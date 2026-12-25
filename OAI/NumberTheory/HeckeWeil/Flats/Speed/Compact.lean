-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.RadixSpec

/-!
# Color pairing and compaction
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

open scoped Classical

/-- Count a mask. -/
def pop {I : Type} (p : I → Prop) := Nat.card {i // p i}

variable {I C α : Type} [Finite I]

lemma pop_le (p : I → Prop) : pop p ≤ Nat.card I :=
  Nat.card_le_card_of_injective _ Subtype.val_injective

lemma pop_eq {I : Type} [Fintype I] (p : I → Prop) :
    pop p = ∑ i, if p i then 1 else 0 := by
  rw [pop, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma pop_fin (n k : ℕ) (le : k ≤ n) : pop (fun i : Fin n => i.val < k) = k := by
  let e : {i : Fin n // i.val < k} ≃ Fin k :=
    ⟨fun i => ⟨_, i.2⟩, fun i => ⟨⟨i, by omega⟩, i.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [pop, Nat.card_congr e, Nat.card_fin]

lemma pop_gates :
    Gates (@pop I) (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) := by
  let := Fintype.ofFinite I
  rw [funext pop_eq]
  (suffices q0 : ∑ i : I, (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * max (span fun (s : I → Prop) => OfNat.ofNat (nat_lit 1)) (span fun (s : I → Prop) => OfNat.ofNat
     (nat_lit 0))) + Finset.card (α := I) Finset.univ * (OfNat.ofNat (nat_lit 16) * span fun (s : I → Prop) => ∑ i : I, if s i then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat
     (nat_lit 4096) * Nat.card I * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (Nat.card I)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q2 := @Pi.finite _ _ qi1 (fun (q1 : I) => Prop.instFinite)
      have q5 := @Cost.const (I → Prop) ℕ instBusNat (Deck.own (I → Prop)) 1
      have q6 := @Cost.const (I → Prop) ℕ instBusNat (Deck.own (I → Prop)) 0
      have q7 := fun (q3 : I) => have q4 := (@Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (I → Prop) instBusForall) q3 :); (@Cost.iteNat _ _ _ _ _ _ _ _ _ q2 q4 q5 q6 :)
      exact Cost.le (@Cost.sumNat _ _ _ q2 _ _ Finset.univ q7) q0))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Nat.clog 2 (Nat.card I)
   let q3 := 4096 * Nat.card I * (1 + q2)
   let q4 := max (span fun (s : I → Prop) => OfNat.ofNat (nat_lit 1)) (span fun (s : I → Prop) => OfNat.ofNat (nat_lit 0))
   let q5 := 4 * q4
   let q6 := 0 + (0 + 0) + q5
   let q7 := ∑ i : I, q6
   let q8 := span fun (s : I → Prop) => ∑ i : I, if s i then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)
   let q9 := 16 * q8
   let q10 := Finset.card (α := I) Finset.univ * q9
   let q11 := q7 + q10
   let q13 := Oom.L (Nat.card I)
   let q14 := Oom.dot (Int.ofNat 1) q13 Oom.dotZ
   let q15 := Oom.dot (Int.negSucc 5) Oom.dotU q14
   let q17 := Oom.dot (Int.negSucc 0) q13 Oom.dotZ
   let q18 := Oom.dot (Int.negSucc 0) Oom.dotU q17
   have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 7)
   have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.negSucc 0) (Int.negSucc 5) (Int.negSucc 0) rfl
   have q27 := fun (q12 : Oom.Miss true q15 → False) (q16 : Oom.Miss false q18 → False) => have q25 := (fun (q20 : Oom.Holds true q15) => have q24 := (Oom.fuse_pos _ _ _ _ _ _ q23 rfl rfl rfl false _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q20 :); (q16 q24 :) :); (Oom.pivot _ _ (fun (q19 : Oom.Miss true q15) => q12 q19) q25 :)
   let q29 := Oom.dot (Int.ofNat 0) Oom.dotU q14
   have q34 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q40 := fun (q28 : Oom.Miss false q29 → False) (q30 : Oom.Miss false q18 → Oom.Miss true q15 → False) (q31 : Oom.Miss true q15) => have q38 := (fun (q33 : Oom.Holds false q29) =>
     have q37 := (Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q33 :); (q30 q37 q31 :) :); (Oom.pivot _ _ (fun (q32 : Oom.Miss false q29) => q28 q32) q38 :)
   let q42 := peak fun (i : I) => q6
   let q43 := Oom.L (Nat.card I * q42)
   let q44 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 Oom.dotZ)
   let q46 := Oom.dot (Int.ofNat 1) q43 Oom.dotZ
   have q53 := fun (q41 : Oom.Miss false q44 → Oom.Miss false q29 → False) (q45 : Oom.Miss false q29 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q46) → False) (q47 : Oom.Miss false q29) => have q51 := (fun
     (q49 : Oom.Holds false q44) => q45 q47 (@Oom.fuse_pos _ _ _ _ q44 _ (@Oom.fuse_both _ _ _ q46 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q34 q43 _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q49) :);
     (Oom.pivot _ _ (fun (q48 : Oom.Miss false q44) => q41 q48 q47) q51 :)
   have q54 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card I * q42))
   let q56 := Oom.L q7
   let q57 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q56 q46)
   let q59 := Oom.dot (Int.ofNat 1) q56 Oom.dotZ
   let q60 := Oom.dot (Int.ofNat 0) Oom.dotU q59
   have q65 := Oom.fuse_right _ _ _ _ _ _ q34 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q56 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q71 := fun (q55 : Oom.Miss false q57 → False) (q58 : Oom.Miss false q29 → Oom.Miss false q60 → False) (q61 : Oom.Miss false q29) (q62 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q46)) => have q69 := (fun
     (q64 : Oom.Holds false q57) => have q68 := (Oom.fuse_pos _ _ _ _ _ _ q67 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q62 q64 :); (q58 q61 q68 :) :);
     (Oom.pivot _ _ (fun (q63 : Oom.Miss false q57) => q55 q63) q69 :)
   let q73 := Oom.L (Finset.card (α := I) Finset.univ)
   let q74 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q73 q14)
   have q80 := Oom.fuse_right _ _ _ _ _ _ q34 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q73 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q86 := fun (q72 : Oom.Miss false q74 → False) (q75 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q73 Oom.dotZ)) → Oom.Miss false q60 → False) (q76 : Oom.Miss false q29) (q77 : Oom.Miss false q60) =>
     have q84 := (fun (q79 : Oom.Holds false q74) => have q83 := (Oom.fuse_pos _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q76 q79 :); (q75 q83 q77 :) :);
     (Oom.pivot _ _ (fun (q78 : Oom.Miss false q74) => q72 q78) q84 :)
   have q87 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Finset.card_univ I this))
   have q88 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q89 := Oom.fuse_right _ _ _ _ _ _ q88 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q90 := Oom.fuse_left _ _ _ _ _ _ q89 (Oom.L (Fintype.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 q73 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q93 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Oom.fcard I this))
   have q94 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Fintype.card I)) q14)) q93
   have q95 := Oom.fuse_cancel _ _ _ _ _ _ q35 (Oom.L (Fintype.card I)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q97 := Oom.fuse_pos _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q94
   have q98 := Oom.fuse_neg _ _ _ _ _ _ q92 rfl rfl rfl false false q97
   have q99 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q73 (Oom.dot (Int.ofNat 1) (Oom.L (Fintype.card I)) Oom.dotZ)))) _ q87 q98
   let q101 := Oom.L q10
   let q102 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q101 Oom.dotZ)
   have q111 := fun (q100 : Oom.Miss false q102 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q73 Oom.dotZ)) → False) (q103 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.ofNat 1) q101 Oom.dotZ)) → Oom.Miss false q60 → False) (q104 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q73 Oom.dotZ))) (q105 : Oom.Miss false q60) => have q107 := (fun (q106 : Oom.Miss false q102) =>
     q100 q106 q104 :); have q110 := (fun (q108 : Oom.Holds false q102) => q103 (@Oom.fuse_pos _ _ _ _ q102 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q34 q101 _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q108) q105 :); (Oom.pivot _ _ q107 q110 :)
   have q112 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q10))
   let q114 := Oom.L q11
   let q115 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q114 q59)
   have q122 := Oom.fuse_right _ _ _ _ _ _ q34 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q114 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q127 := fun (q113 : Oom.Miss false q115 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q101 Oom.dotZ)) → False) (q116 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.ofNat 1) q114 Oom.dotZ)) → False) (q117 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q101 Oom.dotZ))) (q118 : Oom.Miss false q60) => have q120 := (fun (q119 : Oom.Miss false q115) => q113 q119 q117 :);
     have q126 := (fun (q121 : Oom.Holds false q115) => have q125 := (Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q118 q121 :); (q116 q125 :) :); (Oom.pivot _ _ q120 q126 :)
   have q128 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
   have q140 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 6)
   have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.negSucc 5) (Int.negSucc 0) rfl
   have q145 := fun (q133 : Oom.Miss false q18 → Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q15 → False) (q134 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q135 : Oom.Miss false q18) (q136 : Oom.Miss true q15) => have q138 := (fun (q137 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) =>
     q133 q135 q137 q136 :); have q144 := (fun (q139 : Oom.Holds true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q143 := (Oom.fuse_pos _ _ _ _ _ _ q142 rfl rfl rfl false _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q139 :); (q134 q143 :) :); (Oom.pivot _ _ q138 q144 :)
   let q147 := Oom.L q2
   let q148 := Oom.dot (Int.ofNat 1) q147 Oom.dotZ
   let q149 := Oom.dot (Int.negSucc 5) Oom.dotU q148
   have q157 := Oom.fuse_left _ _ _ _ _ _ q34 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.negSucc 5) (Int.negSucc 5) rfl
   have q162 := fun (q146 : Oom.Miss false q18 → Oom.Miss true q149 → Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q150 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q147 q14)) → False) (q151 : Oom.Miss false q18) (q152 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q153 : Oom.Miss true q15) => have q155 := (fun
     (q154 : Oom.Miss true q149) => q146 q151 q154 q152 :); have q161 := (fun (q156 : Oom.Holds true q149) => have q160 := (Oom.fuse_pos _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q153 q156 :);
     (q150 q160 :) :); (Oom.pivot _ _ q155 q161 :)
   let q165 := Oom.dot (Int.negSucc 0) (Oom.L 4096) q17
   have q172 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 9)
   have q173 := Oom.fuse_cancel _ _ _ _ _ _ q172 (Oom.L 4096) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 3) (Int.negSucc 11) (Int.negSucc 0) rfl
   have q176 := Oom.fuse_left _ _ _ _ _ _ q34 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 (Oom.L 4096) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.negSucc 11) (Int.negSucc 11) rfl
   have q181 := Oom.fuse_left _ _ _ _ _ _ q34 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 (Oom.L 4096) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 6) (Int.negSucc 11) (Int.negSucc 5) rfl
   have q185 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 (Oom.L 4096) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 6) (Int.negSucc 11) (Int.negSucc 5) rfl
   have q190 := fun (q163 : Oom.Miss false (Oom.dot (Int.negSucc 11) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4096) Oom.dotZ)) → False) (q164 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 4096) Oom.dotZ)) → Oom.Miss false q18 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q165) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4096) q148)) → Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4096) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q166 : Oom.Miss false q18) (q167 : Oom.Miss true q149) (q168 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q170 := (fun (q169 : Oom.Miss false (Oom.dot (Int.negSucc 11) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4096) Oom.dotZ))) => q163 q169 :); have q179 := (Oom.weaken true false (Int.negSucc 11)
     (Int.negSucc 0) q17 rfl q166 :); have q189 := (fun (q171 : Oom.Holds false (Oom.dot (Int.negSucc 11) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4096) Oom.dotZ))) => have q175 := (Oom.fuse_pos _ _ _ _ _ _ q174 rfl rfl rfl true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q171 :); have q180 := (Oom.fuse_pos _ _ _ _ _ _ q178 rfl rfl rfl true _ q179 q171 :); have q184 := (Oom.fuse_pos _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q167 q171 :); have q188 := (Oom.fuse_pos _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q168 q171 :); (q164 q175 q166 q180 q184 q188 :) :); (Oom.pivot _ _ q170 q189 :)
   have q191 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 4096) 12 (@Eq.refl Bool true)
   let q193 := Oom.L (4096 * Nat.card I)
   let q194 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q193 q165)
   let q196 := Oom.dot (Int.negSucc 0) q193 Oom.dotZ
   let q197 := Oom.dot (Int.negSucc 0) q193 q14
   let q198 := Oom.dot (Int.ofNat 1) q147 q14
   let q199 := Oom.dot (Int.negSucc 0) q193 q198
   let q200 := Oom.dot (Int.ofNat 1) (Oom.L 1) q14
   let q201 := Oom.dot (Int.negSucc 0) q193 q200
   have q211 := Oom.fuse_right _ _ _ _ _ _ q34 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q212 := Oom.fuse_right _ _ _ _ _ _ q211 (Oom.L 4096) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q213 := Oom.fuse_cancel _ _ _ _ _ _ q212 q193 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q216 := Oom.fuse_cancel _ _ _ _ _ _ q34 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q217 := Oom.fuse_right _ _ _ _ _ _ q216 (Oom.L 4096) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q218 := Oom.fuse_cancel _ _ _ _ _ _ q217 q193 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q221 := Oom.fuse_left _ _ _ _ _ _ q216 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q222 := Oom.fuse_right _ _ _ _ _ _ q221 (Oom.L 4096) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q193 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q226 := Oom.fuse_left _ _ _ _ _ _ q216 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q227 := Oom.fuse_right _ _ _ _ _ _ q226 (Oom.L 4096) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q193 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q232 := fun (q192 : Oom.Miss false q194 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4096) Oom.dotZ)) → Oom.Miss false q18 → False) (q195 : Oom.Miss true (Oom.dot
     (Int.ofNat 0) Oom.dotU q196) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q197) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q199) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q201) → False) (q202 : Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4096) Oom.dotZ))) (q203 : Oom.Miss false q18) (q204 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q165)) (q205 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L 4096) q148))) (q206 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4096) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) => have q208 := (Oom.weaken false true (Int.negSucc 0)
     (Int.ofNat 3) (Oom.dot (Int.negSucc 0) (Oom.L 4096) Oom.dotZ) rfl q202 :); have q209 := (fun (q207 : Oom.Miss false q194) => q192 q207 q208 q203 :); have q231 := (fun (q210 : Oom.Holds false q194) =>
     have q215 := (Oom.fuse_pos _ _ _ _ _ _ q214 rfl rfl rfl true _ q204 q210 :); have q220 := (Oom.fuse_pos _ _ _ _ _ _ q219 rfl rfl rfl true _ q202 q210 :); have q225 := (Oom.fuse_pos _ _ _ _ _ _ q224 rfl rfl rfl true _ q205 q210 :);
     have q230 := (Oom.fuse_pos _ _ _ _ _ _ q229 rfl rfl rfl true _ q206 q210 :); (q195 q215 q220 q225 q230 :) :); (Oom.pivot _ _ q209 q231 :)
   have q233 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (4096 * Nat.card I))
   let q235 := Oom.L (1 + q2)
   let q236 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q235 Oom.dotZ)
   let q238 := Oom.dot (Int.negSucc 0) Oom.dotU q196
   let q239 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q235 Oom.dotZ)
   let q240 := Oom.dot (Int.negSucc 0) q235 q196
   have q248 := Oom.fuse_cancel _ _ _ _ _ _ q34 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q251 := Oom.fuse_left _ _ _ _ _ _ q157 q193 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q252 := Oom.fuse_cancel _ _ _ _ _ _ q251 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q255 := Oom.fuse_left _ _ _ _ _ _ q34 q193 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q256 := Oom.fuse_cancel _ _ _ _ _ _ q255 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q259 := Oom.fuse_left _ _ _ _ _ _ q157 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q260 := Oom.fuse_left _ _ _ _ _ _ q259 q193 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q264 := Oom.fuse_left _ _ _ _ _ _ q157 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q265 := Oom.fuse_left _ _ _ _ _ _ q264 q193 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q271 := fun (q234 : Oom.Miss false q236 → False) (q237 : Oom.Miss false q238 → Oom.Miss false q239 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q235 q197)) → Oom.Miss true (Oom.dot
     (Int.ofNat 0) Oom.dotU q240) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q235 q199)) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q235 q201)) → False) (q241 : Oom.Miss true
     (Oom.dot (Int.ofNat 0) Oom.dotU q196)) (q242 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q197)) (q243 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q199)) (q244 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q201)) =>
     have q247 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0) q196 rfl q241 :); have q269 := (fun (q246 : Oom.Holds false q236) => have q250 := (Oom.fuse_pos _ _ _ _ _ _ q249 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q246 :); have q254 := (Oom.fuse_pos _ _ _ _ _ _ q253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q242 q246 :);
     have q258 := (Oom.fuse_pos _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q241 q246 :); have q263 := (Oom.fuse_pos _ _ _ _ _ _ q262 rfl rfl rfl true _ q243 q246 :);
     have q268 := (Oom.fuse_pos _ _ _ _ _ _ q267 rfl rfl rfl true _ q244 q246 :); (q237 q247 q250 q254 q258 q263 q268 :) :); (Oom.pivot _ _ (fun (q245 : Oom.Miss false q236) => q234 q245) q269 :)
   have q272 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + q2)))
   have q273 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q276 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q278 := Oom.fuse_pos _ _ _ _ _ _ q277 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
   have q279 := Oom.fuse_neg _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q278
   have q280 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q235 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q272 q279
   let q282 := Oom.L q3
   let q283 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q282 q240)
   let q285 := Oom.dot (Int.negSucc 0) q282 q14
   let q286 := Oom.dot (Int.negSucc 0) q282 Oom.dotZ
   let q287 := Oom.dot (Int.ofNat 0) Oom.dotU q286
   let q288 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q282 q198)
   let q289 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q282 q200)
   have q299 := Oom.fuse_right _ _ _ _ _ _ q157 q193 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q300 := Oom.fuse_right _ _ _ _ _ _ q299 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 q282 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q304 := Oom.fuse_right _ _ _ _ _ _ q34 q193 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q305 := Oom.fuse_right _ _ _ _ _ _ q304 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q282 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q309 := Oom.fuse_right _ _ _ _ _ _ q259 q193 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q310 := Oom.fuse_right _ _ _ _ _ _ q309 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 q282 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q314 := Oom.fuse_right _ _ _ _ _ _ q264 q193 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q315 := Oom.fuse_right _ _ _ _ _ _ q314 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 q282 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q320 := fun (q281 : Oom.Miss false q283 → Oom.Miss false q238 → Oom.Miss false q239 → False) (q284 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q285) → Oom.Miss true q287 → Oom.Miss true q288 → Oom.Miss true q289 → False)
     (q290 : Oom.Miss false q238) (q291 : Oom.Miss false q239) (q292 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q235 q197))) (q293 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q240)) (q294 : Oom.Miss true
     (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q235 q199))) (q295 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q235 q201))) => have q297 := (fun (q296 : Oom.Miss false q283) =>
     q281 q296 q290 q291 :); have q319 := (fun (q298 : Oom.Holds false q283) => have q303 := (Oom.fuse_pos _ _ _ _ _ _ q302 rfl rfl rfl true _ q292 q298 :); have q308 := (Oom.fuse_pos _ _ _ _ _ _ q307 rfl rfl rfl true _ q293 q298 :);
     have q313 := (Oom.fuse_pos _ _ _ _ _ _ q312 rfl rfl rfl true _ q294 q298 :); have q318 := (Oom.fuse_pos _ _ _ _ _ _ q317 rfl rfl rfl true _ q295 q298 :); (q284 q303 q308 q313 q318 :) :); (Oom.pivot _ _ q297 q319 :)
   have q325 := fun (q321 : Oom.Miss false q283) (q322 : Oom.Miss false q238) (q323 : Oom.Miss false q239) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q282 _ q240 _
     (@Oom.Order.step _ _ q193 q235 _ q196 rfl) rfl) q321) q322 q323
   let q327 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q56 q14)
   let q329 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q56 q286)
   have q336 := Oom.fuse_left _ _ _ _ _ _ q80 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 q56 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
   have q343 := fun (q326 : Oom.Miss false q327 → False) (q328 : Oom.Miss true q329 → Oom.Miss true q287 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q285) → Oom.Miss true q288 → Oom.Miss true q289 → False) (q330 : Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU q285)) (q331 : Oom.Miss true q287) (q332 : Oom.Miss true q288) (q333 : Oom.Miss true q289) => have q340 := (Oom.weaken true true (Int.ofNat 0) (Int.ofNat 3) q285 rfl q330 :); have q341 := (fun
     (q335 : Oom.Holds false q327) => have q339 := (Oom.fuse_pos _ _ _ _ _ _ q338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q330 q335 :); (q328 q339 q331 q340 q332 q333 :) :);
     (Oom.pivot _ _ (fun (q334 : Oom.Miss false q327) => q326 q334) q341 :)
   let q345 := Oom.L q42
   have q348 := fun (q344 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.ofNat 1) q345 q14)))) (q346 : Oom.Miss false q44) => And.left q54 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q43 _ _ _
     (@Oom.Order.step _ _ q13 q345 _ q14 rfl) rfl) q344) q346
   have q349 := Oom.fuse_cancel _ _ _ _ _ _ q88 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q350 := Oom.fuse_left _ _ _ _ _ _ q349 q345 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q351 := Oom.fuse_cancel _ _ _ _ _ _ q350 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q354 := Oom.Laws.L_leRow _ _ (peak_le (fun (q353 : I) => Nat.le_refl q6))
   have q355 := And.right (And.right (@Oom.Laws.L_add_up _ q5 q6 rfl))
   let q357 := Oom.L q5
   let q358 := Oom.L q4
   have q361 := fun (q356 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q357 (Oom.dot (Int.ofNat 1) q358 (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ))))) (q359 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q357 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q5)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q357 _ _ _ (@Oom.Order.step _ _ _ q358 _ _ rfl) rfl) q356) q359
   have q362 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q363 := Oom.fuse_left _ _ _ _ _ _ q362 q358 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q364 := Oom.fuse_cancel _ _ _ _ _ _ q363 q357 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   let q366 := Nat.clog (OfNat.ofNat (nat_lit 2)) (peak fun (s : I → Prop) => OfNat.ofNat (nat_lit 1))
   let q367 := max q366 (Nat.clog 2 1)
   have q368 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q367 + 1)))
   have q369 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q370 := Oom.L (q367 + 1)
   have q371 := Oom.fuse_cancel _ _ _ _ _ _ q369 q370 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q372 := Oom.fuse_both _ _ _ _ _ _ q371 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q373 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q375 := Oom.fuse_pos _ _ _ _ _ _ q374 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
   have q376 := Oom.fuse_neg _ _ _ _ _ _ q372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q375
   have q378 := Oom.Push.cLog _ _ (peak_le (fun (q377 : I → Prop) => Nat.le_refl 1))
   have q379 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q380 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q383 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q384 := Oom.fuse_both _ _ _ _ _ _ q383 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q385 := Oom.fuse_pos _ _ _ _ _ _ q384 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q386 := Oom.fuse_neg _ _ _ _ _ _ q382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q385
   have q387 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q379)) q386
   have q388 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q389 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q390 := Oom.fuse_pos _ _ _ _ _ _ q389 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q387)
   have q391 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 (Oom.L q366) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q394 := Oom.fuse_neg _ _ _ _ _ _ q393 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q390
   have q395 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q366) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q378) q394
   have q396 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L q366) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q398 := Oom.fuse_pos _ _ _ _ _ _ q397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q395)
   let q399 := Oom.L q367
   have q400 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L q366) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q401 := Oom.fuse_cancel _ _ _ _ _ _ q400 q399 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q402 := Oom.fuse_both _ _ _ _ _ _ q401 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q403 := Oom.fuse_neg _ _ _ _ _ _ q402 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q398
   have q404 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q399 (Oom.dot (Int.ofNat 1) (Oom.L q366) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q399 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q367)) q403 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q391 q399 _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q390)
   have q405 := Oom.fuse_cancel _ _ _ _ _ _ q34 q399 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q407 := Oom.fuse_pos _ _ _ _ _ _ q406 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q404)
   have q408 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q370 Oom.dotZ))) _ q407
   have q409 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q370 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ _ (And.right q368) q376 q408
   have q410 := Oom.fuse_cancel _ _ _ _ _ _ q34 q370 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q412 := Oom.fuse_pos _ _ _ _ _ _ q411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q409)
   have q413 := Oom.fuse_left _ _ _ _ _ _ q88 q370 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q414 := Oom.L (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : I → Prop) => OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)))
   have q415 := Oom.fuse_cancel _ _ _ _ _ _ q413 q414 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q417 := Oom.fuse_neg _ _ _ _ _ _ q416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q412
   have q418 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q414 (Oom.dot (Int.ofNat 1) q370 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q417
   have q419 := Oom.fuse_cancel _ _ _ _ _ _ q34 q414 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q421 := Oom.fuse_pos _ _ _ _ _ _ q420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q418)
   have q422 := Oom.fuse_left _ _ _ _ _ _ q88 q414 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 (Oom.L (span fun (s : I → Prop) => OfNat.ofNat (nat_lit 1))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q425 := Oom.fuse_neg _ _ _ _ _ _ q424 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q421
   have q426 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (span fun (s : I → Prop) => OfNat.ofNat (nat_lit 1))) (Oom.dot (Int.ofNat
     (nat_lit 1)) q414 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q425
   have q427 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (span fun (s : I → Prop) => OfNat.ofNat (nat_lit 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q428 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q429 := Oom.fuse_pos _ _ _ _ _ _ q428 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q426)
   have q430 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L (span fun (s : I → Prop) => OfNat.ofNat (nat_lit 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q431 := Oom.fuse_cancel _ _ _ _ _ _ q430 q358 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q433 := Oom.fuse_neg _ _ _ _ _ _ q432 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q429
   let q434 := peak fun (s : I → Prop) => OfNat.ofNat (nat_lit 0)
   let q435 := Nat.clog 2 q434
   let q436 := max q435 (Nat.clog 2 1)
   have q437 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q436 + 1)))
   have q439 := Oom.Laws.L_leRow _ _ (peak_le (fun (q438 : I → Prop) => Nat.le_refl 0))
   have q440 := Oom.fuse_cancel _ _ _ _ _ _ q380 (Oom.L q434) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q441 := Oom.fuse_both _ _ _ _ _ _ q440 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q442 := Oom.fuse_neg _ _ _ _ _ _ q441 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q385
   have q443 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q434) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ q439 q442
   have q444 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L q434) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q445 := Oom.fuse_both _ _ _ _ _ _ q444 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q446 := Oom.fuse_pos _ _ _ _ _ _ q445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q443)
   have q447 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L q434) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q448 := Oom.fuse_cancel _ _ _ _ _ _ q447 (Oom.L q435) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q450 := Oom.fuse_neg _ _ _ _ _ _ q449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q446
   have q451 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q435) (Oom.dot (Int.ofNat 1) (Oom.L q434) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.C.self q434)) q450
   have q452 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L q435) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q454 := Oom.fuse_pos _ _ _ _ _ _ q453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q451)
   let q455 := Oom.L q436
   have q456 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L q435) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q457 := Oom.fuse_cancel _ _ _ _ _ _ q456 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q459 := Oom.fuse_neg _ _ _ _ _ _ q458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q454
   have q460 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot (Int.ofNat 1) (Oom.L q435) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q455 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q436)) q459 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q391 q455 _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q390)
   have q461 := Oom.fuse_cancel _ _ _ _ _ _ q34 q455 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q463 := Oom.fuse_pos _ _ _ _ _ _ q462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q460)
   let q464 := Oom.L (q436 + 1)
   have q465 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q464 Oom.dotZ))) _ q463
   have q466 := Oom.fuse_cancel _ _ _ _ _ _ q369 q464 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q467 := Oom.fuse_both _ _ _ _ _ _ q466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q468 := Oom.fuse_neg _ _ _ _ _ _ q467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q375
   have q469 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q464 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ _ (And.right q437) q468 q465
   have q470 := Oom.fuse_cancel _ _ _ _ _ _ q34 q464 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q472 := Oom.fuse_pos _ _ _ _ _ _ q471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q469)
   have q473 := Oom.fuse_left _ _ _ _ _ _ q88 q464 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q474 := Oom.L (Nat.clog 2 (q434 + 1))
   have q475 := Oom.fuse_cancel _ _ _ _ _ _ q473 q474 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q476 := Oom.fuse_both _ _ _ _ _ _ q475 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q477 := Oom.fuse_neg _ _ _ _ _ _ q476 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q472
   have q478 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q474 (Oom.dot (Int.ofNat 1) q464 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q477
   have q479 := Oom.fuse_cancel _ _ _ _ _ _ q34 q474 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q480 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q481 := Oom.fuse_pos _ _ _ _ _ _ q480 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q478)
   have q482 := Oom.fuse_left _ _ _ _ _ _ q88 q474 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q483 := Oom.fuse_cancel _ _ _ _ _ _ q482 (Oom.L (span fun (s : I → Prop) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q484 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q485 := Oom.fuse_neg _ _ _ _ _ _ q484 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q481
   have q486 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (span fun (s : I → Prop) => OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat
     (nat_lit 1)) q474 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q485
   have q487 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (span fun (s : I → Prop) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q489 := Oom.fuse_pos _ _ _ _ _ _ q488 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q486)
   have q490 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L (span fun (s : I → Prop) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q491 := Oom.fuse_cancel _ _ _ _ _ _ q490 q358 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q492 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q493 := Oom.fuse_neg _ _ _ _ _ _ q492 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q489
   have q494 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q358 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (span fun (s : I → Prop) => OfNat.ofNat
     (nat_lit 1))) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q358 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (span fun (s : I → Prop) => OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _
     (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q4)) q433 q493
   have q495 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q496 := Oom.fuse_cancel _ _ _ _ _ _ q495 q358 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q497 := Oom.fuse_both _ _ _ _ _ _ q496 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
   have q498 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q499 := Oom.fuse_both _ _ _ _ _ _ q498 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q500 := Oom.fuse_pos _ _ _ _ _ _ q499 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 rfl 2 (@Eq.refl Bool true)))
   have q501 := Oom.fuse_pos _ _ _ _ _ _ q497 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q500 (Oom.FM.Forward.toHolds _ _ q494)
   have q502 := Oom.fuse_neg _ _ _ _ _ _ q365 rfl rfl rfl false false q501
   have q503 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 3)
   have q504 := Oom.fuse_cancel _ _ _ _ _ _ q503 q357 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q505 := Oom.fuse_both _ _ _ _ _ _ q504 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q506 := Oom.fuse_neg _ _ _ _ _ _ q505 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q507 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q361 q502 q506)
   have q508 := Oom.fuse_cancel _ _ _ _ _ _ q34 q357 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q510 := Oom.fuse_pos _ _ _ _ _ _ q509 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q507
   have q511 := Oom.fuse_left _ _ _ _ _ _ q88 q357 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q512 := Oom.L q6
   have q513 := Oom.fuse_cancel _ _ _ _ _ _ q511 q512 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q515 := Oom.fuse_neg _ _ _ _ _ _ q514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q510
   have q516 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + (0 + 0)))
   have q517 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
   have q518 := Oom.fuse_both _ _ _ _ _ _ q383 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q519 := Oom.fuse_pos _ _ _ _ _ _ q518 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q520 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q519
   have q521 := Oom.fuse_cancel _ _ _ _ _ _ q380 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q523 := Oom.fuse_neg _ _ _ _ _ _ q522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q385
   have q524 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q517) q523 q520
   have q525 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q526 := Oom.fuse_both _ _ _ _ _ _ q525 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q527 := Oom.fuse_pos _ _ _ _ _ _ q526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q524)
   have q528 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q529 := Oom.fuse_cancel _ _ _ _ _ _ q528 (Oom.L (0 + (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q531 := Oom.fuse_neg _ _ _ _ _ _ q530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q527
   have q532 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)))) _ _ (And.right (And.right q516)) q531
     (@Oom.FM.Forward.constImp _ _ q519)
   have q533 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (0 + (0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q535 := Oom.fuse_pos _ _ _ _ _ _ q534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q532)
   have q536 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q512 Oom.dotZ))) _ q535
   have q537 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q512 (Oom.dot (Int.ofNat 1) q357 Oom.dotZ)))) _ _ q355 q515 q536
   have q538 := Oom.fuse_cancel _ _ _ _ _ _ q34 q512 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q540 := Oom.fuse_pos _ _ _ _ _ _ q539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q537)
   have q541 := Oom.fuse_left _ _ _ _ _ _ q88 q512 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q542 := Oom.fuse_cancel _ _ _ _ _ _ q541 q345 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q544 := Oom.fuse_neg _ _ _ _ _ _ q543 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q540
   have q545 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q345 (Oom.dot (Int.ofNat 1) q512 Oom.dotZ)))) _ q354 q544
   have q546 := Oom.fuse_cancel _ _ _ _ _ _ q34 q345 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q547 := Oom.fuse_both _ _ _ _ _ _ q546 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q548 := Oom.fuse_pos _ _ _ _ _ _ q547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q545)
   have q549 := Oom.fuse_neg _ _ _ _ _ _ q352 rfl rfl rfl false false q548
   have q550 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
   have q551 := Oom.fuse_cancel _ _ _ _ _ _ q550 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q552 := Oom.fuse_both _ _ _ _ _ _ q551 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q553 := Oom.fuse_pos _ _ _ _ _ _ q552 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
   have q554 := Oom.fuse_cancel _ _ _ _ _ _ q89 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
   have q556 := Oom.fuse_neg _ _ _ _ _ _ q555 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q553
   have q557 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q348 q549 q556)
   have q558 := Oom.fuse_cancel _ _ _ _ _ _ q35 q43 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q559 := Oom.fuse_both _ _ _ _ _ _ q558 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q560 := Oom.fuse_pos _ _ _ _ _ _ q559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q557
   have q561 := Oom.fuse_left _ _ _ _ _ _ q89 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q562 := Oom.fuse_cancel _ _ _ _ _ _ q561 q56 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q563 := Oom.fuse_both _ _ _ _ _ _ q562 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q564 := Oom.fuse_neg _ _ _ _ _ _ q563 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q560
   have q565 := Oom.FM.Forward.lift1 (Oom.Miss false q57) _ (@Oom.Laws.L_leRow q7 _ (@Oom.sum_bound I _ _)) q564
   let q568 := Oom.dot (Int.ofNat 1) q73 q286
   let q569 := Oom.dot (Int.ofNat 0) Oom.dotU q568
   let q570 := Oom.dot (Int.ofNat 1) q73 (Oom.dot (Int.negSucc 0) q282 q148)
   let q571 := Oom.dot (Int.ofNat 1) q73 (Oom.dot (Int.negSucc 0) q282 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))
   have q579 := Oom.fuse_left _ _ _ _ _ _ q80 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q580 := Oom.fuse_left _ _ _ _ _ _ q579 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q581 := Oom.fuse_cancel _ _ _ _ _ _ q580 q73 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q582 := Oom.fuse_both _ _ _ _ _ _ q581 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q584 := Oom.fuse_left _ _ _ _ _ _ q80 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q585 := Oom.fuse_left _ _ _ _ _ _ q584 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q586 := Oom.fuse_cancel _ _ _ _ _ _ q585 q73 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q587 := Oom.fuse_both _ _ _ _ _ _ q586 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q589 := Oom.fuse_cancel _ _ _ _ _ _ q336 q73 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q590 := Oom.fuse_both _ _ _ _ _ _ q589 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q594 := fun (q566 : Oom.Miss false q74 → False) (q567 : Oom.Miss true q329 → Oom.Miss true q287 → Oom.Miss true q569 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q570) → Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU q571) → False) (q572 : Oom.Miss true q329) (q573 : Oom.Miss true q287) (q574 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q285)) (q575 : Oom.Miss true q288) (q576 : Oom.Miss true q289) => have q592 := (fun
     (q578 : Oom.Holds false q74) => have q583 := (Oom.fuse_pos _ _ _ _ _ _ q582 rfl rfl rfl true _ q575 q578 :); have q588 := (Oom.fuse_pos _ _ _ _ _ _ q587 rfl rfl rfl true _ q576 q578 :); have q591 := (Oom.fuse_pos _ _ _ _ _ _ q590
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q574 q578 :); (q567 q572 q573 q591 q583 q588 :) :); (Oom.pivot _ _ (fun (q577 : Oom.Miss false q74) => q566 q577) q592 :)
   let q597 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q571)
   have q606 := Oom.fuse_left _ _ _ _ _ _ q181 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q607 := Oom.fuse_left _ _ _ _ _ _ q606 q73 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q608 := Oom.fuse_cancel _ _ _ _ _ _ q607 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q609 := Oom.fuse_both _ _ _ _ _ _ q608 Oom.dotU (Int.ofNat 2) (Int.ofNat 4) (Int.ofNat 6) rfl
   have q611 := Oom.fuse_left _ _ _ _ _ _ q185 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q612 := Oom.fuse_left _ _ _ _ _ _ q611 q73 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q613 := Oom.fuse_cancel _ _ _ _ _ _ q612 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q614 := Oom.fuse_both _ _ _ _ _ _ q613 Oom.dotU (Int.ofNat 2) (Int.ofNat 4) (Int.ofNat 6) rfl
   have q617 := fun (q595 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False) (q596 : Oom.Miss true q329 → Oom.Miss true q287 → Oom.Miss true q569 → Oom.Miss true (Oom.dot
     (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q570)) → Oom.Miss true q597 → False) (q598 : Oom.Miss true q329) (q599 : Oom.Miss true q287) (q600 : Oom.Miss true q569) (q601 : Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU q570)) (q602 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q571)) => have q604 := (fun (q603 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q595 q603 :);
     have q616 := (fun (q605 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => have q610 := (Oom.fuse_pos _ _ _ _ _ _ q609 rfl rfl rfl true _ q601 q605 :);
     have q615 := (Oom.fuse_pos _ _ _ _ _ _ q614 rfl rfl rfl true _ q602 q605 :); (q596 q598 q599 q600 q610 q615 :) :); (Oom.pivot _ _ q604 q616 :)
   have q618 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 16) 4 (@Eq.refl Bool true)
   let q620 := peak fun (s : I → Prop) => ∑ i : I, if s i then OfNat.ofNat (nat_lit 1) else OfNat.ofNat (nat_lit 0)
   let q621 := Nat.clog 2 q620
   let q622 := max q621 (Nat.clog 2 1)
   let q623 := Oom.L q622
   let q624 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q623 q148)
   let q626 := Oom.dot (Int.ofNat 1) (Oom.L 16) q568
   have q634 := Oom.fuse_right _ _ _ _ _ _ q34 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q635 := Oom.fuse_left _ _ _ _ _ _ q634 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q636 := Oom.fuse_left _ _ _ _ _ _ q635 q73 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q637 := Oom.fuse_left _ _ _ _ _ _ q636 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q638 := Oom.fuse_cancel _ _ _ _ _ _ q637 q623 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q639 := Oom.fuse_both _ _ _ _ _ _ q638 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
   have q643 := fun (q619 : Oom.Miss false q624 → False) (q625 : Oom.Miss true q329 → Oom.Miss true q287 → Oom.Miss true q569 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q623 q626)) → Oom.Miss true q597 → False)
     (q627 : Oom.Miss true q329) (q628 : Oom.Miss true q287) (q629 : Oom.Miss true q569) (q630 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q570))) (q631 : Oom.Miss true q597) => have q641 := (fun
     (q633 : Oom.Holds false q624) => have q640 := (Oom.fuse_pos _ _ _ _ _ _ q639 rfl rfl rfl true _ q630 q633 :); (q625 q627 q628 q629 q640 q631 :) :); (Oom.pivot _ _ (fun (q632 : Oom.Miss false q624) => q619 q632) q641 :)
   have q644 := Oom.fuse_right _ _ _ _ _ _ q88 q147 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q645 := Oom.L q621
   have q646 := Oom.fuse_left _ _ _ _ _ _ q644 q645 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q647 := Oom.fuse_cancel _ _ _ _ _ _ q646 q623 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q648 := Oom.fuse_both _ _ _ _ _ _ q647 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q655 := fun (q649 : I → Prop) => have q650 := (@Oom.sum_bound I this (fun i => if q649 i then 1 else 0) :); have q653 := (fun (q651 : I) => have q652 := (@Oom.ite_up (q649 q651) (Classical.propDecidable (q649 q651)) 1 0 :);
     (Nat.le_trans q652 (Nat.le_refl (max 1 0)) :) :); have q654 := (Oom.Push.mul _ _ _ _ (Nat.le_refl (Nat.card I)) (peak_le q653) :); (Nat.le_trans q650 q654 :)
   have q656 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q655))
   have q657 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2 + Nat.clog 2 (max 1 0)))
   have q658 := Oom.C.num _ _ (@Eq.refl ℕ 0) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q659 := Oom.fuse_cancel _ _ _ _ _ _ q380 (Oom.L (Nat.clog 2 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q660 := Oom.fuse_both _ _ _ _ _ _ q659 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q661 := Oom.fuse_neg _ _ _ _ _ _ q660 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q385
   have q662 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q658)) q661
   have q663 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (Nat.clog 2 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q664 := Oom.fuse_both _ _ _ _ _ _ q663 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q665 := Oom.fuse_pos _ _ _ _ _ _ q664 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q662)
   have q666 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L (Nat.clog 2 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q667 := Oom.fuse_cancel _ _ _ _ _ _ q666 (Oom.L (max (Nat.clog 2 1) (Nat.clog 2 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q668 := Oom.fuse_both _ _ _ _ _ _ q667 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q669 := Oom.fuse_neg _ _ _ _ _ _ q668 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q665
   have q670 := Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max (Nat.clog 2 1) (Nat.clog 2 0)))
   have q671 := Oom.fuse_cancel _ _ _ _ _ _ q391 (Oom.L (max (Nat.clog 2 1) (Nat.clog 2 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q672 := Oom.fuse_both _ _ _ _ _ _ q671 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q673 := Oom.fuse_neg _ _ _ _ _ _ q672 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q390
   have q674 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max (Nat.clog 2 1) (Nat.clog 2 0))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) (Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max (Nat.clog 2 1) (Nat.clog 2 0))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 0)) Oom.dotZ)))) _ q670 q673 q669
   have q675 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (max (Nat.clog 2 1) (Nat.clog 2 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q677 := Oom.fuse_pos _ _ _ _ _ _ q676 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q674)
   have q678 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L (max (Nat.clog 2 1) (Nat.clog 2 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q679 := Oom.fuse_cancel _ _ _ _ _ _ q678 (Oom.L (Nat.clog 2 (max 1 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q680 := Oom.fuse_both _ _ _ _ _ _ q679 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q681 := Oom.fuse_neg _ _ _ _ _ _ q680 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q677
   have q682 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (max 1 0))) (Oom.dot (Int.ofNat 1) (Oom.L (max (Nat.clog 2 1) (Nat.clog 2 0))) Oom.dotZ)))) _
     (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.C.maxi _ _))) q681
   have q683 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (Nat.clog 2 (max 1 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q684 := Oom.fuse_both _ _ _ _ _ _ q683 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q685 := Oom.fuse_pos _ _ _ _ _ _ q684 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q682)
   let q686 := Oom.L (q2 + Nat.clog 2 (max 1 0))
   let q687 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q686 q148)
   have q688 := Oom.FM.Forward.constImp (Oom.Miss false q687) _ q685
   have q689 := Oom.FM.Forward.lift2 (Oom.Miss false q687) _ _ (And.left (And.right q657)) (@Oom.FM.Forward.trivialImp _) q688
   have q690 := Oom.fuse_cancel _ _ _ _ _ _ q34 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q691 := Oom.fuse_cancel _ _ _ _ _ _ q690 q686 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q692 := Oom.fuse_both _ _ _ _ _ _ q691 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q693 := Oom.fuse_pos _ _ _ _ _ _ q692 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q689)
   let q694 := Oom.L (Nat.clog 2 (Nat.card I * max 1 0))
   have q695 := Oom.fuse_left _ _ _ _ _ _ q644 q686 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q696 := Oom.fuse_cancel _ _ _ _ _ _ q695 q694 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q697 := Oom.fuse_both _ _ _ _ _ _ q696 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q698 := Oom.fuse_neg _ _ _ _ _ _ q697 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q693
   have q699 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q694 (Oom.dot (Int.ofNat 1) q686 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _)) q698
   have q700 := Oom.fuse_cancel _ _ _ _ _ _ q690 q694 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q701 := Oom.fuse_both _ _ _ _ _ _ q700 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q702 := Oom.fuse_pos _ _ _ _ _ _ q701 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q699)
   have q703 := Oom.fuse_left _ _ _ _ _ _ q644 q694 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q704 := Oom.fuse_cancel _ _ _ _ _ _ q703 q645 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q705 := Oom.fuse_both _ _ _ _ _ _ q704 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q706 := Oom.fuse_neg _ _ _ _ _ _ q705 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q702
   have q707 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q645 (Oom.dot (Int.ofNat 1) q694 Oom.dotZ)))) _ q656 q706
   have q708 := Oom.fuse_cancel _ _ _ _ _ _ q690 q645 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q709 := Oom.fuse_both _ _ _ _ _ _ q708 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q710 := Oom.fuse_pos _ _ _ _ _ _ q709 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q707)
   have q711 := Oom.fuse_neg _ _ _ _ _ _ q648 rfl rfl rfl false false q710
   have q712 := Oom.fuse_left _ _ _ _ _ _ q34 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q713 := Oom.fuse_cancel _ _ _ _ _ _ q712 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q714 := Oom.fuse_both _ _ _ _ _ _ q713 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q715 := Oom.fuse_both _ _ _ _ _ _ q690 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q716 := Oom.fuse_pos _ _ _ _ _ _ q715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base q2))
   have q717 := Oom.fuse_pos _ _ _ _ _ _ q714 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q716 (Oom.FM.Forward.toHolds _ _ q387)
   have q718 := Oom.fuse_left _ _ _ _ _ _ q644 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q719 := Oom.fuse_cancel _ _ _ _ _ _ q718 q623 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q720 := Oom.fuse_both _ _ _ _ _ _ q719 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q721 := Oom.fuse_neg _ _ _ _ _ _ q720 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q717
   have q722 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q623 (Oom.dot (Int.ofNat 1) q645 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q623
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q622)) q711 q721
   let q724 := Oom.L (q622 + 1)
   let q725 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q724 q626)
   have q735 := Oom.fuse_right _ _ _ _ _ _ q34 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q736 := Oom.fuse_right _ _ _ _ _ _ q735 q73 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q737 := Oom.fuse_right _ _ _ _ _ _ q736 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q738 := Oom.fuse_left _ _ _ _ _ _ q737 q623 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q739 := Oom.fuse_cancel _ _ _ _ _ _ q738 q724 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q740 := Oom.fuse_both _ _ _ _ _ _ q739 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q742 := Oom.fuse_right _ _ _ _ _ _ q185 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q743 := Oom.fuse_right _ _ _ _ _ _ q742 q73 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q744 := Oom.fuse_right _ _ _ _ _ _ q743 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q745 := Oom.fuse_cancel _ _ _ _ _ _ q744 q724 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q746 := Oom.fuse_both _ _ _ _ _ _ q745 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q749 := fun (q723 : Oom.Miss true q329 → Oom.Miss true q287 → Oom.Miss true q725 → Oom.Miss true q569 → False) (q726 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q724 (Oom.dot
     (Int.ofNat 1) q623 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q724 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q727 : Oom.Miss true q329) (q728 : Oom.Miss true q287)
     (q729 : Oom.Miss true q569) (q730 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q623 q626))) (q731 : Oom.Miss true q597) => have q733 := (fun (q732 : Oom.Miss true q725) => q723 q727 q728 q732 q729 :);
     have q748 := (fun (q734 : Oom.Holds true q725) => have q741 := (Oom.fuse_pos _ _ _ _ _ _ q740 rfl rfl rfl false _ q730 q734 :); have q747 := (Oom.fuse_pos _ _ _ _ _ _ q746 rfl rfl rfl false _ q731 q734 :); (q726 q741 q747 :) :);
     (Oom.pivot _ _ q733 q748 :)
   let q751 := Oom.L q8
   let q752 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q751 (Oom.dot (Int.ofNat 1) q724 Oom.dotZ))
   have q760 := Oom.fuse_left _ _ _ _ _ _ q34 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q761 := Oom.fuse_left _ _ _ _ _ _ q760 q73 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q762 := Oom.fuse_left _ _ _ _ _ _ q761 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q763 := Oom.fuse_right _ _ _ _ _ _ q762 q724 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q764 := Oom.fuse_cancel _ _ _ _ _ _ q763 q751 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q765 := Oom.fuse_both _ _ _ _ _ _ q764 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q769 := fun (q750 : Oom.Miss false q752 → False) (q753 : Oom.Miss true q329 → Oom.Miss true q287 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q751 q626)) → Oom.Miss true q569 → False)
     (q754 : Oom.Miss true q329) (q755 : Oom.Miss true q287) (q756 : Oom.Miss true q725) (q757 : Oom.Miss true q569) => have q767 := (fun (q759 : Oom.Holds false q752) =>
     have q766 := (Oom.fuse_pos _ _ _ _ _ _ q765 rfl rfl rfl true _ q756 q759 :); (q753 q754 q755 q766 q757 :) :); (Oom.pivot _ _ (fun (q758 : Oom.Miss false q752) => q750 q758) q767 :)
   have q770 := Oom.fuse_right _ _ _ _ _ _ q88 q724 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q771 := Oom.fuse_left _ _ _ _ _ _ q770 (Oom.L (Nat.clog 2 (q620 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q772 := Oom.fuse_cancel _ _ _ _ _ _ q771 q751 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q773 := Oom.fuse_both _ _ _ _ _ _ q772 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q774 := Oom.fuse_cancel _ _ _ _ _ _ q34 q724 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q775 := Oom.fuse_cancel _ _ _ _ _ _ q774 (Oom.L (Nat.clog 2 (q620 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q776 := Oom.fuse_both _ _ _ _ _ _ q775 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q777 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (q620 + 1))) (Oom.dot (Int.ofNat 1) q724 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add q620 _))
   have q778 := Oom.fuse_pos _ _ _ _ _ _ q776 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q777
   have q779 := Oom.fuse_neg _ _ _ _ _ _ q773 rfl rfl rfl false false q778
   have q780 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q751 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (q620 + 1))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q8 _ (@Oom.eq_le q8 _ rfl)) q779
   let q782 := Oom.L q9
   let q783 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q782 q568)
   have q792 := Oom.fuse_left _ _ _ _ _ _ q736 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q793 := Oom.fuse_left _ _ _ _ _ _ q792 q751 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q794 := Oom.fuse_cancel _ _ _ _ _ _ q793 q782 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q795 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q799 := fun (q781 : Oom.Miss true q329 → Oom.Miss true q783 → Oom.Miss true q287 → False) (q784 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q782 (Oom.dot (Int.ofNat 1) q751 (Oom.dot (Int.ofNat 1)
     (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q782 Oom.dotZ)) → False) (q785 : Oom.Miss true q329) (q786 : Oom.Miss true q287) (q787 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.ofNat 1) q751 q626))) (q788 : Oom.Miss true q569) => have q790 := (fun (q789 : Oom.Miss true q783) => q781 q785 q789 q786 :); have q798 := (fun (q791 : Oom.Holds true q783) =>
     have q796 := (Oom.fuse_pos _ _ _ _ _ _ q795 rfl rfl rfl false _ q787 q791 :); (q784 q796 (@Oom.fuse_pos _ _ _ _ q783 q569 (@Oom.fuse_both _ _ _ _ _ q568 (@Oom.fuse_cancel _ _ _ _ q568 q568 q736 q782 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q788 q791) :) :); (Oom.pivot _ _ q790 q798 :)
   let q801 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q101 q286)
   have q809 := Oom.fuse_left _ _ _ _ _ _ q735 q73 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q810 := Oom.fuse_left _ _ _ _ _ _ q809 q782 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q811 := Oom.fuse_cancel _ _ _ _ _ _ q810 q101 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q812 := Oom.fuse_both _ _ _ _ _ _ q811 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q814 := Oom.fuse_cancel _ _ _ _ _ _ q735 q101 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q815 := Oom.fuse_both _ _ _ _ _ _ q814 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q818 := fun (q800 : Oom.Miss true q329 → Oom.Miss true q801 → False) (q802 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q101 (Oom.dot (Int.ofNat 1) q782 (Oom.dot
     (Int.ofNat 1) q73 Oom.dotZ)))) → Oom.Miss false q102 → False) (q803 : Oom.Miss true q329) (q804 : Oom.Miss true q783) (q805 : Oom.Miss true q287) => have q807 := (fun (q806 : Oom.Miss true q801) => q800 q803 q806 :); have q817 := (fun
     (q808 : Oom.Holds true q801) => have q813 := (Oom.fuse_pos _ _ _ _ _ _ q812 rfl rfl rfl false _ q804 q808 :); have q816 := (Oom.fuse_pos _ _ _ _ _ _ q815 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q805 q808 :); (q802 q813 q816 :) :); (Oom.pivot _ _ q807 q817 :)
   let q820 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q114 q286)
   have q826 := Oom.fuse_left _ _ _ _ _ _ q735 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q827 := Oom.fuse_cancel _ _ _ _ _ _ q826 q114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q828 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q830 := Oom.fuse_left _ _ _ _ _ _ q735 q101 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q831 := Oom.fuse_cancel _ _ _ _ _ _ q830 q114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q832 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q836 := fun (q819 : Oom.Miss true q820 → False) (q821 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q114 q59)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q114 (Oom.dot
     (Int.ofNat 1) q101 Oom.dotZ))) → False) (q822 : Oom.Miss true q329) (q823 : Oom.Miss true q801) => have q834 := (fun (q825 : Oom.Holds true q820) => have q829 := (Oom.fuse_pos _ _ _ _ _ _ q828 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q822 q825 :); have q833 := (Oom.fuse_pos _ _ _ _ _ _ q832 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q823 q825 :); (q821 q829 q833 :) :);
     (Oom.pivot _ _ (fun (q824 : Oom.Miss true q820) => q819 q824) q834 :)
   have q840 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
   have q844 := fun (q841 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q101 (Oom.dot (Int.ofNat 1) q782 (Oom.dot (Int.ofNat 1) q73 Oom.dotZ))))) (q842 : Oom.Miss false q102) => And.left
     (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q10)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q101 _ _ _ (@Oom.Order.step _ _ q73 q782 _ _ rfl) rfl) q841) q842
   have q849 := fun (q846 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q782 (Oom.dot (Int.ofNat 1) q751 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ))))) (q847 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q782 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q9)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q782 _ _ _ (@Oom.Order.step _ _ _ q751 _ _ rfl) rfl) q846) q847
   have q851 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q622 + 1)))
   have q857 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   have q867 := fun (q859 : Oom.Miss false q18 → Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q860 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → False) (q861 : Oom.Miss false q18) => have q863 := (fun (q862 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q859 q861 q862 :); have q866 := (fun
     (q864 : Oom.Holds true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q860 (@Oom.fuse_pos _ _ _ _ _ _ q142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q864) :); (Oom.pivot _ _ q863 q866 :)
   let q870 := Oom.dot (Int.negSucc 0) q147 Oom.dotZ
   let q871 := Oom.dot (Int.negSucc 0) Oom.dotU q870
   let q872 := Oom.dot (Int.negSucc 0) q147 q17
   let q873 := Oom.dot (Int.negSucc 0) q147 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   have q879 := Oom.fuse_cancel _ _ _ _ _ _ q21 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q880 := Oom.fuse_both _ _ _ _ _ _ q879 Oom.dotU (Int.negSucc 0) (Int.negSucc 5) (Int.negSucc 0) rfl
   have q882 := Oom.fuse_cancel _ _ _ _ _ _ q176 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q883 := Oom.fuse_both _ _ _ _ _ _ q882 Oom.dotU (Int.negSucc 11) (Int.negSucc 5) (Int.negSucc 17) rfl
   have q886 := Oom.fuse_cancel _ _ _ _ _ _ q185 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q887 := Oom.fuse_both _ _ _ _ _ _ q886 Oom.dotU (Int.negSucc 5) (Int.negSucc 5) (Int.negSucc 11) rfl
   have q891 := fun (q868 : Oom.Miss false q18 → Oom.Miss true q149 → Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q869 : Oom.Miss false q18 → Oom.Miss false q871 → Oom.Miss true
     (Oom.dot (Int.negSucc 11) Oom.dotU q872) → Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU q873) → False) (q874 : Oom.Miss false q18) (q875 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) => have q877 := (fun (q876 : Oom.Miss true q149) => q868 q874 q876 q875 :); have q884 := (Oom.weaken true false (Int.negSucc 17) (Int.negSucc 0) q17 rfl q874 :); have q888 := (Oom.weaken true true (Int.negSucc 11)
     (Int.negSucc 5) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q875 :); have q890 := (fun (q878 : Oom.Holds true q149) => have q881 := (Oom.fuse_pos _ _ _ _ _ _ q880 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q878 :);
     have q885 := (Oom.fuse_pos _ _ _ _ _ _ q883 rfl rfl rfl true _ q884 q878 :); have q889 := (Oom.fuse_pos _ _ _ _ _ _ q887 rfl rfl rfl true _ q888 q878 :); (q869 q874 q881 q885 q889 :) :); (Oom.pivot _ _ q877 q890 :)
   have q901 := Oom.fuse_left _ _ _ _ _ _ q176 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q902 := Oom.fuse_cancel _ _ _ _ _ _ q901 (Oom.L 4096) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q903 := Oom.fuse_both _ _ _ _ _ _ q902 Oom.dotU (Int.ofNat 0) (Int.negSucc 11) (Int.negSucc 11) rfl
   have q905 := Oom.fuse_left _ _ _ _ _ _ q185 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q906 := Oom.fuse_cancel _ _ _ _ _ _ q905 (Oom.L 4096) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q907 := Oom.fuse_both _ _ _ _ _ _ q906 Oom.dotU (Int.ofNat 6) (Int.negSucc 11) (Int.negSucc 5) rfl
   have q909 := Oom.fuse_cancel _ _ _ _ _ _ q140 (Oom.L 4096) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.ofNat 6) (Int.negSucc 11) (Int.negSucc 0) rfl
   have q912 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.negSucc 0) (Int.negSucc 11) (Int.negSucc 12) rfl
   have q916 := Oom.fuse_cancel _ _ _ _ _ _ q712 (Oom.L 4096) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q917 := Oom.fuse_both _ _ _ _ _ _ q916 Oom.dotU (Int.ofNat 3) (Int.negSucc 11) (Int.negSucc 8) rfl
   have q920 := fun (q892 : Oom.Miss false (Oom.dot (Int.negSucc 11) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4096) Oom.dotZ)) → False) (q893 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 4096) Oom.dotZ)) → Oom.Miss false q18 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q165) → Oom.Miss false q871 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4096) q870)) → Oom.Miss true
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4096) q872)) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4096) q873)) → False) (q894 : Oom.Miss false q18) (q895 : Oom.Miss false q871)
     (q896 : Oom.Miss true (Oom.dot (Int.negSucc 11) Oom.dotU q872)) (q897 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU q873)) => have q899 := (fun (q898 : Oom.Miss false (Oom.dot (Int.negSucc 11) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 4096) Oom.dotZ))) => q892 q898 :); have q913 := (Oom.weaken false false (Int.negSucc 12) (Int.negSucc 0) q17 rfl q894 :); have q915 := (Oom.weaken true false (Int.negSucc 8) (Int.negSucc 0) q870 rfl q895 :); have q919 := (fun
     (q900 : Oom.Holds false (Oom.dot (Int.negSucc 11) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4096) Oom.dotZ))) => have q904 := (Oom.fuse_pos _ _ _ _ _ _ q903 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q896 q900 :); have q908 := (Oom.fuse_pos _ _ _ _ _ _ q907 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q897 q900 :); have q911 := (Oom.fuse_pos _ _ _ _ _ _ q910 rfl rfl rfl true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q900 :); have q914 := (Oom.fuse_pos _ _ _ _ _ _ q912 rfl rfl rfl false _ q913 q900 :); have q918 := (Oom.fuse_pos _ _ _ _ _ _ q917 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q915 q900 :); (q893 q911 q894 q914 q895 q918 q904 q908 :) :); (Oom.pivot _ _ q899 q919 :)
   have q934 := Oom.fuse_left _ _ _ _ _ _ q216 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q935 := Oom.fuse_right _ _ _ _ _ _ q934 (Oom.L 4096) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q936 := Oom.fuse_cancel _ _ _ _ _ _ q935 q193 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q937 := Oom.fuse_both _ _ _ _ _ _ q936 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q939 := Oom.fuse_left _ _ _ _ _ _ q211 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q940 := Oom.fuse_right _ _ _ _ _ _ q939 (Oom.L 4096) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q941 := Oom.fuse_cancel _ _ _ _ _ _ q940 q193 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q942 := Oom.fuse_both _ _ _ _ _ _ q941 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q944 := Oom.fuse_left _ _ _ _ _ _ q226 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q945 := Oom.fuse_right _ _ _ _ _ _ q944 (Oom.L 4096) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q946 := Oom.fuse_cancel _ _ _ _ _ _ q945 q193 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q947 := Oom.fuse_both _ _ _ _ _ _ q946 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q949 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q951 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q954 := fun (q921 : Oom.Miss false q194 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4096) Oom.dotZ)) → Oom.Miss false q18 → False)
     (q922 : Oom.Miss false q238 → Oom.Miss false q871 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q193 (Oom.dot (Int.negSucc 0) q147 q14))) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q193 q870)) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q197) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q193 (Oom.dot (Int.negSucc 0) q147 q200))) → False) (q923 : Oom.Miss true
     (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4096) Oom.dotZ))) (q924 : Oom.Miss false q18) (q925 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q165)) (q926 : Oom.Miss false q871) (q927 : Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4096) q870))) (q928 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4096) q872))) (q929 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L 4096) q873))) => have q931 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 6) (Oom.dot (Int.negSucc 0) (Oom.L 4096) Oom.dotZ) rfl q923 :); have q932 := (fun (q930 : Oom.Miss false q194) =>
     q921 q930 q931 q924 :); have q953 := (fun (q933 : Oom.Holds false q194) => have q938 := (Oom.fuse_pos _ _ _ _ _ _ q937 rfl rfl rfl true _ q927 q933 :); have q943 := (Oom.fuse_pos _ _ _ _ _ _ q942 rfl rfl rfl true _ q928 q933 :);
     have q948 := (Oom.fuse_pos _ _ _ _ _ _ q947 rfl rfl rfl true _ q929 q933 :); have q950 := (Oom.fuse_pos _ _ _ _ _ _ q949 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q925 q933 :);
     have q952 := (Oom.fuse_pos _ _ _ _ _ _ q951 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q923 q933 :); (q922 q950 q926 q938 q943 q952 q948 :) :); (Oom.pivot _ _ q932 q953 :)
   let q956 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q235 q870)
   have q966 := Oom.fuse_right _ _ _ _ _ _ q34 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q967 := Oom.fuse_cancel _ _ _ _ _ _ q966 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q968 := Oom.fuse_both _ _ _ _ _ _ q967 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q970 := Oom.fuse_right _ _ _ _ _ _ q157 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q971 := Oom.fuse_left _ _ _ _ _ _ q970 q193 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q972 := Oom.fuse_cancel _ _ _ _ _ _ q971 q235 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q973 := Oom.fuse_both _ _ _ _ _ _ q972 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q975 := Oom.fuse_left _ _ _ _ _ _ q966 q193 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q976 := Oom.fuse_cancel _ _ _ _ _ _ q975 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q977 := Oom.fuse_both _ _ _ _ _ _ q976 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q979 := Oom.fuse_cancel _ _ _ _ _ _ q157 q147 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q980 := Oom.fuse_left _ _ _ _ _ _ q979 q193 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q981 := Oom.fuse_cancel _ _ _ _ _ _ q980 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q982 := Oom.fuse_both _ _ _ _ _ _ q981 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q984 := Oom.fuse_right _ _ _ _ _ _ q264 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q985 := Oom.fuse_left _ _ _ _ _ _ q984 q193 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q986 := Oom.fuse_cancel _ _ _ _ _ _ q985 q235 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q987 := Oom.fuse_both _ _ _ _ _ _ q986 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q991 := fun (q955 : Oom.Miss false q956 → False) (q957 : Oom.Miss false q238 → Oom.Miss false q239 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q235 q197)) → Oom.Miss true (Oom.dot
     (Int.ofNat 0) Oom.dotU q240) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q235 q199)) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q235 q201)) → False)
     (q958 : Oom.Miss false q238) (q959 : Oom.Miss false q871) (q960 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q193 (Oom.dot (Int.negSucc 0) q147 q14)))) (q961 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q193 q870))) (q962 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q197)) (q963 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q193 (Oom.dot (Int.negSucc 0) q147 q200)))) =>
     have q989 := (fun (q965 : Oom.Holds false q956) => have q969 := (Oom.fuse_pos _ _ _ _ _ _ q968 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q959 q965 :);
     have q974 := (Oom.fuse_pos _ _ _ _ _ _ q973 rfl rfl rfl true _ q960 q965 :); have q978 := (Oom.fuse_pos _ _ _ _ _ _ q977 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q961 q965 :);
     have q983 := (Oom.fuse_pos _ _ _ _ _ _ q982 rfl rfl rfl true _ q962 q965 :); have q988 := (Oom.fuse_pos _ _ _ _ _ _ q987 rfl rfl rfl true _ q963 q965 :); (q957 q958 q969 q974 q978 q983 q988 :) :);
     (Oom.pivot _ _ (fun (q964 : Oom.Miss false q956) => q955 q964) q989 :)
   have q992 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + q2)))
   have q996 := fun (q1 : Nat.lt q3 q11) => have q129 := (Oom.combine _ _ _ q127 (And.left q128) (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q130 := (Oom.combine _ _ _ q86 q99 (Oom.combine _ _ _ q111 (And.left q112) q129) :);
     have q131 := (Oom.combine _ _ _ q71 (@Oom.Laws.L_leRow q7 _ (@Oom.sum_bound I _ _)) q130 :); have q132 := (Oom.combine _ _ _ q53 (And.left (And.right q54)) q131 :); have q839 := (fun (q837 : Oom.Miss true q820) => And.left
     (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q282 q114 _ q286 rfl) q837) :); have q845 := (Oom.combine _ _ _ q818 (Oom.combine _ _ _ q836 q839 q840) q844 :); have q850 := (Oom.combine _ _ _ q769 q780
     (Oom.combine _ _ _ q799 q845 q849) :); have q852 := (Oom.combine _ _ _ q643 q722 (Oom.combine _ _ _ q749 q850 q851) :); have q853 := (Oom.combine _ _ _ q594 q99 (Oom.combine _ _ _ q617 q618 q852) :);
     have q854 := (Oom.combine _ _ _ q320 q325 (Oom.combine _ _ _ q343 q565 q853) :); have q855 := (Oom.combine _ _ _ q232 q233 (Oom.combine _ _ _ q271 q280 q854) :); have q856 := (Oom.combine _ _ _ q162 (Oom.combine _ _ _ q190 q191 q855)
     (Oom.Laws.L_leRow _ _ (Oom.C.self (Nat.card I))) :); have q858 := (Oom.combine _ _ _ q40 q132 (Oom.combine _ _ _ q145 q856 q857) :); have q993 := (Oom.combine _ _ _ q954 q233 (Oom.combine _ _ _ q991 q992 q854) :);
     have q994 := (Oom.combine _ _ _ q891 (Oom.combine _ _ _ q190 q191 q855) (Oom.combine _ _ _ q920 q191 q993) :); (Oom.combine _ _ _ q27 q858 (Oom.combine _ _ _ q867 q994 q857) :)
   exact Nat.le_of_not_gt q996)

variable [PairAPI]
variable [Bus α] [Finite (Pin α)]

section Color
variable [Bus C] [Finite (Pin C)]

def matchColor : (I → C) → (I → C) → Equiv.Perm I := (PairAPI.pair I C).choose

lemma matchColor_eq (a b : I → C)
    (h : ∀ z, pop (fun i => a i = z) = pop (fun i => b i = z)) (i : I) :
    b (matchColor a b i) = a i :=
  (PairAPI.pair I C).choose_spec.1 a b h i

def scatterColor (a b : I → C) (x : I → α) : I → α :=
  fun i => x ((matchColor a b).symm i)

def gatherColor (a b : I → C) (x : I → α) : I → α :=
  fun i => x (matchColor a b i)

lemma scatterColor_gates :
    Gates (fun p : (I → C) × (I → C) × (I → α) =>
      scatterColor p.1 p.2.1 p.2.2) (pairCost I C α) :=
  ((PairAPI.pair I C).choose_spec.2 α).2

lemma gatherColor_gates :
    Gates (fun p : (I → C) × (I → C) × (I → α) =>
      gatherColor p.1 p.2.1 p.2.2) (pairCost I C α) :=
  ((PairAPI.pair I C).choose_spec.2 α).1

end Color

lemma matchColor_prop (a b : I → Prop) (h : pop a = pop b) (i : I) :
    b (matchColor a b i) ↔ a i := by
  apply Iff.of_eq
  apply matchColor_eq
  intro z
  by_cases hz : z
  · simpa [hz] using h
  · simp only [hz, eq_iff_iff, iff_false]
    let := Fintype.ofFinite I
    unfold pop at *
    simp only [Nat.card_eq_fintype_card] at *
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h]

def compactCost (I α : Type) [Bus α] :=
  2 ^ shield 1000100 * (1 + Nat.card I) *
  (1 + width α + Nat.clog 2 (Nat.card I))

/-- Send mask to a prefix. Order within mask or complement unspecified. -/
def compact (p : I → Prop) : I ≃ Fin (Nat.card I) :=
  (matchColor p (fun i => (Finite.equivFin I i).val < pop p)).trans (Finite.equivFin I)

lemma compact_lt (p : I → Prop) (i : I) : (compact p i).val < pop p ↔ p i := by
  refine matchColor_prop p (fun j => (Finite.equivFin I j).val < pop p) ?_ i
  symm
  conv => rhs; rw [← pop_fin _ _ (pop_le p)]
  exact Nat.card_congr ((Finite.equivFin I).subtypeEquiv (fun _ => Iff.rfl))

lemma compact_symm (p : I → Prop) (i : Fin (Nat.card I)) :
    p ((compact p).symm i) ↔ i.val < pop p := by
  rw [← compact_lt p, Equiv.apply_symm_apply]

def pack (p : I → Prop) (x : I → α) : Fin (Nat.card I) → α :=
  fun i => x ((compact p).symm i)

def unpack (p : I → Prop) (x : Fin (Nat.card I) → α) : I → α :=
  fun i => x (compact p i)

omit [PairAPI] in
private lemma prop_size : Nat.card Prop = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prop]

set_option maxHeartbeats 4000000 in
lemma pack_gates :
    Gates (fun p : (I → Prop) × (I → α) => pack p.1 p.2) (compactCost I α) := by
  let := Bus.finite α
  change Gates (fun p : (I → Prop) × (I → α) =>
    let n := pop p.1
    let y := scatterColor p.1 (fun i => (Finite.equivFin I i).val < n) p.2
    fun i => y ((Finite.equivFin I).symm i)) _
  (suffices q0 : (let n : (I → Prop) × (I → α) → ℕ := fun (s : (I → Prop) × (I → α)) => pop s.1; OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 4096) * Nat.card I * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2))
     (Nat.card I)) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (I → Prop) × (I → α)) => (DFunLike.coe (Finite.equivFin I) i).val)
     (span fun (s : (I → Prop) × (I → α)) => n s)) + OfNat.ofNat (nat_lit 0)) + pairCost I Prop α + tally fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0))) ≤ compactCost I α from (by
      rename_i qi1 qi2 qi3 qi4
      set_option backward.isDefEq.respectTransparency false in
      have q3 := @Pi.finite _ _ qi1 (fun (q2 : I) => Prop.instFinite)
      have q5 := @Finite.instProd _ _ q3 (@Pi.finite _ _ qi1 (fun (q4 : I) => this))
      have q6 := @Cost.last ((I → Prop) × (I → α)) ℕ instBusNat (Deck.own ((I → Prop) × (I → α))) (fun s => pop s.1)
      have q8 := fun (q1 : I) => have q7 := (@Cost.const ((I → Prop) × (I → α)) ℕ instBusNat (Deck.add (Deck.own ((I → Prop) × (I → α))) fun s => pop s.1) ((DFunLike.coe (Finite.equivFin I) q1).val) :); (@Cost.ltNat _ _ _ _ _ _ q5 q7 q6 :)
      have q9 := @Cost.weaken _ _ _ ℕ _ instBusNat _ (fun s => s) (@Cost.own ((I → Prop) × (I → α)) instBusProd) (fun s => pop s.1)
      have q10 := Cost.pair (@Cost.lam _ _ _ qi1 _ _ _ _ q8) (Cost.snd q9)
      have q11 := @scatterColor_gates _ _ _ qi1 qi2 _ qi4 _ instFinitePinProp
      have q12 := @Finite.of_fintype (Fin (Nat.card I)) (Fin.fintype (Nat.card I))
      have q14 := @Cost.last ((I → Prop) × (I → α)) (I → α) instBusForall (Deck.add (Deck.own ((I → Prop) × (I → α))) fun s => pop s.1) (fun s => scatterColor s.1 (fun i => (DFunLike.coe (Finite.equivFin I) i).val < (fun s =>
        pop s.1) s) s.2)
      have q16 := fun (q13 : Fin (Nat.card I)) => Cost.eval q14 (DFunLike.coe (Equiv.symm (Finite.equivFin I)) q13)
      have q17 := Cost.bind (Cost.map (Cost.pair (Cost.fst q9) q10) q11) (@Cost.lam _ _ _ q12 _ _ _ _ q16)
      have q18 := Cost.bind (@Cost.map _ _ _ _ ℕ _ _ _ _ _ (@Cost.fst _ _ _ _ _ _ _ _ (@Cost.own _ _)) (@pop_gates I qi1)) q17
      exact Cost.le q18 q0))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ qi2 _
   let q2 := Nat.clog 2 (Nat.card I)
   let q3 := 4096 * Nat.card I * (1 + q2)
   let q4 := 0 + q3
   let q5 := span fun (s : (I → Prop) × (I → α)) => pop s.1
   let q6 := tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (I → Prop) × (I → α)) => (DFunLike.coe (Finite.equivFin I) i).val) q5
   let q7 := q6 + 0
   let q8 := 0 + q7
   let q9 := pairCost I Prop α
   let q10 := q8 + q9
   have q11 := @Finite.of_fintype (Fin (Nat.card I)) (Fin.fintype (Nat.card I))
   let q12 := q10 + tally fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0)
   let q13 := q4 + q12
   have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000086)
   have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000085) (Int.negSucc 0) rfl
   have q24 := fun (q14 : Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → False) => have q17 := (fun (q16 : Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q14 q16 :); have q23 := (fun (q18 : Oom.Holds true (Oom.dot
     (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q22 := (Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q18 :); (q15 q22 :) :); (Oom.pivot _ _ q17 q23 :)
   let q26 := Oom.L (Nat.card I)
   let q27 := Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q26 Oom.dotZ)
   let q29 := Oom.dot (Int.ofNat 1) q26 Oom.dotZ
   let q30 := Oom.dot (Int.negSucc 80) Oom.dotU q29
   let q31 := Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000180)
   have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.negSucc 80) (Int.negSucc 1000098) (Int.negSucc 0) rfl
   have q39 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q40 := Oom.fuse_left _ _ _ _ _ _ q39 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.negSucc 1000085) (Int.negSucc 1000098) (Int.negSucc 2000184) rfl
   have q47 := fun (q25 : Oom.Miss true q27 → Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q28 : Oom.Miss true q30 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000085) Oom.dotU q31) → False) (q32 : Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q43 := (Oom.weaken true true (Int.negSucc 2000184) (Int.negSucc 1000085)
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q32 :); have q45 := (fun (q34 : Oom.Holds true q27) => have q38 := (Oom.fuse_pos _ _ _ _ _ _ q37 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q34 :);
     have q44 := (Oom.fuse_pos _ _ _ _ _ _ q42 rfl rfl rfl true _ q43 q34 :); (q28 q38 q44 :) :); (Oom.pivot _ _ (fun (q33 : Oom.Miss true q27) => q25 q33 q32) q45 :)
   let q49 := Oom.L (1 + Nat.card I)
   let q50 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q49 (Oom.dot (Int.negSucc 0) q26 Oom.dotZ))
   let q52 := Oom.dot (Int.negSucc 0) q49 Oom.dotZ
   let q53 := Oom.dot (Int.negSucc 1000098) Oom.dotU q52
   let q54 := Oom.dot (Int.negSucc 0) q49 q29
   let q55 := Oom.dot (Int.negSucc 0) q49 q31
   let q56 := Oom.dot (Int.negSucc 1000085) Oom.dotU q55
   have q61 := Oom.fuse_right _ _ _ _ _ _ q39 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.negSucc 1000098) (Int.ofNat 0) (Int.negSucc 1000098) rfl
   have q65 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000005)
   have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.negSucc 1000004) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q73 := fun (q48 : Oom.Miss false q50 → False) (q51 : Oom.Miss true q53 → Oom.Miss true (Oom.dot (Int.negSucc 1000004) Oom.dotU q54) → Oom.Miss true q56 → False) (q57 : Oom.Miss true q27) (q58 : Oom.Miss true (Oom.dot
     (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q71 := (fun (q60 : Oom.Holds false q50) => have q64 := (Oom.fuse_pos _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q57 q60 :); have q69 := (Oom.fuse_pos _ _ _ _ _ _ q68 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q60 :); (q51 q64 q69 (@Oom.fuse_pos _ _ _ q56 q50 _ (@Oom.fuse_both _ _ _ q55 _ _
     (@Oom.fuse_cancel _ _ _ q31 _ _ q41 q49 _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q58 q60) :) :); (Oom.pivot _ _ (fun (q59 : Oom.Miss false q50) => q48 q59) q71 :)
   have q74 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + Nat.card I))
   let q76 := Oom.L q2
   let q77 := Oom.dot (Int.ofNat 1) q76 Oom.dotZ
   let q78 := Oom.dot (Int.negSucc 80) Oom.dotU q77
   let q79 := Oom.dot (Int.negSucc 1000098) Oom.dotU q54
   let q80 := Oom.dot (Int.ofNat 1) q76 q54
   let q81 := Oom.dot (Int.negSucc 1000085) Oom.dotU q80
   let q83 := Oom.dot (Int.negSucc 1000100) Oom.dotU q52
   let q84 := Oom.dot (Int.negSucc 0) q76 Oom.dotZ
   let q85 := Oom.dot (Int.negSucc 0) Oom.dotU q84
   let q86 := Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q76 q52)
   let q87 := Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q76 q54)
   let q88 := Oom.dot (Int.negSucc 1000085) Oom.dotU q54
   let q89 := Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q76 q55)
   have q95 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q96 := Oom.fuse_left _ _ _ _ _ _ q95 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q97 := Oom.fuse_left _ _ _ _ _ _ q96 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.negSucc 1000085) (Int.negSucc 80) (Int.negSucc 1000004) rfl
   have q104 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 82)
   have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q76 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.negSucc 0) (Int.negSucc 80) (Int.negSucc 0) rfl
   have q109 := Oom.fuse_left _ _ _ _ _ _ q39 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 q76 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.negSucc 1000098) (Int.negSucc 80) (Int.negSucc 1000179) rfl
   have q113 := Oom.fuse_left _ _ _ _ _ _ q39 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q114 := Oom.fuse_left _ _ _ _ _ _ q113 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q76 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.negSucc 1000098) (Int.negSucc 80) (Int.negSucc 1000179) rfl
   have q120 := Oom.fuse_left _ _ _ _ _ _ q40 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q121 := Oom.fuse_left _ _ _ _ _ _ q120 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 q76 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.negSucc 1000085) (Int.negSucc 80) (Int.negSucc 1000166) rfl
   have q127 := fun (q75 : Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q79 → Oom.Miss true q81 → Oom.Miss true q56 → False)
     (q82 : Oom.Miss false q83 → Oom.Miss false q85 → Oom.Miss true q86 → Oom.Miss true q87 → Oom.Miss true q88 → Oom.Miss true q89 → False) (q90 : Oom.Miss true q53) (q91 : Oom.Miss true (Oom.dot (Int.negSucc 1000004) Oom.dotU q54))
     (q92 : Oom.Miss true q56) => have q94 := (Oom.weaken true true (Int.negSucc 1000098) (Int.negSucc 1000004) q54 rfl q91 :); have q101 := (fun (q93 : Oom.Miss true q78) =>
     have q100 := (Oom.fuse_neg _ _ _ _ _ _ q99 rfl rfl rfl true _ q91 q93 :); (q75 q90 q93 q94 q100 q92 :) :); have q103 := (Oom.weaken false true (Int.negSucc 1000100) (Int.negSucc 1000098) q52 rfl q90 :);
     have q108 := (Oom.weaken true true (Int.negSucc 1000179) (Int.negSucc 1000098) q52 rfl q90 :); have q117 := (Oom.weaken true true (Int.negSucc 1000179) (Int.negSucc 1000004) q54 rfl q91 :); have q119 := (Oom.weaken true true
     (Int.negSucc 1000085) (Int.negSucc 1000004) q54 rfl q91 :); have q124 := (Oom.weaken true true (Int.negSucc 1000166) (Int.negSucc 1000085) q55 rfl q92 :); have q126 := (fun (q102 : Oom.Holds true q78) =>
     have q107 := (Oom.fuse_pos _ _ _ _ _ _ q106 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q102 :); have q112 := (Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q108 q102 :); have q118 := (Oom.fuse_pos _ _ _ _ _ _ q116 rfl rfl rfl true _ q117 q102 :); have q125 := (Oom.fuse_pos _ _ _ _ _ _ q123 rfl rfl rfl true _ q124 q102 :);
     (q82 q103 q107 q112 q118 q119 q125 :) :); (Oom.pivot _ _ q101 q126 :)
   let q129 := Oom.L (width α)
   let q130 := Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) q129 Oom.dotZ)
   let q132 := Oom.dot (Int.negSucc 0) q129 Oom.dotZ
   let q133 := Oom.dot (Int.negSucc 0) Oom.dotU q132
   have q143 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 81)
   have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.negSucc 0) (Int.negSucc 79) (Int.negSucc 0) rfl
   have q148 := Oom.fuse_left _ _ _ _ _ _ q39 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.negSucc 80) (Int.negSucc 79) (Int.negSucc 160) rfl
   have q153 := Oom.fuse_left _ _ _ _ _ _ q114 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.negSucc 1000085) (Int.negSucc 79) (Int.negSucc 1000165) rfl
   have q158 := Oom.fuse_cancel _ _ _ _ _ _ q109 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.negSucc 1000098) (Int.negSucc 79) (Int.negSucc 1000178) rfl
   have q162 := Oom.fuse_cancel _ _ _ _ _ _ q114 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.negSucc 1000098) (Int.negSucc 79) (Int.negSucc 1000178) rfl
   have q166 := Oom.fuse_cancel _ _ _ _ _ _ q121 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.negSucc 1000085) (Int.negSucc 79) (Int.negSucc 1000165) rfl
   have q170 := fun (q128 : Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → Oom.Miss true q79 → Oom.Miss true q81 → Oom.Miss true q56 → False) (q131 : Oom.Miss false q83 → Oom.Miss false q133 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q129 q52)) → Oom.Miss true (Oom.dot (Int.negSucc 80) Oom.dotU (Oom.dot (Int.negSucc 0) q129 q77)) → Oom.Miss true (Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot
     (Int.negSucc 0) q129 q54)) → Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q129 q80)) → Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q129 q55)) → False)
     (q134 : Oom.Miss true q53) (q135 : Oom.Miss true q78) (q136 : Oom.Miss true q79) (q137 : Oom.Miss true q81) (q138 : Oom.Miss true q56) => have q140 := (fun (q139 : Oom.Miss true q130) => q128 q134 q135 q139 q136 q137 q138 :);
     have q142 := (Oom.weaken false true (Int.negSucc 1000100) (Int.negSucc 1000098) q52 rfl q134 :); have q147 := (Oom.weaken true true (Int.negSucc 160) (Int.negSucc 80) q77 rfl q135 :); have q152 := (Oom.weaken true true
     (Int.negSucc 1000165) (Int.negSucc 1000085) q80 rfl q137 :); have q157 := (Oom.weaken true true (Int.negSucc 1000178) (Int.negSucc 1000098) q52 rfl q134 :); have q161 := (Oom.weaken true true (Int.negSucc 1000178)
     (Int.negSucc 1000098) q54 rfl q136 :); have q165 := (Oom.weaken true true (Int.negSucc 1000165) (Int.negSucc 1000085) q55 rfl q138 :); have q169 := (fun (q141 : Oom.Holds true q130) =>
     have q146 := (Oom.fuse_pos _ _ _ _ _ _ q145 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q141 :); have q151 := (Oom.fuse_pos _ _ _ _ _ _ q150 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q147 q141 :); have q156 := (Oom.fuse_pos _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q152 q141 :); have q160 := (Oom.fuse_pos _ _ _ _ _ _ q159 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q157 q141 :); have q164 := (Oom.fuse_pos _ _ _ _ _ _ q163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q161 q141 :); have q168 := (Oom.fuse_pos _ _ _ _ _ _ q167
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q165 q141 :); (q131 q142 q146 q160 q151 q164 q156 q168 :) :); (Oom.pivot _ _ q140 q169 :)
   let q172 := Oom.L (4096 * Nat.card I)
   let q173 := Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q172 q29)
   let q175 := Oom.dot (Int.negSucc 1000092) Oom.dotU q80
   let q176 := Oom.dot (Int.negSucc 1000092) Oom.dotU q55
   let q177 := Oom.dot (Int.ofNat 1) q76 q52
   have q188 := Oom.fuse_right _ _ _ _ _ _ q40 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q189 := Oom.fuse_left _ _ _ _ _ _ q188 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 q172 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.negSucc 1000097) (Int.ofNat 12) (Int.negSucc 1000085) (@Eq.refl ℤ (Int.negSucc 1000085))
   have q193 := Oom.fuse_right _ _ _ _ _ _ q39 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q194 := Oom.fuse_left _ _ _ _ _ _ q193 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q195 := Oom.fuse_left _ _ _ _ _ _ q194 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 q172 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.negSucc 1000097) (Int.ofNat 12) (Int.negSucc 1000085) rfl
   have q201 := fun (q171 : Oom.Miss false q173 → False) (q174 : Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → Oom.Miss true q79 → Oom.Miss true q175 → Oom.Miss true q176 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q172 (Oom.dot (Int.negSucc 0) q49 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) → Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q172 q177)) → False)
     (q178 : Oom.Miss true q53) (q179 : Oom.Miss true q78) (q180 : Oom.Miss true q130) (q181 : Oom.Miss true q79) (q182 : Oom.Miss true q81) (q183 : Oom.Miss true q56) => have q186 := (Oom.weaken true true (Int.negSucc 1000092)
     (Int.negSucc 1000085) q80 rfl q182 :); have q187 := (Oom.weaken true true (Int.negSucc 1000092) (Int.negSucc 1000085) q55 rfl q183 :); have q199 := (fun (q185 : Oom.Holds false q173) =>
     have q192 := (Oom.fuse_pos _ _ _ _ _ _ q191 rfl rfl rfl true _ q183 q185 :); have q198 := (Oom.fuse_pos _ _ _ _ _ _ q197 rfl rfl rfl true _ q182 q185 :); (q174 q178 q179 q180 q181 q186 q187 q192 q198 :) :);
     (Oom.pivot _ _ (fun (q184 : Oom.Miss false q173) => q171 q184) q199 :)
   have q202 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4096 * Nat.card I))
   have q203 := Oom.fuse_cancel _ _ _ _ _ _ q95 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q204 := Oom.fuse_left _ _ _ _ _ _ q203 (Oom.L 4096) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q205 := Oom.fuse_cancel _ _ _ _ _ _ q204 q172 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q206 := Oom.fuse_both _ _ _ _ _ _ q205 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
   have q207 := Oom.fuse_neg _ _ _ _ _ _ q206 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q39 _ _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4096 rfl 12 (@Eq.refl Bool true))))
   have q208 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 12)
   have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.negSucc 12) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q211 := Oom.fuse_pos _ _ _ _ _ _ q210 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
   have q212 := Oom.fuse_right _ _ _ _ _ _ q95 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q213 := Oom.fuse_cancel _ _ _ _ _ _ q212 q172 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.negSucc 0) (Int.ofNat 12) (Int.negSucc 12) rfl
   have q215 := Oom.fuse_neg _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q211
   have q216 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q172 (Oom.dot (Int.ofNat 1) (Oom.L 4096) q29)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q172 Oom.dotZ))) _ (And.left q202) q207 q215
   let q218 := Oom.L (1 + q2)
   let q219 := Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.ofNat 1) q218 (Oom.dot (Int.ofNat 1) q172 q52))
   have q232 := Oom.fuse_right _ _ _ _ _ _ q40 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q233 := Oom.fuse_right _ _ _ _ _ _ q232 q172 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 q218 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000098) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q237 := Oom.fuse_right _ _ _ _ _ _ q39 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q238 := Oom.fuse_left _ _ _ _ _ _ q237 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q239 := Oom.fuse_right _ _ _ _ _ _ q238 q172 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q240 := Oom.fuse_cancel _ _ _ _ _ _ q239 q218 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000098) (Int.negSucc 1000097) rfl
   have q244 := fun (q217 : Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → Oom.Miss true q79 → Oom.Miss true q175 → Oom.Miss true q176 → Oom.Miss true q219 → False) (q220 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q218 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q218 q77)) → False) (q221 : Oom.Miss true q53) (q222 : Oom.Miss true q78)
     (q223 : Oom.Miss true q130) (q224 : Oom.Miss true q79) (q225 : Oom.Miss true q175) (q226 : Oom.Miss true q176) (q227 : Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q172 (Oom.dot (Int.negSucc 0) q49
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))) (q228 : Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q172 q177))) => have q230 := (fun (q229 : Oom.Miss true q219) =>
     q217 q221 q222 q223 q224 q225 q226 q229 :); have q243 := (fun (q231 : Oom.Holds true q219) => have q236 := (Oom.fuse_pos _ _ _ _ _ _ q235 rfl rfl rfl false _ q227 q231 :);
     have q242 := (Oom.fuse_pos _ _ _ _ _ _ q241 rfl rfl rfl false _ q228 q231 :); (q220 q236 q242 :) :); (Oom.pivot _ _ q230 q243 :)
   let q246 := Oom.L q3
   let q247 := Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.ofNat 1) q246 q52)
   have q259 := Oom.fuse_left _ _ _ _ _ _ q237 q172 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q260 := Oom.fuse_left _ _ _ _ _ _ q259 q218 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 q246 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000098) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q265 := Oom.fuse_cancel _ _ _ _ _ _ q237 q246 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000098) (Int.negSucc 1000099) rfl
   have q269 := fun (q245 : Oom.Miss true q247 → Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → Oom.Miss true q79 → Oom.Miss true q175 → Oom.Miss true q176 → False) (q248 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q246 (Oom.dot (Int.ofNat 1) q218 (Oom.dot (Int.ofNat 1) q172 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q246 Oom.dotZ)) → False) (q249 : Oom.Miss true q53)
     (q250 : Oom.Miss true q78) (q251 : Oom.Miss true q130) (q252 : Oom.Miss true q79) (q253 : Oom.Miss true q175) (q254 : Oom.Miss true q176) (q255 : Oom.Miss true q219) => have q257 := (fun (q256 : Oom.Miss true q247) =>
     q245 q256 q249 q250 q251 q252 q253 q254 :); have q264 := (Oom.weaken true true (Int.negSucc 1000099) (Int.negSucc 1000098) q52 rfl q249 :); have q268 := (fun (q258 : Oom.Holds true q247) =>
     have q263 := (Oom.fuse_pos _ _ _ _ _ _ q262 rfl rfl rfl false _ q255 q258 :); have q267 := (Oom.fuse_pos _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q264 q258 :); (q248 q263 q267 :) :);
     (Oom.pivot _ _ q257 q268 :)
   let q271 := Oom.L q4
   let q272 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q271 (Oom.dot (Int.ofNat 1) q246 Oom.dotZ))
   let q274 := Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.ofNat 1) q271 q52)
   have q284 := Oom.fuse_right _ _ _ _ _ _ q109 q246 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q285 := Oom.fuse_cancel _ _ _ _ _ _ q284 q271 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.negSucc 1000098) (Int.ofNat 0) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q290 := fun (q270 : Oom.Miss false q272 → False) (q273 : Oom.Miss true q274 → Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → Oom.Miss true q79 → Oom.Miss true q175 → Oom.Miss true q176 → False)
     (q275 : Oom.Miss true q247) (q276 : Oom.Miss true q53) (q277 : Oom.Miss true q78) (q278 : Oom.Miss true q130) (q279 : Oom.Miss true q79) (q280 : Oom.Miss true q175) (q281 : Oom.Miss true q176) => have q288 := (fun
     (q283 : Oom.Holds false q272) => have q287 := (Oom.fuse_pos _ _ _ _ _ _ q286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q275 q283 :); (q273 q287 q276 q277 q278 q279 q280 q281 :) :);
     (Oom.pivot _ _ (fun (q282 : Oom.Miss false q272) => q270 q282) q288 :)
   have q291 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
   have q292 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q294 := Oom.fuse_pos _ _ _ _ _ _ q293 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q295 := Oom.FM.Forward.constImp (Oom.Miss false q272) _ q294
   have q296 := Oom.FM.Forward.lift2 (Oom.Miss false q272) _ _ (And.right q291) (@Oom.FM.Forward.trivialImp _) q295
   let q299 := Oom.dot (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q80)
   let q300 := Oom.dot (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q55)
   have q313 := fun (q297 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q298 : Oom.Miss true q274 → Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → Oom.Miss true q79 → Oom.Miss true q299 → Oom.Miss true q300 → False) (q301 : Oom.Miss true q274) (q302 : Oom.Miss true q53)
     (q303 : Oom.Miss true q78) (q304 : Oom.Miss true q130) (q305 : Oom.Miss true q79) (q306 : Oom.Miss true q175) (q307 : Oom.Miss true q176) => have q309 := (fun (q308 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q297 q308 :); have q312 := (fun (q310 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q298 q301 q302 q303 q304 q305
     (@Oom.fuse_pos _ _ _ q299 _ q175 (@Oom.fuse_both _ _ _ _ _ q80 (@Oom.fuse_cancel _ _ _ q80 _ q80 q153 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q306 q310)
     (@Oom.fuse_pos _ _ _ q300 _ q176 (@Oom.fuse_both _ _ _ _ _ q55 (@Oom.fuse_cancel _ _ _ q55 _ q55 q121 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q307 q310) :);
     (Oom.pivot _ _ q309 q312 :)
   have q314 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 16) 4 (@Eq.refl Bool true)
   let q316 := max q2 (Nat.clog 2 1)
   let q317 := Oom.L q316
   let q318 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q317 q77)
   let q320 := Oom.dot (Int.ofNat 1) (Oom.L 16) q54
   have q330 := Oom.fuse_right _ _ _ _ _ _ q114 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q331 := Oom.fuse_left _ _ _ _ _ _ q330 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q332 := Oom.fuse_cancel _ _ _ _ _ _ q331 q317 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.negSucc 1000096) (Int.ofNat 0) (Int.negSucc 1000096) (@Eq.refl ℤ (Int.negSucc 1000096))
   have q337 := fun (q315 : Oom.Miss false q318 → False) (q319 : Oom.Miss true q274 → Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → Oom.Miss true q79 → Oom.Miss true q299 → Oom.Miss true q300 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) q317 q320)) → False) (q321 : Oom.Miss true q274) (q322 : Oom.Miss true q53) (q323 : Oom.Miss true q78) (q324 : Oom.Miss true q130) (q325 : Oom.Miss true q79)
     (q326 : Oom.Miss true q299) (q327 : Oom.Miss true q300) => have q335 := (fun (q329 : Oom.Holds false q318) => have q334 := (Oom.fuse_pos _ _ _ _ _ _ q333 rfl rfl rfl true _ q326 q329 :);
     (q319 q321 q322 q323 q324 q325 q326 q327 q334 :) :); (Oom.pivot _ _ (fun (q328 : Oom.Miss false q318) => q315 q328) q335 :)
   have q338 := Oom.fuse_right _ _ _ _ _ _ q95 q76 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q339 := Oom.fuse_left _ _ _ _ _ _ q338 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q317 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q342 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q343 := Oom.fuse_left _ _ _ _ _ _ q95 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q344 := Oom.fuse_cancel _ _ _ _ _ _ q343 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q345 := Oom.fuse_both _ _ _ _ _ _ q344 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q346 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q347 := Oom.fuse_pos _ _ _ _ _ _ q346 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q348 := Oom.fuse_neg _ _ _ _ _ _ q345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q347
   have q349 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q342)) q348
   have q350 := Oom.fuse_left _ _ _ _ _ _ q39 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q351 := Oom.fuse_cancel _ _ _ _ _ _ q350 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q353 := Oom.fuse_cancel _ _ _ _ _ _ q39 q76 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q355 := Oom.fuse_pos _ _ _ _ _ _ q354 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base q2))
   have q356 := Oom.fuse_pos _ _ _ _ _ _ q352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q355 (Oom.FM.Forward.toHolds _ _ q349)
   have q357 := Oom.fuse_neg _ _ _ _ _ _ q341 rfl rfl rfl false false q356
   have q358 := Oom.FM.Forward.lift2 (Oom.Miss false q318) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q317 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _
     (@Eq.refl ℕ q316)) (@Oom.FM.Forward.trivialImp _) q357
   let q360 := Oom.L (q316 + 1)
   let q361 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q360 q320)
   have q374 := Oom.fuse_right _ _ _ _ _ _ q193 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q375 := Oom.fuse_right _ _ _ _ _ _ q374 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q376 := Oom.fuse_left _ _ _ _ _ _ q375 q317 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q377 := Oom.fuse_cancel _ _ _ _ _ _ q376 q360 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000097) (Int.negSucc 1000096) rfl
   have q380 := Oom.fuse_right _ _ _ _ _ _ q188 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q381 := Oom.fuse_right _ _ _ _ _ _ q380 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q382 := Oom.fuse_cancel _ _ _ _ _ _ q381 q360 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q383 := Oom.fuse_both _ _ _ _ _ _ q382 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000097) (Int.negSucc 1000096) (@Eq.refl ℤ (Int.negSucc 1000096))
   have q386 := fun (q359 : Oom.Miss true q274 → Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → Oom.Miss true q79 → Oom.Miss true q361 → Oom.Miss true q299 → Oom.Miss true q300 → False) (q362 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q360 (Oom.dot (Int.ofNat 1) q317 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q360 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
     (q363 : Oom.Miss true q274) (q364 : Oom.Miss true q53) (q365 : Oom.Miss true q78) (q366 : Oom.Miss true q130) (q367 : Oom.Miss true q79) (q368 : Oom.Miss true q299) (q369 : Oom.Miss true q300) (q370 : Oom.Miss true (Oom.dot
     (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) q317 q320))) => have q372 := (fun (q371 : Oom.Miss true q361) => q359 q363 q364 q365 q366 q367 q371 q368 q369 :); have q385 := (fun (q373 : Oom.Holds true q361) =>
     have q379 := (Oom.fuse_pos _ _ _ _ _ _ q378 rfl rfl rfl false _ q370 q373 :); have q384 := (Oom.fuse_pos _ _ _ _ _ _ q383 rfl rfl rfl false _ q369 q373 :); (q362 q379 q384 :) :); (Oom.pivot _ _ q372 q385 :)
   let q388 := Oom.L (Nat.clog 2 (Nat.card I + 1))
   let q389 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q388 (Oom.dot (Int.ofNat 1) q360 Oom.dotZ))
   let q391 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q388 q320)
   have q402 := Oom.fuse_left _ _ _ _ _ _ q114 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q403 := Oom.fuse_right _ _ _ _ _ _ q402 q360 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 q388 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.negSucc 1000097) (Int.ofNat 0) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q409 := fun (q387 : Oom.Miss false q389 → False) (q390 : Oom.Miss true q274 → Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → Oom.Miss true q79 → Oom.Miss true q391 → Oom.Miss true q299 → Oom.Miss true q300 → False)
     (q392 : Oom.Miss true q274) (q393 : Oom.Miss true q53) (q394 : Oom.Miss true q78) (q395 : Oom.Miss true q130) (q396 : Oom.Miss true q79) (q397 : Oom.Miss true q361) (q398 : Oom.Miss true q299) (q399 : Oom.Miss true q300) =>
     have q407 := (fun (q401 : Oom.Holds false q389) => have q406 := (Oom.fuse_pos _ _ _ _ _ _ q405 rfl rfl rfl true _ q397 q401 :); (q390 q392 q393 q394 q395 q396 q406 q398 q399 :) :);
     (Oom.pivot _ _ (fun (q400 : Oom.Miss false q389) => q387 q400) q407 :)
   let q411 := peak fun (s : (I → Prop) × (I → α)) => pop s.1
   let q412 := max (Nat.clog 2 q411) (Nat.clog 2 1)
   let q413 := Oom.L q412
   let q414 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q413 q77)
   have q429 := fun (q410 : Oom.Miss false q414 → False) (q415 : Oom.Miss true q274 → Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → Oom.Miss true q79 → Oom.Miss true q391 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) q413 q320)) → Oom.Miss true q300 → False) (q416 : Oom.Miss true q274) (q417 : Oom.Miss true q53) (q418 : Oom.Miss true q78) (q419 : Oom.Miss true q130) (q420 : Oom.Miss true q79)
     (q421 : Oom.Miss true q391) (q422 : Oom.Miss true q299) (q423 : Oom.Miss true q300) => have q427 := (fun (q425 : Oom.Holds false q414) => q415 q416 q417 q418 q419 q420 q421 (@Oom.fuse_pos _ _ _ _ q414 q299 (@Oom.fuse_both _ _ _ _ _ _
     (@Oom.fuse_cancel _ _ _ q320 q77 _ q331 q413 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1000096))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q422 q425) q423 :);
     (Oom.pivot _ _ (fun (q424 : Oom.Miss false q414) => q410 q424) q427 :)
   have q432 := fun (q430 : (I → Prop) × (I → α)) => Nat.le_trans (@pop_le _ qi1 q430.1) (Nat.le_refl (Nat.card I))
   have q433 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q432))
   let q434 := Oom.L (Nat.clog 2 q411)
   have q435 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q434 q77)) q433
   have q436 := Oom.fuse_cancel _ _ _ _ _ _ q353 q434 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q438 := Oom.fuse_pos _ _ _ _ _ _ q437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q435
   have q439 := Oom.fuse_left _ _ _ _ _ _ q338 q434 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q440 := Oom.fuse_cancel _ _ _ _ _ _ q439 q413 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q441 := Oom.fuse_both _ _ _ _ _ _ q440 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q442 := Oom.fuse_neg _ _ _ _ _ _ q441 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q438
   have q443 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q413 (Oom.dot (Int.ofNat 1) q434 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q413
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (@Oom.Laws.L_max_up _ _ q412 rfl) q442 (@Oom.fuse_neg _ _ _ _ q414 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q77 _ q339 q413 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q356)
   let q445 := Oom.L (q412 + 1)
   let q446 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q445 q320)
   have q459 := Oom.fuse_left _ _ _ _ _ _ q375 q413 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q445 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000097) (Int.negSucc 1000096) (@Eq.refl ℤ (Int.negSucc 1000096))
   have q465 := fun (q444 : Oom.Miss true q274 → Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → Oom.Miss true q79 → Oom.Miss true q391 → Oom.Miss true q446 → False) (q447 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q445 (Oom.dot (Int.ofNat 1) q413 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q445 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q448 : Oom.Miss true q274)
     (q449 : Oom.Miss true q53) (q450 : Oom.Miss true q78) (q451 : Oom.Miss true q130) (q452 : Oom.Miss true q79) (q453 : Oom.Miss true q391) (q454 : Oom.Miss true (Oom.dot (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) q413 q320)))
     (q455 : Oom.Miss true q300) => have q457 := (fun (q456 : Oom.Miss true q446) => q444 q448 q449 q450 q451 q452 q453 q456 :); have q464 := (fun (q458 : Oom.Holds true q446) => have q462 := (Oom.fuse_pos _ _ _ _ _ _ q461
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q454 q458 :); (q447 q462 (@Oom.fuse_pos _ _ _ _ q446 q300 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q320 _ q381 q445 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1000096))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q455 q458) :) :); (Oom.pivot _ _ q457 q464 :)
   let q467 := Oom.L q5
   let q468 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q467 (Oom.dot (Int.ofNat 1) q445 Oom.dotZ))
   have q479 := Oom.fuse_right _ _ _ _ _ _ q402 q445 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q480 := Oom.fuse_cancel _ _ _ _ _ _ q479 q467 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q481 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.negSucc 1000097) (Int.ofNat 0) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q485 := fun (q466 : Oom.Miss false q468 → False) (q469 : Oom.Miss true q274 → Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → Oom.Miss true q79 → Oom.Miss true q391 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q467 q320)) → False) (q470 : Oom.Miss true q274) (q471 : Oom.Miss true q53) (q472 : Oom.Miss true q78) (q473 : Oom.Miss true q130) (q474 : Oom.Miss true q79)
     (q475 : Oom.Miss true q391) (q476 : Oom.Miss true q446) => have q483 := (fun (q478 : Oom.Holds false q468) => have q482 := (Oom.fuse_pos _ _ _ _ _ _ q481 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q476 q478 :); (q469 q470 q471 q472 q473 q474 q475 q482 :) :); (Oom.pivot _ _ (fun (q477 : Oom.Miss false q468) => q466 q477) q483 :)
   have q486 := Oom.fuse_right _ _ _ _ _ _ q95 q445 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q487 := Oom.fuse_left _ _ _ _ _ _ q486 (Oom.L (Nat.clog 2 (q411 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q488 := Oom.fuse_cancel _ _ _ _ _ _ q487 q467 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q489 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q490 := Oom.fuse_cancel _ _ _ _ _ _ q39 q445 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q491 := Oom.fuse_cancel _ _ _ _ _ _ q490 (Oom.L (Nat.clog 2 (q411 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q492 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q493 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (q411 + 1))) (Oom.dot (Int.ofNat 1) q445 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add q411 _))
   have q494 := Oom.fuse_pos _ _ _ _ _ _ q492 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q493
   have q495 := Oom.fuse_neg _ _ _ _ _ _ q489 rfl rfl rfl false false q494
   have q496 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q467 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (q411 + 1))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q5 _ (@Oom.eq_le q5 _ rfl)) q495
   let q498 := max (Nat.clog 2 (Nat.card I + 1)) q5
   let q499 := Oom.L q498
   let q500 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q499 q320)
   have q512 := Oom.fuse_left _ _ _ _ _ _ q375 q388 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 q499 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000097) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q516 := Oom.fuse_left _ _ _ _ _ _ q375 q467 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q517 := Oom.fuse_cancel _ _ _ _ _ _ q516 q499 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000097) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q521 := fun (q497 : Oom.Miss true q274 → Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → Oom.Miss true q500 → Oom.Miss true q79 → False) (q501 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q499 (Oom.dot (Int.ofNat 1) q388 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q499 (Oom.dot (Int.ofNat 1) q467 Oom.dotZ))) → False) (q502 : Oom.Miss true q274)
     (q503 : Oom.Miss true q53) (q504 : Oom.Miss true q78) (q505 : Oom.Miss true q130) (q506 : Oom.Miss true q79) (q507 : Oom.Miss true q391) (q508 : Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot
     (Int.ofNat 1) q467 q320))) => have q510 := (fun (q509 : Oom.Miss true q500) => q497 q502 q503 q504 q505 q509 q506 :); have q520 := (fun (q511 : Oom.Holds true q500) => have q515 := (Oom.fuse_pos _ _ _ _ _ _ q514 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q507 q511 :); have q519 := (Oom.fuse_pos _ _ _ _ _ _ q518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q508 q511 :); (q501 q515 q519 :) :);
     (Oom.pivot _ _ q510 q520 :)
   let q523 := 16 * q498
   let q524 := Oom.L q523
   let q525 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q524 q54)
   have q536 := Oom.fuse_left _ _ _ _ _ _ q374 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q537 := Oom.fuse_left _ _ _ _ _ _ q536 q499 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q538 := Oom.fuse_cancel _ _ _ _ _ _ q537 q524 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000097) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q543 := fun (q522 : Oom.Miss true q274 → Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → Oom.Miss true q525 → False) (q526 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q524 (Oom.dot
     (Int.ofNat 1) q499 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q524 Oom.dotZ)) → False) (q527 : Oom.Miss true q274) (q528 : Oom.Miss true q53)
     (q529 : Oom.Miss true q78) (q530 : Oom.Miss true q130) (q531 : Oom.Miss true q500) (q532 : Oom.Miss true q79) => have q534 := (fun (q533 : Oom.Miss true q525) => q522 q527 q528 q529 q530 q533 :); have q542 := (fun
     (q535 : Oom.Holds true q525) => have q540 := (Oom.fuse_pos _ _ _ _ _ _ q539 rfl rfl rfl false _ q531 q535 :); (q526 q540 (@Oom.fuse_pos _ _ _ _ q525 q79 (@Oom.fuse_both _ _ _ _ _ q54 (@Oom.fuse_cancel _ _ _ _ q54 q54 q374 q524 _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1000098))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q532 q535) :) :); (Oom.pivot _ _ q534 q542 :)
   let q545 := peak fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (I → Prop) × (I → α)) => (DFunLike.coe (Finite.equivFin I) i).val) q5
   let q546 := Oom.L q545
   let q547 := Oom.dot (Int.ofNat 1) q524 Oom.dotZ
   let q548 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q546 q547)
   have q557 := Oom.fuse_right _ _ _ _ _ _ q114 q524 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q558 := Oom.fuse_cancel _ _ _ _ _ _ q557 q546 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q559 := Oom.fuse_both _ _ _ _ _ _ q558 Oom.dotU (Int.negSucc 1000097) (Int.ofNat 0) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q563 := fun (q544 : Oom.Miss false q548 → False) (q549 : Oom.Miss true q274 → Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot
     (Int.ofNat 1) q546 q54)) → False) (q550 : Oom.Miss true q274) (q551 : Oom.Miss true q53) (q552 : Oom.Miss true q78) (q553 : Oom.Miss true q130) (q554 : Oom.Miss true q525) => have q561 := (fun (q556 : Oom.Holds false q548) =>
     have q560 := (Oom.fuse_pos _ _ _ _ _ _ q559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q554 q556 :); (q549 q550 q551 q552 q553 q560 :) :);
     (Oom.pivot _ _ (fun (q555 : Oom.Miss false q548) => q544 q555) q561 :)
   have q574 := fun (q564 : I) => have q566 := (@Oom.fin_lt (Nat.card I) (DFunLike.coe (Finite.equivFin I) q564) :); have q567 := (Nat.le_trans (Nat.le_of_lt q566) (Nat.le_refl (Nat.card I)) :); have q568 := (peak_le (fun
     (q565 : (I → Prop) × (I → α)) => q567) :); have q569 := (Oom.Push.cLog _ _ (Oom.Push.add _ _ _ _ q568 (Nat.le_refl 1)) :); have q570 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : (I → Prop) × (I → α)) =>
     (DFunLike.coe (Finite.equivFin I) q564).val) + OfNat.ofNat (nat_lit 1))) :); have q571 := (Oom.eq_le (span fun (s : (I → Prop) × (I → α)) => (DFunLike.coe (Finite.equivFin I) q564).val) _ q570 :); have q572 := (Oom.Push.maxi _ _ _ _
     (Nat.le_trans q571 q569) (Nat.le_refl q5) :); (Oom.Push.add _ _ _ _ (Nat.le_refl (0 + 0)) (Oom.Push.mul _ _ _ _ (Nat.le_refl 16) q572) :)
   have q575 := Oom.fuse_right _ _ _ _ _ _ q95 q524 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q576 := Oom.L (0 + 0 + q523)
   have q577 := Oom.fuse_left _ _ _ _ _ _ q575 q576 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q578 := Oom.fuse_cancel _ _ _ _ _ _ q577 q546 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q580 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + q523))
   have q581 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
   have q582 := Oom.fuse_cancel _ _ _ _ _ _ q343 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q583 := Oom.fuse_both _ _ _ _ _ _ q582 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q584 := Oom.fuse_neg _ _ _ _ _ _ q583 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q347
   have q585 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q294
   have q586 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q581) q584 q585
   have q587 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q588 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q589 := Oom.fuse_pos _ _ _ _ _ _ q588 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q586)
   let q590 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q576 q547)
   have q591 := Oom.FM.Forward.constImp (Oom.Miss false q590) _ q589
   have q592 := Oom.FM.Forward.lift2 (Oom.Miss false q590) _ _ (And.right (And.right q580)) (@Oom.FM.Forward.trivialImp _) q591
   have q593 := Oom.fuse_cancel _ _ _ _ _ _ q39 q524 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q594 := Oom.fuse_cancel _ _ _ _ _ _ q593 q576 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q595 := Oom.fuse_both _ _ _ _ _ _ q594 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q596 := Oom.fuse_pos _ _ _ _ _ _ q595 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q592)
   have q597 := Oom.fuse_neg _ _ _ _ _ _ q579 rfl rfl rfl false false q596
   have q598 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q546 (Oom.dot (Int.ofNat 1) q576 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q574)) q597
   let q600 := Oom.L (Nat.card I * q545)
   let q601 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q600 q52)
   have q611 := Oom.fuse_right _ _ _ _ _ _ q113 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q612 := Oom.fuse_left _ _ _ _ _ _ q611 q546 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q613 := Oom.fuse_cancel _ _ _ _ _ _ q612 q600 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q614 := Oom.fuse_both _ _ _ _ _ _ q613 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000097) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q618 := fun (q599 : Oom.Miss true q274 → Oom.Miss true q601 → Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → False) (q602 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q600 (Oom.dot
     (Int.ofNat 1) q546 q29))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q600 Oom.dotZ)) → False) (q603 : Oom.Miss true q274) (q604 : Oom.Miss true q53) (q605 : Oom.Miss true q78)
     (q606 : Oom.Miss true q130) (q607 : Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q546 q54))) => have q609 := (fun (q608 : Oom.Miss true q601) => q599 q603 q608 q604 q605 q606 :); have q617 := (fun
     (q610 : Oom.Holds true q601) => have q615 := (Oom.fuse_pos _ _ _ _ _ _ q614 rfl rfl rfl false _ q607 q610 :); (q602 q615 (@Oom.fuse_pos _ _ _ _ q601 q53 (@Oom.fuse_both _ _ _ _ _ q52 (@Oom.fuse_cancel _ _ _ _ q52 q52 q237 q600 _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1000098))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q604 q610) :) :); (Oom.pivot _ _ q609 q617 :)
   let q620 := Oom.L q8
   let q621 := Oom.dot (Int.ofNat 1) q600 Oom.dotZ
   let q622 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q620 q621)
   let q624 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q620 q52)
   have q632 := Oom.fuse_right _ _ _ _ _ _ q109 q600 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q633 := Oom.fuse_cancel _ _ _ _ _ _ q632 q620 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q634 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.negSucc 1000097) (Int.ofNat 0) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q638 := fun (q619 : Oom.Miss false q622 → False) (q623 : Oom.Miss true q274 → Oom.Miss true q624 → Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q130 → False) (q625 : Oom.Miss true q274) (q626 : Oom.Miss true q601)
     (q627 : Oom.Miss true q53) (q628 : Oom.Miss true q78) (q629 : Oom.Miss true q130) => have q636 := (fun (q631 : Oom.Holds false q622) => have q635 := (Oom.fuse_pos _ _ _ _ _ _ q634 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q626 q631 :); (q623 q625 q635 q627 q628 q629 :) :); (Oom.pivot _ _ (fun (q630 : Oom.Miss false q622) => q619 q630) q636 :)
   have q639 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
   have q640 := Oom.fuse_right _ _ _ _ _ _ q95 q600 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q641 := Oom.L q7
   have q642 := Oom.fuse_left _ _ _ _ _ _ q640 q641 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q643 := Oom.fuse_cancel _ _ _ _ _ _ q642 q620 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q644 := Oom.fuse_both _ _ _ _ _ _ q643 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q645 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
   have q646 := Oom.fuse_cancel _ _ _ _ _ _ q39 q600 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q647 := Oom.fuse_cancel _ _ _ _ _ _ q646 (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun
     (s : (I → Prop) × (I → α)) => (DFunLike.coe (Finite.equivFin I) i).val) q5))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q648 := Oom.fuse_both _ _ _ _ _ _ q647 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q649 := @Oom.sum_bound I (Fintype.ofFinite I) (fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (I → Prop) × (I → α)) => (DFunLike.coe (Finite.equivFin I) i).val) q5)
   have q650 := Oom.FM.Forward.toHolds _ (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (I → Prop) × (I → α)) => (DFunLike.coe (Finite.equivFin I) i).val) q5))) q621)) (Oom.Laws.L_leRow _ _ q649)
   have q651 := Oom.fuse_pos _ _ _ _ _ _ q648 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q650
   let q652 := Oom.L q6
   have q653 := Oom.fuse_left _ _ _ _ _ _ q640 (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun
     (s : (I → Prop) × (I → α)) => (DFunLike.coe (Finite.equivFin I) i).val) q5))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q654 := Oom.fuse_cancel _ _ _ _ _ _ q653 q652 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q656 := Oom.fuse_neg _ _ _ _ _ _ q655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q651
   have q657 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) q652 (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun (i : I) => OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (I → Prop) × (I → α)) => (DFunLike.coe (Finite.equivFin I) i).val) q5))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q6 _ (@Oom.eq_le q6 _ rfl)) q656
   have q658 := Oom.fuse_cancel _ _ _ _ _ _ q646 q652 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q660 := Oom.fuse_pos _ _ _ _ _ _ q659 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q657)
   have q661 := Oom.fuse_left _ _ _ _ _ _ q640 q652 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q662 := Oom.fuse_cancel _ _ _ _ _ _ q661 q641 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q663 := Oom.fuse_both _ _ _ _ _ _ q662 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q664 := Oom.fuse_neg _ _ _ _ _ _ q663 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q660
   have q665 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q641 (Oom.dot (Int.ofNat 1) q652 Oom.dotZ)))) _ _ (And.left q645) q664 (@Oom.FM.Forward.constImp _ _ q294)
   have q666 := Oom.fuse_cancel _ _ _ _ _ _ q646 q641 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q667 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q668 := Oom.fuse_pos _ _ _ _ _ _ q667 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q665)
   have q669 := Oom.fuse_neg _ _ _ _ _ _ q644 rfl rfl rfl false false q668
   have q670 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q620 (Oom.dot (Int.ofNat 1) q641 Oom.dotZ)))) _ _ (And.right q639) q669 (@Oom.FM.Forward.constImp _ _ q294)
   let q672 := 2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8 * (1 + Nat.card I)
   let q673 := Oom.L q672
   let q674 := Oom.dot (Int.ofNat 1) q49 Oom.dotZ
   let q675 := Oom.dot (Int.ofNat 1000016) Oom.dotU (Oom.dot (Int.negSucc 0) q673 q674)
   let q677 := Oom.dot (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) q673 q177)
   let q678 := Oom.dot (Int.ofNat 1) q673 q52
   let q679 := Oom.dot (Int.negSucc 1000095) Oom.dotU (Oom.dot (Int.ofNat 1) q673 (Oom.dot (Int.ofNat 1) q129 q52))
   have q687 := Oom.fuse_cancel _ _ _ _ _ _ q39 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q688 := Oom.fuse_left _ _ _ _ _ _ q687 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q689 := Oom.fuse_cancel _ _ _ _ _ _ q688 q673 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.negSucc 1000096) (Int.ofNat 1000016) (Int.negSucc 80) rfl
   have q692 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 79)
   have q693 := Oom.fuse_cancel _ _ _ _ _ _ q692 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q694 := Oom.fuse_cancel _ _ _ _ _ _ q693 q673 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q695 := Oom.fuse_both _ _ _ _ _ _ q694 Oom.dotU (Int.negSucc 1000094) (Int.ofNat 1000016) (Int.negSucc 0) rfl
   have q697 := Oom.fuse_left _ _ _ _ _ _ q687 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q698 := Oom.fuse_cancel _ _ _ _ _ _ q697 q673 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q699 := Oom.fuse_both _ _ _ _ _ _ q698 Oom.dotU (Int.negSucc 1000095) (Int.ofNat 1000016) (Int.negSucc 79) (@Eq.refl ℤ (Int.negSucc 79))
   have q703 := fun (q671 : Oom.Miss false q675 → False) (q676 : Oom.Miss true q274 → Oom.Miss true q624 → Oom.Miss true q53 → Oom.Miss true q677 → Oom.Miss true (Oom.dot (Int.negSucc 1000094) Oom.dotU q678) → Oom.Miss true q679 → False)
     (q680 : Oom.Miss true q274) (q681 : Oom.Miss true q624) (q682 : Oom.Miss true q53) (q683 : Oom.Miss true q78) (q684 : Oom.Miss true q130) => have q701 := (fun (q686 : Oom.Holds false q675) =>
     have q691 := (Oom.fuse_pos _ _ _ _ _ _ q690 rfl rfl rfl true _ q683 q686 :); have q696 := (Oom.fuse_pos _ _ _ _ _ _ q695 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q686 :); have q700 := (Oom.fuse_pos _ _ _ _ _ _ q699
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q684 q686 :); (q676 q680 q681 q682 q691 q696 q700 :) :); (Oom.pivot _ _ (fun (q685 : Oom.Miss false q675) => q671 q685) q701 :)
   have q704 := Oom.fuse_cancel _ _ _ _ _ _ q95 q49 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q705 := Oom.fuse_left _ _ _ _ _ _ q704 (Oom.L (2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q706 := Oom.fuse_cancel _ _ _ _ _ _ q705 q673 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q707 := Oom.fuse_both _ _ _ _ _ _ q706 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000016) (Int.negSucc 1000015) (@Eq.refl ℤ (Int.negSucc 1000015))
   have q711 := fun (q708 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8)) (Oom.dot (Int.ofNat 1) (Oom.L ((1 + Nat.card Prop) ^ 8)) (Oom.dot (Int.ofNat 1)
     (Oom.L (2 ^ shield 1000000)) Oom.dotZ)))) :)) (q709 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8)) Oom.dotZ)) :)) => And.left
     (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q708) q709
   have q712 := Oom.fuse_left _ _ _ _ _ _ q95 (Oom.L (2 ^ shield 1000000) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q713 := Oom.fuse_left _ _ _ _ _ _ q712 (Oom.L ((1 + Nat.card Prop) ^ 8) :) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q714 := Oom.fuse_cancel _ _ _ _ _ _ q713 (Oom.L (2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8) :) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000016) (Int.negSucc 1000015) (@Eq.refl ℤ (Int.negSucc 1000015))
   have q716 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 1000000 :))
   have q717 := And.left (Oom.Laws.V_num _ _ (shield_eq 1000000))
   have q718 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1000000) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000)) Oom.dotZ)) q717
   have q719 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.V (shield 1000000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q720 := Oom.fuse_both _ _ _ _ _ _ q719 Oom.dotU (Int.negSucc 999999) (Int.ofNat 1000000) (Int.ofNat 0) rfl
   have q721 := Oom.fuse_pos _ _ _ _ _ _ q720 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q718
   have q722 := Oom.fuse_left _ _ _ _ _ _ q95 (Oom.V (shield 1000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q723 := Oom.fuse_cancel _ _ _ _ _ _ q722 (Oom.L (2 ^ shield 1000000) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q724 := Oom.fuse_both _ _ _ _ _ _ q723 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000000) (Int.negSucc 999999) (@Eq.refl ℤ (Int.negSucc 999999))
   have q725 := Oom.fuse_neg _ _ _ _ _ _ q724 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q721
   have q726 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000000)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000)) Oom.dotZ))) :) _ q716 q725
   have q727 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (2 ^ shield 1000000) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q728 := Oom.fuse_both _ _ _ _ _ _ q727 Oom.dotU (Int.negSucc 999999) (Int.ofNat 1000000) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q729 := Oom.fuse_pos _ _ _ _ _ _ q728 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q726)
   have q730 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 8)
   have q731 := Oom.fuse_left _ _ _ _ _ _ q730 (Oom.L (1 + Nat.card Prop)) (Int.ofNat 8) (Int.ofNat 1) rfl
   have q732 := Oom.fuse_cancel _ _ _ _ _ _ q731 (Oom.L ((1 + Nat.card Prop) ^ 8) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q733 := Oom.fuse_both _ _ _ _ _ _ q732 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 15))
   have q734 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + Nat.card Prop))
   have q735 := Oom.fuse_left _ _ _ _ _ _ q95 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q736 := Oom.fuse_cancel _ _ _ _ _ _ q735 (Oom.L (1 + Nat.card Prop)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q737 := Oom.fuse_both _ _ _ _ _ _ q736 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q738 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q739 := Oom.fuse_both _ _ _ _ _ _ q738 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q740 := Oom.fuse_pos _ _ _ _ _ _ q739 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)))
   have q741 := Oom.fuse_neg _ _ _ _ _ _ q737 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q740
   have q742 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (Nat.card Prop)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q743 := Oom.fuse_both _ _ _ _ _ _ q742 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q744 := Oom.fuse_left _ _ _ _ _ _ q95 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q745 := Oom.fuse_cancel _ _ _ _ _ _ q744 (Oom.L (Nat.card Prop)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q746 := Oom.fuse_both _ _ _ _ _ _ q745 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q747 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q748 := Oom.fuse_both _ _ _ _ _ _ q747 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q749 := Oom.fuse_pos _ _ _ _ _ _ q748 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
   have q750 := Oom.fuse_neg _ _ _ _ _ _ q746 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q749
   have q751 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Prop)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ prop_size)) q750
   have q752 := Oom.fuse_pos _ _ _ _ _ _ q743 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q751)
   have q753 := Oom.fuse_left _ _ _ _ _ _ q95 (Oom.L (Nat.card Prop)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q754 := Oom.fuse_cancel _ _ _ _ _ _ q753 (Oom.L (1 + Nat.card Prop)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q756 := Oom.fuse_neg _ _ _ _ _ _ q755 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q752
   have q757 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + Nat.card Prop)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (1 + Nat.card Prop)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Prop)) Oom.dotZ)))) _ (And.left q734) q741 q756
   have q758 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (1 + Nat.card Prop)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q759 := Oom.fuse_both _ _ _ _ _ _ q758 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q760 := Oom.fuse_pos _ _ _ _ _ _ q759 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q757)
   have q761 := Oom.fuse_neg _ _ _ _ _ _ q733 rfl rfl rfl false false q760
   have q762 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 17)
   have q763 := Oom.fuse_cancel _ _ _ _ _ _ q762 (Oom.L ((1 + Nat.card Prop) ^ 8) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q764 := Oom.fuse_both _ _ _ _ _ _ q763 Oom.dotU (Int.negSucc 0) (Int.ofNat 16) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 16))
   have q765 := Oom.fuse_neg _ _ _ _ _ _ q764 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q766 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L ((1 + Nat.card Prop) ^ 8)) (Oom.dot (Int.ofNat 8) (Oom.L (1 + Nat.card Prop)) Oom.dotZ))) :) (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L ((1 + Nat.card Prop) ^ 8)) Oom.dotZ)) :) _ (@Oom.Laws.L_powRow_up _ _ _ rfl 8 rfl (@Eq.refl Bool true)) q761 q765
   have q767 := Oom.fuse_left _ _ _ _ _ _ q39 (Oom.L (2 ^ shield 1000000) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q768 := Oom.fuse_cancel _ _ _ _ _ _ q767 (Oom.L ((1 + Nat.card Prop) ^ 8) :) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q769 := Oom.fuse_both _ _ _ _ _ _ q768 Oom.dotU (Int.negSucc 1000015) (Int.ofNat 16) (Int.negSucc 999999) (@Eq.refl ℤ (Int.negSucc 999999))
   have q770 := Oom.fuse_pos _ _ _ _ _ _ q769 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q729 (Oom.FM.Forward.toHolds _ _ q766)
   have q771 := Oom.fuse_neg _ _ _ _ _ _ q715 rfl rfl rfl false false q770
   have q772 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000017)
   have q773 := Oom.fuse_cancel _ _ _ _ _ _ q772 (Oom.L (2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q774 := Oom.fuse_both _ _ _ _ _ _ q773 Oom.dotU (Int.negSucc 0) (Int.ofNat 1000016) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1000016))
   have q775 := Oom.fuse_neg _ _ _ _ _ _ q774 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q776 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q711 q771 q775)
   have q777 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q778 := Oom.fuse_both _ _ _ _ _ _ q777 Oom.dotU (Int.negSucc 1000015) (Int.ofNat 1000016) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q779 := Oom.fuse_pos _ _ _ _ _ _ q778 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q776
   have q780 := Oom.fuse_neg _ _ _ _ _ _ q707 rfl rfl rfl false false q779
   have q781 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000017)
   have q782 := Oom.fuse_cancel _ _ _ _ _ _ q781 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q783 := Oom.fuse_both _ _ _ _ _ _ q782 Oom.dotU (Int.negSucc 1000016) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q784 := Oom.fuse_left _ _ _ _ _ _ q95 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q785 := Oom.fuse_cancel _ _ _ _ _ _ q784 q49 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q786 := Oom.fuse_both _ _ _ _ _ _ q785 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q787 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q788 := Oom.fuse_both _ _ _ _ _ _ q787 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q789 := Oom.fuse_pos _ _ _ _ _ _ q788 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)))
   have q790 := Oom.fuse_neg _ _ _ _ _ _ q786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q789
   have q791 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q49 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ (And.left q74) q790
   have q792 := Oom.fuse_pos _ _ _ _ _ _ q783 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q791)
   have q793 := Oom.fuse_right _ _ _ _ _ _ q95 q49 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q794 := Oom.fuse_cancel _ _ _ _ _ _ q793 q673 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q795 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.negSucc 0) (Int.ofNat 1000016) (Int.negSucc 1000016) rfl
   have q796 := Oom.fuse_neg _ _ _ _ _ _ q795 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q792
   have q797 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q673 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8)) q674))) :) (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q673 Oom.dotZ))) _ (And.left (@Oom.Laws.L_mulRow_up _ _ q672 rfl)) q780 q796
   have q809 := Oom.fuse_left _ _ _ _ _ _ q109 q673 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q810 := Oom.fuse_cancel _ _ _ _ _ _ q809 (Oom.L (1 + width Prop)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q811 := Oom.fuse_both _ _ _ _ _ _ q810 Oom.dotU (Int.negSucc 1000095) (Int.ofNat 1) (Int.negSucc 1000094) rfl
   have q814 := fun (q798 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + width Prop)) Oom.dotZ)) → False)
     (q799 : Oom.Miss true q274 → Oom.Miss true q624 → Oom.Miss true q53 → Oom.Miss true q677 → Oom.Miss true (Oom.dot (Int.negSucc 1000095) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (1 + width Prop)) q678)) → Oom.Miss true q679 → False)
     (q800 : Oom.Miss true q274) (q801 : Oom.Miss true q624) (q802 : Oom.Miss true q53) (q803 : Oom.Miss true q677) (q804 : Oom.Miss true (Oom.dot (Int.negSucc 1000094) Oom.dotU q678)) (q805 : Oom.Miss true q679) => have q807 := (fun
     (q806 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + width Prop)) Oom.dotZ))) => q798 q806 :); have q813 := (fun (q808 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L (1 + width Prop)) Oom.dotZ))) => have q812 := (Oom.fuse_pos _ _ _ _ _ _ q811 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q804 q808 :); (q799 q800 q801 q802 q803 q812 q805 :) :);
     (Oom.pivot _ _ q807 q813 :)
   have q815 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + width Prop))
   have q816 := Oom.fuse_cancel _ _ _ _ _ _ q735 (Oom.L (1 + width Prop)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q817 := Oom.fuse_both _ _ _ _ _ _ q816 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q818 := Oom.fuse_both _ _ _ _ _ _ q738 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q819 := Oom.fuse_pos _ _ _ _ _ _ q818 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)))
   have q820 := Oom.fuse_neg _ _ _ _ _ _ q817 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q819
   have q821 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (width Prop)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q822 := Oom.fuse_both _ _ _ _ _ _ q821 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q823 := Oom.fuse_cancel _ _ _ _ _ _ q735 (Oom.L (width Prop)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q824 := Oom.fuse_both _ _ _ _ _ _ q823 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q825 := Oom.fuse_neg _ _ _ _ _ _ q824 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q819
   have q826 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Prop)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_prop)) q825
   have q827 := Oom.fuse_pos _ _ _ _ _ _ q822 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q826)
   have q828 := Oom.fuse_left _ _ _ _ _ _ q95 (Oom.L (width Prop)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q829 := Oom.fuse_cancel _ _ _ _ _ _ q828 (Oom.L (1 + width Prop)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q830 := Oom.fuse_both _ _ _ _ _ _ q829 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q831 := Oom.fuse_neg _ _ _ _ _ _ q830 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q827
   have q832 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + width Prop)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (1 + width Prop)) (Oom.dot (Int.ofNat 1) (Oom.L (width Prop)) Oom.dotZ)))) _ (And.left q815) q820 q831
   let q834 := Oom.L (1 + width Prop + width α)
   let q835 := Oom.dot (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) q834 q678)
   have q846 := Oom.fuse_right _ _ _ _ _ _ q237 q673 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q847 := Oom.fuse_left _ _ _ _ _ _ q846 (Oom.L (1 + width Prop)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q848 := Oom.fuse_cancel _ _ _ _ _ _ q847 q834 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q849 := Oom.fuse_both _ _ _ _ _ _ q848 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000096) (Int.negSucc 1000095) (@Eq.refl ℤ (Int.negSucc 1000095))
   have q851 := Oom.fuse_left _ _ _ _ _ _ q237 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q852 := Oom.fuse_right _ _ _ _ _ _ q851 q673 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q853 := Oom.fuse_cancel _ _ _ _ _ _ q852 q834 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q854 := Oom.fuse_both _ _ _ _ _ _ q853 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000096) (Int.negSucc 1000095) (@Eq.refl ℤ (Int.negSucc 1000095))
   have q857 := fun (q833 : Oom.Miss true q274 → Oom.Miss true q624 → Oom.Miss true q53 → Oom.Miss true q835 → Oom.Miss true q677 → False) (q836 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q834 (Oom.dot
     (Int.ofNat 1) (Oom.L (1 + width Prop)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q834 (Oom.dot (Int.ofNat 1) q129 Oom.dotZ))) → False) (q837 : Oom.Miss true q274) (q838 : Oom.Miss true q624)
     (q839 : Oom.Miss true q53) (q840 : Oom.Miss true q677) (q841 : Oom.Miss true (Oom.dot (Int.negSucc 1000095) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (1 + width Prop)) q678))) (q842 : Oom.Miss true q679) => have q844 := (fun
     (q843 : Oom.Miss true q835) => q833 q837 q838 q839 q843 q840 :); have q856 := (fun (q845 : Oom.Holds true q835) => have q850 := (Oom.fuse_pos _ _ _ _ _ _ q849 rfl rfl rfl false _ q841 q845 :);
     have q855 := (Oom.fuse_pos _ _ _ _ _ _ q854 rfl rfl rfl false _ q842 q845 :); (q836 q850 q855 :) :); (Oom.pivot _ _ q844 q856 :)
   let q859 := 1 + width Prop + width α + q2
   let q860 := Oom.L q859
   let q861 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q860 q678)
   have q871 := Oom.fuse_left _ _ _ _ _ _ q846 q834 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q872 := Oom.fuse_cancel _ _ _ _ _ _ q871 q860 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q873 := Oom.fuse_both _ _ _ _ _ _ q872 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000097) (Int.negSucc 1000096) (@Eq.refl ℤ (Int.negSucc 1000096))
   have q875 := Oom.fuse_right _ _ _ _ _ _ q238 q673 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q876 := Oom.fuse_cancel _ _ _ _ _ _ q875 q860 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q877 := Oom.fuse_both _ _ _ _ _ _ q876 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000097) (Int.negSucc 1000096) (@Eq.refl ℤ (Int.negSucc 1000096))
   have q880 := fun (q858 : Oom.Miss true q274 → Oom.Miss true q624 → Oom.Miss true q861 → Oom.Miss true q53 → False) (q862 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q860 (Oom.dot
     (Int.ofNat 1) q834 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q860 q77)) → False) (q863 : Oom.Miss true q274) (q864 : Oom.Miss true q624) (q865 : Oom.Miss true q53) (q866 : Oom.Miss true q835)
     (q867 : Oom.Miss true q677) => have q869 := (fun (q868 : Oom.Miss true q861) => q858 q863 q864 q868 q865 :); have q879 := (fun (q870 : Oom.Holds true q861) => have q874 := (Oom.fuse_pos _ _ _ _ _ _ q873 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q866 q870 :); have q878 := (Oom.fuse_pos _ _ _ _ _ _ q877 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q867 q870 :); (q862 q874 q878 :) :);
     (Oom.pivot _ _ q869 q879 :)
   let q882 := Oom.L (q672 * q859)
   let q883 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q882 q52)
   have q892 := Oom.fuse_left _ _ _ _ _ _ q237 q673 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q893 := Oom.fuse_left _ _ _ _ _ _ q892 q860 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q894 := Oom.fuse_cancel _ _ _ _ _ _ q893 q882 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q895 := Oom.fuse_both _ _ _ _ _ _ q894 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000097) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q899 := fun (q881 : Oom.Miss true q274 → Oom.Miss true q624 → Oom.Miss true q883 → False) (q884 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q882 (Oom.dot (Int.ofNat 1) q860 (Oom.dot
     (Int.ofNat 1) q673 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q882 Oom.dotZ)) → False) (q885 : Oom.Miss true q274) (q886 : Oom.Miss true q624) (q887 : Oom.Miss true q861)
     (q888 : Oom.Miss true q53) => have q890 := (fun (q889 : Oom.Miss true q883) => q881 q885 q886 q889 :); have q898 := (fun (q891 : Oom.Holds true q883) => have q896 := (Oom.fuse_pos _ _ _ _ _ _ q895 rfl rfl rfl false _ q887 q891 :);
     (q884 q896 (@Oom.fuse_pos _ _ _ _ q883 q53 (@Oom.fuse_both _ _ _ _ _ q52 (@Oom.fuse_cancel _ _ _ _ q52 q52 q237 q882 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1000098))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q888 q891) :) :); (Oom.pivot _ _ q890 q898 :)
   let q901 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q9) (Oom.dot (Int.ofNat 1) q882 Oom.dotZ))
   have q908 := Oom.fuse_right _ _ _ _ _ _ q109 q882 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q909 := Oom.fuse_cancel _ _ _ _ _ _ q908 (Oom.L q9) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.negSucc 1000097) (Int.ofNat 0) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q914 := fun (q900 : Oom.Miss false q901 → False) (q902 : Oom.Miss true q274 → Oom.Miss true q624 → Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q9) q52)) → False) (q903 : Oom.Miss true q274)
     (q904 : Oom.Miss true q624) (q905 : Oom.Miss true q883) => have q912 := (fun (q907 : Oom.Holds false q901) => have q911 := (Oom.fuse_pos _ _ _ _ _ _ q910 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q905 q907 :); (q902 q903 q904 q911 :) :); (Oom.pivot _ _ (fun (q906 : Oom.Miss false q901) => q900 q906) q912 :)
   let q916 := Oom.L q10
   let q917 := Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.ofNat 1) q916 q52)
   have q925 := Oom.fuse_left _ _ _ _ _ _ q237 q620 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q926 := Oom.fuse_cancel _ _ _ _ _ _ q925 q916 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q927 := Oom.fuse_both _ _ _ _ _ _ q926 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000098) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q929 := Oom.fuse_left _ _ _ _ _ _ q237 (Oom.L q9) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q930 := Oom.fuse_cancel _ _ _ _ _ _ q929 q916 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q931 := Oom.fuse_both _ _ _ _ _ _ q930 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000098) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q934 := fun (q915 : Oom.Miss true q274 → Oom.Miss true q917 → False) (q918 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q916 (Oom.dot (Int.ofNat 1) q620 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q916 (Oom.dot (Int.ofNat 1) (Oom.L q9) Oom.dotZ))) → False) (q919 : Oom.Miss true q274) (q920 : Oom.Miss true q624) (q921 : Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L q9) q52))) => have q923 := (fun (q922 : Oom.Miss true q917) => q915 q919 q922 :); have q933 := (fun (q924 : Oom.Holds true q917) => have q928 := (Oom.fuse_pos _ _ _ _ _ _ q927 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q920 q924 :); have q932 := (Oom.fuse_pos _ _ _ _ _ _ q931 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q921 q924 :); (q918 q928 q932 :) :);
     (Oom.pivot _ _ q923 q933 :)
   let q936 := Oom.L q12
   let q937 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q936 (Oom.dot (Int.ofNat 1) q916 Oom.dotZ))
   have q943 := Oom.fuse_right _ _ _ _ _ _ q109 q916 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q944 := Oom.fuse_cancel _ _ _ _ _ _ q943 q936 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q945 := Oom.fuse_both _ _ _ _ _ _ q944 Oom.dotU (Int.negSucc 1000098) (Int.ofNat 0) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q949 := fun (q935 : Oom.Miss false q937 → False) (q938 : Oom.Miss true q274 → Oom.Miss true (Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.ofNat 1) q936 q52)) → False) (q939 : Oom.Miss true q274)
     (q940 : Oom.Miss true q917) => have q947 := (fun (q942 : Oom.Holds false q937) => have q946 := (Oom.fuse_pos _ _ _ _ _ _ q945 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q940 q942 :); (q938 q939 q946 :) :);
     (Oom.pivot _ _ (fun (q941 : Oom.Miss false q937) => q935 q941) q947 :)
   have q950 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q12))
   have q951 := @Eq.refl ℕ (@Finset.sum (Fin (Nat.card I)) ℕ _ (@Finset.univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => 0))
   have q952 := Oom.eq_le (tally fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0)) _ q951
   have q953 := @Eq.refl ℕ (Nat.card (Fin (Nat.card I)) * peak fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0))
   have q954 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q953))
   have q956 := peak_le (fun (q955 : Fin (Nat.card I)) => Nat.le_refl 0)
   have q957 := Oom.fuse_cancel _ _ _ _ _ _ q343 (Oom.L (peak fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q958 := Oom.fuse_both _ _ _ _ _ _ q957 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q959 := Oom.fuse_neg _ _ _ _ _ _ q958 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q347
   have q960 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
     (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q956) q959
   have q961 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (peak fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q962 := Oom.fuse_both _ _ _ _ _ _ q961 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q963 := Oom.fuse_pos _ _ _ _ _ _ q962 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q960)
   let q964 := Oom.L (Nat.card (Fin (Nat.card I)) * peak fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0))
   let q965 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q964 Oom.dotZ)
   have q966 := Oom.FM.Forward.constImp (Oom.Miss false q965) _ q963
   have q967 := Oom.FM.Forward.lift2 (Oom.Miss false q965) _ _ q954 (@Oom.FM.Forward.trivialImp _) q966
   have q968 := Oom.fuse_cancel _ _ _ _ _ _ q39 q964 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q969 := Oom.fuse_both _ _ _ _ _ _ q968 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q970 := Oom.fuse_pos _ _ _ _ _ _ q969 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q967)
   have q971 := Oom.fuse_left _ _ _ _ _ _ q95 q964 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q972 := Oom.fuse_cancel _ _ _ _ _ _ q971 (@Oom.L (@Finset.sum (Fin (Nat.card I)) ℕ _ (@Finset.univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q973 := Oom.fuse_both _ _ _ _ _ _ q972 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q974 := Oom.fuse_neg _ _ _ _ _ _ q973 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q970
   have q975 := @Oom.sum_bound (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I))) (fun i => 0)
   have q976 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin (Nat.card I)) ℕ _ (@Finset.univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i =>
     0))) (Oom.dot (Int.ofNat 1) q964 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q975) q974
   have q977 := Oom.fuse_cancel _ _ _ _ _ _ q39 (@Oom.L (@Finset.sum (Fin (Nat.card I)) ℕ _ (@Finset.univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q978 := Oom.fuse_both _ _ _ _ _ _ q977 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q979 := Oom.fuse_pos _ _ _ _ _ _ q978 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q976)
   have q980 := Oom.fuse_left _ _ _ _ _ _ q95 (@Oom.L (@Finset.sum (Fin (Nat.card I)) ℕ _ (@Finset.univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q981 := Oom.fuse_cancel _ _ _ _ _ _ q980 (Oom.L (tally fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q982 := Oom.fuse_both _ _ _ _ _ _ q981 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q983 := Oom.fuse_neg _ _ _ _ _ _ q982 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q979
   have q984 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0))) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin
     (Nat.card I)) ℕ _ (@Finset.univ (Fin (Nat.card I)) (Fintype.ofFinite (Fin (Nat.card I)))) (fun i => 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q952) q983
   have q985 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (tally fun (i : Fin (Nat.card I)) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q986 := Oom.fuse_both _ _ _ _ _ _ q985 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q987 := Oom.fuse_pos _ _ _ _ _ _ q986 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q984)
   have q988 := Oom.FM.Forward.constImp (Oom.Miss false q937) _ q987
   have q989 := Oom.FM.Forward.lift2 (Oom.Miss false q937) _ _ (And.left q950) (@Oom.FM.Forward.trivialImp _) q988
   let q991 := Oom.L q13
   let q992 := Oom.dot (Int.negSucc 1000099) Oom.dotU (Oom.dot (Int.ofNat 1) q991 q52)
   have q998 := Oom.fuse_left _ _ _ _ _ _ q237 q271 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q999 := Oom.fuse_cancel _ _ _ _ _ _ q998 q991 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1000 := Oom.fuse_both _ _ _ _ _ _ q999 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000099) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q1002 := Oom.fuse_left _ _ _ _ _ _ q237 q936 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1003 := Oom.fuse_cancel _ _ _ _ _ _ q1002 q991 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1004 := Oom.fuse_both _ _ _ _ _ _ q1003 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000099) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q1008 := fun (q990 : Oom.Miss true q992 → False) (q993 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q991 (Oom.dot (Int.ofNat 1) q271 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q991 (Oom.dot (Int.ofNat 1) q936 Oom.dotZ))) → False) (q994 : Oom.Miss true q274) (q995 : Oom.Miss true (Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.ofNat 1) q936 q52))) => have q1006 := (fun
     (q997 : Oom.Holds true q992) => have q1001 := (Oom.fuse_pos _ _ _ _ _ _ q1000 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q994 q997 :); have q1005 := (Oom.fuse_pos _ _ _ _ _ _ q1004 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q995 q997 :); (q993 q1001 q1005 :) :); (Oom.pivot _ _ (fun (q996 : Oom.Miss true q992) => q990 q996) q1006 :)
   let q1010 := Oom.L (compactCost I α)
   let q1011 := Oom.dot (Int.negSucc 0) q1010 Oom.dotZ
   let q1012 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q991 q1011)
   have q1015 := Oom.fuse_right _ _ _ _ _ _ q95 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1016 := Oom.fuse_left _ _ _ _ _ _ q1015 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1017 := Oom.fuse_cancel _ _ _ _ _ _ q1016 q991 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1018 := Oom.fuse_both _ _ _ _ _ _ q1017 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000099) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   let q1020 := 2 ^ shield 1000100 * (1 + Nat.card I)
   let q1021 := 1 + width α + q2
   let q1022 := Oom.L (q1020 * q1021)
   let q1023 := Oom.dot (Int.negSucc 0) q1022 Oom.dotZ
   let q1024 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1010 q1023)
   have q1026 := fun (q1019 : Oom.Miss false q1024) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1022 q1010 _ q1023 rfl) q1019)
   let q1028 := Oom.L q1021
   let q1029 := Oom.L q1020
   let q1030 := Oom.dot (Int.negSucc 0) q1029 Oom.dotZ
   let q1031 := Oom.dot (Int.negSucc 0) q1028 q1030
   let q1032 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1022 q1031)
   let q1034 := Oom.dot (Int.negSucc 0) Oom.dotU q1030
   let q1036 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1028 Oom.dotZ)
   have q1038 := fun (q1027 : Oom.Miss false q1032) (q1033 : Oom.Miss false q1034) (q1035 : Oom.Miss false q1036) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1022 _ q1031 _
     (@Oom.Order.step _ _ q1029 q1028 _ q1030 rfl) rfl) q1027) q1033 q1035
   have q1039 := Oom.fuse_left _ _ _ _ _ _ q1015 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1040 := Oom.fuse_left _ _ _ _ _ _ q1039 q1028 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1041 := Oom.fuse_cancel _ _ _ _ _ _ q1040 q1022 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1042 := Oom.fuse_both _ _ _ _ _ _ q1041 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000099) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   have q1043 := Oom.fuse_left _ _ _ _ _ _ q39 q49 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1044 := Oom.fuse_left _ _ _ _ _ _ q1043 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1045 := Oom.fuse_cancel _ _ _ _ _ _ q1044 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1046 := Oom.fuse_both _ _ _ _ _ _ q1045 Oom.dotU (Int.ofNat 1000100) (Int.ofNat 0) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   have q1047 := Oom.fuse_cancel _ _ _ _ _ _ q95 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1048 := Oom.fuse_left _ _ _ _ _ _ q1047 (Oom.L (2 ^ shield 1000100) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1049 := Oom.fuse_cancel _ _ _ _ _ _ q1048 q1029 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1050 := Oom.fuse_both _ _ _ _ _ _ q1049 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000099) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   have q1051 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 1000100 :))
   have q1052 := And.right (Oom.Laws.V_num _ _ (shield_eq 1000100))
   have q1053 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 1000099) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000100)) Oom.dotZ)) q1052
   have q1054 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.V (shield 1000100)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1055 := Oom.fuse_both _ _ _ _ _ _ q1054 Oom.dotU (Int.ofNat 1000100) (Int.negSucc 1000099) (Int.ofNat 0) rfl
   have q1056 := Oom.fuse_pos _ _ _ _ _ _ q1055 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1053
   have q1057 := Oom.fuse_left _ _ _ _ _ _ q95 (Oom.V (shield 1000100)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q1057 (Oom.L (2 ^ shield 1000100) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1059 := Oom.fuse_both _ _ _ _ _ _ q1058 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000099) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   have q1060 := Oom.fuse_neg _ _ _ _ _ _ q1059 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1056
   have q1061 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000100)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000100)) Oom.dotZ))) :) _ q1051 q1060
   have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (2 ^ shield 1000100) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.ofNat 1000100) (Int.negSucc 1000099) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1064 := Oom.fuse_pos _ _ _ _ _ _ q1063 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1061)
   have q1065 := Oom.fuse_neg _ _ _ _ _ _ q1050 rfl rfl rfl false false q1064
   have q1066 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000101)
   have q1067 := Oom.fuse_cancel _ _ _ _ _ _ q1066 (Oom.L (2 ^ shield 1000100) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1068 := Oom.fuse_both _ _ _ _ _ _ q1067 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000099) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1000100))
   have q1069 := Oom.fuse_pos _ _ _ _ _ _ q1068 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1061)
   let q1070 := Oom.dot (Int.negSucc 1000099) Oom.dotU (Oom.dot (Int.ofNat 1) q1029 q52)
   have q1071 := Oom.FM.Forward.constImp (Oom.Miss false q1070) _ q1069
   have q1072 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1029 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000100)) q52))) :) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ shield 1000100)) Oom.dotZ)) :) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q52)) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q1020)) q1065 q1071 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _
     (@Oom.fuse_both _ _ _ q52 q674 _ q687 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q791)))
   have q1073 := Oom.fuse_cancel _ _ _ _ _ _ q39 q49 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1074 := Oom.fuse_cancel _ _ _ _ _ _ q1073 q1029 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1075 := Oom.fuse_both _ _ _ _ _ _ q1074 Oom.dotU (Int.ofNat 1000100) (Int.negSucc 1000099) (Int.ofNat 0) rfl
   have q1076 := Oom.fuse_pos _ _ _ _ _ _ q1075 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1072)
   have q1077 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q1021))
   have q1078 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + width α))
   let q1079 := Oom.L (1 + width α)
   have q1080 := Oom.fuse_cancel _ _ _ _ _ _ q784 q1079 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1081 := Oom.fuse_both _ _ _ _ _ _ q1080 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1082 := Oom.fuse_neg _ _ _ _ _ _ q1081 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q789
   have q1083 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1079 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ (And.left q1078) q1082
   have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q39 q1079 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1086 := Oom.fuse_pos _ _ _ _ _ _ q1085 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1083)
   have q1087 := Oom.fuse_left _ _ _ _ _ _ q95 q1079 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1088 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q1028 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1089 := Oom.fuse_both _ _ _ _ _ _ q1088 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1090 := Oom.fuse_neg _ _ _ _ _ _ q1089 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1086
   let q1091 := Oom.dot (Int.negSucc 0) q1079 Oom.dotZ
   let q1092 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1028 q1091)
   have q1093 := Oom.FM.Forward.lift1 (Oom.Miss false q1092) _ q1077 q1090
   have q1094 := Oom.fuse_pos _ _ _ _ _ _ q1046 rfl rfl rfl true _ q1076 (Oom.FM.Forward.toHolds _ _ q1093)
   have q1095 := Oom.fuse_neg _ _ _ _ _ _ q1042 rfl rfl rfl false false q1094
   have q1096 := Oom.fuse_cancel _ _ _ _ _ _ q237 q1029 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1097 := Oom.fuse_both _ _ _ _ _ _ q1096 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000099) (Int.negSucc 1000100) rfl
   have q1098 := Oom.fuse_cancel _ _ _ _ _ _ q1066 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1099 := Oom.fuse_both _ _ _ _ _ _ q1098 Oom.dotU (Int.negSucc 1000100) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1100 := Oom.fuse_pos _ _ _ _ _ _ q1099 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q791)
   have q1101 := Oom.fuse_pos _ _ _ _ _ _ q1097 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1100 (Oom.FM.Forward.toHolds _ _ q1072)
   let q1102 := Oom.dot (Int.negSucc 1000099) Oom.dotU (Oom.dot (Int.ofNat 1) q1022 q52)
   have q1103 := Oom.FM.Forward.constImp (Oom.Miss false q1102) _ q1101
   have q1104 := Oom.fuse_cancel _ _ _ _ _ _ q39 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1105 := Oom.fuse_both _ _ _ _ _ _ q1104 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1106 := Oom.fuse_pos _ _ _ _ _ _ q1105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1093)
   have q1107 := Oom.FM.Forward.constImp (Oom.Miss false q1102) _ q1106
   have q1108 := Oom.FM.Forward.lift3 _ _ _ _ q1038 q1095 q1103 q1107
   have q1109 := Oom.fuse_cancel _ _ _ _ _ _ q1073 q1022 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1110 := Oom.fuse_both _ _ _ _ _ _ q1109 Oom.dotU (Int.ofNat 1000100) (Int.negSucc 1000099) (Int.ofNat 0) rfl
   have q1111 := Oom.fuse_pos _ _ _ _ _ _ q1110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1108)
   have q1112 := Oom.fuse_left _ _ _ _ _ _ q1015 q1022 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1113 := Oom.fuse_cancel _ _ _ _ _ _ q1112 q1010 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1114 := Oom.fuse_both _ _ _ _ _ _ q1113 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000099) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   have q1115 := Oom.fuse_neg _ _ _ _ _ _ q1114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1111
   have q1116 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1026 q1115)
   have q1117 := Oom.fuse_cancel _ _ _ _ _ _ q1073 q1010 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1118 := Oom.fuse_both _ _ _ _ _ _ q1117 Oom.dotU (Int.ofNat 1000100) (Int.negSucc 1000099) (Int.ofNat 0) rfl
   have q1119 := Oom.fuse_pos _ _ _ _ _ _ q1118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1116
   have q1120 := Oom.fuse_neg _ _ _ _ _ _ q1018 rfl rfl rfl true true q1119
   have q1121 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q13))
   have q1123 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q10))
   have q1129 := fun (q1126 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q882 (Oom.dot (Int.ofNat 1) q860 (Oom.dot (Int.ofNat 1) q673 Oom.dotZ))))) (q1127 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q882 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q672 q859 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q882 _ _ _ (@Oom.Order.step _ _ q673 q860 _ _ rfl) rfl) q1126) q1127
   have q1131 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + width Prop + width α))
   have q1137 := fun (q1134 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q600 (Oom.dot (Int.ofNat 1) q546 q29)))) (q1135 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q600 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q545 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q600 _ _ _ (@Oom.Order.step _ _ q26 q546 _ q29 rfl) rfl) q1134) q1135
   have q1142 := fun (q1139 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q524 (Oom.dot (Int.ofNat 1) q499 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ))))) (q1140 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q524 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q523)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q524 _ _ _ (@Oom.Order.step _ _ _ q499 _ _ rfl) rfl) q1139) q1140
   have q1144 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q412 + 1)))
   have q1147 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q316 + 1)))
   have q1153 := fun (q1150 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q246 (Oom.dot (Int.ofNat 1) q218 (Oom.dot (Int.ofNat 1) q172 Oom.dotZ))))) (q1151 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q246 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q3)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q246 _ _ _ (@Oom.Order.step _ _ q172 q218 _ _ rfl) rfl) q1150) q1151
   have q1154 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + q2)))
   let q1158 := Oom.dot (Int.ofNat 1) q76 q674
   let q1159 := Oom.dot (Int.negSucc 0) q1029 q674
   let q1160 := Oom.dot (Int.ofNat 1) q76 q29
   have q1172 := Oom.fuse_left _ _ _ _ _ _ q237 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1173 := Oom.fuse_cancel _ _ _ _ _ _ q1172 q1029 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1174 := Oom.fuse_both _ _ _ _ _ _ q1173 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000099) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q1176 := Oom.fuse_left _ _ _ _ _ _ q1073 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1177 := Oom.fuse_left _ _ _ _ _ _ q1176 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1178 := Oom.fuse_cancel _ _ _ _ _ _ q1177 q1029 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1179 := Oom.fuse_both _ _ _ _ _ _ q1178 Oom.dotU (Int.ofNat 1000019) (Int.negSucc 1000099) (Int.negSucc 80) (@Eq.refl ℤ (Int.negSucc 80))
   have q1182 := Oom.fuse_left _ _ _ _ _ _ q1073 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1183 := Oom.fuse_cancel _ _ _ _ _ _ q1182 q1029 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1184 := Oom.fuse_both _ _ _ _ _ _ q1183 Oom.dotU (Int.ofNat 1000021) (Int.negSucc 1000099) (Int.negSucc 78) (@Eq.refl ℤ (Int.negSucc 78))
   have q1186 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 80)
   have q1187 := Oom.fuse_cancel _ _ _ _ _ _ q1186 q49 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1188 := Oom.fuse_cancel _ _ _ _ _ _ q1187 q1029 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1189 := Oom.fuse_both _ _ _ _ _ _ q1188 Oom.dotU (Int.ofNat 1000020) (Int.negSucc 1000099) (Int.negSucc 0) rfl
   have q1191 := Oom.fuse_left _ _ _ _ _ _ q611 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1192 := Oom.fuse_cancel _ _ _ _ _ _ q1191 q1029 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1193 := Oom.fuse_both _ _ _ _ _ _ q1192 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000099) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q1195 := Oom.fuse_left _ _ _ _ _ _ q611 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1196 := Oom.fuse_left _ _ _ _ _ _ q1195 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1197 := Oom.fuse_cancel _ _ _ _ _ _ q1196 q1029 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1198 := Oom.fuse_both _ _ _ _ _ _ q1197 Oom.dotU (Int.ofNat 14) (Int.negSucc 1000099) (Int.negSucc 1000085) (@Eq.refl ℤ (Int.negSucc 1000085))
   have q1200 := Oom.fuse_right _ _ _ _ _ _ q120 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1201 := Oom.fuse_left _ _ _ _ _ _ q1200 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1202 := Oom.fuse_cancel _ _ _ _ _ _ q1201 q1029 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1203 := Oom.fuse_both _ _ _ _ _ _ q1202 Oom.dotU (Int.ofNat 14) (Int.negSucc 1000099) (Int.negSucc 1000085) (@Eq.refl ℤ (Int.negSucc 1000085))
   have q1207 := fun (q1156 : Oom.Miss false q1070 → False) (q1157 : Oom.Miss false q1034 → Oom.Miss false q133 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 q132)) → Oom.Miss true (Oom.dot
     (Int.ofNat 1000019) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 (Oom.dot (Int.negSucc 0) q129 q1158))) → Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 (Oom.dot
     (Int.negSucc 0) q129 q674))) → Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU q1159) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 (Oom.dot (Int.negSucc 0) q129 q29))) → Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 (Oom.dot (Int.negSucc 0) q129 q1160))) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 (Oom.dot (Int.negSucc 0) q129 q31))) → False)
     (q1161 : Oom.Miss false q83) (q1162 : Oom.Miss false q133) (q1163 : Oom.Miss true (Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q129 q52))) (q1164 : Oom.Miss true (Oom.dot (Int.negSucc 80) Oom.dotU (Oom.dot
     (Int.negSucc 0) q129 q77))) (q1165 : Oom.Miss true (Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q129 q54))) (q1166 : Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q129 q80)))
     (q1167 : Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q129 q55))) => have q1169 := (fun (q1168 : Oom.Miss false q1070) => q1156 q1168 :); have q1181 := (Oom.weaken true false (Int.negSucc 78)
     (Int.negSucc 0) q132 rfl q1162 :); have q1206 := (fun (q1170 : Oom.Holds false q1070) => have q1171 := (Oom.fuse_pos _ _ _ _ _ _ q1097 rfl rfl rfl false _ q1161 q1170 :); have q1175 := (Oom.fuse_pos _ _ _ _ _ _ q1174
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1163 q1170 :); have q1180 := (Oom.fuse_pos _ _ _ _ _ _ q1179 rfl rfl rfl true _ q1164 q1170 :); have q1185 := (Oom.fuse_pos _ _ _ _ _ _ q1184 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1181 q1170 :); have q1190 := (Oom.fuse_pos _ _ _ _ _ _ q1189 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1170 :); have q1194 := (Oom.fuse_pos _ _ _ _ _ _ q1193
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1165 q1170 :); have q1199 := (Oom.fuse_pos _ _ _ _ _ _ q1198 rfl rfl rfl true _ q1166 q1170 :);
     have q1204 := (Oom.fuse_pos _ _ _ _ _ _ q1203 rfl rfl rfl true _ q1167 q1170 :); (q1157 q1171 q1162 q1175 q1180 q1185 q1190 q1194 q1199 q1204 :) :); (Oom.pivot _ _ q1169 q1206 :)
   let q1209 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1079 q132)
   let q1211 := Oom.dot (Int.negSucc 0) q1029 q1158
   let q1212 := Oom.dot (Int.ofNat 1) q129 q674
   let q1213 := Oom.dot (Int.negSucc 0) q1029 q1212
   let q1214 := Oom.dot (Int.negSucc 0) q1029 q29
   let q1215 := Oom.dot (Int.negSucc 0) q1029 q1160
   let q1216 := Oom.dot (Int.negSucc 0) q1029 q31
   have q1229 := Oom.fuse_right _ _ _ _ _ _ q39 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1230 := Oom.fuse_cancel _ _ _ _ _ _ q1229 q1079 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1231 := Oom.fuse_both _ _ _ _ _ _ q1230 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1233 := Oom.fuse_left _ _ _ _ _ _ q1229 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1234 := Oom.fuse_cancel _ _ _ _ _ _ q1233 q1079 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1235 := Oom.fuse_both _ _ _ _ _ _ q1234 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1237 := Oom.fuse_left _ _ _ _ _ _ q1043 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1238 := Oom.fuse_right _ _ _ _ _ _ q1237 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1239 := Oom.fuse_left _ _ _ _ _ _ q1238 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1240 := Oom.fuse_cancel _ _ _ _ _ _ q1239 q1079 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1241 := Oom.fuse_both _ _ _ _ _ _ q1240 Oom.dotU (Int.ofNat 1000019) (Int.ofNat 0) (Int.ofNat 1000019) rfl
   have q1243 := Oom.fuse_right _ _ _ _ _ _ q1043 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1244 := Oom.fuse_left _ _ _ _ _ _ q1243 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1245 := Oom.fuse_cancel _ _ _ _ _ _ q1244 q1079 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1246 := Oom.fuse_both _ _ _ _ _ _ q1245 Oom.dotU (Int.ofNat 1000021) (Int.ofNat 0) (Int.ofNat 1000021) (@Eq.refl ℤ (Int.ofNat 1000021))
   have q1248 := Oom.fuse_cancel _ _ _ _ _ _ q1043 q129 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1249 := Oom.fuse_left _ _ _ _ _ _ q1248 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1250 := Oom.fuse_cancel _ _ _ _ _ _ q1249 q1079 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1251 := Oom.fuse_both _ _ _ _ _ _ q1250 Oom.dotU (Int.ofNat 1000020) (Int.ofNat 0) (Int.ofNat 1000020) rfl
   have q1253 := Oom.fuse_right _ _ _ _ _ _ q113 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1254 := Oom.fuse_left _ _ _ _ _ _ q1253 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1255 := Oom.fuse_cancel _ _ _ _ _ _ q1254 q1079 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1256 := Oom.fuse_both _ _ _ _ _ _ q1255 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1258 := Oom.fuse_left _ _ _ _ _ _ q113 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1259 := Oom.fuse_right _ _ _ _ _ _ q1258 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1260 := Oom.fuse_left _ _ _ _ _ _ q1259 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1261 := Oom.fuse_cancel _ _ _ _ _ _ q1260 q1079 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1262 := Oom.fuse_both _ _ _ _ _ _ q1261 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q1264 := Oom.fuse_right _ _ _ _ _ _ q120 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1265 := Oom.fuse_left _ _ _ _ _ _ q1264 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1266 := Oom.fuse_cancel _ _ _ _ _ _ q1265 q1079 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1267 := Oom.fuse_both _ _ _ _ _ _ q1266 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1271 := fun (q1208 : Oom.Miss false q1209 → False) (q1210 : Oom.Miss false q1034 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1091) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1079 q1030)) → Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot (Int.negSucc 0) q1079 q1211)) → Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1079 q1159)) → Oom.Miss true
     (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1079 q1213)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1079 q1214)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1079 q1215)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1079 q1216)) → False) (q1217 : Oom.Miss false q1034) (q1218 : Oom.Miss false q133) (q1219 : Oom.Miss true (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 q132))) (q1220 : Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 (Oom.dot (Int.negSucc 0) q129 q1158)))) (q1221 : Oom.Miss true (Oom.dot
     (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 (Oom.dot (Int.negSucc 0) q129 q674)))) (q1222 : Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU q1159)) (q1223 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1029 (Oom.dot (Int.negSucc 0) q129 q29)))) (q1224 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 (Oom.dot (Int.negSucc 0) q129 q1160)))) (q1225 : Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 (Oom.dot (Int.negSucc 0) q129 q31)))) => have q1227 := (fun (q1226 : Oom.Miss false q1209) => q1208 q1226 :); have q1270 := (fun (q1228 : Oom.Holds false q1209) =>
     have q1232 := (Oom.fuse_pos _ _ _ _ _ _ q1231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1218 q1228 :); have q1236 := (Oom.fuse_pos _ _ _ _ _ _ q1235 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1219 q1228 :); have q1242 := (Oom.fuse_pos _ _ _ _ _ _ q1241 rfl rfl rfl true _ q1220 q1228 :); have q1247 := (Oom.fuse_pos _ _ _ _ _ _ q1246 rfl rfl rfl true _ q1221 q1228 :);
     have q1252 := (Oom.fuse_pos _ _ _ _ _ _ q1251 rfl rfl rfl true _ q1222 q1228 :); have q1257 := (Oom.fuse_pos _ _ _ _ _ _ q1256 rfl rfl rfl true _ q1223 q1228 :);
     have q1263 := (Oom.fuse_pos _ _ _ _ _ _ q1262 rfl rfl rfl true _ q1224 q1228 :); have q1268 := (Oom.fuse_pos _ _ _ _ _ _ q1267 rfl rfl rfl true _ q1225 q1228 :); (q1210 q1217 q1232 q1236 q1242 q1247 q1252 q1257 q1263 q1268 :) :);
     (Oom.pivot _ _ q1227 q1270 :)
   have q1286 := Oom.fuse_right _ _ _ _ _ _ q39 q1079 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1287 := Oom.fuse_cancel _ _ _ _ _ _ q1286 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1288 := Oom.fuse_both _ _ _ _ _ _ q1287 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1290 := Oom.fuse_left _ _ _ _ _ _ q39 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1291 := Oom.fuse_right _ _ _ _ _ _ q1290 q1079 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1292 := Oom.fuse_cancel _ _ _ _ _ _ q1291 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1293 := Oom.fuse_both _ _ _ _ _ _ q1292 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1295 := Oom.fuse_left _ _ _ _ _ _ q1237 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1296 := Oom.fuse_right _ _ _ _ _ _ q1295 q1079 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1297 := Oom.fuse_cancel _ _ _ _ _ _ q1296 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1298 := Oom.fuse_both _ _ _ _ _ _ q1297 Oom.dotU (Int.ofNat 1000019) (Int.ofNat 0) (Int.ofNat 1000019) (@Eq.refl ℤ (Int.ofNat 1000019))
   have q1300 := Oom.fuse_right _ _ _ _ _ _ q1044 q1079 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1301 := Oom.fuse_cancel _ _ _ _ _ _ q1300 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1302 := Oom.fuse_both _ _ _ _ _ _ q1301 Oom.dotU (Int.ofNat 1000021) (Int.ofNat 0) (Int.ofNat 1000021) (@Eq.refl ℤ (Int.ofNat 1000021))
   have q1304 := Oom.fuse_left _ _ _ _ _ _ q1043 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1305 := Oom.fuse_left _ _ _ _ _ _ q1304 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1306 := Oom.fuse_right _ _ _ _ _ _ q1305 q1079 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1307 := Oom.fuse_cancel _ _ _ _ _ _ q1306 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1308 := Oom.fuse_both _ _ _ _ _ _ q1307 Oom.dotU (Int.ofNat 1000020) (Int.ofNat 0) (Int.ofNat 1000020) rfl
   have q1310 := Oom.fuse_left _ _ _ _ _ _ q113 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1311 := Oom.fuse_right _ _ _ _ _ _ q1310 q1079 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1312 := Oom.fuse_cancel _ _ _ _ _ _ q1311 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1313 := Oom.fuse_both _ _ _ _ _ _ q1312 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1315 := Oom.fuse_left _ _ _ _ _ _ q1258 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1316 := Oom.fuse_right _ _ _ _ _ _ q1315 q1079 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1317 := Oom.fuse_cancel _ _ _ _ _ _ q1316 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1318 := Oom.fuse_both _ _ _ _ _ _ q1317 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1320 := Oom.fuse_left _ _ _ _ _ _ q120 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1321 := Oom.fuse_right _ _ _ _ _ _ q1320 q1079 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1322 := Oom.fuse_cancel _ _ _ _ _ _ q1321 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1323 := Oom.fuse_both _ _ _ _ _ _ q1322 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1327 := fun (q1272 : Oom.Miss false q1092 → False) (q1273 : Oom.Miss false q1034 → Oom.Miss false q1036 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1031) → Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1028 q1211)) → Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1028 q1159)) → Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1028 q1213)) → Oom.Miss true
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1028 q1214)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1028 q1215)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1028 q1216)) → False) (q1274 : Oom.Miss false q1034) (q1275 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1091)) (q1276 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1079 q1030)))
     (q1277 : Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot (Int.negSucc 0) q1079 q1211))) (q1278 : Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1079 q1159))) (q1279 : Oom.Miss true (Oom.dot
     (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1079 q1213))) (q1280 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1079 q1214))) (q1281 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1079 q1215))) (q1282 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1079 q1216))) => have q1284 := (fun (q1283 : Oom.Miss false q1092) => q1272 q1283 :); have q1326 := (fun
     (q1285 : Oom.Holds false q1092) => have q1289 := (Oom.fuse_pos _ _ _ _ _ _ q1288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1275 q1285 :);
     have q1294 := (Oom.fuse_pos _ _ _ _ _ _ q1293 rfl rfl rfl true _ q1276 q1285 :); have q1299 := (Oom.fuse_pos _ _ _ _ _ _ q1298 rfl rfl rfl true _ q1277 q1285 :); have q1303 := (Oom.fuse_pos _ _ _ _ _ _ q1302 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1278 q1285 :); have q1309 := (Oom.fuse_pos _ _ _ _ _ _ q1308 rfl rfl rfl true _ q1279 q1285 :); have q1314 := (Oom.fuse_pos _ _ _ _ _ _ q1313 rfl rfl rfl true _ q1280 q1285 :);
     have q1319 := (Oom.fuse_pos _ _ _ _ _ _ q1318 rfl rfl rfl true _ q1281 q1285 :); have q1324 := (Oom.fuse_pos _ _ _ _ _ _ q1323 rfl rfl rfl true _ q1282 q1285 :); (q1273 q1274 q1289 q1294 q1299 q1303 q1309 q1314 q1319 q1324 :) :);
     (Oom.pivot _ _ q1284 q1326 :)
   have q1342 := Oom.fuse_right _ _ _ _ _ _ q39 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1343 := Oom.fuse_right _ _ _ _ _ _ q1342 q1028 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1344 := Oom.fuse_cancel _ _ _ _ _ _ q1343 q1022 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1345 := Oom.fuse_both _ _ _ _ _ _ q1344 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q1347 := Oom.fuse_right _ _ _ _ _ _ q1237 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1348 := Oom.fuse_right _ _ _ _ _ _ q1347 q1028 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1349 := Oom.fuse_cancel _ _ _ _ _ _ q1348 q1022 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1350 := Oom.fuse_both _ _ _ _ _ _ q1349 Oom.dotU (Int.ofNat 1000019) (Int.ofNat 0) (Int.ofNat 1000019) (@Eq.refl ℤ (Int.ofNat 1000019))
   have q1352 := Oom.fuse_right _ _ _ _ _ _ q1043 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1353 := Oom.fuse_right _ _ _ _ _ _ q1352 q1028 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1354 := Oom.fuse_cancel _ _ _ _ _ _ q1353 q1022 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1355 := Oom.fuse_both _ _ _ _ _ _ q1354 Oom.dotU (Int.ofNat 1000021) (Int.ofNat 0) (Int.ofNat 1000021) (@Eq.refl ℤ (Int.ofNat 1000021))
   have q1357 := Oom.fuse_right _ _ _ _ _ _ q1304 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1358 := Oom.fuse_right _ _ _ _ _ _ q1357 q1028 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1359 := Oom.fuse_cancel _ _ _ _ _ _ q1358 q1022 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1360 := Oom.fuse_both _ _ _ _ _ _ q1359 Oom.dotU (Int.ofNat 1000020) (Int.ofNat 0) (Int.ofNat 1000020) (@Eq.refl ℤ (Int.ofNat 1000020))
   have q1362 := Oom.fuse_right _ _ _ _ _ _ q113 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1363 := Oom.fuse_right _ _ _ _ _ _ q1362 q1028 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1364 := Oom.fuse_cancel _ _ _ _ _ _ q1363 q1022 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1365 := Oom.fuse_both _ _ _ _ _ _ q1364 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1367 := Oom.fuse_right _ _ _ _ _ _ q1258 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1368 := Oom.fuse_right _ _ _ _ _ _ q1367 q1028 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1369 := Oom.fuse_cancel _ _ _ _ _ _ q1368 q1022 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1370 := Oom.fuse_both _ _ _ _ _ _ q1369 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1372 := Oom.fuse_right _ _ _ _ _ _ q120 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1373 := Oom.fuse_right _ _ _ _ _ _ q1372 q1028 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1374 := Oom.fuse_cancel _ _ _ _ _ _ q1373 q1022 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1375 := Oom.fuse_both _ _ _ _ _ _ q1374 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1378 := fun (q1328 : Oom.Miss false q1032 → Oom.Miss false q1034 → Oom.Miss false q1036 → False) (q1329 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1023) → Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1022 q1158)) → Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1022 q674)) → Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1022 q1212)) → Oom.Miss true
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1022 q29)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1022 q1160)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1022 q31)) → False) (q1330 : Oom.Miss false q1034) (q1331 : Oom.Miss false q1036) (q1332 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1031)) (q1333 : Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1028 q1211))) (q1334 : Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1028 q1159))) (q1335 : Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1028 q1213)))
     (q1336 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1028 q1214))) (q1337 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1028 q1215))) (q1338 : Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1028 q1216))) => have q1340 := (fun (q1339 : Oom.Miss false q1032) => q1328 q1339 q1330 q1331 :); have q1377 := (fun (q1341 : Oom.Holds false q1032) =>
     have q1346 := (Oom.fuse_pos _ _ _ _ _ _ q1345 rfl rfl rfl true _ q1332 q1341 :); have q1351 := (Oom.fuse_pos _ _ _ _ _ _ q1350 rfl rfl rfl true _ q1333 q1341 :);
     have q1356 := (Oom.fuse_pos _ _ _ _ _ _ q1355 rfl rfl rfl true _ q1334 q1341 :); have q1361 := (Oom.fuse_pos _ _ _ _ _ _ q1360 rfl rfl rfl true _ q1335 q1341 :);
     have q1366 := (Oom.fuse_pos _ _ _ _ _ _ q1365 rfl rfl rfl true _ q1336 q1341 :); have q1371 := (Oom.fuse_pos _ _ _ _ _ _ q1370 rfl rfl rfl true _ q1337 q1341 :);
     have q1376 := (Oom.fuse_pos _ _ _ _ _ _ q1375 rfl rfl rfl true _ q1338 q1341 :); (q1329 q1346 q1351 q1356 q1361 q1366 q1371 q1376 :) :); (Oom.pivot _ _ q1340 q1377 :)
   let q1381 := Oom.dot (Int.ofNat 1) Oom.dotU q1011
   let q1382 := Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot (Int.negSucc 0) q1010 q1158)
   let q1383 := Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1010 q674)
   let q1384 := Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1010 q1212)
   let q1385 := Oom.dot (Int.negSucc 0) q1010 q29
   let q1386 := Oom.dot (Int.ofNat 1) Oom.dotU q1385
   let q1387 := Oom.dot (Int.negSucc 0) q1010 q1160
   let q1388 := Oom.dot (Int.negSucc 0) q1010 q31
   have q1399 := Oom.fuse_right _ _ _ _ _ _ q39 q1022 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1400 := Oom.fuse_cancel _ _ _ _ _ _ q1399 q1010 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1401 := Oom.fuse_both _ _ _ _ _ _ q1400 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q1403 := Oom.fuse_right _ _ _ _ _ _ q1237 q1022 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1404 := Oom.fuse_cancel _ _ _ _ _ _ q1403 q1010 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1405 := Oom.fuse_both _ _ _ _ _ _ q1404 Oom.dotU (Int.ofNat 1000019) (Int.ofNat 0) (Int.ofNat 1000019) (@Eq.refl ℤ (Int.ofNat 1000019))
   have q1407 := Oom.fuse_right _ _ _ _ _ _ q1043 q1022 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1408 := Oom.fuse_cancel _ _ _ _ _ _ q1407 q1010 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1409 := Oom.fuse_both _ _ _ _ _ _ q1408 Oom.dotU (Int.ofNat 1000021) (Int.ofNat 0) (Int.ofNat 1000021) (@Eq.refl ℤ (Int.ofNat 1000021))
   have q1411 := Oom.fuse_right _ _ _ _ _ _ q1304 q1022 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1412 := Oom.fuse_cancel _ _ _ _ _ _ q1411 q1010 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1413 := Oom.fuse_both _ _ _ _ _ _ q1412 Oom.dotU (Int.ofNat 1000020) (Int.ofNat 0) (Int.ofNat 1000020) (@Eq.refl ℤ (Int.ofNat 1000020))
   have q1415 := Oom.fuse_right _ _ _ _ _ _ q113 q1022 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1416 := Oom.fuse_cancel _ _ _ _ _ _ q1415 q1010 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1417 := Oom.fuse_both _ _ _ _ _ _ q1416 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1419 := Oom.fuse_right _ _ _ _ _ _ q1258 q1022 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1420 := Oom.fuse_cancel _ _ _ _ _ _ q1419 q1010 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1421 := Oom.fuse_both _ _ _ _ _ _ q1420 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1423 := Oom.fuse_right _ _ _ _ _ _ q120 q1022 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1424 := Oom.fuse_cancel _ _ _ _ _ _ q1423 q1010 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1425 := Oom.fuse_both _ _ _ _ _ _ q1424 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1428 := fun (q1379 : Oom.Miss false q1024 → False) (q1380 : Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → Oom.Miss true q1386 → Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU q1387) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q1388) → False) (q1389 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1023)) (q1390 : Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1022 q1158))) (q1391 : Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1022 q674))) (q1392 : Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1022 q1212)))
     (q1393 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1022 q29))) (q1394 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1022 q1160))) (q1395 : Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1022 q31))) => have q1397 := (fun (q1396 : Oom.Miss false q1024) => q1379 q1396 :); have q1427 := (fun (q1398 : Oom.Holds false q1024) => have q1402 := (Oom.fuse_pos _ _ _ _ _ _ q1401
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1389 q1398 :); have q1406 := (Oom.fuse_pos _ _ _ _ _ _ q1405 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1390 q1398 :);
     have q1410 := (Oom.fuse_pos _ _ _ _ _ _ q1409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1391 q1398 :); have q1414 := (Oom.fuse_pos _ _ _ _ _ _ q1413 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1392 q1398 :); have q1418 := (Oom.fuse_pos _ _ _ _ _ _ q1417 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1393 q1398 :); have q1422 := (Oom.fuse_pos _ _ _ _ _ _ q1421
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1394 q1398 :); have q1426 := (Oom.fuse_pos _ _ _ _ _ _ q1425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1395 q1398 :);
     (q1380 q1402 q1406 q1410 q1414 q1418 q1422 q1426 :) :); (Oom.pivot _ _ q1397 q1427 :)
   let q1431 := Oom.dot (Int.ofNat 7) Oom.dotU q1387
   let q1432 := Oom.dot (Int.ofNat 7) Oom.dotU q1388
   let q1433 := Oom.dot (Int.negSucc 0) q1010 q77
   have q1445 := Oom.fuse_left _ _ _ _ _ _ q188 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1446 := Oom.fuse_cancel _ _ _ _ _ _ q1445 q172 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1447 := Oom.fuse_both _ _ _ _ _ _ q1446 Oom.dotU (Int.ofNat 2) (Int.ofNat 12) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1449 := Oom.fuse_left _ _ _ _ _ _ q193 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1450 := Oom.fuse_left _ _ _ _ _ _ q1449 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1451 := Oom.fuse_cancel _ _ _ _ _ _ q1450 q172 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1452 := Oom.fuse_both _ _ _ _ _ _ q1451 Oom.dotU (Int.ofNat 2) (Int.ofNat 12) (Int.ofNat 14) rfl
   have q1457 := fun (q1429 : Oom.Miss false q173 → False) (q1430 : Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → Oom.Miss true q1386 → Oom.Miss true q1431 → Oom.Miss true q1432 → Oom.Miss true
     (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q172 (Oom.dot (Int.negSucc 0) q1010 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q172 q1433)) → False)
     (q1434 : Oom.Miss true q1381) (q1435 : Oom.Miss true q1382) (q1436 : Oom.Miss true q1383) (q1437 : Oom.Miss true q1384) (q1438 : Oom.Miss true q1386) (q1439 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q1387))
     (q1440 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q1388)) => have q1443 := (Oom.weaken true true (Int.ofNat 7) (Int.ofNat 14) q1387 rfl q1439 :); have q1444 := (Oom.weaken true true (Int.ofNat 7)
     (Int.ofNat 14) q1388 rfl q1440 :); have q1455 := (fun (q1442 : Oom.Holds false q173) => have q1448 := (Oom.fuse_pos _ _ _ _ _ _ q1447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1440 q1442 :);
     have q1453 := (Oom.fuse_pos _ _ _ _ _ _ q1452 rfl rfl rfl true _ q1439 q1442 :); (q1430 q1434 q1435 q1436 q1437 q1438 q1443 q1444 q1448 q1453 :) :); (Oom.pivot _ _ (fun (q1441 : Oom.Miss false q173) => q1429 q1441) q1455 :)
   let q1459 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q218 (Oom.dot (Int.ofNat 1) q172 q1011))
   have q1474 := Oom.fuse_right _ _ _ _ _ _ q40 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1475 := Oom.fuse_right _ _ _ _ _ _ q1474 q172 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1476 := Oom.fuse_cancel _ _ _ _ _ _ q1475 q218 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1477 := Oom.fuse_both _ _ _ _ _ _ q1476 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1479 := Oom.fuse_right _ _ _ _ _ _ q148 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1480 := Oom.fuse_right _ _ _ _ _ _ q1479 q172 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1481 := Oom.fuse_cancel _ _ _ _ _ _ q1480 q218 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1482 := Oom.fuse_both _ _ _ _ _ _ q1481 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1485 := fun (q1458 : Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → Oom.Miss true q1386 → Oom.Miss true q1431 → Oom.Miss true q1432 → Oom.Miss true q1459 → False) (q1460 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q218 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q218 q77)) → False) (q1461 : Oom.Miss true q1381)
     (q1462 : Oom.Miss true q1382) (q1463 : Oom.Miss true q1383) (q1464 : Oom.Miss true q1384) (q1465 : Oom.Miss true q1386) (q1466 : Oom.Miss true q1431) (q1467 : Oom.Miss true q1432) (q1468 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU
     (Oom.dot (Int.ofNat 1) q172 (Oom.dot (Int.negSucc 0) q1010 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))) (q1469 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q172 q1433))) => have q1472 := (fun
     (q1470 : Oom.Miss true q1459) => q1458 q1461 q1462 q1463 q1464 q1465 q1466 q1467 q1470 :); have q1484 := (fun (q1473 : Oom.Holds true q1459) => have q1478 := (Oom.fuse_pos _ _ _ _ _ _ q1477 rfl rfl rfl false _ q1468 q1473 :);
     have q1483 := (Oom.fuse_pos _ _ _ _ _ _ q1482 rfl rfl rfl false _ q1469 q1473 :); (q1460 q1478 q1483 :) :); (Oom.pivot _ _ q1472 q1484 :)
   let q1487 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q246 q1011)
   have q1501 := Oom.fuse_right _ _ _ _ _ _ q39 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1502 := Oom.fuse_left _ _ _ _ _ _ q1501 q172 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1503 := Oom.fuse_left _ _ _ _ _ _ q1502 q218 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1504 := Oom.fuse_cancel _ _ _ _ _ _ q1503 q246 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1505 := Oom.fuse_both _ _ _ _ _ _ q1504 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1508 := Oom.fuse_cancel _ _ _ _ _ _ q1501 q246 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1509 := Oom.fuse_both _ _ _ _ _ _ q1508 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1512 := fun (q1486 : Oom.Miss true q1487 → Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → Oom.Miss true q1386 → Oom.Miss true q1431 → Oom.Miss true q1432 → False) (q1488 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q246 (Oom.dot (Int.ofNat 1) q218 (Oom.dot (Int.ofNat 1) q172 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q246 Oom.dotZ)) → False)
     (q1489 : Oom.Miss true q1381) (q1490 : Oom.Miss true q1382) (q1491 : Oom.Miss true q1383) (q1492 : Oom.Miss true q1384) (q1493 : Oom.Miss true q1386) (q1494 : Oom.Miss true q1431) (q1495 : Oom.Miss true q1432)
     (q1496 : Oom.Miss true q1459) => have q1499 := (fun (q1497 : Oom.Miss true q1487) => q1486 q1497 q1489 q1490 q1491 q1492 q1493 q1494 q1495 :); have q1507 := (Oom.weaken true true (Int.ofNat 0) (Int.ofNat 1) q1011 rfl q1489 :);
     have q1511 := (fun (q1500 : Oom.Holds true q1487) => have q1506 := (Oom.fuse_pos _ _ _ _ _ _ q1505 rfl rfl rfl false _ q1496 q1500 :); have q1510 := (Oom.fuse_pos _ _ _ _ _ _ q1509 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1507 q1500 :); (q1488 q1506 q1510 :) :); (Oom.pivot _ _ q1499 q1511 :)
   let q1515 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q271 q1011)
   have q1526 := Oom.fuse_left _ _ _ _ _ _ q39 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1527 := Oom.fuse_right _ _ _ _ _ _ q1526 q246 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1528 := Oom.fuse_cancel _ _ _ _ _ _ q1527 q271 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1529 := Oom.fuse_both _ _ _ _ _ _ q1528 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1534 := fun (q1513 : Oom.Miss false q272 → False)
     (q1514 : Oom.Miss true q1515 → Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → Oom.Miss true q1386 → Oom.Miss true q1431 → Oom.Miss true q1432 → False) (q1516 : Oom.Miss true q1487)
     (q1517 : Oom.Miss true q1381) (q1518 : Oom.Miss true q1382) (q1519 : Oom.Miss true q1383) (q1520 : Oom.Miss true q1384) (q1521 : Oom.Miss true q1386) (q1522 : Oom.Miss true q1431) (q1523 : Oom.Miss true q1432) => have q1532 := (fun
     (q1525 : Oom.Holds false q272) => have q1530 := (Oom.fuse_pos _ _ _ _ _ _ q1529 rfl rfl rfl true _ q1516 q1525 :); (q1514 q1530 q1517 q1518 q1519 q1520 q1521 q1522 q1523 :) :);
     (Oom.pivot _ _ (fun (q1524 : Oom.Miss false q272) => q1513 q1524) q1532 :)
   let q1537 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1387)
   let q1538 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1388)
   have q1550 := Oom.fuse_left _ _ _ _ _ _ q1258 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1551 := Oom.fuse_cancel _ _ _ _ _ _ q1550 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1552 := Oom.fuse_both _ _ _ _ _ _ q1551 Oom.dotU (Int.ofNat 3) (Int.ofNat 4) (Int.ofNat 7) rfl
   have q1554 := Oom.fuse_left _ _ _ _ _ _ q120 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1555 := Oom.fuse_cancel _ _ _ _ _ _ q1554 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1556 := Oom.fuse_both _ _ _ _ _ _ q1555 Oom.dotU (Int.ofNat 3) (Int.ofNat 4) (Int.ofNat 7) rfl
   have q1560 := fun (q1535 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q1536 : Oom.Miss true q1515 → Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → Oom.Miss true q1386 → Oom.Miss true q1537 → Oom.Miss true q1538 → False) (q1539 : Oom.Miss true q1515)
     (q1540 : Oom.Miss true q1381) (q1541 : Oom.Miss true q1382) (q1542 : Oom.Miss true q1383) (q1543 : Oom.Miss true q1384) (q1544 : Oom.Miss true q1386) (q1545 : Oom.Miss true q1431) (q1546 : Oom.Miss true q1432) => have q1548 := (fun
     (q1547 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q1535 q1547 :); have q1559 := (fun (q1549 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 16) Oom.dotZ))) => have q1553 := (Oom.fuse_pos _ _ _ _ _ _ q1552 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1545 q1549 :); have q1557 := (Oom.fuse_pos _ _ _ _ _ _ q1556 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1546 q1549 :); (q1536 q1539 q1540 q1541 q1542 q1543 q1544 q1553 q1557 :) :); (Oom.pivot _ _ q1548 q1559 :)
   let q1563 := Oom.dot (Int.ofNat 1) (Oom.L 16) q1385
   have q1574 := Oom.fuse_right _ _ _ _ _ _ q113 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1575 := Oom.fuse_left _ _ _ _ _ _ q1574 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1576 := Oom.fuse_left _ _ _ _ _ _ q1575 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1577 := Oom.fuse_cancel _ _ _ _ _ _ q1576 q317 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1578 := Oom.fuse_both _ _ _ _ _ _ q1577 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q1583 := fun (q1561 : Oom.Miss false q318 → False)
     (q1562 : Oom.Miss true q1515 → Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → Oom.Miss true q1386 → Oom.Miss true q1537 → Oom.Miss true q1538 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU
     (Oom.dot (Int.ofNat 1) q317 q1563)) → False) (q1564 : Oom.Miss true q1515) (q1565 : Oom.Miss true q1381) (q1566 : Oom.Miss true q1382) (q1567 : Oom.Miss true q1383) (q1568 : Oom.Miss true q1384) (q1569 : Oom.Miss true q1386)
     (q1570 : Oom.Miss true q1537) (q1571 : Oom.Miss true q1538) => have q1581 := (fun (q1573 : Oom.Holds false q318) => have q1579 := (Oom.fuse_pos _ _ _ _ _ _ q1578 rfl rfl rfl true _ q1570 q1573 :);
     (q1562 q1564 q1565 q1566 q1567 q1568 q1569 q1570 q1571 q1579 :) :); (Oom.pivot _ _ (fun (q1572 : Oom.Miss false q318) => q1561 q1572) q1581 :)
   let q1585 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q360 q1563)
   have q1600 := Oom.fuse_right _ _ _ _ _ _ q193 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1601 := Oom.fuse_right _ _ _ _ _ _ q1600 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1602 := Oom.fuse_left _ _ _ _ _ _ q1601 q317 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1603 := Oom.fuse_cancel _ _ _ _ _ _ q1602 q360 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1604 := Oom.fuse_both _ _ _ _ _ _ q1603 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
   have q1606 := Oom.fuse_right _ _ _ _ _ _ q188 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1607 := Oom.fuse_right _ _ _ _ _ _ q1606 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1608 := Oom.fuse_cancel _ _ _ _ _ _ q1607 q360 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1609 := Oom.fuse_both _ _ _ _ _ _ q1608 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1612 := fun (q1584 : Oom.Miss true q1515 → Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → Oom.Miss true q1386 → Oom.Miss true q1585 → Oom.Miss true q1537 → Oom.Miss true q1538 → False)
     (q1586 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q360 (Oom.dot (Int.ofNat 1) q317 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q360 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q1587 : Oom.Miss true q1515) (q1588 : Oom.Miss true q1381) (q1589 : Oom.Miss true q1382) (q1590 : Oom.Miss true q1383) (q1591 : Oom.Miss true q1384) (q1592 : Oom.Miss true q1386)
     (q1593 : Oom.Miss true q1537) (q1594 : Oom.Miss true q1538) (q1595 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q317 q1563))) => have q1598 := (fun (q1596 : Oom.Miss true q1585) =>
     q1584 q1587 q1588 q1589 q1590 q1591 q1592 q1596 q1593 q1594 :); have q1611 := (fun (q1599 : Oom.Holds true q1585) => have q1605 := (Oom.fuse_pos _ _ _ _ _ _ q1604 rfl rfl rfl false _ q1595 q1599 :);
     have q1610 := (Oom.fuse_pos _ _ _ _ _ _ q1609 rfl rfl rfl false _ q1594 q1599 :); (q1586 q1605 q1610 :) :); (Oom.pivot _ _ q1598 q1611 :)
   let q1615 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q388 q1563)
   have q1627 := Oom.fuse_left _ _ _ _ _ _ q113 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1628 := Oom.fuse_left _ _ _ _ _ _ q1627 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1629 := Oom.fuse_right _ _ _ _ _ _ q1628 q360 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1630 := Oom.fuse_cancel _ _ _ _ _ _ q1629 q388 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1631 := Oom.fuse_both _ _ _ _ _ _ q1630 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
   have q1636 := fun (q1613 : Oom.Miss false q389 → False)
     (q1614 : Oom.Miss true q1515 → Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → Oom.Miss true q1386 → Oom.Miss true q1615 → Oom.Miss true q1537 → Oom.Miss true q1538 → False)
     (q1616 : Oom.Miss true q1515) (q1617 : Oom.Miss true q1381) (q1618 : Oom.Miss true q1382) (q1619 : Oom.Miss true q1383) (q1620 : Oom.Miss true q1384) (q1621 : Oom.Miss true q1386) (q1622 : Oom.Miss true q1585)
     (q1623 : Oom.Miss true q1537) (q1624 : Oom.Miss true q1538) => have q1634 := (fun (q1626 : Oom.Holds false q389) => have q1632 := (Oom.fuse_pos _ _ _ _ _ _ q1631 rfl rfl rfl true _ q1622 q1626 :);
     (q1614 q1616 q1617 q1618 q1619 q1620 q1621 q1632 q1623 q1624 :) :); (Oom.pivot _ _ (fun (q1625 : Oom.Miss false q389) => q1613 q1625) q1634 :)
   have q1653 := fun (q1637 : Oom.Miss false q414 → False) (q1638 : Oom.Miss true q1515 → Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → Oom.Miss true q1386 → Oom.Miss true q1615 → Oom.Miss true
     (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q413 q1563)) → Oom.Miss true q1538 → False) (q1639 : Oom.Miss true q1515) (q1640 : Oom.Miss true q1381) (q1641 : Oom.Miss true q1382) (q1642 : Oom.Miss true q1383)
     (q1643 : Oom.Miss true q1384) (q1644 : Oom.Miss true q1386) (q1645 : Oom.Miss true q1615) (q1646 : Oom.Miss true q1537) (q1647 : Oom.Miss true q1538) => have q1651 := (fun (q1649 : Oom.Holds false q414) =>
     q1638 q1639 q1640 q1641 q1642 q1643 q1644 q1645 (@Oom.fuse_pos _ _ _ _ q414 q1537 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q1563 q77 _ q1576 q413 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1646 q1649) q1647 :); (Oom.pivot _ _ (fun (q1648 : Oom.Miss false q414) => q1637 q1648) q1651 :)
   let q1655 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q445 q1563)
   have q1670 := Oom.fuse_left _ _ _ _ _ _ q1601 q413 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1671 := Oom.fuse_cancel _ _ _ _ _ _ q1670 q445 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1672 := Oom.fuse_both _ _ _ _ _ _ q1671 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1676 := fun (q1654 : Oom.Miss true q1515 → Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → Oom.Miss true q1386 → Oom.Miss true q1615 → Oom.Miss true q1655 → False) (q1656 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q445 (Oom.dot (Int.ofNat 1) q413 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q445 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
     (q1657 : Oom.Miss true q1515) (q1658 : Oom.Miss true q1381) (q1659 : Oom.Miss true q1382) (q1660 : Oom.Miss true q1383) (q1661 : Oom.Miss true q1384) (q1662 : Oom.Miss true q1386) (q1663 : Oom.Miss true q1615) (q1664 : Oom.Miss true
     (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q413 q1563))) (q1665 : Oom.Miss true q1538) => have q1668 := (fun (q1666 : Oom.Miss true q1655) => q1654 q1657 q1658 q1659 q1660 q1661 q1662 q1663 q1666 :); have q1675 := (fun
     (q1669 : Oom.Holds true q1655) => have q1673 := (Oom.fuse_pos _ _ _ _ _ _ q1672 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1664 q1669 :); (q1656 q1673 (@Oom.fuse_pos _ _ _ _ q1655 q1538
     (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1563 _ q1607 q445 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1665 q1669) :) :);
     (Oom.pivot _ _ q1668 q1675 :)
   have q1689 := Oom.fuse_right _ _ _ _ _ _ q1628 q445 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1690 := Oom.fuse_cancel _ _ _ _ _ _ q1689 q467 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1691 := Oom.fuse_both _ _ _ _ _ _ q1690 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1696 := fun (q1677 : Oom.Miss false q468 → False) (q1678 : Oom.Miss true q1515 → Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → Oom.Miss true q1386 → Oom.Miss true q1615 → Oom.Miss true
     (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q467 q1563)) → False) (q1679 : Oom.Miss true q1515) (q1680 : Oom.Miss true q1381) (q1681 : Oom.Miss true q1382) (q1682 : Oom.Miss true q1383) (q1683 : Oom.Miss true q1384)
     (q1684 : Oom.Miss true q1386) (q1685 : Oom.Miss true q1615) (q1686 : Oom.Miss true q1655) => have q1694 := (fun (q1688 : Oom.Holds false q468) => have q1692 := (Oom.fuse_pos _ _ _ _ _ _ q1691 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1686 q1688 :); (q1678 q1679 q1680 q1681 q1682 q1683 q1684 q1685 q1692 :) :); (Oom.pivot _ _ (fun (q1687 : Oom.Miss false q468) => q1677 q1687) q1694 :)
   let q1698 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q499 q1563)
   have q1711 := Oom.fuse_left _ _ _ _ _ _ q1601 q388 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1712 := Oom.fuse_cancel _ _ _ _ _ _ q1711 q499 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1713 := Oom.fuse_both _ _ _ _ _ _ q1712 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1715 := Oom.fuse_left _ _ _ _ _ _ q1601 q467 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1716 := Oom.fuse_cancel _ _ _ _ _ _ q1715 q499 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1717 := Oom.fuse_both _ _ _ _ _ _ q1716 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1720 := fun (q1697 : Oom.Miss true q1515 → Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → Oom.Miss true q1698 → Oom.Miss true q1386 → False) (q1699 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q499 (Oom.dot (Int.ofNat 1) q388 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q499 (Oom.dot (Int.ofNat 1) q467 Oom.dotZ))) → False)
     (q1700 : Oom.Miss true q1515) (q1701 : Oom.Miss true q1381) (q1702 : Oom.Miss true q1382) (q1703 : Oom.Miss true q1383) (q1704 : Oom.Miss true q1384) (q1705 : Oom.Miss true q1386) (q1706 : Oom.Miss true q1615) (q1707 : Oom.Miss true
     (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q467 q1563))) => have q1709 := (fun (q1708 : Oom.Miss true q1698) => q1697 q1700 q1701 q1702 q1703 q1704 q1708 q1705 :); have q1719 := (fun (q1710 : Oom.Holds true q1698) =>
     have q1714 := (Oom.fuse_pos _ _ _ _ _ _ q1713 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1706 q1710 :); have q1718 := (Oom.fuse_pos _ _ _ _ _ _ q1717 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1707 q1710 :); (q1699 q1714 q1718 :) :); (Oom.pivot _ _ q1709 q1719 :)
   let q1722 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q524 q1385)
   have q1734 := Oom.fuse_left _ _ _ _ _ _ q1600 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1735 := Oom.fuse_left _ _ _ _ _ _ q1734 q499 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1736 := Oom.fuse_cancel _ _ _ _ _ _ q1735 q524 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1737 := Oom.fuse_both _ _ _ _ _ _ q1736 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1741 := fun (q1721 : Oom.Miss true q1515 → Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → Oom.Miss true q1722 → False) (q1723 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q524 (Oom.dot (Int.ofNat 1) q499 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q524 Oom.dotZ)) → False) (q1724 : Oom.Miss true q1515)
     (q1725 : Oom.Miss true q1381) (q1726 : Oom.Miss true q1382) (q1727 : Oom.Miss true q1383) (q1728 : Oom.Miss true q1384) (q1729 : Oom.Miss true q1698) (q1730 : Oom.Miss true q1386) => have q1732 := (fun (q1731 : Oom.Miss true q1722) =>
     q1721 q1724 q1725 q1726 q1727 q1728 q1731 :); have q1740 := (fun (q1733 : Oom.Holds true q1722) => have q1738 := (Oom.fuse_pos _ _ _ _ _ _ q1737 rfl rfl rfl false _ q1729 q1733 :); (q1723 q1738 (@Oom.fuse_pos _ _ _ _ q1722 q1386
     (@Oom.fuse_both _ _ _ _ _ q1385 (@Oom.fuse_cancel _ _ _ _ q1385 q1385 q1600 q524 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1730 q1733) :) :);
     (Oom.pivot _ _ q1732 q1740 :)
   have q1752 := Oom.fuse_right _ _ _ _ _ _ q1627 q524 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1753 := Oom.fuse_cancel _ _ _ _ _ _ q1752 q546 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1754 := Oom.fuse_both _ _ _ _ _ _ q1753 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1758 := fun (q1742 : Oom.Miss false q548 → False) (q1743 : Oom.Miss true q1515 → Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) q546 q1385)) → False) (q1744 : Oom.Miss true q1515) (q1745 : Oom.Miss true q1381) (q1746 : Oom.Miss true q1382) (q1747 : Oom.Miss true q1383) (q1748 : Oom.Miss true q1384) (q1749 : Oom.Miss true q1722) =>
     have q1756 := (fun (q1751 : Oom.Holds false q548) => have q1755 := (Oom.fuse_pos _ _ _ _ _ _ q1754 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1749 q1751 :); (q1743 q1744 q1745 q1746 q1747 q1748 q1755 :) :);
     (Oom.pivot _ _ (fun (q1750 : Oom.Miss false q548) => q1742 q1750) q1756 :)
   let q1760 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q600 q1011)
   have q1771 := Oom.fuse_right _ _ _ _ _ _ q113 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1772 := Oom.fuse_left _ _ _ _ _ _ q1771 q546 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1773 := Oom.fuse_cancel _ _ _ _ _ _ q1772 q600 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1774 := Oom.fuse_both _ _ _ _ _ _ q1773 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1778 := fun (q1759 : Oom.Miss true q1515 → Oom.Miss true q1760 → Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → False) (q1761 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q600 (Oom.dot (Int.ofNat 1) q546 q29))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q600 Oom.dotZ)) → False) (q1762 : Oom.Miss true q1515) (q1763 : Oom.Miss true q1381)
     (q1764 : Oom.Miss true q1382) (q1765 : Oom.Miss true q1383) (q1766 : Oom.Miss true q1384) (q1767 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q546 q1385))) => have q1769 := (fun
     (q1768 : Oom.Miss true q1760) => q1759 q1762 q1768 q1763 q1764 q1765 q1766 :); have q1777 := (fun (q1770 : Oom.Holds true q1760) => have q1775 := (Oom.fuse_pos _ _ _ _ _ _ q1774 rfl rfl rfl false _ q1767 q1770 :); (q1761 q1775
     (@Oom.fuse_pos _ _ _ _ q1760 q1381 (@Oom.fuse_both _ _ _ _ _ q1011 (@Oom.fuse_cancel _ _ _ _ q1011 q1011 q1501 q600 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q1763 q1770) :) :); (Oom.pivot _ _ q1769 q1777 :)
   let q1781 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q620 q1011)
   have q1790 := Oom.fuse_right _ _ _ _ _ _ q1526 q600 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1791 := Oom.fuse_cancel _ _ _ _ _ _ q1790 q620 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1792 := Oom.fuse_both _ _ _ _ _ _ q1791 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1796 := fun (q1779 : Oom.Miss false q622 → False) (q1780 : Oom.Miss true q1515 → Oom.Miss true q1781 → Oom.Miss true q1381 → Oom.Miss true q1382 → Oom.Miss true q1383 → Oom.Miss true q1384 → False) (q1782 : Oom.Miss true q1515)
     (q1783 : Oom.Miss true q1760) (q1784 : Oom.Miss true q1381) (q1785 : Oom.Miss true q1382) (q1786 : Oom.Miss true q1383) (q1787 : Oom.Miss true q1384) => have q1794 := (fun (q1789 : Oom.Holds false q622) =>
     have q1793 := (Oom.fuse_pos _ _ _ _ _ _ q1792 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1783 q1789 :); (q1780 q1782 q1793 q1784 q1785 q1786 q1787 :) :);
     (Oom.pivot _ _ (fun (q1788 : Oom.Miss false q622) => q1779 q1788) q1794 :)
   let q1799 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q673 q1433)
   let q1800 := Oom.dot (Int.ofNat 1) q673 q1011
   let q1801 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q673 (Oom.dot (Int.negSucc 0) q1010 (Oom.dot (Int.ofNat 1) q129 Oom.dotZ)))
   have q1810 := Oom.fuse_right _ _ _ _ _ _ q39 q49 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1811 := Oom.fuse_left _ _ _ _ _ _ q1810 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1812 := Oom.fuse_left _ _ _ _ _ _ q1811 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1813 := Oom.fuse_cancel _ _ _ _ _ _ q1812 q673 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1814 := Oom.fuse_both _ _ _ _ _ _ q1813 Oom.dotU (Int.ofNat 3) (Int.ofNat 1000016) (Int.ofNat 1000019) rfl
   have q1816 := Oom.fuse_left _ _ _ _ _ _ q1810 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1817 := Oom.fuse_cancel _ _ _ _ _ _ q1816 q673 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1818 := Oom.fuse_both _ _ _ _ _ _ q1817 Oom.dotU (Int.ofNat 5) (Int.ofNat 1000016) (Int.ofNat 1000021) (@Eq.refl ℤ (Int.ofNat 1000021))
   have q1820 := Oom.fuse_left _ _ _ _ _ _ q1810 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1821 := Oom.fuse_left _ _ _ _ _ _ q1820 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1822 := Oom.fuse_cancel _ _ _ _ _ _ q1821 q673 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1823 := Oom.fuse_both _ _ _ _ _ _ q1822 Oom.dotU (Int.ofNat 4) (Int.ofNat 1000016) (Int.ofNat 1000020) (@Eq.refl ℤ (Int.ofNat 1000020))
   have q1827 := fun (q1797 : Oom.Miss false q675 → False) (q1798 : Oom.Miss true q1515 → Oom.Miss true q1781 → Oom.Miss true q1381 → Oom.Miss true q1799 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q1800) → Oom.Miss true q1801 → False)
     (q1802 : Oom.Miss true q1515) (q1803 : Oom.Miss true q1781) (q1804 : Oom.Miss true q1381) (q1805 : Oom.Miss true q1382) (q1806 : Oom.Miss true q1383) (q1807 : Oom.Miss true q1384) => have q1825 := (fun (q1809 : Oom.Holds false q675) =>
     have q1815 := (Oom.fuse_pos _ _ _ _ _ _ q1814 rfl rfl rfl true _ q1805 q1809 :); have q1819 := (Oom.fuse_pos _ _ _ _ _ _ q1818 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1806 q1809 :);
     have q1824 := (Oom.fuse_pos _ _ _ _ _ _ q1823 rfl rfl rfl true _ q1807 q1809 :); (q1798 q1802 q1803 q1804 q1815 q1819 q1824 :) :); (Oom.pivot _ _ (fun (q1808 : Oom.Miss false q675) => q1797 q1808) q1825 :)
   have q1839 := Oom.fuse_left _ _ _ _ _ _ q1526 q673 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1840 := Oom.fuse_cancel _ _ _ _ _ _ q1839 (Oom.L (1 + width Prop)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1841 := Oom.fuse_both _ _ _ _ _ _ q1840 Oom.dotU (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 5) rfl
   have q1844 := fun (q1828 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + width Prop)) Oom.dotZ)) → False)
     (q1829 : Oom.Miss true q1515 → Oom.Miss true q1781 → Oom.Miss true q1381 → Oom.Miss true q1799 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (1 + width Prop)) q1800)) → Oom.Miss true q1801 → False)
     (q1830 : Oom.Miss true q1515) (q1831 : Oom.Miss true q1781) (q1832 : Oom.Miss true q1381) (q1833 : Oom.Miss true q1799) (q1834 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q1800)) (q1835 : Oom.Miss true q1801) => have q1837 := (fun
     (q1836 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + width Prop)) Oom.dotZ))) => q1828 q1836 :); have q1843 := (fun (q1838 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (1 + width Prop)) Oom.dotZ))) => have q1842 := (Oom.fuse_pos _ _ _ _ _ _ q1841 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1834 q1838 :);
     (q1829 q1830 q1831 q1832 q1833 q1842 q1835 :) :); (Oom.pivot _ _ q1837 q1843 :)
   let q1846 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q834 q1800)
   have q1857 := Oom.fuse_right _ _ _ _ _ _ q1501 q673 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1858 := Oom.fuse_left _ _ _ _ _ _ q1857 (Oom.L (1 + width Prop)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1859 := Oom.fuse_cancel _ _ _ _ _ _ q1858 q834 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1860 := Oom.fuse_both _ _ _ _ _ _ q1859 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1862 := Oom.fuse_left _ _ _ _ _ _ q39 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1863 := Oom.fuse_right _ _ _ _ _ _ q1862 q1010 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1864 := Oom.fuse_right _ _ _ _ _ _ q1863 q673 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1865 := Oom.fuse_cancel _ _ _ _ _ _ q1864 q834 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1866 := Oom.fuse_both _ _ _ _ _ _ q1865 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) rfl
   have q1869 := fun (q1845 : Oom.Miss true q1515 → Oom.Miss true q1781 → Oom.Miss true q1381 → Oom.Miss true q1846 → Oom.Miss true q1799 → False) (q1847 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q834
     (Oom.dot (Int.ofNat 1) (Oom.L (1 + width Prop)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q834 (Oom.dot (Int.ofNat 1) q129 Oom.dotZ))) → False) (q1848 : Oom.Miss true q1515)
     (q1849 : Oom.Miss true q1781) (q1850 : Oom.Miss true q1381) (q1851 : Oom.Miss true q1799) (q1852 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (1 + width Prop)) q1800))) (q1853 : Oom.Miss true q1801) =>
     have q1855 := (fun (q1854 : Oom.Miss true q1846) => q1845 q1848 q1849 q1850 q1854 q1851 :); have q1868 := (fun (q1856 : Oom.Holds true q1846) => have q1861 := (Oom.fuse_pos _ _ _ _ _ _ q1860 rfl rfl rfl false _ q1852 q1856 :);
     have q1867 := (Oom.fuse_pos _ _ _ _ _ _ q1866 rfl rfl rfl false _ q1853 q1856 :); (q1847 q1861 q1867 :) :); (Oom.pivot _ _ q1855 q1868 :)
   let q1871 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q860 q1800)
   have q1881 := Oom.fuse_left _ _ _ _ _ _ q1857 q834 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1882 := Oom.fuse_cancel _ _ _ _ _ _ q1881 q860 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1883 := Oom.fuse_both _ _ _ _ _ _ q1882 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1885 := Oom.fuse_right _ _ _ _ _ _ q1479 q673 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1886 := Oom.fuse_cancel _ _ _ _ _ _ q1885 q860 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1887 := Oom.fuse_both _ _ _ _ _ _ q1886 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1890 := fun (q1870 : Oom.Miss true q1515 → Oom.Miss true q1781 → Oom.Miss true q1871 → Oom.Miss true q1381 → False) (q1872 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q860 (Oom.dot
     (Int.ofNat 1) q834 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q860 q77)) → False) (q1873 : Oom.Miss true q1515) (q1874 : Oom.Miss true q1781) (q1875 : Oom.Miss true q1381)
     (q1876 : Oom.Miss true q1846) (q1877 : Oom.Miss true q1799) => have q1879 := (fun (q1878 : Oom.Miss true q1871) => q1870 q1873 q1874 q1878 q1875 :); have q1889 := (fun (q1880 : Oom.Holds true q1871) =>
     have q1884 := (Oom.fuse_pos _ _ _ _ _ _ q1883 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1876 q1880 :); have q1888 := (Oom.fuse_pos _ _ _ _ _ _ q1887 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1877 q1880 :); (q1872 q1884 q1888 :) :); (Oom.pivot _ _ q1879 q1889 :)
   let q1892 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q882 q1011)
   have q1901 := Oom.fuse_left _ _ _ _ _ _ q1501 q673 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1902 := Oom.fuse_left _ _ _ _ _ _ q1901 q860 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1903 := Oom.fuse_cancel _ _ _ _ _ _ q1902 q882 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1904 := Oom.fuse_both _ _ _ _ _ _ q1903 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1908 := fun (q1891 : Oom.Miss true q1515 → Oom.Miss true q1781 → Oom.Miss true q1892 → False) (q1893 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q882 (Oom.dot (Int.ofNat 1) q860 (Oom.dot
     (Int.ofNat 1) q673 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q882 Oom.dotZ)) → False) (q1894 : Oom.Miss true q1515) (q1895 : Oom.Miss true q1781) (q1896 : Oom.Miss true q1871)
     (q1897 : Oom.Miss true q1381) => have q1899 := (fun (q1898 : Oom.Miss true q1892) => q1891 q1894 q1895 q1898 :); have q1907 := (fun (q1900 : Oom.Holds true q1892) =>
     have q1905 := (Oom.fuse_pos _ _ _ _ _ _ q1904 rfl rfl rfl false _ q1896 q1900 :); (q1893 q1905 (@Oom.fuse_pos _ _ _ _ q1892 q1381 (@Oom.fuse_both _ _ _ _ _ q1011 (@Oom.fuse_cancel _ _ _ _ q1011 q1011 q1501 q882 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1897 q1900) :) :); (Oom.pivot _ _ q1899 q1907 :)
   have q1916 := Oom.fuse_right _ _ _ _ _ _ q1526 q882 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1917 := Oom.fuse_cancel _ _ _ _ _ _ q1916 (Oom.L q9) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1918 := Oom.fuse_both _ _ _ _ _ _ q1917 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1922 := fun (q1909 : Oom.Miss false q901 → False) (q1910 : Oom.Miss true q1515 → Oom.Miss true q1781 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q9) q1011)) → False) (q1911 : Oom.Miss true q1515)
     (q1912 : Oom.Miss true q1781) (q1913 : Oom.Miss true q1892) => have q1920 := (fun (q1915 : Oom.Holds false q901) => have q1919 := (Oom.fuse_pos _ _ _ _ _ _ q1918 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1913 q1915 :); (q1910 q1911 q1912 q1919 :) :); (Oom.pivot _ _ (fun (q1914 : Oom.Miss false q901) => q1909 q1914) q1920 :)
   let q1924 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q916 q1011)
   have q1932 := Oom.fuse_left _ _ _ _ _ _ q1501 q620 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1933 := Oom.fuse_cancel _ _ _ _ _ _ q1932 q916 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1934 := Oom.fuse_both _ _ _ _ _ _ q1933 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1936 := Oom.fuse_left _ _ _ _ _ _ q1501 (Oom.L q9) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1937 := Oom.fuse_cancel _ _ _ _ _ _ q1936 q916 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1938 := Oom.fuse_both _ _ _ _ _ _ q1937 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1941 := fun (q1923 : Oom.Miss true q1515 → Oom.Miss true q1924 → False) (q1925 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q916 (Oom.dot (Int.ofNat 1) q620 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q916 (Oom.dot (Int.ofNat 1) (Oom.L q9) Oom.dotZ))) → False) (q1926 : Oom.Miss true q1515) (q1927 : Oom.Miss true q1781) (q1928 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L q9) q1011))) => have q1930 := (fun (q1929 : Oom.Miss true q1924) => q1923 q1926 q1929 :); have q1940 := (fun (q1931 : Oom.Holds true q1924) => have q1935 := (Oom.fuse_pos _ _ _ _ _ _ q1934 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1927 q1931 :); have q1939 := (Oom.fuse_pos _ _ _ _ _ _ q1938 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1928 q1931 :); (q1925 q1935 q1939 :) :);
     (Oom.pivot _ _ q1930 q1940 :)
   have q1948 := Oom.fuse_right _ _ _ _ _ _ q1526 q916 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1949 := Oom.fuse_cancel _ _ _ _ _ _ q1948 q936 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1950 := Oom.fuse_both _ _ _ _ _ _ q1949 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1954 := fun (q1942 : Oom.Miss false q937 → False) (q1943 : Oom.Miss true q1515 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q936 q1011)) → False) (q1944 : Oom.Miss true q1515)
     (q1945 : Oom.Miss true q1924) => have q1952 := (fun (q1947 : Oom.Holds false q937) => have q1951 := (Oom.fuse_pos _ _ _ _ _ _ q1950 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1945 q1947 :);
     (q1943 q1944 q1951 :) :); (Oom.pivot _ _ (fun (q1946 : Oom.Miss false q937) => q1942 q1946) q1952 :)
   have q1961 := Oom.fuse_left _ _ _ _ _ _ q1501 q271 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1962 := Oom.fuse_cancel _ _ _ _ _ _ q1961 q991 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1963 := Oom.fuse_both _ _ _ _ _ _ q1962 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1965 := Oom.fuse_left _ _ _ _ _ _ q1501 q936 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1966 := Oom.fuse_cancel _ _ _ _ _ _ q1965 q991 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1967 := Oom.fuse_both _ _ _ _ _ _ q1966 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1971 := fun (q1955 : Oom.Miss true q1012 → False) (q1956 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q991 (Oom.dot (Int.ofNat 1) q271 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q991 (Oom.dot (Int.ofNat 1) q936 Oom.dotZ))) → False) (q1957 : Oom.Miss true q1515) (q1958 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q936 q1011))) => have q1969 := (fun
     (q1960 : Oom.Holds true q1012) => have q1964 := (Oom.fuse_pos _ _ _ _ _ _ q1963 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1957 q1960 :); have q1968 := (Oom.fuse_pos _ _ _ _ _ _ q1967 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1958 q1960 :); (q1956 q1964 q1968 :) :); (Oom.pivot _ _ (fun (q1959 : Oom.Miss true q1012) => q1955 q1959) q1969 :)
   let q1989 := Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) q129 q84)
   have q2001 := Oom.fuse_right _ _ _ _ _ _ q39 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2002 := Oom.fuse_cancel _ _ _ _ _ _ q2001 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2003 := Oom.fuse_both _ _ _ _ _ _ q2002 Oom.dotU (Int.negSucc 0) (Int.negSucc 79) (Int.negSucc 80) rfl
   have q2005 := Oom.fuse_right _ _ _ _ _ _ q109 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2006 := Oom.fuse_cancel _ _ _ _ _ _ q2005 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2007 := Oom.fuse_both _ _ _ _ _ _ q2006 Oom.dotU (Int.negSucc 1000098) (Int.negSucc 79) (Int.negSucc 1000178) (@Eq.refl ℤ (Int.negSucc 1000178))
   have q2010 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 161)
   have q2011 := Oom.fuse_cancel _ _ _ _ _ _ q2010 q76 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2012 := Oom.fuse_cancel _ _ _ _ _ _ q2011 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2013 := Oom.fuse_both _ _ _ _ _ _ q2012 Oom.dotU (Int.negSucc 80) (Int.negSucc 79) (Int.negSucc 0) rfl
   have q2015 := Oom.fuse_right _ _ _ _ _ _ q114 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2016 := Oom.fuse_cancel _ _ _ _ _ _ q2015 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2017 := Oom.fuse_both _ _ _ _ _ _ q2016 Oom.dotU (Int.negSucc 1000098) (Int.negSucc 79) (Int.negSucc 1000178) (@Eq.refl ℤ (Int.negSucc 1000178))
   have q2021 := Oom.fuse_cancel _ _ _ _ _ _ q114 q76 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2022 := Oom.fuse_cancel _ _ _ _ _ _ q2021 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2023 := Oom.fuse_both _ _ _ _ _ _ q2022 Oom.dotU (Int.negSucc 1000085) (Int.negSucc 79) (Int.negSucc 1000165) rfl
   have q2025 := Oom.fuse_right _ _ _ _ _ _ q121 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2026 := Oom.fuse_cancel _ _ _ _ _ _ q2025 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2027 := Oom.fuse_both _ _ _ _ _ _ q2026 Oom.dotU (Int.negSucc 1000085) (Int.negSucc 79) (Int.negSucc 1000165) (@Eq.refl ℤ (Int.negSucc 1000165))
   have q2031 := fun (q1988 : Oom.Miss false q83 → Oom.Miss false q85 → Oom.Miss true q86 → Oom.Miss true q1989 → Oom.Miss true q87 → Oom.Miss true q88 → Oom.Miss true q89 → False)
     (q1990 : Oom.Miss false q83 → Oom.Miss false q133 → Oom.Miss true (Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q129 q52)) → Oom.Miss true (Oom.dot (Int.negSucc 80) Oom.dotU (Oom.dot
     (Int.negSucc 0) q129 q77)) → Oom.Miss true (Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q129 q54)) → Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q129 q80)) → Oom.Miss true (Oom.dot
     (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q129 q55)) → False) (q1991 : Oom.Miss false q83) (q1992 : Oom.Miss false q85) (q1993 : Oom.Miss true q86) (q1994 : Oom.Miss true q87) (q1995 : Oom.Miss true q88)
     (q1996 : Oom.Miss true q89) => have q1998 := (fun (q1997 : Oom.Miss true q1989) => q1988 q1991 q1992 q1993 q1997 q1994 q1995 q1996 :); have q2000 := (Oom.weaken true false (Int.negSucc 80) (Int.negSucc 0) q84 rfl q1992 :);
     have q2008 := (Oom.weaken true true (Int.negSucc 1000178) (Int.negSucc 1000098) (Oom.dot (Int.negSucc 0) q76 q52) rfl q1993 :); have q2018 := (Oom.weaken true true (Int.negSucc 1000178) (Int.negSucc 1000098) (Oom.dot
     (Int.negSucc 0) q76 q54) rfl q1994 :); have q2020 := (Oom.weaken true true (Int.negSucc 1000165) (Int.negSucc 1000085) q54 rfl q1995 :); have q2028 := (Oom.weaken true true (Int.negSucc 1000165) (Int.negSucc 1000085) (Oom.dot
     (Int.negSucc 0) q76 q55) rfl q1996 :); have q2030 := (fun (q1999 : Oom.Holds true q1989) => have q2004 := (Oom.fuse_pos _ _ _ _ _ _ q2003 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2000 q1999 :);
     have q2009 := (Oom.fuse_pos _ _ _ _ _ _ q2007 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2008 q1999 :); have q2014 := (Oom.fuse_pos _ _ _ _ _ _ q2013 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q1999 :); have q2019 := (Oom.fuse_pos _ _ _ _ _ _ q2017 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2018 q1999 :); have q2024 := (Oom.fuse_pos _ _ _ _ _ _ q2023 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2020 q1999 :); have q2029 := (Oom.fuse_pos _ _ _ _ _ _ q2027 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2028 q1999 :);
     (q1990 q1991 q2004 q2009 q2014 q2019 q2024 q2029 :) :); (Oom.pivot _ _ q1998 q2030 :)
   let q2034 := Oom.dot (Int.negSucc 0) q76 q674
   let q2035 := Oom.dot (Int.negSucc 0) q76 q29
   have q2047 := Oom.fuse_left _ _ _ _ _ _ q237 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2048 := Oom.fuse_cancel _ _ _ _ _ _ q2047 q1029 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2049 := Oom.fuse_both _ _ _ _ _ _ q2048 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000099) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q2051 := Oom.fuse_cancel _ _ _ _ _ _ q143 q49 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2052 := Oom.fuse_cancel _ _ _ _ _ _ q2051 q1029 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2053 := Oom.fuse_both _ _ _ _ _ _ q2052 Oom.dotU (Int.ofNat 1000019) (Int.negSucc 1000099) (Int.negSucc 0) rfl
   have q2056 := Oom.fuse_left _ _ _ _ _ _ q1073 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2057 := Oom.fuse_cancel _ _ _ _ _ _ q2056 q1029 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2058 := Oom.fuse_both _ _ _ _ _ _ q2057 Oom.dotU (Int.ofNat 1000021) (Int.negSucc 1000099) (Int.negSucc 78) rfl
   have q2060 := Oom.fuse_left _ _ _ _ _ _ q2056 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2061 := Oom.fuse_cancel _ _ _ _ _ _ q2060 q1029 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2062 := Oom.fuse_both _ _ _ _ _ _ q2061 Oom.dotU (Int.ofNat 1000020) (Int.negSucc 1000099) (Int.negSucc 79) (@Eq.refl ℤ (Int.negSucc 79))
   have q2064 := Oom.fuse_left _ _ _ _ _ _ q611 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2065 := Oom.fuse_cancel _ _ _ _ _ _ q2064 q1029 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2066 := Oom.fuse_both _ _ _ _ _ _ q2065 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000099) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q2068 := Oom.fuse_left _ _ _ _ _ _ q1200 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2069 := Oom.fuse_cancel _ _ _ _ _ _ q2068 q1029 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2070 := Oom.fuse_both _ _ _ _ _ _ q2069 Oom.dotU (Int.ofNat 14) (Int.negSucc 1000099) (Int.negSucc 1000085) (@Eq.refl ℤ (Int.negSucc 1000085))
   have q2074 := fun (q2032 : Oom.Miss false q1070 → False) (q2033 : Oom.Miss false q1034 → Oom.Miss false q85 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 q84)) → Oom.Miss true (Oom.dot
     (Int.ofNat 1000019) Oom.dotU q1159) → Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 q2034)) → Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 (Oom.dot
     (Int.ofNat 1) q129 q2034))) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 q2035)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q1214) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1029 (Oom.dot (Int.negSucc 0) q76 q31))) → False) (q2036 : Oom.Miss false q83) (q2037 : Oom.Miss false q85) (q2038 : Oom.Miss true q86) (q2039 : Oom.Miss true q1989) (q2040 : Oom.Miss true q87)
     (q2041 : Oom.Miss true q88) (q2042 : Oom.Miss true q89) => have q2044 := (fun (q2043 : Oom.Miss false q1070) => q2032 q2043 :); have q2055 := (Oom.weaken true false (Int.negSucc 78) (Int.negSucc 0) q84 rfl q2037 :); have q2073 := (fun
     (q2045 : Oom.Holds false q1070) => have q2046 := (Oom.fuse_pos _ _ _ _ _ _ q1097 rfl rfl rfl false _ q2036 q2045 :); have q2050 := (Oom.fuse_pos _ _ _ _ _ _ q2049 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2038 q2045 :); have q2054 := (Oom.fuse_pos _ _ _ _ _ _ q2053 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2045 :);
     have q2059 := (Oom.fuse_pos _ _ _ _ _ _ q2058 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2055 q2045 :); have q2063 := (Oom.fuse_pos _ _ _ _ _ _ q2062 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2039 q2045 :); have q2067 := (Oom.fuse_pos _ _ _ _ _ _ q2066 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2040 q2045 :); have q2071 := (Oom.fuse_pos _ _ _ _ _ _ q2070
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2042 q2045 :); (q2033 q2046 q2037 q2050 q2054 q2059 q2063 q2067 (@Oom.fuse_pos _ _ _ _ q1070 q88 (@Oom.fuse_both _ _ _ q1214 _ q54
     (@Oom.fuse_cancel _ _ _ q29 q52 q54 q611 q1029 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1000085))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2041 q2045) q2071 :) :);
     (Oom.pivot _ _ q2044 q2073 :)
   let q2076 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1028 q84)
   have q2090 := Oom.fuse_cancel _ _ _ _ _ _ q2001 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2091 := Oom.fuse_both _ _ _ _ _ _ q2090 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2093 := Oom.fuse_left _ _ _ _ _ _ q2001 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2094 := Oom.fuse_cancel _ _ _ _ _ _ q2093 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2095 := Oom.fuse_both _ _ _ _ _ _ q2094 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2097 := Oom.fuse_cancel _ _ _ _ _ _ q1043 q76 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2098 := Oom.fuse_left _ _ _ _ _ _ q2097 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2099 := Oom.fuse_cancel _ _ _ _ _ _ q2098 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2100 := Oom.fuse_both _ _ _ _ _ _ q2099 Oom.dotU (Int.ofNat 1000019) (Int.ofNat 0) (Int.ofNat 1000019) rfl
   have q2102 := Oom.fuse_right _ _ _ _ _ _ q1043 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2103 := Oom.fuse_left _ _ _ _ _ _ q2102 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2104 := Oom.fuse_cancel _ _ _ _ _ _ q2103 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2105 := Oom.fuse_both _ _ _ _ _ _ q2104 Oom.dotU (Int.ofNat 1000021) (Int.ofNat 0) (Int.ofNat 1000021) (@Eq.refl ℤ (Int.ofNat 1000021))
   have q2107 := Oom.fuse_left _ _ _ _ _ _ q2102 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2108 := Oom.fuse_left _ _ _ _ _ _ q2107 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2109 := Oom.fuse_cancel _ _ _ _ _ _ q2108 q1028 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2110 := Oom.fuse_both _ _ _ _ _ _ q2109 Oom.dotU (Int.ofNat 1000020) (Int.ofNat 0) (Int.ofNat 1000020) (@Eq.refl ℤ (Int.ofNat 1000020))
   have q2112 := Oom.fuse_right _ _ _ _ _ _ q113 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2113 := Oom.fuse_left _ _ _ _ _ _ q2112 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2114 := Oom.fuse_cancel _ _ _ _ _ _ q2113 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2115 := Oom.fuse_both _ _ _ _ _ _ q2114 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2117 := Oom.fuse_cancel _ _ _ _ _ _ q113 q76 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2118 := Oom.fuse_left _ _ _ _ _ _ q2117 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2119 := Oom.fuse_cancel _ _ _ _ _ _ q2118 q1028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2120 := Oom.fuse_both _ _ _ _ _ _ q2119 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q2122 := Oom.fuse_right _ _ _ _ _ _ q120 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2123 := Oom.fuse_left _ _ _ _ _ _ q2122 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2124 := Oom.fuse_cancel _ _ _ _ _ _ q2123 q1028 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2125 := Oom.fuse_both _ _ _ _ _ _ q2124 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q2129 := fun (q2075 : Oom.Miss false q2076 → False) (q2077 : Oom.Miss false q1034 → Oom.Miss false q1036 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1031) → Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1028 q1211)) → Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1028 q1159)) → Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1028 q1213)) → Oom.Miss true
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1028 q1214)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1028 q1215)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1028 q1216)) → False) (q2078 : Oom.Miss false q1034) (q2079 : Oom.Miss false q85) (q2080 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 q84))) (q2081 : Oom.Miss true (Oom.dot
     (Int.ofNat 1000019) Oom.dotU q1159)) (q2082 : Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 q2034))) (q2083 : Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1029
     (Oom.dot (Int.ofNat 1) q129 q2034)))) (q2084 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 q2035))) (q2085 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q1214)) (q2086 : Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 (Oom.dot (Int.negSucc 0) q76 q31)))) => have q2088 := (fun (q2087 : Oom.Miss false q2076) => q2075 q2087 :); have q2128 := (fun (q2089 : Oom.Holds false q2076) =>
     have q2092 := (Oom.fuse_pos _ _ _ _ _ _ q2091 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2079 q2089 :); have q2096 := (Oom.fuse_pos _ _ _ _ _ _ q2095 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2080 q2089 :); have q2101 := (Oom.fuse_pos _ _ _ _ _ _ q2100 rfl rfl rfl true _ q2081 q2089 :); have q2106 := (Oom.fuse_pos _ _ _ _ _ _ q2105 rfl rfl rfl true _ q2082 q2089 :);
     have q2111 := (Oom.fuse_pos _ _ _ _ _ _ q2110 rfl rfl rfl true _ q2083 q2089 :); have q2116 := (Oom.fuse_pos _ _ _ _ _ _ q2115 rfl rfl rfl true _ q2084 q2089 :);
     have q2121 := (Oom.fuse_pos _ _ _ _ _ _ q2120 rfl rfl rfl true _ q2085 q2089 :); have q2126 := (Oom.fuse_pos _ _ _ _ _ _ q2125 rfl rfl rfl true _ q2086 q2089 :); (q2077 q2078 q2092 q2096 q2101 q2106 q2111 q2116 q2121 q2126 :) :);
     (Oom.pivot _ _ q2088 q2128 :)
   have q2130 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q1021))
   let q2135 := Oom.dot (Int.ofNat 0) Oom.dotU q674
   have q2142 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000099)
   have q2143 := Oom.fuse_cancel _ _ _ _ _ _ q2142 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2144 := Oom.fuse_both _ _ _ _ _ _ q2143 Oom.dotU (Int.negSucc 1000098) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2146 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
   have q2147 := Oom.fuse_left _ _ _ _ _ _ q2146 q26 (Int.ofNat 2) (Int.ofNat 1) rfl
   have q2148 := Oom.fuse_cancel _ _ _ _ _ _ q2147 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2149 := Oom.fuse_both _ _ _ _ _ _ q2148 Oom.dotU (Int.negSucc 1000085) (Int.ofNat 0) (Int.negSucc 500042) rfl
   have q2152 := Oom.fuse_cancel _ _ _ _ _ _ q113 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2153 := Oom.fuse_both _ _ _ _ _ _ q2152 Oom.dotU (Int.negSucc 1000098) (Int.ofNat 0) (Int.negSucc 1000098) rfl
   have q2156 := Oom.fuse_cancel _ _ _ _ _ _ q120 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2157 := Oom.fuse_both _ _ _ _ _ _ q2156 Oom.dotU (Int.negSucc 1000085) (Int.ofNat 0) (Int.negSucc 1000085) rfl
   have q2160 := fun (q2134 : Oom.Miss false q2135 → False) (q2136 : Oom.Miss true q53 → Oom.Miss true q30 → Oom.Miss true q79 → Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q49 (Oom.dot
     (Int.ofNat 2) q26 Oom.dotZ))) → Oom.Miss true q56 → False) (q2137 : Oom.Miss true q30) (q2138 : Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU q31)) => have q2140 := (fun (q2139 : Oom.Miss false q2135) => q2134 q2139 :);
     have q2150 := (Oom.weaken true true (Int.negSucc 500042) (Int.negSucc 80) q29 rfl q2137 :); have q2154 := (Oom.weaken true true (Int.negSucc 1000098) (Int.negSucc 80) q29 rfl q2137 :); have q2159 := (fun
     (q2141 : Oom.Holds false q2135) => have q2145 := (Oom.fuse_pos _ _ _ _ _ _ q2144 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2141 :); have q2151 := (Oom.fuse_pos _ _ _ _ _ _ q2149 rfl rfl rfl true _ q2150 q2141 :);
     have q2155 := (Oom.fuse_pos _ _ _ _ _ _ q2153 rfl rfl rfl true _ q2154 q2141 :); have q2158 := (Oom.fuse_pos _ _ _ _ _ _ q2157 rfl rfl rfl true _ q2138 q2141 :); (q2136 q2145 q2137 q2155 q2151 q2158 :) :); (Oom.pivot _ _ q2140 q2159 :)
   let q2162 := Oom.dot (Int.ofNat 0) Oom.dotU q2035
   have q2172 := Oom.fuse_cancel _ _ _ _ _ _ q193 q76 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2173 := Oom.fuse_both _ _ _ _ _ _ q2172 Oom.dotU (Int.negSucc 80) (Int.ofNat 0) (Int.negSucc 80) rfl
   have q2175 := Oom.fuse_both _ _ _ _ _ _ q39 q26 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q2176 := Oom.fuse_left _ _ _ _ _ _ q2175 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2177 := Oom.fuse_cancel _ _ _ _ _ _ q2176 q76 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2178 := Oom.fuse_both _ _ _ _ _ _ q2177 Oom.dotU (Int.negSucc 1000085) (Int.ofNat 0) (Int.negSucc 1000085) (@Eq.refl ℤ (Int.negSucc 1000085))
   have q2181 := fun (q2161 : Oom.Miss false q2162 → False) (q2163 : Oom.Miss true q53 → Oom.Miss true q78 → Oom.Miss true q79 → Oom.Miss true q81 → Oom.Miss true q56 → False) (q2164 : Oom.Miss true q53) (q2165 : Oom.Miss true q30)
     (q2166 : Oom.Miss true q79) (q2167 : Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q49 (Oom.dot (Int.ofNat 2) q26 Oom.dotZ)))) (q2168 : Oom.Miss true q56) => have q2170 := (fun
     (q2169 : Oom.Miss false q2162) => q2161 q2169 :); have q2180 := (fun (q2171 : Oom.Holds false q2162) => have q2174 := (Oom.fuse_pos _ _ _ _ _ _ q2173 rfl rfl rfl true _ q2165 q2171 :);
     have q2179 := (Oom.fuse_pos _ _ _ _ _ _ q2178 rfl rfl rfl true _ q2167 q2171 :); (q2163 q2164 q2174 q2166 q2179 q2168 :) :); (Oom.pivot _ _ q2170 q2180 :)
   have q2184 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   have q2185 := fun (q1 : Nat.lt (compactCost I α) q13) => have q1014 := (fun (q1009 : Oom.Miss true q1012) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1010 q991 _ q1011 rfl) q1009) :);
     have q1122 := (Oom.combine _ _ _ q1008 (Oom.FM.Forward.lift1 _ _ q1014 q1120) q1121 :); have q1124 := (Oom.combine _ _ _ q934 (Oom.combine _ _ _ q949 q989 q1122) q1123 :); have q1125 := (Oom.combine _ _ _ q914 (@Oom.Laws.L_leRow q9 _
     (@Oom.eq_le q9 _ rfl)) q1124 :); have q1130 := (Oom.combine _ _ _ q880 (Oom.combine _ _ _ q899 q1125 q1129) (And.left (@Oom.Laws.L_add_up _ q2 q859 rfl)) :); have q1132 := (Oom.combine _ _ _ q814 q832 (Oom.combine _ _ _ q857 q1130
     (And.left q1131)) :); have q1133 := (Oom.combine _ _ _ q638 q670 (Oom.combine _ _ _ q703 q797 q1132) :); have q1138 := (Oom.combine _ _ _ q563 q598 (Oom.combine _ _ _ q618 q1133 q1137) :); have q1143 := (Oom.combine _ _ _ q521
     (Oom.combine _ _ _ q543 q1138 q1142) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q498)) :); have q1145 := (Oom.combine _ _ _ q465 (Oom.combine _ _ _ q485 q496 q1143) q1144 :); have q1146 := (Oom.combine _ _ _ q409 (@Oom.Laws.L_leRow _ _
     (@Oom.C.add _ _)) (Oom.combine _ _ _ q429 q443 q1145) :); have q1148 := (Oom.combine _ _ _ q337 q358 (Oom.combine _ _ _ q386 q1146 q1147) :); have q1149 := (Oom.combine _ _ _ q290 q296 (Oom.combine _ _ _ q313 q314 q1148) :);
     have q1155 := (Oom.combine _ _ _ q244 (Oom.combine _ _ _ q269 q1149 q1153) q1154 :); have q1972 := (Oom.combine _ _ _ q1954 q989 (Oom.combine _ _ _ q1971 q1014 q1121) :); have q1973 := (Oom.combine _ _ _ q1922 (@Oom.Laws.L_leRow q9 _
     (@Oom.eq_le q9 _ rfl)) (Oom.combine _ _ _ q1941 q1972 q1123) :); have q1974 := (Oom.combine _ _ _ q1890 (Oom.combine _ _ _ q1908 q1973 q1129) (And.left (@Oom.Laws.L_add_up _ q2 q859 rfl)) :); have q1975 := (Oom.combine _ _ _ q1844 q832
     (Oom.combine _ _ _ q1869 q1974 (And.left q1131)) :); have q1976 := (Oom.combine _ _ _ q1796 q670 (Oom.combine _ _ _ q1827 q797 q1975) :); have q1977 := (Oom.combine _ _ _ q1758 q598 (Oom.combine _ _ _ q1778 q1976 q1137) :);
     have q1978 := (Oom.combine _ _ _ q1720 (Oom.combine _ _ _ q1741 q1977 q1142) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q498)) :); have q1979 := (Oom.combine _ _ _ q1676 (Oom.combine _ _ _ q1696 q496 q1978) q1144 :);
     have q1980 := (Oom.combine _ _ _ q1636 (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) (Oom.combine _ _ _ q1653 q443 q1979) :); have q1981 := (Oom.combine _ _ _ q1583 q358 (Oom.combine _ _ _ q1612 q1980 q1147) :);
     have q1982 := (Oom.combine _ _ _ q1534 q296 (Oom.combine _ _ _ q1560 q314 q1981) :); have q1983 := (Oom.combine _ _ _ q1485 (Oom.combine _ _ _ q1512 q1982 q1153) q1154 :); have q1984 := (Oom.combine _ _ _ q1428 q1026
     (Oom.combine _ _ _ q1457 q216 q1983) :); have q1985 := (Oom.combine _ _ _ q1327 q1077 (Oom.combine _ _ _ q1378 q1038 q1984) :); have q1986 := (Oom.combine _ _ _ q1207 q1072 (Oom.combine _ _ _ q1271 (And.right q1078) q1985) :);
     have q1987 := (Oom.combine _ _ _ q170 (Oom.combine _ _ _ q201 q216 q1155) q1986 :); have q2131 := (Oom.combine _ _ _ q2129 q2130 (Oom.combine _ _ _ q1378 q1038 q1984) :); have q2132 := (Oom.combine _ _ _ q2031
     (Oom.combine _ _ _ q2074 q1072 q2131) q1986 :); have q2133 := (Oom.combine _ _ _ q73 (And.right q74) (Oom.combine _ _ _ q127 q1987 q2132) :); have q2182 := (Oom.combine _ _ _ q2181 (Oom.Laws.L_leRow _ _ (Oom.C.self
     (Nat.card I))) q1987 :); have q2183 := (Oom.combine _ _ _ q47 q2133 (Oom.combine _ _ _ q2160 q791 q2182) :); (Oom.combine _ _ _ q24 q2183 q2184 :)
   exact Nat.le_of_not_gt q2185)

set_option maxHeartbeats 4000000 in
lemma unpack_gates :
    Gates (fun p : (I → Prop) × (Fin (Nat.card I) → α) => unpack p.1 p.2)
      (compactCost I α) := by
  let := Bus.finite α
  change Gates (fun p : (I → Prop) × (Fin (Nat.card I) → α) =>
    let n := pop p.1
    gatherColor p.1 (fun i => (Finite.equivFin I i).val < n)
      (fun i => p.2 (Finite.equivFin I i))) _
  (suffices q0 : (let n : (I → Prop) × (Fin (Nat.card I) → α) → ℕ := fun (s : (I → Prop) × (Fin (Nat.card I) → α)) => pop s.1; OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 4096) * Nat.card I * (OfNat.ofNat (nat_lit 1) + Nat.clog
     (OfNat.ofNat (nat_lit 2)) (Nat.card I)) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (I → Prop) × (Fin (Nat.card I) → α)) =>
     (DFunLike.coe (Finite.equivFin I) i).val) (span fun (s : (I → Prop) × (Fin (Nat.card I) → α)) => n s)) + tally fun (i : I) => OfNat.ofNat (nat_lit 0)) + pairCost I Prop α)) ≤ compactCost I α from (by
      rename_i qi1 qi2 qi3 qi4
      set_option backward.isDefEq.respectTransparency false in
      have q3 := @Pi.finite _ _ qi1 (fun (q2 : I) => Prop.instFinite)
      have q4 := @Finite.of_fintype (Fin (Nat.card I)) (Fin.fintype (Nat.card I))
      have q6 := @Pi.finite _ _ q4 (fun (q5 : Fin (Nat.card I)) => this)
      have q7 := @Cost.last ((I → Prop) × (Fin (Nat.card I) → α)) ℕ instBusNat (Deck.own ((I → Prop) × (Fin (Nat.card I) → α))) (fun s => pop s.1)
      have q10 := fun (q1 : I) => have q8 := (@Cost.const ((I → Prop) × (Fin (Nat.card I) → α)) ℕ instBusNat (Deck.add (Deck.own ((I → Prop) × (Fin (Nat.card I) → α))) fun s => pop s.1) ((DFunLike.coe (Finite.equivFin I) q1).val) :);
        (@Cost.ltNat _ _ _ _ _ _ (@Finite.instProd _ _ q3 q6) q8 q7 :)
      have q12 := @Cost.own ((I → Prop) × (Fin (Nat.card I) → α)) instBusProd
      have q13 := @Cost.weaken _ _ _ ℕ _ instBusNat _ (fun s => s) q12 (fun s => pop s.1)
      have q15 := fun (q11 : I) => Cost.eval (Cost.snd q13) (DFunLike.coe (Finite.equivFin I) q11)
      have q16 := Cost.pair (@Cost.lam _ _ _ qi1 _ _ _ _ q10) (@Cost.lam _ _ _ qi1 _ _ _ _ q15)
      have q17 := @gatherColor_gates _ _ _ qi1 qi2 _ qi4 _ instFinitePinProp
      have q18 := Cost.bind (@Cost.map _ _ _ _ ℕ _ _ _ _ _ (@Cost.fst _ _ _ _ _ _ _ _ (@Cost.own _ _)) (@pop_gates I qi1)) (Cost.map (Cost.pair (Cost.fst q13) q16) q17)
      exact Cost.le q18 q0))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ qi2 _
   let q2 := Nat.clog 2 (Nat.card I)
   let q3 := 4096 * Nat.card I * (1 + q2)
   let q4 := 0 + q3
   let q5 := span fun (s : (I → Prop) × (Fin (Nat.card I) → α)) => pop s.1
   let q6 := tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (I → Prop) × (Fin (Nat.card I) → α)) => (DFunLike.coe (Finite.equivFin I) i).val) q5
   let q7 := q6 + tally fun (i : I) => OfNat.ofNat (nat_lit 0)
   let q8 := 0 + q7
   let q9 := pairCost I Prop α
   let q10 := q8 + q9
   let q11 := q4 + q10
   have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000086)
   have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000085) (Int.negSucc 0) rfl
   have q22 := fun (q12 : Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q13 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → False) => have q15 := (fun (q14 : Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q12 q14 :); have q21 := (fun (q16 : Oom.Holds true (Oom.dot
     (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q20 := (Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q16 :); (q13 q20 :) :); (Oom.pivot _ _ q15 q21 :)
   let q24 := Oom.L (Nat.card I)
   let q25 := Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q24 Oom.dotZ)
   let q27 := Oom.dot (Int.ofNat 1) q24 Oom.dotZ
   let q28 := Oom.dot (Int.negSucc 80) Oom.dotU q27
   let q29 := Oom.dot (Int.ofNat 1) q24 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   have q33 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000180)
   have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.negSucc 80) (Int.negSucc 1000098) (Int.negSucc 0) rfl
   have q37 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q38 := Oom.fuse_left _ _ _ _ _ _ q37 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.negSucc 1000085) (Int.negSucc 1000098) (Int.negSucc 2000184) rfl
   have q45 := fun (q23 : Oom.Miss true q25 → Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q26 : Oom.Miss true q28 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000085) Oom.dotU q29) → False) (q30 : Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q41 := (Oom.weaken true true (Int.negSucc 2000184) (Int.negSucc 1000085)
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q30 :); have q43 := (fun (q32 : Oom.Holds true q25) => have q36 := (Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q32 :);
     have q42 := (Oom.fuse_pos _ _ _ _ _ _ q40 rfl rfl rfl true _ q41 q32 :); (q26 q36 q42 :) :); (Oom.pivot _ _ (fun (q31 : Oom.Miss true q25) => q23 q31 q30) q43 :)
   let q47 := Oom.L (1 + Nat.card I)
   let q48 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q47 (Oom.dot (Int.negSucc 0) q24 Oom.dotZ))
   let q50 := Oom.dot (Int.negSucc 0) q47 Oom.dotZ
   let q51 := Oom.dot (Int.negSucc 1000098) Oom.dotU q50
   let q52 := Oom.dot (Int.negSucc 0) q47 q27
   let q53 := Oom.dot (Int.negSucc 0) q47 q29
   let q54 := Oom.dot (Int.negSucc 1000085) Oom.dotU q53
   have q59 := Oom.fuse_right _ _ _ _ _ _ q37 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.negSucc 1000098) (Int.ofNat 0) (Int.negSucc 1000098) rfl
   have q63 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000005)
   have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.negSucc 1000004) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q71 := fun (q46 : Oom.Miss false q48 → False) (q49 : Oom.Miss true q51 → Oom.Miss true (Oom.dot (Int.negSucc 1000004) Oom.dotU q52) → Oom.Miss true q54 → False) (q55 : Oom.Miss true q25) (q56 : Oom.Miss true (Oom.dot
     (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q69 := (fun (q58 : Oom.Holds false q48) => have q62 := (Oom.fuse_pos _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q55 q58 :); have q67 := (Oom.fuse_pos _ _ _ _ _ _ q66 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q58 :); (q49 q62 q67 (@Oom.fuse_pos _ _ _ q54 q48 _ (@Oom.fuse_both _ _ _ q53 _ _
     (@Oom.fuse_cancel _ _ _ q29 _ _ q39 q47 _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q56 q58) :) :); (Oom.pivot _ _ (fun (q57 : Oom.Miss false q48) => q46 q57) q69 :)
   have q72 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + Nat.card I))
   let q74 := Oom.L q2
   let q75 := Oom.dot (Int.ofNat 1) q74 Oom.dotZ
   let q76 := Oom.dot (Int.negSucc 80) Oom.dotU q75
   let q77 := Oom.dot (Int.negSucc 1000098) Oom.dotU q52
   let q78 := Oom.dot (Int.ofNat 1) q74 q52
   let q79 := Oom.dot (Int.negSucc 1000085) Oom.dotU q78
   let q81 := Oom.dot (Int.negSucc 1000100) Oom.dotU q50
   let q82 := Oom.dot (Int.negSucc 0) q74 Oom.dotZ
   let q83 := Oom.dot (Int.negSucc 0) Oom.dotU q82
   let q84 := Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q74 q50)
   let q85 := Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q74 q52)
   let q86 := Oom.dot (Int.negSucc 1000085) Oom.dotU q52
   let q87 := Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q74 q53)
   have q93 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q94 := Oom.fuse_left _ _ _ _ _ _ q93 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q95 := Oom.fuse_left _ _ _ _ _ _ q94 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.negSucc 1000085) (Int.negSucc 80) (Int.negSucc 1000004) rfl
   have q102 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 82)
   have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.negSucc 0) (Int.negSucc 80) (Int.negSucc 0) rfl
   have q107 := Oom.fuse_left _ _ _ _ _ _ q37 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q108 := Oom.fuse_cancel _ _ _ _ _ _ q107 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.negSucc 1000098) (Int.negSucc 80) (Int.negSucc 1000179) rfl
   have q111 := Oom.fuse_left _ _ _ _ _ _ q37 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q112 := Oom.fuse_left _ _ _ _ _ _ q111 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.negSucc 1000098) (Int.negSucc 80) (Int.negSucc 1000179) rfl
   have q118 := Oom.fuse_left _ _ _ _ _ _ q38 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q119 := Oom.fuse_left _ _ _ _ _ _ q118 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.negSucc 1000085) (Int.negSucc 80) (Int.negSucc 1000166) rfl
   have q125 := fun (q73 : Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q77 → Oom.Miss true q79 → Oom.Miss true q54 → False)
     (q80 : Oom.Miss false q81 → Oom.Miss false q83 → Oom.Miss true q84 → Oom.Miss true q85 → Oom.Miss true q86 → Oom.Miss true q87 → False) (q88 : Oom.Miss true q51) (q89 : Oom.Miss true (Oom.dot (Int.negSucc 1000004) Oom.dotU q52))
     (q90 : Oom.Miss true q54) => have q92 := (Oom.weaken true true (Int.negSucc 1000098) (Int.negSucc 1000004) q52 rfl q89 :); have q99 := (fun (q91 : Oom.Miss true q76) =>
     have q98 := (Oom.fuse_neg _ _ _ _ _ _ q97 rfl rfl rfl true _ q89 q91 :); (q73 q88 q91 q92 q98 q90 :) :); have q101 := (Oom.weaken false true (Int.negSucc 1000100) (Int.negSucc 1000098) q50 rfl q88 :); have q106 := (Oom.weaken true true
     (Int.negSucc 1000179) (Int.negSucc 1000098) q50 rfl q88 :); have q115 := (Oom.weaken true true (Int.negSucc 1000179) (Int.negSucc 1000004) q52 rfl q89 :); have q117 := (Oom.weaken true true (Int.negSucc 1000085)
     (Int.negSucc 1000004) q52 rfl q89 :); have q122 := (Oom.weaken true true (Int.negSucc 1000166) (Int.negSucc 1000085) q53 rfl q90 :); have q124 := (fun (q100 : Oom.Holds true q76) =>
     have q105 := (Oom.fuse_pos _ _ _ _ _ _ q104 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q100 :); have q110 := (Oom.fuse_pos _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q106 q100 :); have q116 := (Oom.fuse_pos _ _ _ _ _ _ q114 rfl rfl rfl true _ q115 q100 :); have q123 := (Oom.fuse_pos _ _ _ _ _ _ q121 rfl rfl rfl true _ q122 q100 :);
     (q80 q101 q105 q110 q116 q117 q123 :) :); (Oom.pivot _ _ q99 q124 :)
   let q127 := Oom.L (width α)
   let q128 := Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) q127 Oom.dotZ)
   let q130 := Oom.dot (Int.negSucc 0) q127 Oom.dotZ
   let q131 := Oom.dot (Int.negSucc 0) Oom.dotU q130
   have q141 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 81)
   have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q127 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.negSucc 0) (Int.negSucc 79) (Int.negSucc 0) rfl
   have q146 := Oom.fuse_left _ _ _ _ _ _ q37 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q127 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.negSucc 80) (Int.negSucc 79) (Int.negSucc 160) rfl
   have q151 := Oom.fuse_left _ _ _ _ _ _ q112 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q152 := Oom.fuse_cancel _ _ _ _ _ _ q151 q127 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.negSucc 1000085) (Int.negSucc 79) (Int.negSucc 1000165) rfl
   have q156 := Oom.fuse_cancel _ _ _ _ _ _ q107 q127 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.negSucc 1000098) (Int.negSucc 79) (Int.negSucc 1000178) rfl
   have q160 := Oom.fuse_cancel _ _ _ _ _ _ q112 q127 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.negSucc 1000098) (Int.negSucc 79) (Int.negSucc 1000178) rfl
   have q164 := Oom.fuse_cancel _ _ _ _ _ _ q119 q127 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.negSucc 1000085) (Int.negSucc 79) (Int.negSucc 1000165) rfl
   have q168 := fun (q126 : Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → Oom.Miss true q77 → Oom.Miss true q79 → Oom.Miss true q54 → False) (q129 : Oom.Miss false q81 → Oom.Miss false q131 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q127 q50)) → Oom.Miss true (Oom.dot (Int.negSucc 80) Oom.dotU (Oom.dot (Int.negSucc 0) q127 q75)) → Oom.Miss true (Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot
     (Int.negSucc 0) q127 q52)) → Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q127 q78)) → Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q127 q53)) → False)
     (q132 : Oom.Miss true q51) (q133 : Oom.Miss true q76) (q134 : Oom.Miss true q77) (q135 : Oom.Miss true q79) (q136 : Oom.Miss true q54) => have q138 := (fun (q137 : Oom.Miss true q128) => q126 q132 q133 q137 q134 q135 q136 :);
     have q140 := (Oom.weaken false true (Int.negSucc 1000100) (Int.negSucc 1000098) q50 rfl q132 :); have q145 := (Oom.weaken true true (Int.negSucc 160) (Int.negSucc 80) q75 rfl q133 :); have q150 := (Oom.weaken true true
     (Int.negSucc 1000165) (Int.negSucc 1000085) q78 rfl q135 :); have q155 := (Oom.weaken true true (Int.negSucc 1000178) (Int.negSucc 1000098) q50 rfl q132 :); have q159 := (Oom.weaken true true (Int.negSucc 1000178)
     (Int.negSucc 1000098) q52 rfl q134 :); have q163 := (Oom.weaken true true (Int.negSucc 1000165) (Int.negSucc 1000085) q53 rfl q136 :); have q167 := (fun (q139 : Oom.Holds true q128) =>
     have q144 := (Oom.fuse_pos _ _ _ _ _ _ q143 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q139 :); have q149 := (Oom.fuse_pos _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q145 q139 :); have q154 := (Oom.fuse_pos _ _ _ _ _ _ q153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q150 q139 :); have q158 := (Oom.fuse_pos _ _ _ _ _ _ q157 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q155 q139 :); have q162 := (Oom.fuse_pos _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q159 q139 :); have q166 := (Oom.fuse_pos _ _ _ _ _ _ q165
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q163 q139 :); (q129 q140 q144 q158 q149 q162 q154 q166 :) :); (Oom.pivot _ _ q138 q167 :)
   let q170 := Oom.L (4096 * Nat.card I)
   let q171 := Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q170 q27)
   let q173 := Oom.dot (Int.negSucc 1000092) Oom.dotU q78
   let q174 := Oom.dot (Int.negSucc 1000092) Oom.dotU q53
   let q175 := Oom.dot (Int.ofNat 1) q74 q50
   have q186 := Oom.fuse_right _ _ _ _ _ _ q38 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q187 := Oom.fuse_left _ _ _ _ _ _ q186 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q188 := Oom.fuse_cancel _ _ _ _ _ _ q187 q170 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q189 := Oom.fuse_both _ _ _ _ _ _ q188 Oom.dotU (Int.negSucc 1000097) (Int.ofNat 12) (Int.negSucc 1000085) (@Eq.refl ℤ (Int.negSucc 1000085))
   have q191 := Oom.fuse_right _ _ _ _ _ _ q37 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q192 := Oom.fuse_left _ _ _ _ _ _ q191 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q193 := Oom.fuse_left _ _ _ _ _ _ q192 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q170 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.negSucc 1000097) (Int.ofNat 12) (Int.negSucc 1000085) rfl
   have q199 := fun (q169 : Oom.Miss false q171 → False) (q172 : Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → Oom.Miss true q77 → Oom.Miss true q173 → Oom.Miss true q174 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q170 (Oom.dot (Int.negSucc 0) q47 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) → Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q170 q175)) → False)
     (q176 : Oom.Miss true q51) (q177 : Oom.Miss true q76) (q178 : Oom.Miss true q128) (q179 : Oom.Miss true q77) (q180 : Oom.Miss true q79) (q181 : Oom.Miss true q54) => have q184 := (Oom.weaken true true (Int.negSucc 1000092)
     (Int.negSucc 1000085) q78 rfl q180 :); have q185 := (Oom.weaken true true (Int.negSucc 1000092) (Int.negSucc 1000085) q53 rfl q181 :); have q197 := (fun (q183 : Oom.Holds false q171) =>
     have q190 := (Oom.fuse_pos _ _ _ _ _ _ q189 rfl rfl rfl true _ q181 q183 :); have q196 := (Oom.fuse_pos _ _ _ _ _ _ q195 rfl rfl rfl true _ q180 q183 :); (q172 q176 q177 q178 q179 q184 q185 q190 q196 :) :);
     (Oom.pivot _ _ (fun (q182 : Oom.Miss false q171) => q169 q182) q197 :)
   have q200 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4096 * Nat.card I))
   have q201 := Oom.fuse_cancel _ _ _ _ _ _ q93 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q202 := Oom.fuse_left _ _ _ _ _ _ q201 (Oom.L 4096) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q170 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
   have q205 := Oom.fuse_neg _ _ _ _ _ _ q204 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q37 _ _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4096 rfl 12 (@Eq.refl Bool true))))
   have q206 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 12)
   have q207 := Oom.fuse_cancel _ _ _ _ _ _ q206 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.negSucc 12) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q209 := Oom.fuse_pos _ _ _ _ _ _ q208 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
   have q210 := Oom.fuse_right _ _ _ _ _ _ q93 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 q170 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.negSucc 0) (Int.ofNat 12) (Int.negSucc 12) rfl
   have q213 := Oom.fuse_neg _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q209
   have q214 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q170 (Oom.dot (Int.ofNat 1) (Oom.L 4096) q27)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q170 Oom.dotZ))) _ (And.left q200) q205 q213
   let q216 := Oom.L (1 + q2)
   let q217 := Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.ofNat 1) q216 (Oom.dot (Int.ofNat 1) q170 q50))
   have q230 := Oom.fuse_right _ _ _ _ _ _ q38 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q231 := Oom.fuse_right _ _ _ _ _ _ q230 q170 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 q216 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000098) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q235 := Oom.fuse_right _ _ _ _ _ _ q37 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q236 := Oom.fuse_left _ _ _ _ _ _ q235 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q237 := Oom.fuse_right _ _ _ _ _ _ q236 q170 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 q216 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000098) (Int.negSucc 1000097) rfl
   have q242 := fun (q215 : Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → Oom.Miss true q77 → Oom.Miss true q173 → Oom.Miss true q174 → Oom.Miss true q217 → False) (q218 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q216 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q216 q75)) → False) (q219 : Oom.Miss true q51) (q220 : Oom.Miss true q76)
     (q221 : Oom.Miss true q128) (q222 : Oom.Miss true q77) (q223 : Oom.Miss true q173) (q224 : Oom.Miss true q174) (q225 : Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q170 (Oom.dot (Int.negSucc 0) q47
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))) (q226 : Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q170 q175))) => have q228 := (fun (q227 : Oom.Miss true q217) =>
     q215 q219 q220 q221 q222 q223 q224 q227 :); have q241 := (fun (q229 : Oom.Holds true q217) => have q234 := (Oom.fuse_pos _ _ _ _ _ _ q233 rfl rfl rfl false _ q225 q229 :);
     have q240 := (Oom.fuse_pos _ _ _ _ _ _ q239 rfl rfl rfl false _ q226 q229 :); (q218 q234 q240 :) :); (Oom.pivot _ _ q228 q241 :)
   let q244 := Oom.L q3
   let q245 := Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.ofNat 1) q244 q50)
   have q257 := Oom.fuse_left _ _ _ _ _ _ q235 q170 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q258 := Oom.fuse_left _ _ _ _ _ _ q257 q216 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 q244 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000098) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q263 := Oom.fuse_cancel _ _ _ _ _ _ q235 q244 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000098) (Int.negSucc 1000099) rfl
   have q267 := fun (q243 : Oom.Miss true q245 → Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → Oom.Miss true q77 → Oom.Miss true q173 → Oom.Miss true q174 → False) (q246 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q244 (Oom.dot (Int.ofNat 1) q216 (Oom.dot (Int.ofNat 1) q170 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q244 Oom.dotZ)) → False) (q247 : Oom.Miss true q51)
     (q248 : Oom.Miss true q76) (q249 : Oom.Miss true q128) (q250 : Oom.Miss true q77) (q251 : Oom.Miss true q173) (q252 : Oom.Miss true q174) (q253 : Oom.Miss true q217) => have q255 := (fun (q254 : Oom.Miss true q245) =>
     q243 q254 q247 q248 q249 q250 q251 q252 :); have q262 := (Oom.weaken true true (Int.negSucc 1000099) (Int.negSucc 1000098) q50 rfl q247 :); have q266 := (fun (q256 : Oom.Holds true q245) =>
     have q261 := (Oom.fuse_pos _ _ _ _ _ _ q260 rfl rfl rfl false _ q253 q256 :); have q265 := (Oom.fuse_pos _ _ _ _ _ _ q264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q262 q256 :); (q246 q261 q265 :) :);
     (Oom.pivot _ _ q255 q266 :)
   let q269 := Oom.L q4
   let q270 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q269 (Oom.dot (Int.ofNat 1) q244 Oom.dotZ))
   let q272 := Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.ofNat 1) q269 q50)
   have q282 := Oom.fuse_right _ _ _ _ _ _ q107 q244 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 q269 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.negSucc 1000098) (Int.ofNat 0) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q288 := fun (q268 : Oom.Miss false q270 → False) (q271 : Oom.Miss true q272 → Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → Oom.Miss true q77 → Oom.Miss true q173 → Oom.Miss true q174 → False)
     (q273 : Oom.Miss true q245) (q274 : Oom.Miss true q51) (q275 : Oom.Miss true q76) (q276 : Oom.Miss true q128) (q277 : Oom.Miss true q77) (q278 : Oom.Miss true q173) (q279 : Oom.Miss true q174) => have q286 := (fun
     (q281 : Oom.Holds false q270) => have q285 := (Oom.fuse_pos _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q273 q281 :); (q271 q285 q274 q275 q276 q277 q278 q279 :) :);
     (Oom.pivot _ _ (fun (q280 : Oom.Miss false q270) => q268 q280) q286 :)
   have q289 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
   have q290 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q292 := Oom.fuse_pos _ _ _ _ _ _ q291 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q293 := Oom.FM.Forward.constImp (Oom.Miss false q270) _ q292
   have q294 := Oom.FM.Forward.lift2 (Oom.Miss false q270) _ _ (And.right q289) (@Oom.FM.Forward.trivialImp _) q293
   let q297 := Oom.dot (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q78)
   let q298 := Oom.dot (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q53)
   have q311 := fun (q295 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q296 : Oom.Miss true q272 → Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → Oom.Miss true q77 → Oom.Miss true q297 → Oom.Miss true q298 → False) (q299 : Oom.Miss true q272) (q300 : Oom.Miss true q51)
     (q301 : Oom.Miss true q76) (q302 : Oom.Miss true q128) (q303 : Oom.Miss true q77) (q304 : Oom.Miss true q173) (q305 : Oom.Miss true q174) => have q307 := (fun (q306 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q295 q306 :); have q310 := (fun (q308 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q296 q299 q300 q301 q302 q303
     (@Oom.fuse_pos _ _ _ q297 _ q173 (@Oom.fuse_both _ _ _ _ _ q78 (@Oom.fuse_cancel _ _ _ q78 _ q78 q151 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q304 q308)
     (@Oom.fuse_pos _ _ _ q298 _ q174 (@Oom.fuse_both _ _ _ _ _ q53 (@Oom.fuse_cancel _ _ _ q53 _ q53 q119 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q305 q308) :);
     (Oom.pivot _ _ q307 q310 :)
   have q312 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 16) 4 (@Eq.refl Bool true)
   let q314 := max q2 (Nat.clog 2 1)
   let q315 := Oom.L q314
   let q316 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q315 q75)
   let q318 := Oom.dot (Int.ofNat 1) (Oom.L 16) q52
   have q328 := Oom.fuse_right _ _ _ _ _ _ q112 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q329 := Oom.fuse_left _ _ _ _ _ _ q328 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q330 := Oom.fuse_cancel _ _ _ _ _ _ q329 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.negSucc 1000096) (Int.ofNat 0) (Int.negSucc 1000096) (@Eq.refl ℤ (Int.negSucc 1000096))
   have q335 := fun (q313 : Oom.Miss false q316 → False) (q317 : Oom.Miss true q272 → Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → Oom.Miss true q77 → Oom.Miss true q297 → Oom.Miss true q298 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) q315 q318)) → False) (q319 : Oom.Miss true q272) (q320 : Oom.Miss true q51) (q321 : Oom.Miss true q76) (q322 : Oom.Miss true q128) (q323 : Oom.Miss true q77)
     (q324 : Oom.Miss true q297) (q325 : Oom.Miss true q298) => have q333 := (fun (q327 : Oom.Holds false q316) => have q332 := (Oom.fuse_pos _ _ _ _ _ _ q331 rfl rfl rfl true _ q324 q327 :);
     (q317 q319 q320 q321 q322 q323 q324 q325 q332 :) :); (Oom.pivot _ _ (fun (q326 : Oom.Miss false q316) => q313 q326) q333 :)
   have q336 := Oom.fuse_right _ _ _ _ _ _ q93 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q337 := Oom.fuse_left _ _ _ _ _ _ q336 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q340 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q341 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q342 := Oom.fuse_cancel _ _ _ _ _ _ q341 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q343 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q344 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q345 := Oom.fuse_pos _ _ _ _ _ _ q344 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q346 := Oom.fuse_neg _ _ _ _ _ _ q343 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q345
   have q347 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q340)) q346
   have q348 := Oom.fuse_left _ _ _ _ _ _ q37 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q349 := Oom.fuse_cancel _ _ _ _ _ _ q348 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q351 := Oom.fuse_cancel _ _ _ _ _ _ q37 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q353 := Oom.fuse_pos _ _ _ _ _ _ q352 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base q2))
   have q354 := Oom.fuse_pos _ _ _ _ _ _ q350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q353 (Oom.FM.Forward.toHolds _ _ q347)
   have q355 := Oom.fuse_neg _ _ _ _ _ _ q339 rfl rfl rfl false false q354
   have q356 := Oom.FM.Forward.lift2 (Oom.Miss false q316) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q315 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _
     (@Eq.refl ℕ q314)) (@Oom.FM.Forward.trivialImp _) q355
   let q358 := Oom.L (q314 + 1)
   let q359 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q358 q318)
   have q372 := Oom.fuse_right _ _ _ _ _ _ q191 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q373 := Oom.fuse_right _ _ _ _ _ _ q372 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q374 := Oom.fuse_left _ _ _ _ _ _ q373 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 q358 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000097) (Int.negSucc 1000096) rfl
   have q378 := Oom.fuse_right _ _ _ _ _ _ q186 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q379 := Oom.fuse_right _ _ _ _ _ _ q378 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q358 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000097) (Int.negSucc 1000096) (@Eq.refl ℤ (Int.negSucc 1000096))
   have q384 := fun (q357 : Oom.Miss true q272 → Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → Oom.Miss true q77 → Oom.Miss true q359 → Oom.Miss true q297 → Oom.Miss true q298 → False) (q360 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q358 (Oom.dot (Int.ofNat 1) q315 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q358 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
     (q361 : Oom.Miss true q272) (q362 : Oom.Miss true q51) (q363 : Oom.Miss true q76) (q364 : Oom.Miss true q128) (q365 : Oom.Miss true q77) (q366 : Oom.Miss true q297) (q367 : Oom.Miss true q298) (q368 : Oom.Miss true (Oom.dot
     (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) q315 q318))) => have q370 := (fun (q369 : Oom.Miss true q359) => q357 q361 q362 q363 q364 q365 q369 q366 q367 :); have q383 := (fun (q371 : Oom.Holds true q359) =>
     have q377 := (Oom.fuse_pos _ _ _ _ _ _ q376 rfl rfl rfl false _ q368 q371 :); have q382 := (Oom.fuse_pos _ _ _ _ _ _ q381 rfl rfl rfl false _ q367 q371 :); (q360 q377 q382 :) :); (Oom.pivot _ _ q370 q383 :)
   let q386 := Oom.L (Nat.clog 2 (Nat.card I + 1))
   let q387 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q386 (Oom.dot (Int.ofNat 1) q358 Oom.dotZ))
   let q389 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q386 q318)
   have q400 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q401 := Oom.fuse_right _ _ _ _ _ _ q400 q358 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q402 := Oom.fuse_cancel _ _ _ _ _ _ q401 q386 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.negSucc 1000097) (Int.ofNat 0) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q407 := fun (q385 : Oom.Miss false q387 → False) (q388 : Oom.Miss true q272 → Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → Oom.Miss true q77 → Oom.Miss true q389 → Oom.Miss true q297 → Oom.Miss true q298 → False)
     (q390 : Oom.Miss true q272) (q391 : Oom.Miss true q51) (q392 : Oom.Miss true q76) (q393 : Oom.Miss true q128) (q394 : Oom.Miss true q77) (q395 : Oom.Miss true q359) (q396 : Oom.Miss true q297) (q397 : Oom.Miss true q298) =>
     have q405 := (fun (q399 : Oom.Holds false q387) => have q404 := (Oom.fuse_pos _ _ _ _ _ _ q403 rfl rfl rfl true _ q395 q399 :); (q388 q390 q391 q392 q393 q394 q404 q396 q397 :) :);
     (Oom.pivot _ _ (fun (q398 : Oom.Miss false q387) => q385 q398) q405 :)
   let q409 := peak fun (s : (I → Prop) × (Fin (Nat.card I) → α)) => pop s.1
   let q410 := max (Nat.clog 2 q409) (Nat.clog 2 1)
   let q411 := Oom.L q410
   let q412 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q411 q75)
   have q427 := fun (q408 : Oom.Miss false q412 → False) (q413 : Oom.Miss true q272 → Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → Oom.Miss true q77 → Oom.Miss true q389 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) q411 q318)) → Oom.Miss true q298 → False) (q414 : Oom.Miss true q272) (q415 : Oom.Miss true q51) (q416 : Oom.Miss true q76) (q417 : Oom.Miss true q128) (q418 : Oom.Miss true q77)
     (q419 : Oom.Miss true q389) (q420 : Oom.Miss true q297) (q421 : Oom.Miss true q298) => have q425 := (fun (q423 : Oom.Holds false q412) => q413 q414 q415 q416 q417 q418 q419 (@Oom.fuse_pos _ _ _ _ q412 q297 (@Oom.fuse_both _ _ _ _ _ _
     (@Oom.fuse_cancel _ _ _ q318 q75 _ q329 q411 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1000096))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q420 q423) q421 :);
     (Oom.pivot _ _ (fun (q422 : Oom.Miss false q412) => q408 q422) q425 :)
   have q430 := fun (q428 : (I → Prop) × (Fin (Nat.card I) → α)) => Nat.le_trans (@pop_le _ qi1 q428.1) (Nat.le_refl (Nat.card I))
   have q431 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q430))
   let q432 := Oom.L (Nat.clog 2 q409)
   have q433 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q432 q75)) q431
   have q434 := Oom.fuse_cancel _ _ _ _ _ _ q351 q432 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q436 := Oom.fuse_pos _ _ _ _ _ _ q435 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q433
   have q437 := Oom.fuse_left _ _ _ _ _ _ q336 q432 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 q411 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q440 := Oom.fuse_neg _ _ _ _ _ _ q439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q436
   have q441 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q411 (Oom.dot (Int.ofNat 1) q432 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q411
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (@Oom.Laws.L_max_up _ _ q410 rfl) q440 (@Oom.fuse_neg _ _ _ _ q412 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q75 _ q337 q411 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q354)
   let q443 := Oom.L (q410 + 1)
   let q444 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q443 q318)
   have q457 := Oom.fuse_left _ _ _ _ _ _ q373 q411 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 q443 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000097) (Int.negSucc 1000096) (@Eq.refl ℤ (Int.negSucc 1000096))
   have q463 := fun (q442 : Oom.Miss true q272 → Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → Oom.Miss true q77 → Oom.Miss true q389 → Oom.Miss true q444 → False) (q445 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q443 (Oom.dot (Int.ofNat 1) q411 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q443 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q446 : Oom.Miss true q272)
     (q447 : Oom.Miss true q51) (q448 : Oom.Miss true q76) (q449 : Oom.Miss true q128) (q450 : Oom.Miss true q77) (q451 : Oom.Miss true q389) (q452 : Oom.Miss true (Oom.dot (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) q411 q318)))
     (q453 : Oom.Miss true q298) => have q455 := (fun (q454 : Oom.Miss true q444) => q442 q446 q447 q448 q449 q450 q451 q454 :); have q462 := (fun (q456 : Oom.Holds true q444) => have q460 := (Oom.fuse_pos _ _ _ _ _ _ q459
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q452 q456 :); (q445 q460 (@Oom.fuse_pos _ _ _ _ q444 q298 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q318 _ q379 q443 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1000096))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q453 q456) :) :); (Oom.pivot _ _ q455 q462 :)
   let q465 := Oom.L q5
   let q466 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q465 (Oom.dot (Int.ofNat 1) q443 Oom.dotZ))
   have q477 := Oom.fuse_right _ _ _ _ _ _ q400 q443 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q478 := Oom.fuse_cancel _ _ _ _ _ _ q477 q465 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q479 := Oom.fuse_both _ _ _ _ _ _ q478 Oom.dotU (Int.negSucc 1000097) (Int.ofNat 0) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q483 := fun (q464 : Oom.Miss false q466 → False) (q467 : Oom.Miss true q272 → Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → Oom.Miss true q77 → Oom.Miss true q389 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q465 q318)) → False) (q468 : Oom.Miss true q272) (q469 : Oom.Miss true q51) (q470 : Oom.Miss true q76) (q471 : Oom.Miss true q128) (q472 : Oom.Miss true q77)
     (q473 : Oom.Miss true q389) (q474 : Oom.Miss true q444) => have q481 := (fun (q476 : Oom.Holds false q466) => have q480 := (Oom.fuse_pos _ _ _ _ _ _ q479 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q474 q476 :); (q467 q468 q469 q470 q471 q472 q473 q480 :) :); (Oom.pivot _ _ (fun (q475 : Oom.Miss false q466) => q464 q475) q481 :)
   have q484 := Oom.fuse_right _ _ _ _ _ _ q93 q443 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q485 := Oom.fuse_left _ _ _ _ _ _ q484 (Oom.L (Nat.clog 2 (q409 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 q465 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q488 := Oom.fuse_cancel _ _ _ _ _ _ q37 q443 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q489 := Oom.fuse_cancel _ _ _ _ _ _ q488 (Oom.L (Nat.clog 2 (q409 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q491 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (q409 + 1))) (Oom.dot (Int.ofNat 1) q443 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add q409 _))
   have q492 := Oom.fuse_pos _ _ _ _ _ _ q490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q491
   have q493 := Oom.fuse_neg _ _ _ _ _ _ q487 rfl rfl rfl false false q492
   have q494 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q465 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (q409 + 1))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q5 _ (@Oom.eq_le q5 _ rfl)) q493
   let q496 := max (Nat.clog 2 (Nat.card I + 1)) q5
   let q497 := Oom.L q496
   let q498 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q497 q318)
   have q510 := Oom.fuse_left _ _ _ _ _ _ q373 q386 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q511 := Oom.fuse_cancel _ _ _ _ _ _ q510 q497 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q512 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000097) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q514 := Oom.fuse_left _ _ _ _ _ _ q373 q465 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q515 := Oom.fuse_cancel _ _ _ _ _ _ q514 q497 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q516 := Oom.fuse_both _ _ _ _ _ _ q515 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000097) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q519 := fun (q495 : Oom.Miss true q272 → Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → Oom.Miss true q498 → Oom.Miss true q77 → False) (q499 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q497 (Oom.dot (Int.ofNat 1) q386 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q497 (Oom.dot (Int.ofNat 1) q465 Oom.dotZ))) → False) (q500 : Oom.Miss true q272)
     (q501 : Oom.Miss true q51) (q502 : Oom.Miss true q76) (q503 : Oom.Miss true q128) (q504 : Oom.Miss true q77) (q505 : Oom.Miss true q389) (q506 : Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot
     (Int.ofNat 1) q465 q318))) => have q508 := (fun (q507 : Oom.Miss true q498) => q495 q500 q501 q502 q503 q507 q504 :); have q518 := (fun (q509 : Oom.Holds true q498) => have q513 := (Oom.fuse_pos _ _ _ _ _ _ q512 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q505 q509 :); have q517 := (Oom.fuse_pos _ _ _ _ _ _ q516 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q506 q509 :); (q499 q513 q517 :) :);
     (Oom.pivot _ _ q508 q518 :)
   let q521 := 16 * q496
   let q522 := Oom.L q521
   let q523 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q522 q52)
   have q534 := Oom.fuse_left _ _ _ _ _ _ q372 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q535 := Oom.fuse_left _ _ _ _ _ _ q534 q497 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q536 := Oom.fuse_cancel _ _ _ _ _ _ q535 q522 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q537 := Oom.fuse_both _ _ _ _ _ _ q536 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000097) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q541 := fun (q520 : Oom.Miss true q272 → Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → Oom.Miss true q523 → False) (q524 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q522 (Oom.dot
     (Int.ofNat 1) q497 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q522 Oom.dotZ)) → False) (q525 : Oom.Miss true q272) (q526 : Oom.Miss true q51)
     (q527 : Oom.Miss true q76) (q528 : Oom.Miss true q128) (q529 : Oom.Miss true q498) (q530 : Oom.Miss true q77) => have q532 := (fun (q531 : Oom.Miss true q523) => q520 q525 q526 q527 q528 q531 :); have q540 := (fun
     (q533 : Oom.Holds true q523) => have q538 := (Oom.fuse_pos _ _ _ _ _ _ q537 rfl rfl rfl false _ q529 q533 :); (q524 q538 (@Oom.fuse_pos _ _ _ _ q523 q77 (@Oom.fuse_both _ _ _ _ _ q52 (@Oom.fuse_cancel _ _ _ _ q52 q52 q372 q522 _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1000098))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q530 q533) :) :); (Oom.pivot _ _ q532 q540 :)
   let q543 := peak fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (I → Prop) × (Fin (Nat.card I) → α)) => (DFunLike.coe (Finite.equivFin I) i).val) q5
   let q544 := Oom.L q543
   let q545 := Oom.dot (Int.ofNat 1) q522 Oom.dotZ
   let q546 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q544 q545)
   have q555 := Oom.fuse_right _ _ _ _ _ _ q112 q522 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q556 := Oom.fuse_cancel _ _ _ _ _ _ q555 q544 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q557 := Oom.fuse_both _ _ _ _ _ _ q556 Oom.dotU (Int.negSucc 1000097) (Int.ofNat 0) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q561 := fun (q542 : Oom.Miss false q546 → False) (q547 : Oom.Miss true q272 → Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot
     (Int.ofNat 1) q544 q52)) → False) (q548 : Oom.Miss true q272) (q549 : Oom.Miss true q51) (q550 : Oom.Miss true q76) (q551 : Oom.Miss true q128) (q552 : Oom.Miss true q523) => have q559 := (fun (q554 : Oom.Holds false q546) =>
     have q558 := (Oom.fuse_pos _ _ _ _ _ _ q557 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q552 q554 :); (q547 q548 q549 q550 q551 q558 :) :);
     (Oom.pivot _ _ (fun (q553 : Oom.Miss false q546) => q542 q553) q559 :)
   have q572 := fun (q562 : I) => have q564 := (@Oom.fin_lt (Nat.card I) (DFunLike.coe (Finite.equivFin I) q562) :); have q565 := (Nat.le_trans (Nat.le_of_lt q564) (Nat.le_refl (Nat.card I)) :); have q566 := (fun (q563 : (I → Prop) × (Fin
     (Nat.card I) → α)) => q565 :); have q567 := (Oom.Push.add _ _ _ _ (peak_le q566) (Nat.le_refl 1) :); have q568 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : (I → Prop) × (Fin (Nat.card I) → α)) => (DFunLike.coe
     (Finite.equivFin I) q562).val) + OfNat.ofNat (nat_lit 1))) :); have q569 := (Oom.eq_le (span fun (s : (I → Prop) × (Fin (Nat.card I) → α)) => (DFunLike.coe (Finite.equivFin I) q562).val) _ q568 :); have q570 := (Oom.Push.maxi _ _ _ _
     (Nat.le_trans q569 (Oom.Push.cLog _ _ q567)) (Nat.le_refl q5) :); (Oom.Push.add _ _ _ _ (Nat.le_refl (0 + 0)) (Oom.Push.mul _ _ _ _ (Nat.le_refl 16) q570) :)
   have q573 := Oom.fuse_right _ _ _ _ _ _ q93 q522 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q574 := Oom.L (0 + 0 + q521)
   have q575 := Oom.fuse_left _ _ _ _ _ _ q573 q574 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q576 := Oom.fuse_cancel _ _ _ _ _ _ q575 q544 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q577 := Oom.fuse_both _ _ _ _ _ _ q576 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q578 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + q521))
   have q579 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
   have q580 := Oom.fuse_cancel _ _ _ _ _ _ q341 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q581 := Oom.fuse_both _ _ _ _ _ _ q580 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q582 := Oom.fuse_neg _ _ _ _ _ _ q581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q345
   have q583 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q292
   have q584 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q579) q582 q583
   have q585 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q586 := Oom.fuse_both _ _ _ _ _ _ q585 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q587 := Oom.fuse_pos _ _ _ _ _ _ q586 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q584)
   let q588 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q574 q545)
   have q589 := Oom.FM.Forward.constImp (Oom.Miss false q588) _ q587
   have q590 := Oom.FM.Forward.lift2 (Oom.Miss false q588) _ _ (And.right (And.right q578)) (@Oom.FM.Forward.trivialImp _) q589
   have q591 := Oom.fuse_cancel _ _ _ _ _ _ q37 q522 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q592 := Oom.fuse_cancel _ _ _ _ _ _ q591 q574 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q593 := Oom.fuse_both _ _ _ _ _ _ q592 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q594 := Oom.fuse_pos _ _ _ _ _ _ q593 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q590)
   have q595 := Oom.fuse_neg _ _ _ _ _ _ q577 rfl rfl rfl false false q594
   have q596 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q544 (Oom.dot (Int.ofNat 1) q574 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q572)) q595
   let q598 := Oom.L (Nat.card I * q543)
   let q599 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q598 q50)
   have q609 := Oom.fuse_right _ _ _ _ _ _ q111 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q610 := Oom.fuse_left _ _ _ _ _ _ q609 q544 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q611 := Oom.fuse_cancel _ _ _ _ _ _ q610 q598 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q612 := Oom.fuse_both _ _ _ _ _ _ q611 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000097) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q616 := fun (q597 : Oom.Miss true q272 → Oom.Miss true q599 → Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → False) (q600 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q598 (Oom.dot
     (Int.ofNat 1) q544 q27))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q598 Oom.dotZ)) → False) (q601 : Oom.Miss true q272) (q602 : Oom.Miss true q51) (q603 : Oom.Miss true q76)
     (q604 : Oom.Miss true q128) (q605 : Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q544 q52))) => have q607 := (fun (q606 : Oom.Miss true q599) => q597 q601 q606 q602 q603 q604 :); have q615 := (fun
     (q608 : Oom.Holds true q599) => have q613 := (Oom.fuse_pos _ _ _ _ _ _ q612 rfl rfl rfl false _ q605 q608 :); (q600 q613 (@Oom.fuse_pos _ _ _ _ q599 q51 (@Oom.fuse_both _ _ _ _ _ q50 (@Oom.fuse_cancel _ _ _ _ q50 q50 q235 q598 _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1000098))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q602 q608) :) :); (Oom.pivot _ _ q607 q615 :)
   let q618 := Oom.L q8
   let q619 := Oom.dot (Int.ofNat 1) q598 Oom.dotZ
   let q620 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q618 q619)
   let q622 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q618 q50)
   have q630 := Oom.fuse_right _ _ _ _ _ _ q107 q598 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q631 := Oom.fuse_cancel _ _ _ _ _ _ q630 q618 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q632 := Oom.fuse_both _ _ _ _ _ _ q631 Oom.dotU (Int.negSucc 1000097) (Int.ofNat 0) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q636 := fun (q617 : Oom.Miss false q620 → False) (q621 : Oom.Miss true q272 → Oom.Miss true q622 → Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q128 → False) (q623 : Oom.Miss true q272) (q624 : Oom.Miss true q599)
     (q625 : Oom.Miss true q51) (q626 : Oom.Miss true q76) (q627 : Oom.Miss true q128) => have q634 := (fun (q629 : Oom.Holds false q620) => have q633 := (Oom.fuse_pos _ _ _ _ _ _ q632 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q624 q629 :); (q621 q623 q633 q625 q626 q627 :) :); (Oom.pivot _ _ (fun (q628 : Oom.Miss false q620) => q617 q628) q634 :)
   have q637 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
   have q638 := Oom.fuse_right _ _ _ _ _ _ q93 q598 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q639 := Oom.L q7
   have q640 := Oom.fuse_left _ _ _ _ _ _ q638 q639 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q641 := Oom.fuse_cancel _ _ _ _ _ _ q640 q618 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q642 := Oom.fuse_both _ _ _ _ _ _ q641 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q643 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
   have q644 := Oom.fuse_cancel _ _ _ _ _ _ q37 q598 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q645 := Oom.fuse_cancel _ _ _ _ _ _ q644 (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun
     (s : (I → Prop) × (Fin (Nat.card I) → α)) => (DFunLike.coe (Finite.equivFin I) i).val) q5))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q646 := Oom.fuse_both _ _ _ _ _ _ q645 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q647 := @Oom.sum_bound I (Fintype.ofFinite I) (fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (I → Prop) × (Fin (Nat.card I) → α)) => (DFunLike.coe
     (Finite.equivFin I) i).val) q5)
   have q648 := Oom.FM.Forward.toHolds _ (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (I → Prop) × (Fin (Nat.card I) → α)) => (DFunLike.coe (Finite.equivFin I) i).val) q5))) q619)) (Oom.Laws.L_leRow _ _ q647)
   have q649 := Oom.fuse_pos _ _ _ _ _ _ q646 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q648
   let q650 := Oom.L q6
   have q651 := Oom.fuse_left _ _ _ _ _ _ q638 (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun
     (s : (I → Prop) × (Fin (Nat.card I) → α)) => (DFunLike.coe (Finite.equivFin I) i).val) q5))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q652 := Oom.fuse_cancel _ _ _ _ _ _ q651 q650 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q653 := Oom.fuse_both _ _ _ _ _ _ q652 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q654 := Oom.fuse_neg _ _ _ _ _ _ q653 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q649
   have q655 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) q650 (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun (i : I) => OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (I → Prop) × (Fin (Nat.card I) → α)) => (DFunLike.coe (Finite.equivFin I) i).val) q5))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q6 _
     (@Oom.eq_le q6 _ rfl)) q654
   have q656 := Oom.fuse_cancel _ _ _ _ _ _ q644 q650 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q657 := Oom.fuse_both _ _ _ _ _ _ q656 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q658 := Oom.fuse_pos _ _ _ _ _ _ q657 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q655)
   have q659 := Oom.fuse_left _ _ _ _ _ _ q638 q650 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q660 := Oom.fuse_cancel _ _ _ _ _ _ q659 q639 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q661 := Oom.fuse_both _ _ _ _ _ _ q660 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q662 := Oom.fuse_neg _ _ _ _ _ _ q661 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q658
   have q663 := @Eq.refl ℕ (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => 0))
   have q664 := Oom.eq_le (tally fun (i : I) => OfNat.ofNat (nat_lit 0)) _ q663
   have q665 := @Oom.sum_bound I (Fintype.ofFinite I) (fun i => 0)
   have q666 := @Eq.refl ℕ (Nat.card I * peak fun (i : I) => OfNat.ofNat (nat_lit 0))
   have q667 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q666))
   have q669 := Oom.Laws.L_leRow _ _ (peak_le (fun (q668 : I) => Nat.le_refl 0))
   have q670 := Oom.fuse_cancel _ _ _ _ _ _ q341 (Oom.L (peak fun (i : I) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q671 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q672 := Oom.fuse_neg _ _ _ _ _ _ q671 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q345
   have q673 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : I) => OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat
     (nat_lit 0))) Oom.dotZ)))) _ q669 q672
   have q674 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L (peak fun (i : I) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q675 := Oom.fuse_both _ _ _ _ _ _ q674 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q676 := Oom.fuse_pos _ _ _ _ _ _ q675 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q673)
   let q677 := Oom.dot (Int.negSucc (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (Nat.card I * peak fun (i : I) => OfNat.ofNat (nat_lit 0))) Oom.dotZ)
   have q678 := Oom.FM.Forward.constImp (Oom.Miss false q677) _ q676
   have q679 := Oom.FM.Forward.lift2 (Oom.Miss false q677) _ _ q667 (@Oom.FM.Forward.trivialImp _) q678
   have q680 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L (Nat.card I * peak fun (i : I) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q681 := Oom.fuse_both _ _ _ _ _ _ q680 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q682 := Oom.fuse_pos _ _ _ _ _ _ q681 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q679)
   have q683 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.L (Nat.card I * peak fun (i : I) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q684 := Oom.fuse_cancel _ _ _ _ _ _ q683 (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q686 := Oom.fuse_neg _ _ _ _ _ _ q685 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q682
   have q687 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => 0))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
     (Nat.card I * peak fun (i : I) => OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q665) q686
   have q688 := Oom.fuse_cancel _ _ _ _ _ _ q37 (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q689 := Oom.fuse_both _ _ _ _ _ _ q688 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q690 := Oom.fuse_pos _ _ _ _ _ _ q689 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q687)
   have q691 := Oom.fuse_left _ _ _ _ _ _ q93 (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q692 := Oom.fuse_cancel _ _ _ _ _ _ q691 (Oom.L (tally fun (i : I) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q693 := Oom.fuse_both _ _ _ _ _ _ q692 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q694 := Oom.fuse_neg _ _ _ _ _ _ q693 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q690
   have q695 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : I) => OfNat.ofNat (nat_lit 0))) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I
     (Fintype.ofFinite I)) (fun i => 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q664) q694
   have q696 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L (tally fun (i : I) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q697 := Oom.fuse_both _ _ _ _ _ _ q696 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q698 := Oom.fuse_pos _ _ _ _ _ _ q697 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q695)
   have q699 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q639 q619))) _ q698
   have q700 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q639 (Oom.dot (Int.ofNat 1) q650 Oom.dotZ)))) _ _ (And.left q643) q662 q699
   have q701 := Oom.fuse_cancel _ _ _ _ _ _ q644 q639 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q702 := Oom.fuse_both _ _ _ _ _ _ q701 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q703 := Oom.fuse_pos _ _ _ _ _ _ q702 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q700)
   have q704 := Oom.fuse_neg _ _ _ _ _ _ q642 rfl rfl rfl false false q703
   have q705 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q618 (Oom.dot (Int.ofNat 1) q639 Oom.dotZ)))) _ _ (And.right q637) q704 (@Oom.FM.Forward.constImp _ _ q292)
   let q707 := 2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8 * (1 + Nat.card I)
   let q708 := Oom.L q707
   let q709 := Oom.dot (Int.ofNat 1) q47 Oom.dotZ
   let q710 := Oom.dot (Int.ofNat 1000016) Oom.dotU (Oom.dot (Int.negSucc 0) q708 q709)
   let q712 := Oom.dot (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) q708 q175)
   let q713 := Oom.dot (Int.ofNat 1) q708 q50
   let q714 := Oom.dot (Int.negSucc 1000095) Oom.dotU (Oom.dot (Int.ofNat 1) q708 (Oom.dot (Int.ofNat 1) q127 q50))
   have q722 := Oom.fuse_cancel _ _ _ _ _ _ q37 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q723 := Oom.fuse_left _ _ _ _ _ _ q722 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q724 := Oom.fuse_cancel _ _ _ _ _ _ q723 q708 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q725 := Oom.fuse_both _ _ _ _ _ _ q724 Oom.dotU (Int.negSucc 1000096) (Int.ofNat 1000016) (Int.negSucc 80) rfl
   have q727 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 79)
   have q728 := Oom.fuse_cancel _ _ _ _ _ _ q727 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q729 := Oom.fuse_cancel _ _ _ _ _ _ q728 q708 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q730 := Oom.fuse_both _ _ _ _ _ _ q729 Oom.dotU (Int.negSucc 1000094) (Int.ofNat 1000016) (Int.negSucc 0) rfl
   have q732 := Oom.fuse_left _ _ _ _ _ _ q722 q127 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q733 := Oom.fuse_cancel _ _ _ _ _ _ q732 q708 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q734 := Oom.fuse_both _ _ _ _ _ _ q733 Oom.dotU (Int.negSucc 1000095) (Int.ofNat 1000016) (Int.negSucc 79) (@Eq.refl ℤ (Int.negSucc 79))
   have q738 := fun (q706 : Oom.Miss false q710 → False) (q711 : Oom.Miss true q272 → Oom.Miss true q622 → Oom.Miss true q51 → Oom.Miss true q712 → Oom.Miss true (Oom.dot (Int.negSucc 1000094) Oom.dotU q713) → Oom.Miss true q714 → False)
     (q715 : Oom.Miss true q272) (q716 : Oom.Miss true q622) (q717 : Oom.Miss true q51) (q718 : Oom.Miss true q76) (q719 : Oom.Miss true q128) => have q736 := (fun (q721 : Oom.Holds false q710) =>
     have q726 := (Oom.fuse_pos _ _ _ _ _ _ q725 rfl rfl rfl true _ q718 q721 :); have q731 := (Oom.fuse_pos _ _ _ _ _ _ q730 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q721 :); have q735 := (Oom.fuse_pos _ _ _ _ _ _ q734
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q719 q721 :); (q711 q715 q716 q717 q726 q731 q735 :) :); (Oom.pivot _ _ (fun (q720 : Oom.Miss false q710) => q706 q720) q736 :)
   have q739 := Oom.fuse_cancel _ _ _ _ _ _ q93 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q740 := Oom.fuse_left _ _ _ _ _ _ q739 (Oom.L (2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q741 := Oom.fuse_cancel _ _ _ _ _ _ q740 q708 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q742 := Oom.fuse_both _ _ _ _ _ _ q741 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000016) (Int.negSucc 1000015) (@Eq.refl ℤ (Int.negSucc 1000015))
   have q746 := fun (q743 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8)) (Oom.dot (Int.ofNat 1) (Oom.L ((1 + Nat.card Prop) ^ 8)) (Oom.dot (Int.ofNat 1)
     (Oom.L (2 ^ shield 1000000)) Oom.dotZ)))) :)) (q744 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8)) Oom.dotZ)) :)) => And.left
     (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q743) q744
   have q747 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.L (2 ^ shield 1000000) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q748 := Oom.fuse_left _ _ _ _ _ _ q747 (Oom.L ((1 + Nat.card Prop) ^ 8) :) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q749 := Oom.fuse_cancel _ _ _ _ _ _ q748 (Oom.L (2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8) :) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q750 := Oom.fuse_both _ _ _ _ _ _ q749 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000016) (Int.negSucc 1000015) (@Eq.refl ℤ (Int.negSucc 1000015))
   have q751 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 1000000 :))
   have q752 := And.left (Oom.Laws.V_num _ _ (shield_eq 1000000))
   have q753 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1000000) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000)) Oom.dotZ)) q752
   have q754 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.V (shield 1000000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.negSucc 999999) (Int.ofNat 1000000) (Int.ofNat 0) rfl
   have q756 := Oom.fuse_pos _ _ _ _ _ _ q755 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q753
   have q757 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.V (shield 1000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q758 := Oom.fuse_cancel _ _ _ _ _ _ q757 (Oom.L (2 ^ shield 1000000) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q759 := Oom.fuse_both _ _ _ _ _ _ q758 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000000) (Int.negSucc 999999) (@Eq.refl ℤ (Int.negSucc 999999))
   have q760 := Oom.fuse_neg _ _ _ _ _ _ q759 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q756
   have q761 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000000)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000)) Oom.dotZ))) :) _ q751 q760
   have q762 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L (2 ^ shield 1000000) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q763 := Oom.fuse_both _ _ _ _ _ _ q762 Oom.dotU (Int.negSucc 999999) (Int.ofNat 1000000) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q764 := Oom.fuse_pos _ _ _ _ _ _ q763 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q761)
   have q765 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 8)
   have q766 := Oom.fuse_left _ _ _ _ _ _ q765 (Oom.L (1 + Nat.card Prop)) (Int.ofNat 8) (Int.ofNat 1) rfl
   have q767 := Oom.fuse_cancel _ _ _ _ _ _ q766 (Oom.L ((1 + Nat.card Prop) ^ 8) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q768 := Oom.fuse_both _ _ _ _ _ _ q767 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 15))
   have q769 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + Nat.card Prop))
   have q770 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q771 := Oom.fuse_cancel _ _ _ _ _ _ q770 (Oom.L (1 + Nat.card Prop)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q772 := Oom.fuse_both _ _ _ _ _ _ q771 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q773 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q774 := Oom.fuse_both _ _ _ _ _ _ q773 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q775 := Oom.fuse_pos _ _ _ _ _ _ q774 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)))
   have q776 := Oom.fuse_neg _ _ _ _ _ _ q772 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q775
   have q777 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L (Nat.card Prop)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q778 := Oom.fuse_both _ _ _ _ _ _ q777 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q779 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q780 := Oom.fuse_cancel _ _ _ _ _ _ q779 (Oom.L (Nat.card Prop)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q781 := Oom.fuse_both _ _ _ _ _ _ q780 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q782 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q783 := Oom.fuse_both _ _ _ _ _ _ q782 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q784 := Oom.fuse_pos _ _ _ _ _ _ q783 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
   have q785 := Oom.fuse_neg _ _ _ _ _ _ q781 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q784
   have q786 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Prop)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ prop_size)) q785
   have q787 := Oom.fuse_pos _ _ _ _ _ _ q778 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q786)
   have q788 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.L (Nat.card Prop)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q789 := Oom.fuse_cancel _ _ _ _ _ _ q788 (Oom.L (1 + Nat.card Prop)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q790 := Oom.fuse_both _ _ _ _ _ _ q789 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q791 := Oom.fuse_neg _ _ _ _ _ _ q790 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q787
   have q792 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + Nat.card Prop)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (1 + Nat.card Prop)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Prop)) Oom.dotZ)))) _ (And.left q769) q776 q791
   have q793 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L (1 + Nat.card Prop)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q794 := Oom.fuse_both _ _ _ _ _ _ q793 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q795 := Oom.fuse_pos _ _ _ _ _ _ q794 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q792)
   have q796 := Oom.fuse_neg _ _ _ _ _ _ q768 rfl rfl rfl false false q795
   have q797 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 17)
   have q798 := Oom.fuse_cancel _ _ _ _ _ _ q797 (Oom.L ((1 + Nat.card Prop) ^ 8) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q799 := Oom.fuse_both _ _ _ _ _ _ q798 Oom.dotU (Int.negSucc 0) (Int.ofNat 16) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 16))
   have q800 := Oom.fuse_neg _ _ _ _ _ _ q799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q801 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L ((1 + Nat.card Prop) ^ 8)) (Oom.dot (Int.ofNat 8) (Oom.L (1 + Nat.card Prop)) Oom.dotZ))) :) (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L ((1 + Nat.card Prop) ^ 8)) Oom.dotZ)) :) _ (@Oom.Laws.L_powRow_up _ _ _ rfl 8 rfl (@Eq.refl Bool true)) q796 q800
   have q802 := Oom.fuse_left _ _ _ _ _ _ q37 (Oom.L (2 ^ shield 1000000) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q803 := Oom.fuse_cancel _ _ _ _ _ _ q802 (Oom.L ((1 + Nat.card Prop) ^ 8) :) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q804 := Oom.fuse_both _ _ _ _ _ _ q803 Oom.dotU (Int.negSucc 1000015) (Int.ofNat 16) (Int.negSucc 999999) (@Eq.refl ℤ (Int.negSucc 999999))
   have q805 := Oom.fuse_pos _ _ _ _ _ _ q804 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q764 (Oom.FM.Forward.toHolds _ _ q801)
   have q806 := Oom.fuse_neg _ _ _ _ _ _ q750 rfl rfl rfl false false q805
   have q807 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000017)
   have q808 := Oom.fuse_cancel _ _ _ _ _ _ q807 (Oom.L (2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q809 := Oom.fuse_both _ _ _ _ _ _ q808 Oom.dotU (Int.negSucc 0) (Int.ofNat 1000016) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1000016))
   have q810 := Oom.fuse_neg _ _ _ _ _ _ q809 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q811 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q746 q806 q810)
   have q812 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L (2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q813 := Oom.fuse_both _ _ _ _ _ _ q812 Oom.dotU (Int.negSucc 1000015) (Int.ofNat 1000016) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q814 := Oom.fuse_pos _ _ _ _ _ _ q813 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q811
   have q815 := Oom.fuse_neg _ _ _ _ _ _ q742 rfl rfl rfl false false q814
   have q816 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000017)
   have q817 := Oom.fuse_cancel _ _ _ _ _ _ q816 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q818 := Oom.fuse_both _ _ _ _ _ _ q817 Oom.dotU (Int.negSucc 1000016) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q819 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q820 := Oom.fuse_cancel _ _ _ _ _ _ q819 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q821 := Oom.fuse_both _ _ _ _ _ _ q820 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q822 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q823 := Oom.fuse_both _ _ _ _ _ _ q822 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q824 := Oom.fuse_pos _ _ _ _ _ _ q823 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)))
   have q825 := Oom.fuse_neg _ _ _ _ _ _ q821 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q824
   have q826 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q47 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ (And.left q72) q825
   have q827 := Oom.fuse_pos _ _ _ _ _ _ q818 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q826)
   have q828 := Oom.fuse_right _ _ _ _ _ _ q93 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q829 := Oom.fuse_cancel _ _ _ _ _ _ q828 q708 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q830 := Oom.fuse_both _ _ _ _ _ _ q829 Oom.dotU (Int.negSucc 0) (Int.ofNat 1000016) (Int.negSucc 1000016) rfl
   have q831 := Oom.fuse_neg _ _ _ _ _ _ q830 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q827
   have q832 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q708 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000000 * (1 + Nat.card Prop) ^ 8)) q709))) :) (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q708 Oom.dotZ))) _ (And.left (@Oom.Laws.L_mulRow_up _ _ q707 rfl)) q815 q831
   have q844 := Oom.fuse_left _ _ _ _ _ _ q107 q708 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q845 := Oom.fuse_cancel _ _ _ _ _ _ q844 (Oom.L (1 + width Prop)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q846 := Oom.fuse_both _ _ _ _ _ _ q845 Oom.dotU (Int.negSucc 1000095) (Int.ofNat 1) (Int.negSucc 1000094) rfl
   have q849 := fun (q833 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + width Prop)) Oom.dotZ)) → False)
     (q834 : Oom.Miss true q272 → Oom.Miss true q622 → Oom.Miss true q51 → Oom.Miss true q712 → Oom.Miss true (Oom.dot (Int.negSucc 1000095) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (1 + width Prop)) q713)) → Oom.Miss true q714 → False)
     (q835 : Oom.Miss true q272) (q836 : Oom.Miss true q622) (q837 : Oom.Miss true q51) (q838 : Oom.Miss true q712) (q839 : Oom.Miss true (Oom.dot (Int.negSucc 1000094) Oom.dotU q713)) (q840 : Oom.Miss true q714) => have q842 := (fun
     (q841 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + width Prop)) Oom.dotZ))) => q833 q841 :); have q848 := (fun (q843 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L (1 + width Prop)) Oom.dotZ))) => have q847 := (Oom.fuse_pos _ _ _ _ _ _ q846 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q839 q843 :); (q834 q835 q836 q837 q838 q847 q840 :) :);
     (Oom.pivot _ _ q842 q848 :)
   have q850 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + width Prop))
   have q851 := Oom.fuse_cancel _ _ _ _ _ _ q770 (Oom.L (1 + width Prop)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q852 := Oom.fuse_both _ _ _ _ _ _ q851 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q853 := Oom.fuse_both _ _ _ _ _ _ q773 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q854 := Oom.fuse_pos _ _ _ _ _ _ q853 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)))
   have q855 := Oom.fuse_neg _ _ _ _ _ _ q852 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q854
   have q856 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L (width Prop)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q858 := Oom.fuse_cancel _ _ _ _ _ _ q770 (Oom.L (width Prop)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q859 := Oom.fuse_both _ _ _ _ _ _ q858 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q860 := Oom.fuse_neg _ _ _ _ _ _ q859 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q854
   have q861 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Prop)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_prop)) q860
   have q862 := Oom.fuse_pos _ _ _ _ _ _ q857 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q861)
   have q863 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.L (width Prop)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q864 := Oom.fuse_cancel _ _ _ _ _ _ q863 (Oom.L (1 + width Prop)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q865 := Oom.fuse_both _ _ _ _ _ _ q864 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q866 := Oom.fuse_neg _ _ _ _ _ _ q865 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q862
   have q867 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + width Prop)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (1 + width Prop)) (Oom.dot (Int.ofNat 1) (Oom.L (width Prop)) Oom.dotZ)))) _ (And.left q850) q855 q866
   let q869 := Oom.L (1 + width Prop + width α)
   let q870 := Oom.dot (Int.negSucc 1000096) Oom.dotU (Oom.dot (Int.ofNat 1) q869 q713)
   have q881 := Oom.fuse_right _ _ _ _ _ _ q235 q708 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q882 := Oom.fuse_left _ _ _ _ _ _ q881 (Oom.L (1 + width Prop)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q883 := Oom.fuse_cancel _ _ _ _ _ _ q882 q869 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q884 := Oom.fuse_both _ _ _ _ _ _ q883 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000096) (Int.negSucc 1000095) (@Eq.refl ℤ (Int.negSucc 1000095))
   have q886 := Oom.fuse_left _ _ _ _ _ _ q235 q127 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q887 := Oom.fuse_right _ _ _ _ _ _ q886 q708 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q888 := Oom.fuse_cancel _ _ _ _ _ _ q887 q869 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q889 := Oom.fuse_both _ _ _ _ _ _ q888 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000096) (Int.negSucc 1000095) (@Eq.refl ℤ (Int.negSucc 1000095))
   have q892 := fun (q868 : Oom.Miss true q272 → Oom.Miss true q622 → Oom.Miss true q51 → Oom.Miss true q870 → Oom.Miss true q712 → False) (q871 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q869 (Oom.dot
     (Int.ofNat 1) (Oom.L (1 + width Prop)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q869 (Oom.dot (Int.ofNat 1) q127 Oom.dotZ))) → False) (q872 : Oom.Miss true q272) (q873 : Oom.Miss true q622)
     (q874 : Oom.Miss true q51) (q875 : Oom.Miss true q712) (q876 : Oom.Miss true (Oom.dot (Int.negSucc 1000095) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (1 + width Prop)) q713))) (q877 : Oom.Miss true q714) => have q879 := (fun
     (q878 : Oom.Miss true q870) => q868 q872 q873 q874 q878 q875 :); have q891 := (fun (q880 : Oom.Holds true q870) => have q885 := (Oom.fuse_pos _ _ _ _ _ _ q884 rfl rfl rfl false _ q876 q880 :);
     have q890 := (Oom.fuse_pos _ _ _ _ _ _ q889 rfl rfl rfl false _ q877 q880 :); (q871 q885 q890 :) :); (Oom.pivot _ _ q879 q891 :)
   let q894 := 1 + width Prop + width α + q2
   let q895 := Oom.L q894
   let q896 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q895 q713)
   have q906 := Oom.fuse_left _ _ _ _ _ _ q881 q869 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q907 := Oom.fuse_cancel _ _ _ _ _ _ q906 q895 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q908 := Oom.fuse_both _ _ _ _ _ _ q907 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000097) (Int.negSucc 1000096) (@Eq.refl ℤ (Int.negSucc 1000096))
   have q910 := Oom.fuse_right _ _ _ _ _ _ q236 q708 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q911 := Oom.fuse_cancel _ _ _ _ _ _ q910 q895 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q912 := Oom.fuse_both _ _ _ _ _ _ q911 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000097) (Int.negSucc 1000096) (@Eq.refl ℤ (Int.negSucc 1000096))
   have q915 := fun (q893 : Oom.Miss true q272 → Oom.Miss true q622 → Oom.Miss true q896 → Oom.Miss true q51 → False) (q897 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q895 (Oom.dot
     (Int.ofNat 1) q869 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q895 q75)) → False) (q898 : Oom.Miss true q272) (q899 : Oom.Miss true q622) (q900 : Oom.Miss true q51) (q901 : Oom.Miss true q870)
     (q902 : Oom.Miss true q712) => have q904 := (fun (q903 : Oom.Miss true q896) => q893 q898 q899 q903 q900 :); have q914 := (fun (q905 : Oom.Holds true q896) => have q909 := (Oom.fuse_pos _ _ _ _ _ _ q908 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q901 q905 :); have q913 := (Oom.fuse_pos _ _ _ _ _ _ q912 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q902 q905 :); (q897 q909 q913 :) :);
     (Oom.pivot _ _ q904 q914 :)
   let q917 := Oom.L (q707 * q894)
   let q918 := Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) q917 q50)
   have q927 := Oom.fuse_left _ _ _ _ _ _ q235 q708 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q928 := Oom.fuse_left _ _ _ _ _ _ q927 q895 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q929 := Oom.fuse_cancel _ _ _ _ _ _ q928 q917 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q930 := Oom.fuse_both _ _ _ _ _ _ q929 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000097) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q934 := fun (q916 : Oom.Miss true q272 → Oom.Miss true q622 → Oom.Miss true q918 → False) (q919 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q917 (Oom.dot (Int.ofNat 1) q895 (Oom.dot
     (Int.ofNat 1) q708 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q917 Oom.dotZ)) → False) (q920 : Oom.Miss true q272) (q921 : Oom.Miss true q622) (q922 : Oom.Miss true q896)
     (q923 : Oom.Miss true q51) => have q925 := (fun (q924 : Oom.Miss true q918) => q916 q920 q921 q924 :); have q933 := (fun (q926 : Oom.Holds true q918) => have q931 := (Oom.fuse_pos _ _ _ _ _ _ q930 rfl rfl rfl false _ q922 q926 :);
     (q919 q931 (@Oom.fuse_pos _ _ _ _ q918 q51 (@Oom.fuse_both _ _ _ _ _ q50 (@Oom.fuse_cancel _ _ _ _ q50 q50 q235 q917 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1000098))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q923 q926) :) :); (Oom.pivot _ _ q925 q933 :)
   let q936 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q9) (Oom.dot (Int.ofNat 1) q917 Oom.dotZ))
   have q943 := Oom.fuse_right _ _ _ _ _ _ q107 q917 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q944 := Oom.fuse_cancel _ _ _ _ _ _ q943 (Oom.L q9) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q945 := Oom.fuse_both _ _ _ _ _ _ q944 Oom.dotU (Int.negSucc 1000097) (Int.ofNat 0) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q949 := fun (q935 : Oom.Miss false q936 → False) (q937 : Oom.Miss true q272 → Oom.Miss true q622 → Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q9) q50)) → False) (q938 : Oom.Miss true q272)
     (q939 : Oom.Miss true q622) (q940 : Oom.Miss true q918) => have q947 := (fun (q942 : Oom.Holds false q936) => have q946 := (Oom.fuse_pos _ _ _ _ _ _ q945 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q940 q942 :); (q937 q938 q939 q946 :) :); (Oom.pivot _ _ (fun (q941 : Oom.Miss false q936) => q935 q941) q947 :)
   let q951 := Oom.L q10
   let q952 := Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.ofNat 1) q951 q50)
   have q960 := Oom.fuse_left _ _ _ _ _ _ q235 q618 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q961 := Oom.fuse_cancel _ _ _ _ _ _ q960 q951 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q962 := Oom.fuse_both _ _ _ _ _ _ q961 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000098) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q964 := Oom.fuse_left _ _ _ _ _ _ q235 (Oom.L q9) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q965 := Oom.fuse_cancel _ _ _ _ _ _ q964 q951 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q966 := Oom.fuse_both _ _ _ _ _ _ q965 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000098) (Int.negSucc 1000097) (@Eq.refl ℤ (Int.negSucc 1000097))
   have q969 := fun (q950 : Oom.Miss true q272 → Oom.Miss true q952 → False) (q953 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q951 (Oom.dot (Int.ofNat 1) q618 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q951 (Oom.dot (Int.ofNat 1) (Oom.L q9) Oom.dotZ))) → False) (q954 : Oom.Miss true q272) (q955 : Oom.Miss true q622) (q956 : Oom.Miss true (Oom.dot (Int.negSucc 1000097) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L q9) q50))) => have q958 := (fun (q957 : Oom.Miss true q952) => q950 q954 q957 :); have q968 := (fun (q959 : Oom.Holds true q952) => have q963 := (Oom.fuse_pos _ _ _ _ _ _ q962 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q955 q959 :); have q967 := (Oom.fuse_pos _ _ _ _ _ _ q966 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q956 q959 :); (q953 q963 q967 :) :);
     (Oom.pivot _ _ q958 q968 :)
   let q971 := Oom.L q11
   let q972 := Oom.dot (Int.negSucc 1000099) Oom.dotU (Oom.dot (Int.ofNat 1) q971 q50)
   have q978 := Oom.fuse_left _ _ _ _ _ _ q235 q269 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q979 := Oom.fuse_cancel _ _ _ _ _ _ q978 q971 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q980 := Oom.fuse_both _ _ _ _ _ _ q979 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000099) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q982 := Oom.fuse_left _ _ _ _ _ _ q235 q951 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q983 := Oom.fuse_cancel _ _ _ _ _ _ q982 q971 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q984 := Oom.fuse_both _ _ _ _ _ _ q983 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000099) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q988 := fun (q970 : Oom.Miss true q972 → False) (q973 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q971 (Oom.dot (Int.ofNat 1) q269 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q971 (Oom.dot (Int.ofNat 1) q951 Oom.dotZ))) → False) (q974 : Oom.Miss true q272) (q975 : Oom.Miss true q952) => have q986 := (fun (q977 : Oom.Holds true q972) => have q981 := (Oom.fuse_pos _ _ _ _ _ _ q980
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q974 q977 :); have q985 := (Oom.fuse_pos _ _ _ _ _ _ q984 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q975 q977 :);
     (q973 q981 q985 :) :); (Oom.pivot _ _ (fun (q976 : Oom.Miss true q972) => q970 q976) q986 :)
   let q990 := Oom.L (compactCost I α)
   let q991 := Oom.dot (Int.negSucc 0) q990 Oom.dotZ
   let q992 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q971 q991)
   have q995 := Oom.fuse_right _ _ _ _ _ _ q93 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q996 := Oom.fuse_left _ _ _ _ _ _ q995 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q997 := Oom.fuse_cancel _ _ _ _ _ _ q996 q971 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q998 := Oom.fuse_both _ _ _ _ _ _ q997 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000099) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   let q1000 := 2 ^ shield 1000100 * (1 + Nat.card I)
   let q1001 := 1 + width α + q2
   let q1002 := Oom.L (q1000 * q1001)
   let q1003 := Oom.dot (Int.negSucc 0) q1002 Oom.dotZ
   let q1004 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q990 q1003)
   have q1006 := fun (q999 : Oom.Miss false q1004) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1002 q990 _ q1003 rfl) q999)
   let q1008 := Oom.L q1001
   let q1009 := Oom.L q1000
   let q1010 := Oom.dot (Int.negSucc 0) q1009 Oom.dotZ
   let q1011 := Oom.dot (Int.negSucc 0) q1008 q1010
   let q1012 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1002 q1011)
   let q1014 := Oom.dot (Int.negSucc 0) Oom.dotU q1010
   let q1016 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 Oom.dotZ)
   have q1018 := fun (q1007 : Oom.Miss false q1012) (q1013 : Oom.Miss false q1014) (q1015 : Oom.Miss false q1016) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1002 _ q1011 _
     (@Oom.Order.step _ _ q1009 q1008 _ q1010 rfl) rfl) q1007) q1013 q1015
   have q1019 := Oom.fuse_left _ _ _ _ _ _ q995 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1020 := Oom.fuse_left _ _ _ _ _ _ q1019 q1008 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1021 := Oom.fuse_cancel _ _ _ _ _ _ q1020 q1002 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1022 := Oom.fuse_both _ _ _ _ _ _ q1021 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000099) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   have q1023 := Oom.fuse_left _ _ _ _ _ _ q37 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1024 := Oom.fuse_left _ _ _ _ _ _ q1023 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1025 := Oom.fuse_cancel _ _ _ _ _ _ q1024 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1026 := Oom.fuse_both _ _ _ _ _ _ q1025 Oom.dotU (Int.ofNat 1000100) (Int.ofNat 0) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   have q1027 := Oom.fuse_cancel _ _ _ _ _ _ q93 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1028 := Oom.fuse_left _ _ _ _ _ _ q1027 (Oom.L (2 ^ shield 1000100) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1029 := Oom.fuse_cancel _ _ _ _ _ _ q1028 q1009 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1030 := Oom.fuse_both _ _ _ _ _ _ q1029 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000099) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   have q1031 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 1000100 :))
   have q1032 := And.right (Oom.Laws.V_num _ _ (shield_eq 1000100))
   have q1033 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 1000099) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000100)) Oom.dotZ)) q1032
   have q1034 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.V (shield 1000100)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1035 := Oom.fuse_both _ _ _ _ _ _ q1034 Oom.dotU (Int.ofNat 1000100) (Int.negSucc 1000099) (Int.ofNat 0) rfl
   have q1036 := Oom.fuse_pos _ _ _ _ _ _ q1035 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1033
   have q1037 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.V (shield 1000100)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1038 := Oom.fuse_cancel _ _ _ _ _ _ q1037 (Oom.L (2 ^ shield 1000100) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1039 := Oom.fuse_both _ _ _ _ _ _ q1038 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000099) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   have q1040 := Oom.fuse_neg _ _ _ _ _ _ q1039 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1036
   have q1041 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000100)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000100)) Oom.dotZ))) :) _ q1031 q1040
   have q1042 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L (2 ^ shield 1000100) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1043 := Oom.fuse_both _ _ _ _ _ _ q1042 Oom.dotU (Int.ofNat 1000100) (Int.negSucc 1000099) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1044 := Oom.fuse_pos _ _ _ _ _ _ q1043 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1041)
   have q1045 := Oom.fuse_neg _ _ _ _ _ _ q1030 rfl rfl rfl false false q1044
   have q1046 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000101)
   have q1047 := Oom.fuse_cancel _ _ _ _ _ _ q1046 (Oom.L (2 ^ shield 1000100) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1048 := Oom.fuse_both _ _ _ _ _ _ q1047 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000099) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1000100))
   have q1049 := Oom.fuse_pos _ _ _ _ _ _ q1048 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1041)
   let q1050 := Oom.dot (Int.negSucc 1000099) Oom.dotU (Oom.dot (Int.ofNat 1) q1009 q50)
   have q1051 := Oom.FM.Forward.constImp (Oom.Miss false q1050) _ q1049
   have q1052 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1009 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000100)) q50))) :) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ shield 1000100)) Oom.dotZ)) :) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q50)) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q1000)) q1045 q1051 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _
     (@Oom.fuse_both _ _ _ q50 q709 _ q722 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q826)))
   have q1053 := Oom.fuse_cancel _ _ _ _ _ _ q37 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1054 := Oom.fuse_cancel _ _ _ _ _ _ q1053 q1009 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1055 := Oom.fuse_both _ _ _ _ _ _ q1054 Oom.dotU (Int.ofNat 1000100) (Int.negSucc 1000099) (Int.ofNat 0) rfl
   have q1056 := Oom.fuse_pos _ _ _ _ _ _ q1055 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1052)
   have q1057 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q1001))
   have q1058 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + width α))
   let q1059 := Oom.L (1 + width α)
   have q1060 := Oom.fuse_cancel _ _ _ _ _ _ q819 q1059 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1061 := Oom.fuse_both _ _ _ _ _ _ q1060 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1062 := Oom.fuse_neg _ _ _ _ _ _ q1061 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q824
   have q1063 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1059 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ (And.left q1058) q1062
   have q1064 := Oom.fuse_cancel _ _ _ _ _ _ q37 q1059 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1065 := Oom.fuse_both _ _ _ _ _ _ q1064 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1066 := Oom.fuse_pos _ _ _ _ _ _ q1065 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1063)
   have q1067 := Oom.fuse_left _ _ _ _ _ _ q93 q1059 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1068 := Oom.fuse_cancel _ _ _ _ _ _ q1067 q1008 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1069 := Oom.fuse_both _ _ _ _ _ _ q1068 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1070 := Oom.fuse_neg _ _ _ _ _ _ q1069 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1066
   let q1071 := Oom.dot (Int.negSucc 0) q1059 Oom.dotZ
   let q1072 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1008 q1071)
   have q1073 := Oom.FM.Forward.lift1 (Oom.Miss false q1072) _ q1057 q1070
   have q1074 := Oom.fuse_pos _ _ _ _ _ _ q1026 rfl rfl rfl true _ q1056 (Oom.FM.Forward.toHolds _ _ q1073)
   have q1075 := Oom.fuse_neg _ _ _ _ _ _ q1022 rfl rfl rfl false false q1074
   have q1076 := Oom.fuse_cancel _ _ _ _ _ _ q235 q1009 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1077 := Oom.fuse_both _ _ _ _ _ _ q1076 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000099) (Int.negSucc 1000100) rfl
   have q1078 := Oom.fuse_cancel _ _ _ _ _ _ q1046 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1079 := Oom.fuse_both _ _ _ _ _ _ q1078 Oom.dotU (Int.negSucc 1000100) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1080 := Oom.fuse_pos _ _ _ _ _ _ q1079 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q826)
   have q1081 := Oom.fuse_pos _ _ _ _ _ _ q1077 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1080 (Oom.FM.Forward.toHolds _ _ q1052)
   let q1082 := Oom.dot (Int.negSucc 1000099) Oom.dotU (Oom.dot (Int.ofNat 1) q1002 q50)
   have q1083 := Oom.FM.Forward.constImp (Oom.Miss false q1082) _ q1081
   have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q37 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1086 := Oom.fuse_pos _ _ _ _ _ _ q1085 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1073)
   have q1087 := Oom.FM.Forward.constImp (Oom.Miss false q1082) _ q1086
   have q1088 := Oom.FM.Forward.lift3 _ _ _ _ q1018 q1075 q1083 q1087
   have q1089 := Oom.fuse_cancel _ _ _ _ _ _ q1053 q1002 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1090 := Oom.fuse_both _ _ _ _ _ _ q1089 Oom.dotU (Int.ofNat 1000100) (Int.negSucc 1000099) (Int.ofNat 0) rfl
   have q1091 := Oom.fuse_pos _ _ _ _ _ _ q1090 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1088)
   have q1092 := Oom.fuse_left _ _ _ _ _ _ q995 q1002 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1093 := Oom.fuse_cancel _ _ _ _ _ _ q1092 q990 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1094 := Oom.fuse_both _ _ _ _ _ _ q1093 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000099) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   have q1095 := Oom.fuse_neg _ _ _ _ _ _ q1094 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1091
   have q1096 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1006 q1095)
   have q1097 := Oom.fuse_cancel _ _ _ _ _ _ q1053 q990 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1098 := Oom.fuse_both _ _ _ _ _ _ q1097 Oom.dotU (Int.ofNat 1000100) (Int.negSucc 1000099) (Int.ofNat 0) rfl
   have q1099 := Oom.fuse_pos _ _ _ _ _ _ q1098 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1096
   have q1100 := Oom.fuse_neg _ _ _ _ _ _ q998 rfl rfl rfl true true q1099
   have q1101 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
   have q1103 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q10))
   have q1108 := fun (q1105 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q917 (Oom.dot (Int.ofNat 1) q895 (Oom.dot (Int.ofNat 1) q708 Oom.dotZ))))) (q1106 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q917 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q707 q894 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q917 _ _ _ (@Oom.Order.step _ _ q708 q895 _ _ rfl) rfl) q1105) q1106
   have q1110 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + width Prop + width α))
   have q1116 := fun (q1113 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q598 (Oom.dot (Int.ofNat 1) q544 q27)))) (q1114 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q598 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q543 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q598 _ _ _ (@Oom.Order.step _ _ q24 q544 _ q27 rfl) rfl) q1113) q1114
   have q1121 := fun (q1118 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q522 (Oom.dot (Int.ofNat 1) q497 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ))))) (q1119 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q522 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q521)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q522 _ _ _ (@Oom.Order.step _ _ _ q497 _ _ rfl) rfl) q1118) q1119
   have q1123 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q410 + 1)))
   have q1126 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q314 + 1)))
   have q1132 := fun (q1129 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q244 (Oom.dot (Int.ofNat 1) q216 (Oom.dot (Int.ofNat 1) q170 Oom.dotZ))))) (q1130 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q244 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q3)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q244 _ _ _ (@Oom.Order.step _ _ q170 q216 _ _ rfl) rfl) q1129) q1130
   have q1133 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + q2)))
   let q1137 := Oom.dot (Int.ofNat 1) q74 q709
   let q1138 := Oom.dot (Int.negSucc 0) q1009 q709
   let q1139 := Oom.dot (Int.ofNat 1) q74 q27
   have q1151 := Oom.fuse_left _ _ _ _ _ _ q235 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1152 := Oom.fuse_cancel _ _ _ _ _ _ q1151 q1009 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1153 := Oom.fuse_both _ _ _ _ _ _ q1152 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000099) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q1155 := Oom.fuse_left _ _ _ _ _ _ q1053 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1156 := Oom.fuse_left _ _ _ _ _ _ q1155 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1157 := Oom.fuse_cancel _ _ _ _ _ _ q1156 q1009 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1158 := Oom.fuse_both _ _ _ _ _ _ q1157 Oom.dotU (Int.ofNat 1000019) (Int.negSucc 1000099) (Int.negSucc 80) (@Eq.refl ℤ (Int.negSucc 80))
   have q1161 := Oom.fuse_left _ _ _ _ _ _ q1053 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1162 := Oom.fuse_cancel _ _ _ _ _ _ q1161 q1009 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1163 := Oom.fuse_both _ _ _ _ _ _ q1162 Oom.dotU (Int.ofNat 1000021) (Int.negSucc 1000099) (Int.negSucc 78) (@Eq.refl ℤ (Int.negSucc 78))
   have q1165 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 80)
   have q1166 := Oom.fuse_cancel _ _ _ _ _ _ q1165 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1167 := Oom.fuse_cancel _ _ _ _ _ _ q1166 q1009 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1168 := Oom.fuse_both _ _ _ _ _ _ q1167 Oom.dotU (Int.ofNat 1000020) (Int.negSucc 1000099) (Int.negSucc 0) rfl
   have q1170 := Oom.fuse_left _ _ _ _ _ _ q609 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1171 := Oom.fuse_cancel _ _ _ _ _ _ q1170 q1009 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1172 := Oom.fuse_both _ _ _ _ _ _ q1171 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000099) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q1174 := Oom.fuse_left _ _ _ _ _ _ q609 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1175 := Oom.fuse_left _ _ _ _ _ _ q1174 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1176 := Oom.fuse_cancel _ _ _ _ _ _ q1175 q1009 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1177 := Oom.fuse_both _ _ _ _ _ _ q1176 Oom.dotU (Int.ofNat 14) (Int.negSucc 1000099) (Int.negSucc 1000085) (@Eq.refl ℤ (Int.negSucc 1000085))
   have q1179 := Oom.fuse_right _ _ _ _ _ _ q118 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1180 := Oom.fuse_left _ _ _ _ _ _ q1179 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1181 := Oom.fuse_cancel _ _ _ _ _ _ q1180 q1009 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1182 := Oom.fuse_both _ _ _ _ _ _ q1181 Oom.dotU (Int.ofNat 14) (Int.negSucc 1000099) (Int.negSucc 1000085) (@Eq.refl ℤ (Int.negSucc 1000085))
   have q1186 := fun (q1135 : Oom.Miss false q1050 → False) (q1136 : Oom.Miss false q1014 → Oom.Miss false q131 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 q130)) → Oom.Miss true (Oom.dot
     (Int.ofNat 1000019) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 (Oom.dot (Int.negSucc 0) q127 q1137))) → Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 (Oom.dot
     (Int.negSucc 0) q127 q709))) → Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU q1138) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 (Oom.dot (Int.negSucc 0) q127 q27))) → Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 (Oom.dot (Int.negSucc 0) q127 q1139))) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 (Oom.dot (Int.negSucc 0) q127 q29))) → False)
     (q1140 : Oom.Miss false q81) (q1141 : Oom.Miss false q131) (q1142 : Oom.Miss true (Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q127 q50))) (q1143 : Oom.Miss true (Oom.dot (Int.negSucc 80) Oom.dotU (Oom.dot
     (Int.negSucc 0) q127 q75))) (q1144 : Oom.Miss true (Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q127 q52))) (q1145 : Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q127 q78)))
     (q1146 : Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q127 q53))) => have q1148 := (fun (q1147 : Oom.Miss false q1050) => q1135 q1147 :); have q1160 := (Oom.weaken true false (Int.negSucc 78)
     (Int.negSucc 0) q130 rfl q1141 :); have q1185 := (fun (q1149 : Oom.Holds false q1050) => have q1150 := (Oom.fuse_pos _ _ _ _ _ _ q1077 rfl rfl rfl false _ q1140 q1149 :); have q1154 := (Oom.fuse_pos _ _ _ _ _ _ q1153
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1142 q1149 :); have q1159 := (Oom.fuse_pos _ _ _ _ _ _ q1158 rfl rfl rfl true _ q1143 q1149 :); have q1164 := (Oom.fuse_pos _ _ _ _ _ _ q1163 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1160 q1149 :); have q1169 := (Oom.fuse_pos _ _ _ _ _ _ q1168 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1149 :); have q1173 := (Oom.fuse_pos _ _ _ _ _ _ q1172
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1144 q1149 :); have q1178 := (Oom.fuse_pos _ _ _ _ _ _ q1177 rfl rfl rfl true _ q1145 q1149 :);
     have q1183 := (Oom.fuse_pos _ _ _ _ _ _ q1182 rfl rfl rfl true _ q1146 q1149 :); (q1136 q1150 q1141 q1154 q1159 q1164 q1169 q1173 q1178 q1183 :) :); (Oom.pivot _ _ q1148 q1185 :)
   let q1188 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1059 q130)
   let q1190 := Oom.dot (Int.negSucc 0) q1009 q1137
   let q1191 := Oom.dot (Int.ofNat 1) q127 q709
   let q1192 := Oom.dot (Int.negSucc 0) q1009 q1191
   let q1193 := Oom.dot (Int.negSucc 0) q1009 q27
   let q1194 := Oom.dot (Int.negSucc 0) q1009 q1139
   let q1195 := Oom.dot (Int.negSucc 0) q1009 q29
   have q1208 := Oom.fuse_right _ _ _ _ _ _ q37 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1209 := Oom.fuse_cancel _ _ _ _ _ _ q1208 q1059 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1210 := Oom.fuse_both _ _ _ _ _ _ q1209 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1212 := Oom.fuse_left _ _ _ _ _ _ q1208 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1213 := Oom.fuse_cancel _ _ _ _ _ _ q1212 q1059 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1214 := Oom.fuse_both _ _ _ _ _ _ q1213 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1216 := Oom.fuse_left _ _ _ _ _ _ q1023 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1217 := Oom.fuse_right _ _ _ _ _ _ q1216 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1218 := Oom.fuse_left _ _ _ _ _ _ q1217 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1219 := Oom.fuse_cancel _ _ _ _ _ _ q1218 q1059 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1220 := Oom.fuse_both _ _ _ _ _ _ q1219 Oom.dotU (Int.ofNat 1000019) (Int.ofNat 0) (Int.ofNat 1000019) rfl
   have q1222 := Oom.fuse_right _ _ _ _ _ _ q1023 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1223 := Oom.fuse_left _ _ _ _ _ _ q1222 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1224 := Oom.fuse_cancel _ _ _ _ _ _ q1223 q1059 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1225 := Oom.fuse_both _ _ _ _ _ _ q1224 Oom.dotU (Int.ofNat 1000021) (Int.ofNat 0) (Int.ofNat 1000021) (@Eq.refl ℤ (Int.ofNat 1000021))
   have q1227 := Oom.fuse_cancel _ _ _ _ _ _ q1023 q127 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1228 := Oom.fuse_left _ _ _ _ _ _ q1227 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1229 := Oom.fuse_cancel _ _ _ _ _ _ q1228 q1059 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1230 := Oom.fuse_both _ _ _ _ _ _ q1229 Oom.dotU (Int.ofNat 1000020) (Int.ofNat 0) (Int.ofNat 1000020) rfl
   have q1232 := Oom.fuse_right _ _ _ _ _ _ q111 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1233 := Oom.fuse_left _ _ _ _ _ _ q1232 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1234 := Oom.fuse_cancel _ _ _ _ _ _ q1233 q1059 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1235 := Oom.fuse_both _ _ _ _ _ _ q1234 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1237 := Oom.fuse_left _ _ _ _ _ _ q111 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1238 := Oom.fuse_right _ _ _ _ _ _ q1237 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1239 := Oom.fuse_left _ _ _ _ _ _ q1238 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1240 := Oom.fuse_cancel _ _ _ _ _ _ q1239 q1059 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1241 := Oom.fuse_both _ _ _ _ _ _ q1240 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q1243 := Oom.fuse_right _ _ _ _ _ _ q118 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1244 := Oom.fuse_left _ _ _ _ _ _ q1243 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1245 := Oom.fuse_cancel _ _ _ _ _ _ q1244 q1059 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1246 := Oom.fuse_both _ _ _ _ _ _ q1245 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1250 := fun (q1187 : Oom.Miss false q1188 → False) (q1189 : Oom.Miss false q1014 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1071) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1059 q1010)) → Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot (Int.negSucc 0) q1059 q1190)) → Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1059 q1138)) → Oom.Miss true
     (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1059 q1192)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1059 q1193)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1059 q1194)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1059 q1195)) → False) (q1196 : Oom.Miss false q1014) (q1197 : Oom.Miss false q131) (q1198 : Oom.Miss true (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 q130))) (q1199 : Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 (Oom.dot (Int.negSucc 0) q127 q1137)))) (q1200 : Oom.Miss true (Oom.dot
     (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 (Oom.dot (Int.negSucc 0) q127 q709)))) (q1201 : Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU q1138)) (q1202 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1009 (Oom.dot (Int.negSucc 0) q127 q27)))) (q1203 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 (Oom.dot (Int.negSucc 0) q127 q1139)))) (q1204 : Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 (Oom.dot (Int.negSucc 0) q127 q29)))) => have q1206 := (fun (q1205 : Oom.Miss false q1188) => q1187 q1205 :); have q1249 := (fun (q1207 : Oom.Holds false q1188) =>
     have q1211 := (Oom.fuse_pos _ _ _ _ _ _ q1210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1197 q1207 :); have q1215 := (Oom.fuse_pos _ _ _ _ _ _ q1214 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1198 q1207 :); have q1221 := (Oom.fuse_pos _ _ _ _ _ _ q1220 rfl rfl rfl true _ q1199 q1207 :); have q1226 := (Oom.fuse_pos _ _ _ _ _ _ q1225 rfl rfl rfl true _ q1200 q1207 :);
     have q1231 := (Oom.fuse_pos _ _ _ _ _ _ q1230 rfl rfl rfl true _ q1201 q1207 :); have q1236 := (Oom.fuse_pos _ _ _ _ _ _ q1235 rfl rfl rfl true _ q1202 q1207 :);
     have q1242 := (Oom.fuse_pos _ _ _ _ _ _ q1241 rfl rfl rfl true _ q1203 q1207 :); have q1247 := (Oom.fuse_pos _ _ _ _ _ _ q1246 rfl rfl rfl true _ q1204 q1207 :); (q1189 q1196 q1211 q1215 q1221 q1226 q1231 q1236 q1242 q1247 :) :);
     (Oom.pivot _ _ q1206 q1249 :)
   have q1265 := Oom.fuse_right _ _ _ _ _ _ q37 q1059 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1266 := Oom.fuse_cancel _ _ _ _ _ _ q1265 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1267 := Oom.fuse_both _ _ _ _ _ _ q1266 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1269 := Oom.fuse_left _ _ _ _ _ _ q37 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1270 := Oom.fuse_right _ _ _ _ _ _ q1269 q1059 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1271 := Oom.fuse_cancel _ _ _ _ _ _ q1270 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1272 := Oom.fuse_both _ _ _ _ _ _ q1271 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1274 := Oom.fuse_left _ _ _ _ _ _ q1216 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1275 := Oom.fuse_right _ _ _ _ _ _ q1274 q1059 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1276 := Oom.fuse_cancel _ _ _ _ _ _ q1275 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1277 := Oom.fuse_both _ _ _ _ _ _ q1276 Oom.dotU (Int.ofNat 1000019) (Int.ofNat 0) (Int.ofNat 1000019) (@Eq.refl ℤ (Int.ofNat 1000019))
   have q1279 := Oom.fuse_right _ _ _ _ _ _ q1024 q1059 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1280 := Oom.fuse_cancel _ _ _ _ _ _ q1279 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1281 := Oom.fuse_both _ _ _ _ _ _ q1280 Oom.dotU (Int.ofNat 1000021) (Int.ofNat 0) (Int.ofNat 1000021) (@Eq.refl ℤ (Int.ofNat 1000021))
   have q1283 := Oom.fuse_left _ _ _ _ _ _ q1023 q127 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1284 := Oom.fuse_left _ _ _ _ _ _ q1283 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1285 := Oom.fuse_right _ _ _ _ _ _ q1284 q1059 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1286 := Oom.fuse_cancel _ _ _ _ _ _ q1285 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1287 := Oom.fuse_both _ _ _ _ _ _ q1286 Oom.dotU (Int.ofNat 1000020) (Int.ofNat 0) (Int.ofNat 1000020) rfl
   have q1289 := Oom.fuse_left _ _ _ _ _ _ q111 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1290 := Oom.fuse_right _ _ _ _ _ _ q1289 q1059 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1291 := Oom.fuse_cancel _ _ _ _ _ _ q1290 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1292 := Oom.fuse_both _ _ _ _ _ _ q1291 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1294 := Oom.fuse_left _ _ _ _ _ _ q1237 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1295 := Oom.fuse_right _ _ _ _ _ _ q1294 q1059 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1296 := Oom.fuse_cancel _ _ _ _ _ _ q1295 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1297 := Oom.fuse_both _ _ _ _ _ _ q1296 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1299 := Oom.fuse_left _ _ _ _ _ _ q118 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1300 := Oom.fuse_right _ _ _ _ _ _ q1299 q1059 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1301 := Oom.fuse_cancel _ _ _ _ _ _ q1300 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1302 := Oom.fuse_both _ _ _ _ _ _ q1301 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1306 := fun (q1251 : Oom.Miss false q1072 → False) (q1252 : Oom.Miss false q1014 → Oom.Miss false q1016 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1011) → Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1008 q1190)) → Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 q1138)) → Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 q1192)) → Oom.Miss true
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 q1193)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 q1194)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1008 q1195)) → False) (q1253 : Oom.Miss false q1014) (q1254 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1071)) (q1255 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1059 q1010)))
     (q1256 : Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot (Int.negSucc 0) q1059 q1190))) (q1257 : Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1059 q1138))) (q1258 : Oom.Miss true (Oom.dot
     (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1059 q1192))) (q1259 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1059 q1193))) (q1260 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1059 q1194))) (q1261 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1059 q1195))) => have q1263 := (fun (q1262 : Oom.Miss false q1072) => q1251 q1262 :); have q1305 := (fun
     (q1264 : Oom.Holds false q1072) => have q1268 := (Oom.fuse_pos _ _ _ _ _ _ q1267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1254 q1264 :);
     have q1273 := (Oom.fuse_pos _ _ _ _ _ _ q1272 rfl rfl rfl true _ q1255 q1264 :); have q1278 := (Oom.fuse_pos _ _ _ _ _ _ q1277 rfl rfl rfl true _ q1256 q1264 :); have q1282 := (Oom.fuse_pos _ _ _ _ _ _ q1281 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1257 q1264 :); have q1288 := (Oom.fuse_pos _ _ _ _ _ _ q1287 rfl rfl rfl true _ q1258 q1264 :); have q1293 := (Oom.fuse_pos _ _ _ _ _ _ q1292 rfl rfl rfl true _ q1259 q1264 :);
     have q1298 := (Oom.fuse_pos _ _ _ _ _ _ q1297 rfl rfl rfl true _ q1260 q1264 :); have q1303 := (Oom.fuse_pos _ _ _ _ _ _ q1302 rfl rfl rfl true _ q1261 q1264 :); (q1252 q1253 q1268 q1273 q1278 q1282 q1288 q1293 q1298 q1303 :) :);
     (Oom.pivot _ _ q1263 q1305 :)
   have q1321 := Oom.fuse_right _ _ _ _ _ _ q37 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1322 := Oom.fuse_right _ _ _ _ _ _ q1321 q1008 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1323 := Oom.fuse_cancel _ _ _ _ _ _ q1322 q1002 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1324 := Oom.fuse_both _ _ _ _ _ _ q1323 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q1326 := Oom.fuse_right _ _ _ _ _ _ q1216 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1327 := Oom.fuse_right _ _ _ _ _ _ q1326 q1008 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1328 := Oom.fuse_cancel _ _ _ _ _ _ q1327 q1002 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1329 := Oom.fuse_both _ _ _ _ _ _ q1328 Oom.dotU (Int.ofNat 1000019) (Int.ofNat 0) (Int.ofNat 1000019) (@Eq.refl ℤ (Int.ofNat 1000019))
   have q1331 := Oom.fuse_right _ _ _ _ _ _ q1023 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1332 := Oom.fuse_right _ _ _ _ _ _ q1331 q1008 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1333 := Oom.fuse_cancel _ _ _ _ _ _ q1332 q1002 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1334 := Oom.fuse_both _ _ _ _ _ _ q1333 Oom.dotU (Int.ofNat 1000021) (Int.ofNat 0) (Int.ofNat 1000021) (@Eq.refl ℤ (Int.ofNat 1000021))
   have q1336 := Oom.fuse_right _ _ _ _ _ _ q1283 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1337 := Oom.fuse_right _ _ _ _ _ _ q1336 q1008 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1338 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q1002 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1339 := Oom.fuse_both _ _ _ _ _ _ q1338 Oom.dotU (Int.ofNat 1000020) (Int.ofNat 0) (Int.ofNat 1000020) (@Eq.refl ℤ (Int.ofNat 1000020))
   have q1341 := Oom.fuse_right _ _ _ _ _ _ q111 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1342 := Oom.fuse_right _ _ _ _ _ _ q1341 q1008 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1343 := Oom.fuse_cancel _ _ _ _ _ _ q1342 q1002 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1344 := Oom.fuse_both _ _ _ _ _ _ q1343 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1346 := Oom.fuse_right _ _ _ _ _ _ q1237 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1347 := Oom.fuse_right _ _ _ _ _ _ q1346 q1008 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1348 := Oom.fuse_cancel _ _ _ _ _ _ q1347 q1002 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1349 := Oom.fuse_both _ _ _ _ _ _ q1348 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1351 := Oom.fuse_right _ _ _ _ _ _ q118 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1352 := Oom.fuse_right _ _ _ _ _ _ q1351 q1008 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1353 := Oom.fuse_cancel _ _ _ _ _ _ q1352 q1002 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1354 := Oom.fuse_both _ _ _ _ _ _ q1353 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1357 := fun (q1307 : Oom.Miss false q1012 → Oom.Miss false q1014 → Oom.Miss false q1016 → False) (q1308 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1003) → Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1002 q1137)) → Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1002 q709)) → Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1002 q1191)) → Oom.Miss true
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1002 q27)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1002 q1139)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1002 q29)) → False) (q1309 : Oom.Miss false q1014) (q1310 : Oom.Miss false q1016) (q1311 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1011)) (q1312 : Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1008 q1190))) (q1313 : Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 q1138))) (q1314 : Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 q1192)))
     (q1315 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 q1193))) (q1316 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 q1194))) (q1317 : Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 q1195))) => have q1319 := (fun (q1318 : Oom.Miss false q1012) => q1307 q1318 q1309 q1310 :); have q1356 := (fun (q1320 : Oom.Holds false q1012) =>
     have q1325 := (Oom.fuse_pos _ _ _ _ _ _ q1324 rfl rfl rfl true _ q1311 q1320 :); have q1330 := (Oom.fuse_pos _ _ _ _ _ _ q1329 rfl rfl rfl true _ q1312 q1320 :);
     have q1335 := (Oom.fuse_pos _ _ _ _ _ _ q1334 rfl rfl rfl true _ q1313 q1320 :); have q1340 := (Oom.fuse_pos _ _ _ _ _ _ q1339 rfl rfl rfl true _ q1314 q1320 :);
     have q1345 := (Oom.fuse_pos _ _ _ _ _ _ q1344 rfl rfl rfl true _ q1315 q1320 :); have q1350 := (Oom.fuse_pos _ _ _ _ _ _ q1349 rfl rfl rfl true _ q1316 q1320 :);
     have q1355 := (Oom.fuse_pos _ _ _ _ _ _ q1354 rfl rfl rfl true _ q1317 q1320 :); (q1308 q1325 q1330 q1335 q1340 q1345 q1350 q1355 :) :); (Oom.pivot _ _ q1319 q1356 :)
   let q1360 := Oom.dot (Int.ofNat 1) Oom.dotU q991
   let q1361 := Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot (Int.negSucc 0) q990 q1137)
   let q1362 := Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q990 q709)
   let q1363 := Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q990 q1191)
   let q1364 := Oom.dot (Int.negSucc 0) q990 q27
   let q1365 := Oom.dot (Int.ofNat 1) Oom.dotU q1364
   let q1366 := Oom.dot (Int.negSucc 0) q990 q1139
   let q1367 := Oom.dot (Int.negSucc 0) q990 q29
   have q1378 := Oom.fuse_right _ _ _ _ _ _ q37 q1002 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1379 := Oom.fuse_cancel _ _ _ _ _ _ q1378 q990 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1380 := Oom.fuse_both _ _ _ _ _ _ q1379 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q1382 := Oom.fuse_right _ _ _ _ _ _ q1216 q1002 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1383 := Oom.fuse_cancel _ _ _ _ _ _ q1382 q990 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1384 := Oom.fuse_both _ _ _ _ _ _ q1383 Oom.dotU (Int.ofNat 1000019) (Int.ofNat 0) (Int.ofNat 1000019) (@Eq.refl ℤ (Int.ofNat 1000019))
   have q1386 := Oom.fuse_right _ _ _ _ _ _ q1023 q1002 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1387 := Oom.fuse_cancel _ _ _ _ _ _ q1386 q990 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1388 := Oom.fuse_both _ _ _ _ _ _ q1387 Oom.dotU (Int.ofNat 1000021) (Int.ofNat 0) (Int.ofNat 1000021) (@Eq.refl ℤ (Int.ofNat 1000021))
   have q1390 := Oom.fuse_right _ _ _ _ _ _ q1283 q1002 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1391 := Oom.fuse_cancel _ _ _ _ _ _ q1390 q990 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1392 := Oom.fuse_both _ _ _ _ _ _ q1391 Oom.dotU (Int.ofNat 1000020) (Int.ofNat 0) (Int.ofNat 1000020) (@Eq.refl ℤ (Int.ofNat 1000020))
   have q1394 := Oom.fuse_right _ _ _ _ _ _ q111 q1002 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1395 := Oom.fuse_cancel _ _ _ _ _ _ q1394 q990 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1396 := Oom.fuse_both _ _ _ _ _ _ q1395 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1398 := Oom.fuse_right _ _ _ _ _ _ q1237 q1002 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1399 := Oom.fuse_cancel _ _ _ _ _ _ q1398 q990 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1400 := Oom.fuse_both _ _ _ _ _ _ q1399 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1402 := Oom.fuse_right _ _ _ _ _ _ q118 q1002 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1403 := Oom.fuse_cancel _ _ _ _ _ _ q1402 q990 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1404 := Oom.fuse_both _ _ _ _ _ _ q1403 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1407 := fun (q1358 : Oom.Miss false q1004 → False) (q1359 : Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → Oom.Miss true q1365 → Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU q1366) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q1367) → False) (q1368 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1003)) (q1369 : Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1002 q1137))) (q1370 : Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1002 q709))) (q1371 : Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1002 q1191)))
     (q1372 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1002 q27))) (q1373 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1002 q1139))) (q1374 : Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1002 q29))) => have q1376 := (fun (q1375 : Oom.Miss false q1004) => q1358 q1375 :); have q1406 := (fun (q1377 : Oom.Holds false q1004) => have q1381 := (Oom.fuse_pos _ _ _ _ _ _ q1380
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1368 q1377 :); have q1385 := (Oom.fuse_pos _ _ _ _ _ _ q1384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1369 q1377 :);
     have q1389 := (Oom.fuse_pos _ _ _ _ _ _ q1388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1370 q1377 :); have q1393 := (Oom.fuse_pos _ _ _ _ _ _ q1392 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1371 q1377 :); have q1397 := (Oom.fuse_pos _ _ _ _ _ _ q1396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1372 q1377 :); have q1401 := (Oom.fuse_pos _ _ _ _ _ _ q1400
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1373 q1377 :); have q1405 := (Oom.fuse_pos _ _ _ _ _ _ q1404 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1374 q1377 :);
     (q1359 q1381 q1385 q1389 q1393 q1397 q1401 q1405 :) :); (Oom.pivot _ _ q1376 q1406 :)
   let q1410 := Oom.dot (Int.ofNat 7) Oom.dotU q1366
   let q1411 := Oom.dot (Int.ofNat 7) Oom.dotU q1367
   let q1412 := Oom.dot (Int.negSucc 0) q990 q75
   have q1424 := Oom.fuse_left _ _ _ _ _ _ q186 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1425 := Oom.fuse_cancel _ _ _ _ _ _ q1424 q170 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1426 := Oom.fuse_both _ _ _ _ _ _ q1425 Oom.dotU (Int.ofNat 2) (Int.ofNat 12) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q1428 := Oom.fuse_left _ _ _ _ _ _ q191 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1429 := Oom.fuse_left _ _ _ _ _ _ q1428 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1430 := Oom.fuse_cancel _ _ _ _ _ _ q1429 q170 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1431 := Oom.fuse_both _ _ _ _ _ _ q1430 Oom.dotU (Int.ofNat 2) (Int.ofNat 12) (Int.ofNat 14) rfl
   have q1436 := fun (q1408 : Oom.Miss false q171 → False) (q1409 : Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → Oom.Miss true q1365 → Oom.Miss true q1410 → Oom.Miss true q1411 → Oom.Miss true
     (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q170 (Oom.dot (Int.negSucc 0) q990 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q170 q1412)) → False)
     (q1413 : Oom.Miss true q1360) (q1414 : Oom.Miss true q1361) (q1415 : Oom.Miss true q1362) (q1416 : Oom.Miss true q1363) (q1417 : Oom.Miss true q1365) (q1418 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q1366))
     (q1419 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q1367)) => have q1422 := (Oom.weaken true true (Int.ofNat 7) (Int.ofNat 14) q1366 rfl q1418 :); have q1423 := (Oom.weaken true true (Int.ofNat 7)
     (Int.ofNat 14) q1367 rfl q1419 :); have q1434 := (fun (q1421 : Oom.Holds false q171) => have q1427 := (Oom.fuse_pos _ _ _ _ _ _ q1426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1419 q1421 :);
     have q1432 := (Oom.fuse_pos _ _ _ _ _ _ q1431 rfl rfl rfl true _ q1418 q1421 :); (q1409 q1413 q1414 q1415 q1416 q1417 q1422 q1423 q1427 q1432 :) :); (Oom.pivot _ _ (fun (q1420 : Oom.Miss false q171) => q1408 q1420) q1434 :)
   let q1438 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q216 (Oom.dot (Int.ofNat 1) q170 q991))
   have q1453 := Oom.fuse_right _ _ _ _ _ _ q38 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1454 := Oom.fuse_right _ _ _ _ _ _ q1453 q170 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1455 := Oom.fuse_cancel _ _ _ _ _ _ q1454 q216 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1456 := Oom.fuse_both _ _ _ _ _ _ q1455 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1458 := Oom.fuse_right _ _ _ _ _ _ q146 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1459 := Oom.fuse_right _ _ _ _ _ _ q1458 q170 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1460 := Oom.fuse_cancel _ _ _ _ _ _ q1459 q216 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1461 := Oom.fuse_both _ _ _ _ _ _ q1460 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1464 := fun (q1437 : Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → Oom.Miss true q1365 → Oom.Miss true q1410 → Oom.Miss true q1411 → Oom.Miss true q1438 → False) (q1439 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q216 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q216 q75)) → False) (q1440 : Oom.Miss true q1360)
     (q1441 : Oom.Miss true q1361) (q1442 : Oom.Miss true q1362) (q1443 : Oom.Miss true q1363) (q1444 : Oom.Miss true q1365) (q1445 : Oom.Miss true q1410) (q1446 : Oom.Miss true q1411) (q1447 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU
     (Oom.dot (Int.ofNat 1) q170 (Oom.dot (Int.negSucc 0) q990 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))) (q1448 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q170 q1412))) => have q1451 := (fun
     (q1449 : Oom.Miss true q1438) => q1437 q1440 q1441 q1442 q1443 q1444 q1445 q1446 q1449 :); have q1463 := (fun (q1452 : Oom.Holds true q1438) => have q1457 := (Oom.fuse_pos _ _ _ _ _ _ q1456 rfl rfl rfl false _ q1447 q1452 :);
     have q1462 := (Oom.fuse_pos _ _ _ _ _ _ q1461 rfl rfl rfl false _ q1448 q1452 :); (q1439 q1457 q1462 :) :); (Oom.pivot _ _ q1451 q1463 :)
   let q1466 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q244 q991)
   have q1480 := Oom.fuse_right _ _ _ _ _ _ q37 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1481 := Oom.fuse_left _ _ _ _ _ _ q1480 q170 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1482 := Oom.fuse_left _ _ _ _ _ _ q1481 q216 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1483 := Oom.fuse_cancel _ _ _ _ _ _ q1482 q244 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1484 := Oom.fuse_both _ _ _ _ _ _ q1483 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1487 := Oom.fuse_cancel _ _ _ _ _ _ q1480 q244 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1488 := Oom.fuse_both _ _ _ _ _ _ q1487 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1491 := fun (q1465 : Oom.Miss true q1466 → Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → Oom.Miss true q1365 → Oom.Miss true q1410 → Oom.Miss true q1411 → False) (q1467 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q244 (Oom.dot (Int.ofNat 1) q216 (Oom.dot (Int.ofNat 1) q170 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q244 Oom.dotZ)) → False)
     (q1468 : Oom.Miss true q1360) (q1469 : Oom.Miss true q1361) (q1470 : Oom.Miss true q1362) (q1471 : Oom.Miss true q1363) (q1472 : Oom.Miss true q1365) (q1473 : Oom.Miss true q1410) (q1474 : Oom.Miss true q1411)
     (q1475 : Oom.Miss true q1438) => have q1478 := (fun (q1476 : Oom.Miss true q1466) => q1465 q1476 q1468 q1469 q1470 q1471 q1472 q1473 q1474 :); have q1486 := (Oom.weaken true true (Int.ofNat 0) (Int.ofNat 1) q991 rfl q1468 :);
     have q1490 := (fun (q1479 : Oom.Holds true q1466) => have q1485 := (Oom.fuse_pos _ _ _ _ _ _ q1484 rfl rfl rfl false _ q1475 q1479 :); have q1489 := (Oom.fuse_pos _ _ _ _ _ _ q1488 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1486 q1479 :); (q1467 q1485 q1489 :) :); (Oom.pivot _ _ q1478 q1490 :)
   let q1494 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q269 q991)
   have q1505 := Oom.fuse_left _ _ _ _ _ _ q37 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1506 := Oom.fuse_right _ _ _ _ _ _ q1505 q244 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1507 := Oom.fuse_cancel _ _ _ _ _ _ q1506 q269 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1508 := Oom.fuse_both _ _ _ _ _ _ q1507 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1513 := fun (q1492 : Oom.Miss false q270 → False)
     (q1493 : Oom.Miss true q1494 → Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → Oom.Miss true q1365 → Oom.Miss true q1410 → Oom.Miss true q1411 → False) (q1495 : Oom.Miss true q1466)
     (q1496 : Oom.Miss true q1360) (q1497 : Oom.Miss true q1361) (q1498 : Oom.Miss true q1362) (q1499 : Oom.Miss true q1363) (q1500 : Oom.Miss true q1365) (q1501 : Oom.Miss true q1410) (q1502 : Oom.Miss true q1411) => have q1511 := (fun
     (q1504 : Oom.Holds false q270) => have q1509 := (Oom.fuse_pos _ _ _ _ _ _ q1508 rfl rfl rfl true _ q1495 q1504 :); (q1493 q1509 q1496 q1497 q1498 q1499 q1500 q1501 q1502 :) :);
     (Oom.pivot _ _ (fun (q1503 : Oom.Miss false q270) => q1492 q1503) q1511 :)
   let q1516 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1366)
   let q1517 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1367)
   have q1529 := Oom.fuse_left _ _ _ _ _ _ q1237 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1530 := Oom.fuse_cancel _ _ _ _ _ _ q1529 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1531 := Oom.fuse_both _ _ _ _ _ _ q1530 Oom.dotU (Int.ofNat 3) (Int.ofNat 4) (Int.ofNat 7) rfl
   have q1533 := Oom.fuse_left _ _ _ _ _ _ q118 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1534 := Oom.fuse_cancel _ _ _ _ _ _ q1533 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1535 := Oom.fuse_both _ _ _ _ _ _ q1534 Oom.dotU (Int.ofNat 3) (Int.ofNat 4) (Int.ofNat 7) rfl
   have q1539 := fun (q1514 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q1515 : Oom.Miss true q1494 → Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → Oom.Miss true q1365 → Oom.Miss true q1516 → Oom.Miss true q1517 → False) (q1518 : Oom.Miss true q1494)
     (q1519 : Oom.Miss true q1360) (q1520 : Oom.Miss true q1361) (q1521 : Oom.Miss true q1362) (q1522 : Oom.Miss true q1363) (q1523 : Oom.Miss true q1365) (q1524 : Oom.Miss true q1410) (q1525 : Oom.Miss true q1411) => have q1527 := (fun
     (q1526 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q1514 q1526 :); have q1538 := (fun (q1528 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 16) Oom.dotZ))) => have q1532 := (Oom.fuse_pos _ _ _ _ _ _ q1531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1524 q1528 :); have q1536 := (Oom.fuse_pos _ _ _ _ _ _ q1535 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1525 q1528 :); (q1515 q1518 q1519 q1520 q1521 q1522 q1523 q1532 q1536 :) :); (Oom.pivot _ _ q1527 q1538 :)
   let q1542 := Oom.dot (Int.ofNat 1) (Oom.L 16) q1364
   have q1553 := Oom.fuse_right _ _ _ _ _ _ q111 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1554 := Oom.fuse_left _ _ _ _ _ _ q1553 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1555 := Oom.fuse_left _ _ _ _ _ _ q1554 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1556 := Oom.fuse_cancel _ _ _ _ _ _ q1555 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1557 := Oom.fuse_both _ _ _ _ _ _ q1556 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q1562 := fun (q1540 : Oom.Miss false q316 → False)
     (q1541 : Oom.Miss true q1494 → Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → Oom.Miss true q1365 → Oom.Miss true q1516 → Oom.Miss true q1517 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU
     (Oom.dot (Int.ofNat 1) q315 q1542)) → False) (q1543 : Oom.Miss true q1494) (q1544 : Oom.Miss true q1360) (q1545 : Oom.Miss true q1361) (q1546 : Oom.Miss true q1362) (q1547 : Oom.Miss true q1363) (q1548 : Oom.Miss true q1365)
     (q1549 : Oom.Miss true q1516) (q1550 : Oom.Miss true q1517) => have q1560 := (fun (q1552 : Oom.Holds false q316) => have q1558 := (Oom.fuse_pos _ _ _ _ _ _ q1557 rfl rfl rfl true _ q1549 q1552 :);
     (q1541 q1543 q1544 q1545 q1546 q1547 q1548 q1549 q1550 q1558 :) :); (Oom.pivot _ _ (fun (q1551 : Oom.Miss false q316) => q1540 q1551) q1560 :)
   let q1564 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q358 q1542)
   have q1579 := Oom.fuse_right _ _ _ _ _ _ q191 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1580 := Oom.fuse_right _ _ _ _ _ _ q1579 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1581 := Oom.fuse_left _ _ _ _ _ _ q1580 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1582 := Oom.fuse_cancel _ _ _ _ _ _ q1581 q358 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1583 := Oom.fuse_both _ _ _ _ _ _ q1582 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
   have q1585 := Oom.fuse_right _ _ _ _ _ _ q186 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1586 := Oom.fuse_right _ _ _ _ _ _ q1585 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1587 := Oom.fuse_cancel _ _ _ _ _ _ q1586 q358 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1588 := Oom.fuse_both _ _ _ _ _ _ q1587 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1591 := fun (q1563 : Oom.Miss true q1494 → Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → Oom.Miss true q1365 → Oom.Miss true q1564 → Oom.Miss true q1516 → Oom.Miss true q1517 → False)
     (q1565 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q358 (Oom.dot (Int.ofNat 1) q315 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q358 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q1566 : Oom.Miss true q1494) (q1567 : Oom.Miss true q1360) (q1568 : Oom.Miss true q1361) (q1569 : Oom.Miss true q1362) (q1570 : Oom.Miss true q1363) (q1571 : Oom.Miss true q1365)
     (q1572 : Oom.Miss true q1516) (q1573 : Oom.Miss true q1517) (q1574 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q315 q1542))) => have q1577 := (fun (q1575 : Oom.Miss true q1564) =>
     q1563 q1566 q1567 q1568 q1569 q1570 q1571 q1575 q1572 q1573 :); have q1590 := (fun (q1578 : Oom.Holds true q1564) => have q1584 := (Oom.fuse_pos _ _ _ _ _ _ q1583 rfl rfl rfl false _ q1574 q1578 :);
     have q1589 := (Oom.fuse_pos _ _ _ _ _ _ q1588 rfl rfl rfl false _ q1573 q1578 :); (q1565 q1584 q1589 :) :); (Oom.pivot _ _ q1577 q1590 :)
   let q1594 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q386 q1542)
   have q1606 := Oom.fuse_left _ _ _ _ _ _ q111 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1607 := Oom.fuse_left _ _ _ _ _ _ q1606 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1608 := Oom.fuse_right _ _ _ _ _ _ q1607 q358 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1609 := Oom.fuse_cancel _ _ _ _ _ _ q1608 q386 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1610 := Oom.fuse_both _ _ _ _ _ _ q1609 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
   have q1615 := fun (q1592 : Oom.Miss false q387 → False)
     (q1593 : Oom.Miss true q1494 → Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → Oom.Miss true q1365 → Oom.Miss true q1594 → Oom.Miss true q1516 → Oom.Miss true q1517 → False)
     (q1595 : Oom.Miss true q1494) (q1596 : Oom.Miss true q1360) (q1597 : Oom.Miss true q1361) (q1598 : Oom.Miss true q1362) (q1599 : Oom.Miss true q1363) (q1600 : Oom.Miss true q1365) (q1601 : Oom.Miss true q1564)
     (q1602 : Oom.Miss true q1516) (q1603 : Oom.Miss true q1517) => have q1613 := (fun (q1605 : Oom.Holds false q387) => have q1611 := (Oom.fuse_pos _ _ _ _ _ _ q1610 rfl rfl rfl true _ q1601 q1605 :);
     (q1593 q1595 q1596 q1597 q1598 q1599 q1600 q1611 q1602 q1603 :) :); (Oom.pivot _ _ (fun (q1604 : Oom.Miss false q387) => q1592 q1604) q1613 :)
   have q1632 := fun (q1616 : Oom.Miss false q412 → False) (q1617 : Oom.Miss true q1494 → Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → Oom.Miss true q1365 → Oom.Miss true q1594 → Oom.Miss true
     (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q411 q1542)) → Oom.Miss true q1517 → False) (q1618 : Oom.Miss true q1494) (q1619 : Oom.Miss true q1360) (q1620 : Oom.Miss true q1361) (q1621 : Oom.Miss true q1362)
     (q1622 : Oom.Miss true q1363) (q1623 : Oom.Miss true q1365) (q1624 : Oom.Miss true q1594) (q1625 : Oom.Miss true q1516) (q1626 : Oom.Miss true q1517) => have q1630 := (fun (q1628 : Oom.Holds false q412) =>
     q1617 q1618 q1619 q1620 q1621 q1622 q1623 q1624 (@Oom.fuse_pos _ _ _ _ q412 q1516 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q1542 q75 _ q1555 q411 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1625 q1628) q1626 :); (Oom.pivot _ _ (fun (q1627 : Oom.Miss false q412) => q1616 q1627) q1630 :)
   let q1634 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q443 q1542)
   have q1649 := Oom.fuse_left _ _ _ _ _ _ q1580 q411 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1650 := Oom.fuse_cancel _ _ _ _ _ _ q1649 q443 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1651 := Oom.fuse_both _ _ _ _ _ _ q1650 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1655 := fun (q1633 : Oom.Miss true q1494 → Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → Oom.Miss true q1365 → Oom.Miss true q1594 → Oom.Miss true q1634 → False) (q1635 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q443 (Oom.dot (Int.ofNat 1) q411 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q443 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
     (q1636 : Oom.Miss true q1494) (q1637 : Oom.Miss true q1360) (q1638 : Oom.Miss true q1361) (q1639 : Oom.Miss true q1362) (q1640 : Oom.Miss true q1363) (q1641 : Oom.Miss true q1365) (q1642 : Oom.Miss true q1594) (q1643 : Oom.Miss true
     (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q411 q1542))) (q1644 : Oom.Miss true q1517) => have q1647 := (fun (q1645 : Oom.Miss true q1634) => q1633 q1636 q1637 q1638 q1639 q1640 q1641 q1642 q1645 :); have q1654 := (fun
     (q1648 : Oom.Holds true q1634) => have q1652 := (Oom.fuse_pos _ _ _ _ _ _ q1651 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1643 q1648 :); (q1635 q1652 (@Oom.fuse_pos _ _ _ _ q1634 q1517
     (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1542 _ q1586 q443 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1644 q1648) :) :);
     (Oom.pivot _ _ q1647 q1654 :)
   have q1668 := Oom.fuse_right _ _ _ _ _ _ q1607 q443 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1669 := Oom.fuse_cancel _ _ _ _ _ _ q1668 q465 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1670 := Oom.fuse_both _ _ _ _ _ _ q1669 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1675 := fun (q1656 : Oom.Miss false q466 → False) (q1657 : Oom.Miss true q1494 → Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → Oom.Miss true q1365 → Oom.Miss true q1594 → Oom.Miss true
     (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q465 q1542)) → False) (q1658 : Oom.Miss true q1494) (q1659 : Oom.Miss true q1360) (q1660 : Oom.Miss true q1361) (q1661 : Oom.Miss true q1362) (q1662 : Oom.Miss true q1363)
     (q1663 : Oom.Miss true q1365) (q1664 : Oom.Miss true q1594) (q1665 : Oom.Miss true q1634) => have q1673 := (fun (q1667 : Oom.Holds false q466) => have q1671 := (Oom.fuse_pos _ _ _ _ _ _ q1670 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1665 q1667 :); (q1657 q1658 q1659 q1660 q1661 q1662 q1663 q1664 q1671 :) :); (Oom.pivot _ _ (fun (q1666 : Oom.Miss false q466) => q1656 q1666) q1673 :)
   let q1677 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q497 q1542)
   have q1690 := Oom.fuse_left _ _ _ _ _ _ q1580 q386 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1691 := Oom.fuse_cancel _ _ _ _ _ _ q1690 q497 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1692 := Oom.fuse_both _ _ _ _ _ _ q1691 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1694 := Oom.fuse_left _ _ _ _ _ _ q1580 q465 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1695 := Oom.fuse_cancel _ _ _ _ _ _ q1694 q497 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1696 := Oom.fuse_both _ _ _ _ _ _ q1695 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1699 := fun (q1676 : Oom.Miss true q1494 → Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → Oom.Miss true q1677 → Oom.Miss true q1365 → False) (q1678 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q497 (Oom.dot (Int.ofNat 1) q386 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q497 (Oom.dot (Int.ofNat 1) q465 Oom.dotZ))) → False)
     (q1679 : Oom.Miss true q1494) (q1680 : Oom.Miss true q1360) (q1681 : Oom.Miss true q1361) (q1682 : Oom.Miss true q1362) (q1683 : Oom.Miss true q1363) (q1684 : Oom.Miss true q1365) (q1685 : Oom.Miss true q1594) (q1686 : Oom.Miss true
     (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q465 q1542))) => have q1688 := (fun (q1687 : Oom.Miss true q1677) => q1676 q1679 q1680 q1681 q1682 q1683 q1687 q1684 :); have q1698 := (fun (q1689 : Oom.Holds true q1677) =>
     have q1693 := (Oom.fuse_pos _ _ _ _ _ _ q1692 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1685 q1689 :); have q1697 := (Oom.fuse_pos _ _ _ _ _ _ q1696 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1686 q1689 :); (q1678 q1693 q1697 :) :); (Oom.pivot _ _ q1688 q1698 :)
   let q1701 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q522 q1364)
   have q1713 := Oom.fuse_left _ _ _ _ _ _ q1579 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1714 := Oom.fuse_left _ _ _ _ _ _ q1713 q497 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1715 := Oom.fuse_cancel _ _ _ _ _ _ q1714 q522 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1716 := Oom.fuse_both _ _ _ _ _ _ q1715 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1720 := fun (q1700 : Oom.Miss true q1494 → Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → Oom.Miss true q1701 → False) (q1702 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q522 (Oom.dot (Int.ofNat 1) q497 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q522 Oom.dotZ)) → False) (q1703 : Oom.Miss true q1494)
     (q1704 : Oom.Miss true q1360) (q1705 : Oom.Miss true q1361) (q1706 : Oom.Miss true q1362) (q1707 : Oom.Miss true q1363) (q1708 : Oom.Miss true q1677) (q1709 : Oom.Miss true q1365) => have q1711 := (fun (q1710 : Oom.Miss true q1701) =>
     q1700 q1703 q1704 q1705 q1706 q1707 q1710 :); have q1719 := (fun (q1712 : Oom.Holds true q1701) => have q1717 := (Oom.fuse_pos _ _ _ _ _ _ q1716 rfl rfl rfl false _ q1708 q1712 :); (q1702 q1717 (@Oom.fuse_pos _ _ _ _ q1701 q1365
     (@Oom.fuse_both _ _ _ _ _ q1364 (@Oom.fuse_cancel _ _ _ _ q1364 q1364 q1579 q522 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1709 q1712) :) :);
     (Oom.pivot _ _ q1711 q1719 :)
   have q1731 := Oom.fuse_right _ _ _ _ _ _ q1606 q522 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1732 := Oom.fuse_cancel _ _ _ _ _ _ q1731 q544 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1733 := Oom.fuse_both _ _ _ _ _ _ q1732 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1737 := fun (q1721 : Oom.Miss false q546 → False) (q1722 : Oom.Miss true q1494 → Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) q544 q1364)) → False) (q1723 : Oom.Miss true q1494) (q1724 : Oom.Miss true q1360) (q1725 : Oom.Miss true q1361) (q1726 : Oom.Miss true q1362) (q1727 : Oom.Miss true q1363) (q1728 : Oom.Miss true q1701) =>
     have q1735 := (fun (q1730 : Oom.Holds false q546) => have q1734 := (Oom.fuse_pos _ _ _ _ _ _ q1733 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1728 q1730 :); (q1722 q1723 q1724 q1725 q1726 q1727 q1734 :) :);
     (Oom.pivot _ _ (fun (q1729 : Oom.Miss false q546) => q1721 q1729) q1735 :)
   let q1739 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q598 q991)
   have q1750 := Oom.fuse_right _ _ _ _ _ _ q111 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1751 := Oom.fuse_left _ _ _ _ _ _ q1750 q544 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1752 := Oom.fuse_cancel _ _ _ _ _ _ q1751 q598 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1753 := Oom.fuse_both _ _ _ _ _ _ q1752 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1757 := fun (q1738 : Oom.Miss true q1494 → Oom.Miss true q1739 → Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → False) (q1740 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q598 (Oom.dot (Int.ofNat 1) q544 q27))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q598 Oom.dotZ)) → False) (q1741 : Oom.Miss true q1494) (q1742 : Oom.Miss true q1360)
     (q1743 : Oom.Miss true q1361) (q1744 : Oom.Miss true q1362) (q1745 : Oom.Miss true q1363) (q1746 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q544 q1364))) => have q1748 := (fun
     (q1747 : Oom.Miss true q1739) => q1738 q1741 q1747 q1742 q1743 q1744 q1745 :); have q1756 := (fun (q1749 : Oom.Holds true q1739) => have q1754 := (Oom.fuse_pos _ _ _ _ _ _ q1753 rfl rfl rfl false _ q1746 q1749 :); (q1740 q1754
     (@Oom.fuse_pos _ _ _ _ q1739 q1360 (@Oom.fuse_both _ _ _ _ _ q991 (@Oom.fuse_cancel _ _ _ _ q991 q991 q1480 q598 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q1742 q1749) :) :); (Oom.pivot _ _ q1748 q1756 :)
   let q1760 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q618 q991)
   have q1769 := Oom.fuse_right _ _ _ _ _ _ q1505 q598 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1770 := Oom.fuse_cancel _ _ _ _ _ _ q1769 q618 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1771 := Oom.fuse_both _ _ _ _ _ _ q1770 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1775 := fun (q1758 : Oom.Miss false q620 → False) (q1759 : Oom.Miss true q1494 → Oom.Miss true q1760 → Oom.Miss true q1360 → Oom.Miss true q1361 → Oom.Miss true q1362 → Oom.Miss true q1363 → False) (q1761 : Oom.Miss true q1494)
     (q1762 : Oom.Miss true q1739) (q1763 : Oom.Miss true q1360) (q1764 : Oom.Miss true q1361) (q1765 : Oom.Miss true q1362) (q1766 : Oom.Miss true q1363) => have q1773 := (fun (q1768 : Oom.Holds false q620) =>
     have q1772 := (Oom.fuse_pos _ _ _ _ _ _ q1771 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1762 q1768 :); (q1759 q1761 q1772 q1763 q1764 q1765 q1766 :) :);
     (Oom.pivot _ _ (fun (q1767 : Oom.Miss false q620) => q1758 q1767) q1773 :)
   let q1778 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q708 q1412)
   let q1779 := Oom.dot (Int.ofNat 1) q708 q991
   let q1780 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q708 (Oom.dot (Int.negSucc 0) q990 (Oom.dot (Int.ofNat 1) q127 Oom.dotZ)))
   have q1789 := Oom.fuse_right _ _ _ _ _ _ q37 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1790 := Oom.fuse_left _ _ _ _ _ _ q1789 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1791 := Oom.fuse_left _ _ _ _ _ _ q1790 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1792 := Oom.fuse_cancel _ _ _ _ _ _ q1791 q708 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1793 := Oom.fuse_both _ _ _ _ _ _ q1792 Oom.dotU (Int.ofNat 3) (Int.ofNat 1000016) (Int.ofNat 1000019) rfl
   have q1795 := Oom.fuse_left _ _ _ _ _ _ q1789 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1796 := Oom.fuse_cancel _ _ _ _ _ _ q1795 q708 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1797 := Oom.fuse_both _ _ _ _ _ _ q1796 Oom.dotU (Int.ofNat 5) (Int.ofNat 1000016) (Int.ofNat 1000021) (@Eq.refl ℤ (Int.ofNat 1000021))
   have q1799 := Oom.fuse_left _ _ _ _ _ _ q1789 q127 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1800 := Oom.fuse_left _ _ _ _ _ _ q1799 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1801 := Oom.fuse_cancel _ _ _ _ _ _ q1800 q708 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1802 := Oom.fuse_both _ _ _ _ _ _ q1801 Oom.dotU (Int.ofNat 4) (Int.ofNat 1000016) (Int.ofNat 1000020) (@Eq.refl ℤ (Int.ofNat 1000020))
   have q1806 := fun (q1776 : Oom.Miss false q710 → False) (q1777 : Oom.Miss true q1494 → Oom.Miss true q1760 → Oom.Miss true q1360 → Oom.Miss true q1778 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q1779) → Oom.Miss true q1780 → False)
     (q1781 : Oom.Miss true q1494) (q1782 : Oom.Miss true q1760) (q1783 : Oom.Miss true q1360) (q1784 : Oom.Miss true q1361) (q1785 : Oom.Miss true q1362) (q1786 : Oom.Miss true q1363) => have q1804 := (fun (q1788 : Oom.Holds false q710) =>
     have q1794 := (Oom.fuse_pos _ _ _ _ _ _ q1793 rfl rfl rfl true _ q1784 q1788 :); have q1798 := (Oom.fuse_pos _ _ _ _ _ _ q1797 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1785 q1788 :);
     have q1803 := (Oom.fuse_pos _ _ _ _ _ _ q1802 rfl rfl rfl true _ q1786 q1788 :); (q1777 q1781 q1782 q1783 q1794 q1798 q1803 :) :); (Oom.pivot _ _ (fun (q1787 : Oom.Miss false q710) => q1776 q1787) q1804 :)
   have q1818 := Oom.fuse_left _ _ _ _ _ _ q1505 q708 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1819 := Oom.fuse_cancel _ _ _ _ _ _ q1818 (Oom.L (1 + width Prop)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1820 := Oom.fuse_both _ _ _ _ _ _ q1819 Oom.dotU (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 5) rfl
   have q1823 := fun (q1807 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + width Prop)) Oom.dotZ)) → False)
     (q1808 : Oom.Miss true q1494 → Oom.Miss true q1760 → Oom.Miss true q1360 → Oom.Miss true q1778 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (1 + width Prop)) q1779)) → Oom.Miss true q1780 → False)
     (q1809 : Oom.Miss true q1494) (q1810 : Oom.Miss true q1760) (q1811 : Oom.Miss true q1360) (q1812 : Oom.Miss true q1778) (q1813 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q1779)) (q1814 : Oom.Miss true q1780) => have q1816 := (fun
     (q1815 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + width Prop)) Oom.dotZ))) => q1807 q1815 :); have q1822 := (fun (q1817 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (1 + width Prop)) Oom.dotZ))) => have q1821 := (Oom.fuse_pos _ _ _ _ _ _ q1820 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1813 q1817 :);
     (q1808 q1809 q1810 q1811 q1812 q1821 q1814 :) :); (Oom.pivot _ _ q1816 q1822 :)
   let q1825 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q869 q1779)
   have q1836 := Oom.fuse_right _ _ _ _ _ _ q1480 q708 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1837 := Oom.fuse_left _ _ _ _ _ _ q1836 (Oom.L (1 + width Prop)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1838 := Oom.fuse_cancel _ _ _ _ _ _ q1837 q869 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1839 := Oom.fuse_both _ _ _ _ _ _ q1838 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1841 := Oom.fuse_left _ _ _ _ _ _ q37 q127 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1842 := Oom.fuse_right _ _ _ _ _ _ q1841 q990 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1843 := Oom.fuse_right _ _ _ _ _ _ q1842 q708 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1844 := Oom.fuse_cancel _ _ _ _ _ _ q1843 q869 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1845 := Oom.fuse_both _ _ _ _ _ _ q1844 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) rfl
   have q1848 := fun (q1824 : Oom.Miss true q1494 → Oom.Miss true q1760 → Oom.Miss true q1360 → Oom.Miss true q1825 → Oom.Miss true q1778 → False) (q1826 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q869
     (Oom.dot (Int.ofNat 1) (Oom.L (1 + width Prop)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q869 (Oom.dot (Int.ofNat 1) q127 Oom.dotZ))) → False) (q1827 : Oom.Miss true q1494)
     (q1828 : Oom.Miss true q1760) (q1829 : Oom.Miss true q1360) (q1830 : Oom.Miss true q1778) (q1831 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (1 + width Prop)) q1779))) (q1832 : Oom.Miss true q1780) =>
     have q1834 := (fun (q1833 : Oom.Miss true q1825) => q1824 q1827 q1828 q1829 q1833 q1830 :); have q1847 := (fun (q1835 : Oom.Holds true q1825) => have q1840 := (Oom.fuse_pos _ _ _ _ _ _ q1839 rfl rfl rfl false _ q1831 q1835 :);
     have q1846 := (Oom.fuse_pos _ _ _ _ _ _ q1845 rfl rfl rfl false _ q1832 q1835 :); (q1826 q1840 q1846 :) :); (Oom.pivot _ _ q1834 q1847 :)
   let q1850 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q895 q1779)
   have q1860 := Oom.fuse_left _ _ _ _ _ _ q1836 q869 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1861 := Oom.fuse_cancel _ _ _ _ _ _ q1860 q895 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1862 := Oom.fuse_both _ _ _ _ _ _ q1861 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1864 := Oom.fuse_right _ _ _ _ _ _ q1458 q708 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1865 := Oom.fuse_cancel _ _ _ _ _ _ q1864 q895 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1866 := Oom.fuse_both _ _ _ _ _ _ q1865 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1869 := fun (q1849 : Oom.Miss true q1494 → Oom.Miss true q1760 → Oom.Miss true q1850 → Oom.Miss true q1360 → False) (q1851 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q895 (Oom.dot
     (Int.ofNat 1) q869 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q895 q75)) → False) (q1852 : Oom.Miss true q1494) (q1853 : Oom.Miss true q1760) (q1854 : Oom.Miss true q1360)
     (q1855 : Oom.Miss true q1825) (q1856 : Oom.Miss true q1778) => have q1858 := (fun (q1857 : Oom.Miss true q1850) => q1849 q1852 q1853 q1857 q1854 :); have q1868 := (fun (q1859 : Oom.Holds true q1850) =>
     have q1863 := (Oom.fuse_pos _ _ _ _ _ _ q1862 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1855 q1859 :); have q1867 := (Oom.fuse_pos _ _ _ _ _ _ q1866 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1856 q1859 :); (q1851 q1863 q1867 :) :); (Oom.pivot _ _ q1858 q1868 :)
   let q1871 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q917 q991)
   have q1880 := Oom.fuse_left _ _ _ _ _ _ q1480 q708 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1881 := Oom.fuse_left _ _ _ _ _ _ q1880 q895 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1882 := Oom.fuse_cancel _ _ _ _ _ _ q1881 q917 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1883 := Oom.fuse_both _ _ _ _ _ _ q1882 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1887 := fun (q1870 : Oom.Miss true q1494 → Oom.Miss true q1760 → Oom.Miss true q1871 → False) (q1872 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q917 (Oom.dot (Int.ofNat 1) q895 (Oom.dot
     (Int.ofNat 1) q708 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q917 Oom.dotZ)) → False) (q1873 : Oom.Miss true q1494) (q1874 : Oom.Miss true q1760) (q1875 : Oom.Miss true q1850)
     (q1876 : Oom.Miss true q1360) => have q1878 := (fun (q1877 : Oom.Miss true q1871) => q1870 q1873 q1874 q1877 :); have q1886 := (fun (q1879 : Oom.Holds true q1871) =>
     have q1884 := (Oom.fuse_pos _ _ _ _ _ _ q1883 rfl rfl rfl false _ q1875 q1879 :); (q1872 q1884 (@Oom.fuse_pos _ _ _ _ q1871 q1360 (@Oom.fuse_both _ _ _ _ _ q991 (@Oom.fuse_cancel _ _ _ _ q991 q991 q1480 q917 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1876 q1879) :) :); (Oom.pivot _ _ q1878 q1886 :)
   have q1895 := Oom.fuse_right _ _ _ _ _ _ q1505 q917 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1896 := Oom.fuse_cancel _ _ _ _ _ _ q1895 (Oom.L q9) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1897 := Oom.fuse_both _ _ _ _ _ _ q1896 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1901 := fun (q1888 : Oom.Miss false q936 → False) (q1889 : Oom.Miss true q1494 → Oom.Miss true q1760 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q9) q991)) → False) (q1890 : Oom.Miss true q1494)
     (q1891 : Oom.Miss true q1760) (q1892 : Oom.Miss true q1871) => have q1899 := (fun (q1894 : Oom.Holds false q936) => have q1898 := (Oom.fuse_pos _ _ _ _ _ _ q1897 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1892 q1894 :); (q1889 q1890 q1891 q1898 :) :); (Oom.pivot _ _ (fun (q1893 : Oom.Miss false q936) => q1888 q1893) q1899 :)
   let q1903 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q951 q991)
   have q1911 := Oom.fuse_left _ _ _ _ _ _ q1480 q618 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1912 := Oom.fuse_cancel _ _ _ _ _ _ q1911 q951 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1913 := Oom.fuse_both _ _ _ _ _ _ q1912 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1915 := Oom.fuse_left _ _ _ _ _ _ q1480 (Oom.L q9) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1916 := Oom.fuse_cancel _ _ _ _ _ _ q1915 q951 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1917 := Oom.fuse_both _ _ _ _ _ _ q1916 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1920 := fun (q1902 : Oom.Miss true q1494 → Oom.Miss true q1903 → False) (q1904 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q951 (Oom.dot (Int.ofNat 1) q618 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q951 (Oom.dot (Int.ofNat 1) (Oom.L q9) Oom.dotZ))) → False) (q1905 : Oom.Miss true q1494) (q1906 : Oom.Miss true q1760) (q1907 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L q9) q991))) => have q1909 := (fun (q1908 : Oom.Miss true q1903) => q1902 q1905 q1908 :); have q1919 := (fun (q1910 : Oom.Holds true q1903) => have q1914 := (Oom.fuse_pos _ _ _ _ _ _ q1913 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1906 q1910 :); have q1918 := (Oom.fuse_pos _ _ _ _ _ _ q1917 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1907 q1910 :); (q1904 q1914 q1918 :) :);
     (Oom.pivot _ _ q1909 q1919 :)
   have q1927 := Oom.fuse_left _ _ _ _ _ _ q1480 q269 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1928 := Oom.fuse_cancel _ _ _ _ _ _ q1927 q971 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1929 := Oom.fuse_both _ _ _ _ _ _ q1928 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1931 := Oom.fuse_left _ _ _ _ _ _ q1480 q951 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1932 := Oom.fuse_cancel _ _ _ _ _ _ q1931 q971 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1933 := Oom.fuse_both _ _ _ _ _ _ q1932 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1937 := fun (q1921 : Oom.Miss true q992 → False) (q1922 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q971 (Oom.dot (Int.ofNat 1) q269 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q971 (Oom.dot (Int.ofNat 1) q951 Oom.dotZ))) → False) (q1923 : Oom.Miss true q1494) (q1924 : Oom.Miss true q1903) => have q1935 := (fun (q1926 : Oom.Holds true q992) =>
     have q1930 := (Oom.fuse_pos _ _ _ _ _ _ q1929 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1923 q1926 :); have q1934 := (Oom.fuse_pos _ _ _ _ _ _ q1933 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1924 q1926 :); (q1922 q1930 q1934 :) :); (Oom.pivot _ _ (fun (q1925 : Oom.Miss true q992) => q1921 q1925) q1935 :)
   let q1955 := Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) q127 q82)
   have q1967 := Oom.fuse_right _ _ _ _ _ _ q37 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1968 := Oom.fuse_cancel _ _ _ _ _ _ q1967 q127 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1969 := Oom.fuse_both _ _ _ _ _ _ q1968 Oom.dotU (Int.negSucc 0) (Int.negSucc 79) (Int.negSucc 80) rfl
   have q1971 := Oom.fuse_right _ _ _ _ _ _ q107 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1972 := Oom.fuse_cancel _ _ _ _ _ _ q1971 q127 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1973 := Oom.fuse_both _ _ _ _ _ _ q1972 Oom.dotU (Int.negSucc 1000098) (Int.negSucc 79) (Int.negSucc 1000178) (@Eq.refl ℤ (Int.negSucc 1000178))
   have q1976 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 161)
   have q1977 := Oom.fuse_cancel _ _ _ _ _ _ q1976 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1978 := Oom.fuse_cancel _ _ _ _ _ _ q1977 q127 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1979 := Oom.fuse_both _ _ _ _ _ _ q1978 Oom.dotU (Int.negSucc 80) (Int.negSucc 79) (Int.negSucc 0) rfl
   have q1981 := Oom.fuse_right _ _ _ _ _ _ q112 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1982 := Oom.fuse_cancel _ _ _ _ _ _ q1981 q127 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1983 := Oom.fuse_both _ _ _ _ _ _ q1982 Oom.dotU (Int.negSucc 1000098) (Int.negSucc 79) (Int.negSucc 1000178) (@Eq.refl ℤ (Int.negSucc 1000178))
   have q1987 := Oom.fuse_cancel _ _ _ _ _ _ q112 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1988 := Oom.fuse_cancel _ _ _ _ _ _ q1987 q127 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1989 := Oom.fuse_both _ _ _ _ _ _ q1988 Oom.dotU (Int.negSucc 1000085) (Int.negSucc 79) (Int.negSucc 1000165) rfl
   have q1991 := Oom.fuse_right _ _ _ _ _ _ q119 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1992 := Oom.fuse_cancel _ _ _ _ _ _ q1991 q127 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1993 := Oom.fuse_both _ _ _ _ _ _ q1992 Oom.dotU (Int.negSucc 1000085) (Int.negSucc 79) (Int.negSucc 1000165) (@Eq.refl ℤ (Int.negSucc 1000165))
   have q1997 := fun (q1954 : Oom.Miss false q81 → Oom.Miss false q83 → Oom.Miss true q84 → Oom.Miss true q1955 → Oom.Miss true q85 → Oom.Miss true q86 → Oom.Miss true q87 → False)
     (q1956 : Oom.Miss false q81 → Oom.Miss false q131 → Oom.Miss true (Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q127 q50)) → Oom.Miss true (Oom.dot (Int.negSucc 80) Oom.dotU (Oom.dot
     (Int.negSucc 0) q127 q75)) → Oom.Miss true (Oom.dot (Int.negSucc 1000098) Oom.dotU (Oom.dot (Int.negSucc 0) q127 q52)) → Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q127 q78)) → Oom.Miss true (Oom.dot
     (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q127 q53)) → False) (q1957 : Oom.Miss false q81) (q1958 : Oom.Miss false q83) (q1959 : Oom.Miss true q84) (q1960 : Oom.Miss true q85) (q1961 : Oom.Miss true q86)
     (q1962 : Oom.Miss true q87) => have q1964 := (fun (q1963 : Oom.Miss true q1955) => q1954 q1957 q1958 q1959 q1963 q1960 q1961 q1962 :); have q1966 := (Oom.weaken true false (Int.negSucc 80) (Int.negSucc 0) q82 rfl q1958 :);
     have q1974 := (Oom.weaken true true (Int.negSucc 1000178) (Int.negSucc 1000098) (Oom.dot (Int.negSucc 0) q74 q50) rfl q1959 :); have q1984 := (Oom.weaken true true (Int.negSucc 1000178) (Int.negSucc 1000098) (Oom.dot
     (Int.negSucc 0) q74 q52) rfl q1960 :); have q1986 := (Oom.weaken true true (Int.negSucc 1000165) (Int.negSucc 1000085) q52 rfl q1961 :); have q1994 := (Oom.weaken true true (Int.negSucc 1000165) (Int.negSucc 1000085) (Oom.dot
     (Int.negSucc 0) q74 q53) rfl q1962 :); have q1996 := (fun (q1965 : Oom.Holds true q1955) => have q1970 := (Oom.fuse_pos _ _ _ _ _ _ q1969 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1966 q1965 :);
     have q1975 := (Oom.fuse_pos _ _ _ _ _ _ q1973 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1974 q1965 :); have q1980 := (Oom.fuse_pos _ _ _ _ _ _ q1979 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q1965 :); have q1985 := (Oom.fuse_pos _ _ _ _ _ _ q1983 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1984 q1965 :); have q1990 := (Oom.fuse_pos _ _ _ _ _ _ q1989 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1986 q1965 :); have q1995 := (Oom.fuse_pos _ _ _ _ _ _ q1993 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1994 q1965 :);
     (q1956 q1957 q1970 q1975 q1980 q1985 q1990 q1995 :) :); (Oom.pivot _ _ q1964 q1996 :)
   let q2000 := Oom.dot (Int.negSucc 0) q74 q709
   let q2001 := Oom.dot (Int.negSucc 0) q74 q27
   have q2013 := Oom.fuse_left _ _ _ _ _ _ q235 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2014 := Oom.fuse_cancel _ _ _ _ _ _ q2013 q1009 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2015 := Oom.fuse_both _ _ _ _ _ _ q2014 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000099) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q2017 := Oom.fuse_cancel _ _ _ _ _ _ q141 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2018 := Oom.fuse_cancel _ _ _ _ _ _ q2017 q1009 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2019 := Oom.fuse_both _ _ _ _ _ _ q2018 Oom.dotU (Int.ofNat 1000019) (Int.negSucc 1000099) (Int.negSucc 0) rfl
   have q2022 := Oom.fuse_left _ _ _ _ _ _ q1053 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2023 := Oom.fuse_cancel _ _ _ _ _ _ q2022 q1009 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2024 := Oom.fuse_both _ _ _ _ _ _ q2023 Oom.dotU (Int.ofNat 1000021) (Int.negSucc 1000099) (Int.negSucc 78) rfl
   have q2026 := Oom.fuse_left _ _ _ _ _ _ q2022 q127 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2027 := Oom.fuse_cancel _ _ _ _ _ _ q2026 q1009 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2028 := Oom.fuse_both _ _ _ _ _ _ q2027 Oom.dotU (Int.ofNat 1000020) (Int.negSucc 1000099) (Int.negSucc 79) (@Eq.refl ℤ (Int.negSucc 79))
   have q2030 := Oom.fuse_left _ _ _ _ _ _ q609 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2031 := Oom.fuse_cancel _ _ _ _ _ _ q2030 q1009 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2032 := Oom.fuse_both _ _ _ _ _ _ q2031 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000099) (Int.negSucc 1000098) (@Eq.refl ℤ (Int.negSucc 1000098))
   have q2034 := Oom.fuse_left _ _ _ _ _ _ q1179 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2035 := Oom.fuse_cancel _ _ _ _ _ _ q2034 q1009 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2036 := Oom.fuse_both _ _ _ _ _ _ q2035 Oom.dotU (Int.ofNat 14) (Int.negSucc 1000099) (Int.negSucc 1000085) (@Eq.refl ℤ (Int.negSucc 1000085))
   have q2040 := fun (q1998 : Oom.Miss false q1050 → False) (q1999 : Oom.Miss false q1014 → Oom.Miss false q83 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 q82)) → Oom.Miss true (Oom.dot
     (Int.ofNat 1000019) Oom.dotU q1138) → Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 q2000)) → Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 (Oom.dot
     (Int.ofNat 1) q127 q2000))) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 q2001)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q1193) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1009 (Oom.dot (Int.negSucc 0) q74 q29))) → False) (q2002 : Oom.Miss false q81) (q2003 : Oom.Miss false q83) (q2004 : Oom.Miss true q84) (q2005 : Oom.Miss true q1955) (q2006 : Oom.Miss true q85)
     (q2007 : Oom.Miss true q86) (q2008 : Oom.Miss true q87) => have q2010 := (fun (q2009 : Oom.Miss false q1050) => q1998 q2009 :); have q2021 := (Oom.weaken true false (Int.negSucc 78) (Int.negSucc 0) q82 rfl q2003 :); have q2039 := (fun
     (q2011 : Oom.Holds false q1050) => have q2012 := (Oom.fuse_pos _ _ _ _ _ _ q1077 rfl rfl rfl false _ q2002 q2011 :); have q2016 := (Oom.fuse_pos _ _ _ _ _ _ q2015 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2004 q2011 :); have q2020 := (Oom.fuse_pos _ _ _ _ _ _ q2019 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2011 :);
     have q2025 := (Oom.fuse_pos _ _ _ _ _ _ q2024 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2021 q2011 :); have q2029 := (Oom.fuse_pos _ _ _ _ _ _ q2028 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2005 q2011 :); have q2033 := (Oom.fuse_pos _ _ _ _ _ _ q2032 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2006 q2011 :); have q2037 := (Oom.fuse_pos _ _ _ _ _ _ q2036
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2008 q2011 :); (q1999 q2012 q2003 q2016 q2020 q2025 q2029 q2033 (@Oom.fuse_pos _ _ _ _ q1050 q86 (@Oom.fuse_both _ _ _ q1193 _ q52
     (@Oom.fuse_cancel _ _ _ q27 q50 q52 q609 q1009 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1000085))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2007 q2011) q2037 :) :);
     (Oom.pivot _ _ q2010 q2039 :)
   let q2042 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1008 q82)
   have q2056 := Oom.fuse_cancel _ _ _ _ _ _ q1967 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2057 := Oom.fuse_both _ _ _ _ _ _ q2056 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2059 := Oom.fuse_left _ _ _ _ _ _ q1967 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2060 := Oom.fuse_cancel _ _ _ _ _ _ q2059 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2061 := Oom.fuse_both _ _ _ _ _ _ q2060 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2063 := Oom.fuse_cancel _ _ _ _ _ _ q1023 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2064 := Oom.fuse_left _ _ _ _ _ _ q2063 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2065 := Oom.fuse_cancel _ _ _ _ _ _ q2064 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2066 := Oom.fuse_both _ _ _ _ _ _ q2065 Oom.dotU (Int.ofNat 1000019) (Int.ofNat 0) (Int.ofNat 1000019) rfl
   have q2068 := Oom.fuse_right _ _ _ _ _ _ q1023 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2069 := Oom.fuse_left _ _ _ _ _ _ q2068 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2070 := Oom.fuse_cancel _ _ _ _ _ _ q2069 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2071 := Oom.fuse_both _ _ _ _ _ _ q2070 Oom.dotU (Int.ofNat 1000021) (Int.ofNat 0) (Int.ofNat 1000021) (@Eq.refl ℤ (Int.ofNat 1000021))
   have q2073 := Oom.fuse_left _ _ _ _ _ _ q2068 q127 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2074 := Oom.fuse_left _ _ _ _ _ _ q2073 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2075 := Oom.fuse_cancel _ _ _ _ _ _ q2074 q1008 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2076 := Oom.fuse_both _ _ _ _ _ _ q2075 Oom.dotU (Int.ofNat 1000020) (Int.ofNat 0) (Int.ofNat 1000020) (@Eq.refl ℤ (Int.ofNat 1000020))
   have q2078 := Oom.fuse_right _ _ _ _ _ _ q111 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2079 := Oom.fuse_left _ _ _ _ _ _ q2078 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2080 := Oom.fuse_cancel _ _ _ _ _ _ q2079 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2081 := Oom.fuse_both _ _ _ _ _ _ q2080 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2083 := Oom.fuse_cancel _ _ _ _ _ _ q111 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2084 := Oom.fuse_left _ _ _ _ _ _ q2083 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2085 := Oom.fuse_cancel _ _ _ _ _ _ q2084 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2086 := Oom.fuse_both _ _ _ _ _ _ q2085 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q2088 := Oom.fuse_right _ _ _ _ _ _ q118 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2089 := Oom.fuse_left _ _ _ _ _ _ q2088 q1009 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2090 := Oom.fuse_cancel _ _ _ _ _ _ q2089 q1008 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2091 := Oom.fuse_both _ _ _ _ _ _ q2090 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q2095 := fun (q2041 : Oom.Miss false q2042 → False) (q2043 : Oom.Miss false q1014 → Oom.Miss false q1016 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1011) → Oom.Miss true (Oom.dot (Int.ofNat 1000019) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1008 q1190)) → Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 q1138)) → Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 q1192)) → Oom.Miss true
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 q1193)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 q1194)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1008 q1195)) → False) (q2044 : Oom.Miss false q1014) (q2045 : Oom.Miss false q83) (q2046 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 q82))) (q2047 : Oom.Miss true (Oom.dot
     (Int.ofNat 1000019) Oom.dotU q1138)) (q2048 : Oom.Miss true (Oom.dot (Int.ofNat 1000021) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 q2000))) (q2049 : Oom.Miss true (Oom.dot (Int.ofNat 1000020) Oom.dotU (Oom.dot (Int.negSucc 0) q1009
     (Oom.dot (Int.ofNat 1) q127 q2000)))) (q2050 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 q2001))) (q2051 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q1193)) (q2052 : Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1009 (Oom.dot (Int.negSucc 0) q74 q29)))) => have q2054 := (fun (q2053 : Oom.Miss false q2042) => q2041 q2053 :); have q2094 := (fun (q2055 : Oom.Holds false q2042) =>
     have q2058 := (Oom.fuse_pos _ _ _ _ _ _ q2057 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2045 q2055 :); have q2062 := (Oom.fuse_pos _ _ _ _ _ _ q2061 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2046 q2055 :); have q2067 := (Oom.fuse_pos _ _ _ _ _ _ q2066 rfl rfl rfl true _ q2047 q2055 :); have q2072 := (Oom.fuse_pos _ _ _ _ _ _ q2071 rfl rfl rfl true _ q2048 q2055 :);
     have q2077 := (Oom.fuse_pos _ _ _ _ _ _ q2076 rfl rfl rfl true _ q2049 q2055 :); have q2082 := (Oom.fuse_pos _ _ _ _ _ _ q2081 rfl rfl rfl true _ q2050 q2055 :);
     have q2087 := (Oom.fuse_pos _ _ _ _ _ _ q2086 rfl rfl rfl true _ q2051 q2055 :); have q2092 := (Oom.fuse_pos _ _ _ _ _ _ q2091 rfl rfl rfl true _ q2052 q2055 :); (q2043 q2044 q2058 q2062 q2067 q2072 q2077 q2082 q2087 q2092 :) :);
     (Oom.pivot _ _ q2054 q2094 :)
   have q2096 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q1001))
   let q2101 := Oom.dot (Int.ofNat 0) Oom.dotU q709
   have q2108 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000099)
   have q2109 := Oom.fuse_cancel _ _ _ _ _ _ q2108 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2110 := Oom.fuse_both _ _ _ _ _ _ q2109 Oom.dotU (Int.negSucc 1000098) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2112 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
   have q2113 := Oom.fuse_left _ _ _ _ _ _ q2112 q24 (Int.ofNat 2) (Int.ofNat 1) rfl
   have q2114 := Oom.fuse_cancel _ _ _ _ _ _ q2113 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2115 := Oom.fuse_both _ _ _ _ _ _ q2114 Oom.dotU (Int.negSucc 1000085) (Int.ofNat 0) (Int.negSucc 500042) rfl
   have q2118 := Oom.fuse_cancel _ _ _ _ _ _ q111 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2119 := Oom.fuse_both _ _ _ _ _ _ q2118 Oom.dotU (Int.negSucc 1000098) (Int.ofNat 0) (Int.negSucc 1000098) rfl
   have q2122 := Oom.fuse_cancel _ _ _ _ _ _ q118 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2123 := Oom.fuse_both _ _ _ _ _ _ q2122 Oom.dotU (Int.negSucc 1000085) (Int.ofNat 0) (Int.negSucc 1000085) rfl
   have q2126 := fun (q2100 : Oom.Miss false q2101 → False) (q2102 : Oom.Miss true q51 → Oom.Miss true q28 → Oom.Miss true q77 → Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q47 (Oom.dot
     (Int.ofNat 2) q24 Oom.dotZ))) → Oom.Miss true q54 → False) (q2103 : Oom.Miss true q28) (q2104 : Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU q29)) => have q2106 := (fun (q2105 : Oom.Miss false q2101) => q2100 q2105 :);
     have q2116 := (Oom.weaken true true (Int.negSucc 500042) (Int.negSucc 80) q27 rfl q2103 :); have q2120 := (Oom.weaken true true (Int.negSucc 1000098) (Int.negSucc 80) q27 rfl q2103 :); have q2125 := (fun
     (q2107 : Oom.Holds false q2101) => have q2111 := (Oom.fuse_pos _ _ _ _ _ _ q2110 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2107 :); have q2117 := (Oom.fuse_pos _ _ _ _ _ _ q2115 rfl rfl rfl true _ q2116 q2107 :);
     have q2121 := (Oom.fuse_pos _ _ _ _ _ _ q2119 rfl rfl rfl true _ q2120 q2107 :); have q2124 := (Oom.fuse_pos _ _ _ _ _ _ q2123 rfl rfl rfl true _ q2104 q2107 :); (q2102 q2111 q2103 q2121 q2117 q2124 :) :); (Oom.pivot _ _ q2106 q2125 :)
   let q2128 := Oom.dot (Int.ofNat 0) Oom.dotU q2001
   have q2138 := Oom.fuse_cancel _ _ _ _ _ _ q191 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2139 := Oom.fuse_both _ _ _ _ _ _ q2138 Oom.dotU (Int.negSucc 80) (Int.ofNat 0) (Int.negSucc 80) rfl
   have q2141 := Oom.fuse_both _ _ _ _ _ _ q37 q24 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q2142 := Oom.fuse_left _ _ _ _ _ _ q2141 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2143 := Oom.fuse_cancel _ _ _ _ _ _ q2142 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2144 := Oom.fuse_both _ _ _ _ _ _ q2143 Oom.dotU (Int.negSucc 1000085) (Int.ofNat 0) (Int.negSucc 1000085) (@Eq.refl ℤ (Int.negSucc 1000085))
   have q2147 := fun (q2127 : Oom.Miss false q2128 → False) (q2129 : Oom.Miss true q51 → Oom.Miss true q76 → Oom.Miss true q77 → Oom.Miss true q79 → Oom.Miss true q54 → False) (q2130 : Oom.Miss true q51) (q2131 : Oom.Miss true q28)
     (q2132 : Oom.Miss true q77) (q2133 : Oom.Miss true (Oom.dot (Int.negSucc 1000085) Oom.dotU (Oom.dot (Int.negSucc 0) q47 (Oom.dot (Int.ofNat 2) q24 Oom.dotZ)))) (q2134 : Oom.Miss true q54) => have q2136 := (fun
     (q2135 : Oom.Miss false q2128) => q2127 q2135 :); have q2146 := (fun (q2137 : Oom.Holds false q2128) => have q2140 := (Oom.fuse_pos _ _ _ _ _ _ q2139 rfl rfl rfl true _ q2131 q2137 :);
     have q2145 := (Oom.fuse_pos _ _ _ _ _ _ q2144 rfl rfl rfl true _ q2133 q2137 :); (q2129 q2130 q2140 q2132 q2145 q2134 :) :); (Oom.pivot _ _ q2136 q2146 :)
   have q2150 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   have q2151 := fun (q1 : Nat.lt (compactCost I α) q11) => have q994 := (fun (q989 : Oom.Miss true q992) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q990 q971 _ q991 rfl) q989) :);
     have q1102 := (Oom.combine _ _ _ q988 (Oom.FM.Forward.lift1 _ _ q994 q1100) q1101 :); have q1104 := (Oom.combine _ _ _ q949 (@Oom.Laws.L_leRow q9 _ (@Oom.eq_le q9 _ rfl)) (Oom.combine _ _ _ q969 q1102 q1103) :);
     have q1109 := (Oom.combine _ _ _ q915 (Oom.combine _ _ _ q934 q1104 q1108) (And.left (@Oom.Laws.L_add_up _ q2 q894 rfl)) :); have q1111 := (Oom.combine _ _ _ q849 q867 (Oom.combine _ _ _ q892 q1109 (And.left q1110)) :);
     have q1112 := (Oom.combine _ _ _ q636 q705 (Oom.combine _ _ _ q738 q832 q1111) :); have q1117 := (Oom.combine _ _ _ q561 q596 (Oom.combine _ _ _ q616 q1112 q1116) :); have q1122 := (Oom.combine _ _ _ q519
     (Oom.combine _ _ _ q541 q1117 q1121) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q496)) :); have q1124 := (Oom.combine _ _ _ q463 (Oom.combine _ _ _ q483 q494 q1122) q1123 :); have q1125 := (Oom.combine _ _ _ q407 (@Oom.Laws.L_leRow _ _
     (@Oom.C.add _ _)) (Oom.combine _ _ _ q427 q441 q1124) :); have q1127 := (Oom.combine _ _ _ q335 q356 (Oom.combine _ _ _ q384 q1125 q1126) :); have q1128 := (Oom.combine _ _ _ q288 q294 (Oom.combine _ _ _ q311 q312 q1127) :);
     have q1134 := (Oom.combine _ _ _ q242 (Oom.combine _ _ _ q267 q1128 q1132) q1133 :); have q1938 := (Oom.combine _ _ _ q1920 (Oom.combine _ _ _ q1937 q994 q1101) q1103 :); have q1939 := (Oom.combine _ _ _ q1901 (@Oom.Laws.L_leRow q9 _
     (@Oom.eq_le q9 _ rfl)) q1938 :); have q1940 := (Oom.combine _ _ _ q1869 (Oom.combine _ _ _ q1887 q1939 q1108) (And.left (@Oom.Laws.L_add_up _ q2 q894 rfl)) :); have q1941 := (Oom.combine _ _ _ q1823 q867 (Oom.combine _ _ _ q1848 q1940
     (And.left q1110)) :); have q1942 := (Oom.combine _ _ _ q1775 q705 (Oom.combine _ _ _ q1806 q832 q1941) :); have q1943 := (Oom.combine _ _ _ q1737 q596 (Oom.combine _ _ _ q1757 q1942 q1116) :); have q1944 := (Oom.combine _ _ _ q1699
     (Oom.combine _ _ _ q1720 q1943 q1121) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q496)) :); have q1945 := (Oom.combine _ _ _ q1655 (Oom.combine _ _ _ q1675 q494 q1944) q1123 :); have q1946 := (Oom.combine _ _ _ q1615 (@Oom.Laws.L_leRow _ _
     (@Oom.C.add _ _)) (Oom.combine _ _ _ q1632 q441 q1945) :); have q1947 := (Oom.combine _ _ _ q1562 q356 (Oom.combine _ _ _ q1591 q1946 q1126) :); have q1948 := (Oom.combine _ _ _ q1513 q294 (Oom.combine _ _ _ q1539 q312 q1947) :);
     have q1949 := (Oom.combine _ _ _ q1464 (Oom.combine _ _ _ q1491 q1948 q1132) q1133 :); have q1950 := (Oom.combine _ _ _ q1407 q1006 (Oom.combine _ _ _ q1436 q214 q1949) :); have q1951 := (Oom.combine _ _ _ q1306 q1057
     (Oom.combine _ _ _ q1357 q1018 q1950) :); have q1952 := (Oom.combine _ _ _ q1186 q1052 (Oom.combine _ _ _ q1250 (And.right q1058) q1951) :); have q1953 := (Oom.combine _ _ _ q168 (Oom.combine _ _ _ q199 q214 q1134) q1952 :);
     have q2097 := (Oom.combine _ _ _ q2095 q2096 (Oom.combine _ _ _ q1357 q1018 q1950) :); have q2098 := (Oom.combine _ _ _ q1997 (Oom.combine _ _ _ q2040 q1052 q2097) q1952 :); have q2099 := (Oom.combine _ _ _ q71 (And.right q72)
     (Oom.combine _ _ _ q125 q1953 q2098) :); have q2148 := (Oom.combine _ _ _ q2147 (Oom.Laws.L_leRow _ _ (Oom.C.self (Nat.card I))) q1953 :); have q2149 := (Oom.combine _ _ _ q45 q2099 (Oom.combine _ _ _ q2126 q826 q2148) :);
     (Oom.combine _ _ _ q22 q2149 q2150 :)
   exact Nat.le_of_not_gt q2151)

end OAI.NumberTheory.HeckeWeil.Flats.Speed
