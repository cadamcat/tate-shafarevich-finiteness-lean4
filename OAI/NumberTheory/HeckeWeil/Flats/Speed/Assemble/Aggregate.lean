-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Common

/-!
# Summing scores
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

variable {m p : ℕ} {I : Type} [Fintype I]

lemma sum_le_max (f : I → Fin (p + 1)) :
    ∑ i, (f i).val ≤ Nat.card I * p := by
  simpa [Nat.card_eq_fintype_card] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Nat.le_of_lt_succ (f i).isLt)

/-- Sum all fields, increasing upper bounds accordingly. -/
def aggregate (s : I → Score m p) :
    Score (Nat.card I * m) (Nat.card I * p) where
  exp := ⟨∑ i, (s i).exp.val, by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1
                                  let q2 := Int.natAbs (∑ i, (s i).exp.val)
                                  let q4 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.card I)) Oom.dotZ
                                  let q5 := Oom.dot (Int.negSucc 0) Oom.dotU q4
                                  let q7 := Oom.dot (Int.negSucc 0) (Oom.L (Nat.card I)) Oom.dotZ
                                  let q8 := Oom.dot (Int.negSucc 0) Oom.dotU q7
                                  have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                  have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                  have q17 := fun (q3 : Oom.Miss false q5 → False) (q6 : Oom.Miss false q8 → False) => have q15 := (fun (q10 : Oom.Holds false q5) => have q14 := (Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl false _
                                    (Oom.miss_neg false (Int.negSucc 0) rfl) q10 :); (q6 q14 :) :); (Oom.pivot _ _ (fun (q9 : Oom.Miss false q5) => q3 q9) q15 :)
                                  let q19 := Oom.dot (Int.ofNat 0) Oom.dotU q4
                                  have q24 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                  have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                  have q30 := fun (q18 : Oom.Miss false q19 → False) (q20 : Oom.Miss false q8 → Oom.Miss false q5 → False) (q21 : Oom.Miss false q5) => have q28 := (fun (q23 : Oom.Holds false q19) =>
                                    have q27 := (Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q23 :); (q20 q27 q21 :) :); (Oom.pivot _ _ (fun (q22 : Oom.Miss false q19) => q18 q22) q28 :)
                                  let q32 := Oom.L (Nat.card I * peak fun i => Int.natAbs (s i).exp.val)
                                  let q33 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 Oom.dotZ)
                                  let q35 := Oom.dot (Int.ofNat 1) q32 Oom.dotZ
                                  let q36 := Oom.dot (Int.ofNat 0) Oom.dotU q35
                                  have q40 := Oom.fuse_cancel _ _ _ _ _ _ q24 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
                                  have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                  have q45 := fun (q31 : Oom.Miss false q33 → Oom.Miss false q19 → False) (q34 : Oom.Miss false q36 → False) (q37 : Oom.Miss false q19) => have q43 := (fun (q39 : Oom.Holds false q33) =>
                                    have q42 := (Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q39 :); (q34 q42 :) :);
                                    (Oom.pivot _ _ (fun (q38 : Oom.Miss false q33) => q31 q38 q37) q43 :)
                                  have q46 := @Eq.refl ℕ (Nat.card I * peak fun i => Int.natAbs (s i).exp.val)
                                  have q47 := And.left (And.right (Oom.Laws.L_mulRow_up _ _ _ q46))
                                  let q49 := Oom.L q2
                                  let q50 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q49 q35)
                                  have q55 := Oom.fuse_right _ _ _ _ _ _ q24 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                  have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q49 (Int.ofNat 1) (Int.negSucc 0) rfl
                                  have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                  have q61 := fun (q48 : Oom.Miss false q50 → False) (q51 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q49 Oom.dotZ)) → False) (q52 : Oom.Miss false q36) => have q59 := (fun
                                    (q54 : Oom.Holds false q50) => have q58 := (Oom.fuse_pos _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q52 q54 :); (q51 q58 :) :);
                                    (Oom.pivot _ _ (fun (q53 : Oom.Miss false q50) => q48 q53) q59 :)
                                  have q62 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                  have q63 := Oom.fuse_right _ _ _ _ _ _ q62 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
                                  have q64 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.L (∑ i, Int.natAbs (s i).exp.val)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                  have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q49 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                  have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                  have q67 := Oom.fuse_cancel _ _ _ _ _ _ q24 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 (Oom.L (∑ i, Int.natAbs (s i).exp.val)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                  have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                  have q70 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (∑ i, Int.natAbs (s i).exp.val)) q35)) (@Oom.Laws.L_leRow _ _ (@Oom.sum_bound I _ _))
                                  have q71 := Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q70
                                  have q72 := Oom.fuse_neg _ _ _ _ _ _ q66 rfl rfl rfl false false q71
                                  have q73 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q49 (Oom.dot (Int.ofNat 1) (Oom.L (∑ i, Int.natAbs (s i).exp.val)) Oom.dotZ)))) _
                                    (@Oom.Laws.L_leRow q2 _ (@Cost.sum_abs I _ _)) q72
                                  let q76 := Oom.dot (Int.ofNat 1) (Oom.L m) q4
                                  let q77 := Oom.dot (Int.ofNat 0) Oom.dotU q76
                                  let q79 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L m) Oom.dotZ)
                                  let q80 := Oom.dot (Int.negSucc 0) (Oom.L m) q7
                                  have q85 := Oom.fuse_right _ _ _ _ _ _ q24 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                  have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                  have q89 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                  have q94 := fun (q75 : Oom.Miss false q77 → False) (q78 : Oom.Miss false q8 → Oom.Miss false q79 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q80) → False) (q81 : Oom.Miss false q8)
                                    (q82 : Oom.Miss false q5) => have q92 := (fun (q84 : Oom.Holds false q77) => have q88 := (Oom.fuse_pos _ _ _ _ _ _ q87 rfl rfl rfl false _ q82 q84 :);
                                    have q91 := (Oom.fuse_pos _ _ _ _ _ _ q90 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q84 :); (q78 q81 q88 q91 :) :); (Oom.pivot _ _ (fun (q83 : Oom.Miss false q77) => q75 q83) q92 :)
                                  let q96 := Oom.L (peak fun i => Int.natAbs (s i).exp.val)
                                  let q97 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q96 (Oom.dot (Int.ofNat 1) (Oom.L m) Oom.dotZ))
                                  let q99 := Oom.dot (Int.ofNat 1) q96 q4
                                  have q103 := Oom.fuse_left _ _ _ _ _ _ q24 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                  have q104 := Oom.fuse_right _ _ _ _ _ _ q103 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                  have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q96 (Int.ofNat 1) (Int.negSucc 0) rfl
                                  have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                  have q110 := fun (q95 : Oom.Miss false q97 → False) (q98 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q99) → False) (q100 : Oom.Miss false q77) => have q108 := (fun (q102 : Oom.Holds false q97) =>
                                    have q107 := (Oom.fuse_pos _ _ _ _ _ _ q106 rfl rfl rfl false _ q100 q102 :); (q98 q107 :) :); (Oom.pivot _ _ (fun (q101 : Oom.Miss false q97) => q95 q101) q108 :)
                                  have q113 := fun (q111 : I) => Nat.le_trans (@Signed.bound m ((s q111).exp)) (Nat.le_refl m)
                                  have q119 := Oom.fuse_left _ _ _ _ _ _ q103 q96 (Int.ofNat 1) (Int.ofNat 1) rfl
                                  have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                  have q123 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                  have q127 := fun (q114 : Oom.Miss false q36 → False) (q115 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 q99)) → Oom.Miss false q33 → False) (q116 : Oom.Miss false (Oom.dot
                                    (Int.ofNat 0) Oom.dotU q99)) => have q125 := (fun (q118 : Oom.Holds false q36) => have q122 := (Oom.fuse_pos _ _ _ _ _ _ q121 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                    (@Eq.refl Bool true) false _ q116 q118 :); have q124 := (Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                                    (Int.negSucc 0) rfl) q118 :); (q115 q122 q124 :) :); (Oom.pivot _ _ (fun (q117 : Oom.Miss false q36) => q114 q117) q125 :)
                                  have q131 := fun (q128 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 q99))) (q129 : Oom.Miss false q33) => And.left (Oom.Laws.L_mulRow_up _ _ _ q46)
                                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q32 _ q99 _ (@Oom.Order.step _ _ _ q96 _ q4 rfl) rfl) q128) q129
                                  let q134 := Oom.L (Nat.card I * m)
                                  let q135 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q134 q80)
                                  let q137 := Oom.dot (Int.negSucc 0) q134 Oom.dotZ
                                  let q138 := Oom.dot (Int.negSucc 0) Oom.dotU q137
                                  have q145 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                  have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) rfl
                                  have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q134 (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                  have q150 := Oom.fuse_right _ _ _ _ _ _ q24 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                  have q151 := Oom.fuse_right _ _ _ _ _ _ q150 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
                                  have q152 := Oom.fuse_cancel _ _ _ _ _ _ q151 q134 (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                  have q156 := fun (q133 : Oom.Miss false q135 → Oom.Miss false q8 → Oom.Miss false q79 → False) (q136 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                    (Int.negSucc 0) q134 q76)) → Oom.Miss true q138 → False) (q139 : Oom.Miss false q8) (q140 : Oom.Miss false q79) (q141 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q80)) => have q143 := (fun
                                    (q142 : Oom.Miss false q135) => q133 q142 q139 q140 :); have q155 := (fun (q144 : Oom.Holds false q135) => have q149 := (Oom.fuse_pos _ _ _ _ _ _ q148 rfl rfl rfl true _ Oom.miss_zero q144 :);
                                    have q154 := (Oom.fuse_pos _ _ _ _ _ _ q153 rfl rfl rfl true _ q141 q144 :); (q136 q149 q154 :) :); (Oom.pivot _ _ q143 q155 :)
                                  have q161 := fun (q157 : Oom.Miss false q135) (q158 : Oom.Miss false q8) (q159 : Oom.Miss false q79) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q134 _ q80 _
                                    (@Oom.Order.step _ _ _ _ _ q7 rfl) rfl) q157) q158 q159
                                  have q168 := Oom.fuse_left _ _ _ _ _ _ q104 q134 (Int.negSucc 0) (Int.negSucc 0) rfl
                                  have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 q96 (Int.ofNat 1) (Int.negSucc 0) rfl
                                  have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                  have q174 := fun (q162 : Oom.Miss false q97 → False) (q163 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.negSucc 0) q134 q4))) → Oom.Miss true q138 → False)
                                    (q164 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q134 q76))) (q165 : Oom.Miss true q138) => have q172 := (fun (q167 : Oom.Holds false q97) =>
                                    have q171 := (Oom.fuse_pos _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q164 q167 :); (q163 q171 q165 :) :);
                                    (Oom.pivot _ _ (fun (q166 : Oom.Miss false q97) => q162 q166) q172 :)
                                  let q176 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q32 q137)
                                  have q182 := Oom.fuse_right _ _ _ _ _ _ q103 q134 (Int.negSucc 0) (Int.negSucc 0) rfl
                                  have q183 := Oom.fuse_left _ _ _ _ _ _ q182 q96 (Int.ofNat 1) (Int.ofNat 1) rfl
                                  have q184 := Oom.fuse_cancel _ _ _ _ _ _ q183 q32 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                  have q185 := Oom.fuse_both _ _ _ _ _ _ q184 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                  have q187 := Oom.fuse_right _ _ _ _ _ _ q24 q134 (Int.negSucc 0) (Int.negSucc 0) rfl
                                  have q188 := Oom.fuse_cancel _ _ _ _ _ _ q187 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q189 := Oom.fuse_both _ _ _ _ _ _ q188 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                  have q193 := fun (q175 : Oom.Miss true q176 → False) (q177 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 q99)) → Oom.Miss false q33 → False) (q178 : Oom.Miss true (Oom.dot
                                    (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.negSucc 0) q134 q4)))) (q179 : Oom.Miss true q138) => have q191 := (fun (q181 : Oom.Holds true q176) =>
                                    have q186 := (Oom.fuse_pos _ _ _ _ _ _ q185 rfl rfl rfl false _ q178 q181 :); have q190 := (Oom.fuse_pos _ _ _ _ _ _ q189 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                    (@Eq.refl Bool true) false _ q179 q181 :); (q177 q186 q190 :) :); (Oom.pivot _ _ (fun (q180 : Oom.Miss true q176) => q175 q180) q191 :)
                                  have q199 := Oom.fuse_left _ _ _ _ _ _ q24 q134 (Int.negSucc 0) (Int.negSucc 0) rfl
                                  have q200 := Oom.fuse_right _ _ _ _ _ _ q199 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                  have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q49 (Int.ofNat 1) (Int.negSucc 0) rfl
                                  have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                  have q206 := fun (q194 : Oom.Miss false q50 → False) (q195 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q49 q137)) → False) (q196 : Oom.Miss true q176) => have q204 := (fun
                                    (q198 : Oom.Holds false q50) => have q203 := (Oom.fuse_pos _ _ _ _ _ _ q202 rfl rfl rfl true _ q196 q198 :); (q195 q203 :) :); (Oom.pivot _ _ (fun (q197 : Oom.Miss false q50) => q194 q197) q204 :)
                                  let q215 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L m) Oom.dotZ)
                                  have q220 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                  have q223 := Oom.fuse_left _ _ _ _ _ _ q24 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                  have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
                                  have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                  have q230 := fun (q214 : Oom.Miss false q215 → False) (q216 : Oom.Miss false q8 → Oom.Miss false q79 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q80) → False) (q217 : Oom.Miss false q8) =>
                                    have q226 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q7 rfl q217 :); have q228 := (fun (q219 : Oom.Holds false q215) => have q222 := (Oom.fuse_pos _ _ _ _ _ _ q221 rfl rfl rfl false _
                                    (Oom.miss_neg false (Int.negSucc 0) rfl) q219 :); have q227 := (Oom.fuse_pos _ _ _ _ _ _ q225 rfl rfl rfl true _ q226 q219 :); (q216 q217 q222 q227 :) :);
                                    (Oom.pivot _ _ (fun (q218 : Oom.Miss false q215) => q214 q218) q228 :)
                                  have q236 := Oom.fuse_right _ _ _ _ _ _ q24 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
                                  have q237 := Oom.fuse_cancel _ _ _ _ _ _ q236 q96 (Int.ofNat 1) (Int.negSucc 0) rfl
                                  have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                  have q242 := fun (q231 : Oom.Miss false q97 → False) (q232 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 Oom.dotZ)) → False) (q233 : Oom.Miss false q215) => have q240 := (fun
                                    (q235 : Oom.Holds false q97) => have q239 := (Oom.fuse_pos _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q233 q235 :); (q232 q239 :) :);
                                    (Oom.pivot _ _ (fun (q234 : Oom.Miss false q97) => q231 q234) q240 :)
                                  have q251 := fun (q243 : Oom.Miss false q33 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 Oom.dotZ)) → False) (q244 : Oom.Miss false q36 → False) (q245 : Oom.Miss false
                                    (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 Oom.dotZ))) => have q247 := (fun (q246 : Oom.Miss false q33) => q243 q246 q245 :); have q250 := (fun (q248 : Oom.Holds false q33) =>
                                    have q249 := (Oom.fuse_pos _ _ _ _ _ _ q41 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q248 :); (q244 q249 :) :); (Oom.pivot _ _ q247 q250 :)
                                  have q252 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q46))
                                  have q255 := fun (q1 : Nat.lt (Nat.card I * m) q2) => have q74 := (Oom.combine _ _ _ q61 q73 (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q132 := (Oom.combine _ _ _ q110 (Oom.Laws.L_leRow _ _
                                    (peak_le q113)) (Oom.combine _ _ _ q127 q74 q131) :); have q209 := (fun (q207 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q49 q137))) => And.left (Oom.Laws.L_ltRow _ _ q1)
                                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q134 q49 _ q137 rfl) q207) :); have q210 := (Oom.combine _ _ _ q193 (Oom.combine _ _ _ q206 q73 q209) q131 :); have q211 := (Oom.combine _ _ _ q174
                                    (Oom.Laws.L_leRow _ _ (peak_le q113)) q210 :); have q212 := (Oom.combine _ _ _ q94 q132 (Oom.combine _ _ _ q156 q161 q211) :); have q213 := (Oom.combine _ _ _ q30 (Oom.combine _ _ _ q45 q47 q74) q212 :);
                                    have q253 := (Oom.combine _ _ _ q242 (Oom.Laws.L_leRow _ _ (peak_le q113)) (Oom.combine _ _ _ q251 q252 q74) :); have q254 := (Oom.combine _ _ _ q230 q253 (Oom.combine _ _ _ q156 q161 q211) :);
                                    (Oom.combine _ _ _ q17 q213 q254 :)
                                  exact Nat.le_of_not_gt q255)⟩
  room := ⟨∑ i, (s i).room.val, Nat.lt_succ_of_le (sum_le_max _)⟩
  log a b := ⟨∑ i, ((s i).log a b).val, Nat.lt_succ_of_le (sum_le_max _)⟩

set_option maxHeartbeats 4000000 in
lemma aggregate_gates :
    Gates (aggregate (m := m) (p := p) (I := I))
      (2 ^ ⌜80⌝ * (1 + Nat.card I) *
        (1 + Nat.clog 2 (Nat.card I) + Nat.clog 2 m + Nat.clog 2 p)) := by
  (suffices q0 : ∑ i : I, (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + shield (OfNat.ofNat (nat_lit 65536)) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) m)) + Finset.card (α := I) Finset.univ * (OfNat.ofNat
     (nat_lit 1024) * (OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 2) * span fun (s : I → Score m p) => ∑ i : I, Int.natAbs (s i).exp.val)) + shield (OfNat.ofNat (nat_lit 65536)) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat
     (nat_lit 2)) (Nat.card I * m)) + (∑ i : I, (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + Finset.card (α := I) Finset.univ * (OfNat.ofNat (nat_lit 16) * span fun (s : I → Score m p) =>
     ∑ i : I, (s i).room.val) + tally fun (i : Bool) => tally fun (i_1 : Bool) => ∑ i : I, (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + Finset.card (α := I) Finset.univ * (OfNat.ofNat (nat_lit 16) * span
     fun (s : I → Score m p) => ∑ i_2 : I, ((s i_2).log i i_1).val)) + OfNat.ofNat (nat_lit 0) ≤ OfNat.ofNat (nat_lit 2) ^ shield (OfNat.ofNat (nat_lit 80)) * (OfNat.ofNat (nat_lit 1) + Nat.card I) * (OfNat.ofNat (nat_lit 1) + Nat.clog
     (OfNat.ofNat (nat_lit 2)) (Nat.card I) + Nat.clog (OfNat.ofNat (nat_lit 2)) m + Nat.clog (OfNat.ofNat (nat_lit 2)) p) from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @Pi.finite _ _ (@Finite.of_fintype I qi1) (fun (q1 : I) => Score.bus_finite m p)
      have q6 := fun (q3 : I) => have q4 := (@Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (I → Score m p) instBusForall) q3 :); (Cost.map (Cost.map q4 (Score.bus_proj_exp m p)) (@Signed.svalue m) :)
      let q11 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.card I)) Oom.dotZ
      let q12 := Oom.dot (Int.negSucc 0) Oom.dotU q11
      let q14 := Oom.dot (Int.negSucc 0) (Oom.L (Nat.card I)) Oom.dotZ
      let q15 := Oom.dot (Int.negSucc 0) Oom.dotU q14
      have q18 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
      have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q24 := fun (q10 : Oom.Miss false q12 → False) (q13 : Oom.Miss false q15 → False) => have q22 := (fun (q17 : Oom.Holds false q12) => have q21 := (Oom.fuse_pos _ _ _ _ _ _ q20 rfl rfl rfl false _ (Oom.miss_neg false
        (Int.negSucc 0) rfl) q17 :); (q13 q21 :) :); (Oom.pivot _ _ (fun (q16 : Oom.Miss false q12) => q10 q16) q22 :)
      let q26 := Oom.dot (Int.ofNat 0) Oom.dotU q11
      have q31 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
      have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q37 := fun (q25 : Oom.Miss false q26 → False) (q27 : Oom.Miss false q15 → Oom.Miss false q12 → False) (q28 : Oom.Miss false q12) => have q35 := (fun (q30 : Oom.Holds false q26) =>
        have q34 := (Oom.fuse_pos _ _ _ _ _ _ q33 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q30 :); (q27 q34 q28 :) :); (Oom.pivot _ _ (fun (q29 : Oom.Miss false q26) => q25 q29) q35 :)
      have q69 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
      let q83 := Oom.dot (Int.ofNat 1) (Oom.L m) q11
      let q84 := Oom.dot (Int.ofNat 0) Oom.dotU q83
      let q86 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L m) Oom.dotZ)
      let q87 := Oom.dot (Int.negSucc 0) (Oom.L m) q14
      have q92 := Oom.fuse_right _ _ _ _ _ _ q31 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
      have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q96 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q101 := fun (q82 : Oom.Miss false q84 → False) (q85 : Oom.Miss false q15 → Oom.Miss false q86 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q87) → False) (q88 : Oom.Miss false q15) (q89 : Oom.Miss false q12) =>
        have q99 := (fun (q91 : Oom.Holds false q84) => have q95 := (Oom.fuse_pos _ _ _ _ _ _ q94 rfl rfl rfl false _ q89 q91 :); have q98 := (Oom.fuse_pos _ _ _ _ _ _ q97 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q91 :);
        (q85 q88 q95 q98 :) :); (Oom.pivot _ _ (fun (q90 : Oom.Miss false q84) => q82 q90) q99 :)
      have q110 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
      have q111 := Oom.fuse_right _ _ _ _ _ _ q110 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
      let q141 := Oom.L (Nat.card I * m)
      let q142 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q141 q87)
      let q144 := Oom.dot (Int.negSucc 0) q141 Oom.dotZ
      let q145 := Oom.dot (Int.negSucc 0) Oom.dotU q144
      have q152 := Oom.fuse_cancel _ _ _ _ _ _ q31 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.negSucc 0) rfl
      have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) rfl
      have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 q141 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q157 := Oom.fuse_right _ _ _ _ _ _ q31 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q158 := Oom.fuse_right _ _ _ _ _ _ q157 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q141 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q163 := fun (q140 : Oom.Miss false q142 → Oom.Miss false q15 → Oom.Miss false q86 → False) (q143 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q141 q83)) → Oom.Miss true q145 → False)
        (q146 : Oom.Miss false q15) (q147 : Oom.Miss false q86) (q148 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q87)) => have q150 := (fun (q149 : Oom.Miss false q142) => q140 q149 q146 q147 :); have q162 := (fun
        (q151 : Oom.Holds false q142) => have q156 := (Oom.fuse_pos _ _ _ _ _ _ q155 rfl rfl rfl true _ Oom.miss_zero q151 :); have q161 := (Oom.fuse_pos _ _ _ _ _ _ q160 rfl rfl rfl true _ q148 q151 :); (q143 q156 q161 :) :);
        (Oom.pivot _ _ q150 q162 :)
      have q168 := fun (q164 : Oom.Miss false q142) (q165 : Oom.Miss false q15) (q166 : Oom.Miss false q86) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q141 _ q87 _
        (@Oom.Order.step _ _ _ _ _ q14 rfl) rfl) q164) q165 q166
      have q175 := Oom.fuse_left _ _ _ _ _ _ q111 q141 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q189 := Oom.fuse_right _ _ _ _ _ _ q110 q141 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q194 := Oom.fuse_right _ _ _ _ _ _ q31 q141 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q206 := Oom.fuse_left _ _ _ _ _ _ q31 q141 (Int.negSucc 0) (Int.negSucc 0) rfl
      let q222 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L m) Oom.dotZ)
      have q227 := Oom.fuse_cancel _ _ _ _ _ _ q31 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q230 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q231 := Oom.fuse_cancel _ _ _ _ _ _ q230 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q237 := fun (q221 : Oom.Miss false q222 → False) (q223 : Oom.Miss false q15 → Oom.Miss false q86 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q87) → False) (q224 : Oom.Miss false q15) => have q233 := (Oom.weaken true false
        (Int.negSucc 0) (Int.negSucc 0) q14 rfl q224 :); have q235 := (fun (q226 : Oom.Holds false q222) => have q229 := (Oom.fuse_pos _ _ _ _ _ _ q228 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q226 :);
        have q234 := (Oom.fuse_pos _ _ _ _ _ _ q232 rfl rfl rfl true _ q233 q226 :); (q223 q224 q229 q234 :) :); (Oom.pivot _ _ (fun (q225 : Oom.Miss false q222) => q221 q225) q235 :)
      have q243 := Oom.fuse_right _ _ _ _ _ _ q31 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
      have q263 : (∀ (q7 : I → Score m p), Int.natAbs (∑ i, (q7 i).exp.val) ≤ Nat.card I * m) := fun (q7 : I → Score m p) => let q9 := (Int.natAbs (∑ i, (q7 i).exp.val) :); let q39 := (Oom.L (Nat.card I * peak fun i => Int.natAbs
        (q7 i).exp.val) :); let q40 := (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q39 Oom.dotZ) :); let q42 := (Oom.dot (Int.ofNat 1) q39 Oom.dotZ :); let q43 := (Oom.dot (Int.ofNat 0) Oom.dotU q42 :);
        have q47 := (Oom.fuse_cancel _ _ _ _ _ _ q31 q39 (Int.ofNat 1) (Int.negSucc 0) rfl :); have q48 := (Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl :); have q52 := (fun
        (q38 : Oom.Miss false q40 → Oom.Miss false q26 → False) (q41 : Oom.Miss false q43 → False) (q44 : Oom.Miss false q26) => have q50 := (fun (q46 : Oom.Holds false q40) => have q49 := (Oom.fuse_pos _ _ _ _ _ _ q48 (@Eq.refl Bool true)
        (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q46 :); (q41 q49 :) :); (Oom.pivot _ _ (fun (q45 : Oom.Miss false q40) => q38 q45 q44) q50 :) :); have q53 := (@Eq.refl ℕ (Nat.card I * peak
        fun i => Int.natAbs (q7 i).exp.val) :); have q54 := (And.left (And.right (Oom.Laws.L_mulRow_up _ _ _ q53)) :); let q56 := (Oom.L q9 :); let q57 := (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q56 q42) :);
        have q62 := (Oom.fuse_right _ _ _ _ _ _ q31 q39 (Int.ofNat 1) (Int.ofNat 1) rfl :); have q63 := (Oom.fuse_cancel _ _ _ _ _ _ q62 q56 (Int.ofNat 1) (Int.negSucc 0) rfl :); have q64 := (Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU
        (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl :); have q68 := (fun (q55 : Oom.Miss false q57 → False) (q58 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q56 Oom.dotZ)) → False) (q59 : Oom.Miss false q43) =>
        have q66 := (fun (q61 : Oom.Holds false q57) => have q65 := (Oom.fuse_pos _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q59 q61 :); (q58 q65 :) :); (Oom.pivot _ _ (fun
        (q60 : Oom.Miss false q57) => q55 q60) q66 :) :); have q70 := (Oom.fuse_right _ _ _ _ _ _ q69 q39 (Int.ofNat 1) (Int.negSucc 0) rfl :); have q71 := (Oom.fuse_left _ _ _ _ _ _ q70 (Oom.L (∑ i, Int.natAbs (q7 i).exp.val))
        (Int.ofNat 1) (Int.ofNat 1) rfl :); have q72 := (Oom.fuse_cancel _ _ _ _ _ _ q71 q56 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0)) :); have q73 := (Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.ofNat 0)
        (Int.ofNat 0) rfl :); have q74 := (Oom.fuse_cancel _ _ _ _ _ _ q31 q39 (Int.negSucc 0) (Int.ofNat 1) rfl :); have q75 := (Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.L (∑ i, Int.natAbs (q7 i).exp.val)) (Int.ofNat 1) (Int.negSucc 0) rfl :);
        have q76 := (Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0)) :); have q77 := (Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
        (∑ i, Int.natAbs (q7 i).exp.val)) q42)) (@Oom.Laws.L_leRow _ _ (@Oom.sum_bound I _ _)) :); have q78 := (Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q77 :);
        have q79 := (Oom.fuse_neg _ _ _ _ _ _ q73 rfl rfl rfl false false q78 :); have q80 := (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q56 (Oom.dot (Int.ofNat 1) (Oom.L (∑ i, Int.natAbs
        (q7 i).exp.val)) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q9 _ (@Cost.sum_abs I _ _)) q79 :); let q103 := (Oom.L (peak fun i => Int.natAbs (q7 i).exp.val) :); let q104 := (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q103
        (Oom.dot (Int.ofNat 1) (Oom.L m) Oom.dotZ)) :); let q106 := (Oom.dot (Int.ofNat 1) q103 q11 :); have q112 := (Oom.fuse_cancel _ _ _ _ _ _ q111 q103 (Int.ofNat 1) (Int.negSucc 0) rfl :);
        have q113 := (Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl :); have q117 := (fun (q102 : Oom.Miss false q104 → False) (q105 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q106) → False)
        (q107 : Oom.Miss false q84) => have q115 := (fun (q109 : Oom.Holds false q104) => have q114 := (Oom.fuse_pos _ _ _ _ _ _ q113 rfl rfl rfl false _ q107 q109 :); (q105 q114 :) :); (Oom.pivot _ _ (fun (q108 : Oom.Miss false q104) =>
        q102 q108) q115 :) :); have q120 := (fun (q118 : I) => Nat.le_trans (@Signed.bound m ((q7 q118).exp)) (Nat.le_refl m) :); have q126 := (Oom.fuse_left _ _ _ _ _ _ q110 q103 (Int.ofNat 1) (Int.ofNat 1) rfl :);
        have q127 := (Oom.fuse_cancel _ _ _ _ _ _ q126 q39 (Int.negSucc 0) (Int.ofNat 1) rfl :); have q128 := (Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl :);
        have q130 := (Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl :); have q134 := (fun (q121 : Oom.Miss false q43 → False) (q122 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
        (Int.negSucc 0) q39 q106)) → Oom.Miss false q40 → False) (q123 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q106)) => have q132 := (fun (q125 : Oom.Holds false q43) => have q129 := (Oom.fuse_pos _ _ _ _ _ _ q128
        (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q123 q125 :); have q131 := (Oom.fuse_pos _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
        (Int.negSucc 0) rfl) q125 :); (q122 q129 q131 :) :); (Oom.pivot _ _ (fun (q124 : Oom.Miss false q43) => q121 q124) q132 :) :); have q138 := (fun (q135 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
        (Int.negSucc 0) q39 q106))) (q136 : Oom.Miss false q40) => And.left (Oom.Laws.L_mulRow_up _ _ _ q53) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q39 _ q106 _ (@Oom.Order.step _ _ _ q103 _ q11 rfl) rfl) q135) q136 :);
        have q176 := (Oom.fuse_cancel _ _ _ _ _ _ q175 q103 (Int.ofNat 1) (Int.negSucc 0) rfl :); have q177 := (Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0)) :);
        have q181 := (fun (q169 : Oom.Miss false q104 → False) (q170 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q103 (Oom.dot (Int.negSucc 0) q141 q11))) → Oom.Miss true q145 → False) (q171 : Oom.Miss true
        (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q141 q83))) (q172 : Oom.Miss true q145) => have q179 := (fun (q174 : Oom.Holds false q104) => have q178 := (Oom.fuse_pos _ _ _ _ _ _ q177 (@Eq.refl Bool true)
        (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q171 q174 :); (q170 q178 q172 :) :); (Oom.pivot _ _ (fun (q173 : Oom.Miss false q104) => q169 q173) q179 :) :); let q183 := (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
        (Int.ofNat 1) q39 q144) :); have q190 := (Oom.fuse_left _ _ _ _ _ _ q189 q103 (Int.ofNat 1) (Int.ofNat 1) rfl :); have q191 := (Oom.fuse_cancel _ _ _ _ _ _ q190 q39 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0)) :);
        have q192 := (Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0)) :); have q195 := (Oom.fuse_cancel _ _ _ _ _ _ q194 q39 (Int.negSucc 0) (Int.ofNat 1) rfl :);
        have q196 := (Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl :); have q200 := (fun (q182 : Oom.Miss true q183 → False) (q184 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
        (Int.negSucc 0) q39 q106)) → Oom.Miss false q40 → False) (q185 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q103 (Oom.dot (Int.negSucc 0) q141 q11)))) (q186 : Oom.Miss true q145) => have q198 := (fun
        (q188 : Oom.Holds true q183) => have q193 := (Oom.fuse_pos _ _ _ _ _ _ q192 rfl rfl rfl false _ q185 q188 :); have q197 := (Oom.fuse_pos _ _ _ _ _ _ q196 (@Eq.refl Bool true) (@Eq.refl Bool true)
        (@Eq.refl Bool true) false _ q186 q188 :); (q184 q193 q197 :) :); (Oom.pivot _ _ (fun (q187 : Oom.Miss true q183) => q182 q187) q198 :) :); have q207 := (Oom.fuse_right _ _ _ _ _ _ q206 q39 (Int.ofNat 1) (Int.ofNat 1) rfl :);
        have q208 := (Oom.fuse_cancel _ _ _ _ _ _ q207 q56 (Int.ofNat 1) (Int.negSucc 0) rfl :); have q209 := (Oom.fuse_both _ _ _ _ _ _ q208 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0)) :);
        have q213 := (fun (q201 : Oom.Miss false q57 → False) (q202 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q56 q144)) → False) (q203 : Oom.Miss true q183) => have q211 := (fun (q205 : Oom.Holds false q57) =>
        have q210 := (Oom.fuse_pos _ _ _ _ _ _ q209 rfl rfl rfl true _ q203 q205 :); (q202 q210 :) :); (Oom.pivot _ _ (fun (q204 : Oom.Miss false q57) => q201 q204) q211 :) :); have q244 := (Oom.fuse_cancel _ _ _ _ _ _ q243 q103
        (Int.ofNat 1) (Int.negSucc 0) rfl :); have q245 := (Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl :); have q249 := (fun (q238 : Oom.Miss false q104 → False) (q239 : Oom.Miss false (Oom.dot
        (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q103 Oom.dotZ)) → False) (q240 : Oom.Miss false q222) => have q247 := (fun (q242 : Oom.Holds false q104) => have q246 := (Oom.fuse_pos _ _ _ _ _ _ q245 (@Eq.refl Bool true)
        (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q240 q242 :); (q239 q246 :) :); (Oom.pivot _ _ (fun (q241 : Oom.Miss false q104) => q238 q241) q247 :) :); have q258 := (fun (q250 : Oom.Miss false q40 → Oom.Miss false (Oom.dot
        (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q103 Oom.dotZ)) → False) (q251 : Oom.Miss false q43 → False) (q252 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q103 Oom.dotZ))) => have q254 := (fun
        (q253 : Oom.Miss false q40) => q250 q253 q252 :); have q257 := (fun (q255 : Oom.Holds false q40) => have q256 := (Oom.fuse_pos _ _ _ _ _ _ q48 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q255 :); (q251 q256 :) :);
        (Oom.pivot _ _ q254 q257 :) :); have q259 := (And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q53)) :); have q262 := (fun (q8 : Nat.lt (Nat.card I * m) q9) => have q81 := (Oom.combine _ _ _ q68 q80 (And.right
        (Oom.Laws.L_ltRow _ _ q8)) :); have q139 := (Oom.combine _ _ _ q117 (Oom.Laws.L_leRow _ _ (peak_le q120)) (Oom.combine _ _ _ q134 q81 q138) :); have q216 := (fun (q214 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
        (Int.ofNat 1) q56 q144))) => And.left (Oom.Laws.L_ltRow _ _ q8) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q141 q56 _ q144 rfl) q214) :); have q217 := (Oom.combine _ _ _ q200 (Oom.combine _ _ _ q213 q80 q216) q138 :);
        have q218 := (Oom.combine _ _ _ q181 (Oom.Laws.L_leRow _ _ (peak_le q120)) q217 :); have q219 := (Oom.combine _ _ _ q101 q139 (Oom.combine _ _ _ q163 q168 q218) :); have q220 := (Oom.combine _ _ _ q37
        (Oom.combine _ _ _ q52 q54 q81) q219 :); have q260 := (Oom.combine _ _ _ q249 (Oom.Laws.L_leRow _ _ (peak_le q120)) (Oom.combine _ _ _ q258 q259 q81) :); have q261 := (Oom.combine _ _ _ q237 q260
        (Oom.combine _ _ _ q163 q168 q218) :); (Oom.combine _ _ _ q24 q220 q261 :) :); (Nat.le_of_not_gt q262 :)
      have q264 := @Signed.build _ _ _ _ _ q2 (@Cost.sumInt _ _ _ q2 Finset.univ _ _ q6) q263
      have q267 := fun (q265 : I → Score m p) => Nat.lt_succ_of_le (@sum_le_max p I qi1 (fun i => (q265 i).room))
      have q271 := fun (q268 : I) => have q269 := (@Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (I → Score m p) instBusForall) q268 :); (Cost.map (Cost.map q269 (Score.bus_proj_room m p)) (@Gates.fin_val (p + 1)) :)
      have q272 := Cost.fin q267 (@Cost.sumNat _ _ _ q2 _ _ Finset.univ q271)
      have q285 := fun (q273 : Bool) => have q284 := (fun (q274 : Bool) => have q277 := (fun (q275 : I → Score m p) => have q276 := (@sum_le_max m I qi1 (fun i => (q275 i).log q273 q274) :); (Nat.lt_succ_of_le q276 :) :); have q282 := (fun
        (q278 : I) => have q279 := (@Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (I → Score m p) instBusForall) q278 :); have q280 := (Cost.eval (Cost.map q279 (Score.bus_proj_log m p)) q273 :); (Cost.map (Cost.eval q280 q274)
        (@Gates.fin_val (m + 1)) :) :); (Cost.fin q277 (@Cost.sumNat _ _ _ q2 _ _ Finset.univ q282) :) :); (@Cost.lam _ _ _ Bool.instFinite _ _ _ _ q284 :)
      have q286 := Cost.pair q272 (@Cost.lam _ _ _ Bool.instFinite _ _ _ _ q285)
      have q287 := Cost.map (Cost.pair q264 q286) (Score.bus_mk (Nat.card I * m) (Nat.card I * p))
      exact @Cost.le _ _ _ _ _ _ aggregate q287 q0))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := 2 ^ shield 80 * (1 + Nat.card I)
   let q3 := Nat.clog 2 (Nat.card I)
   let q4 := Nat.clog 2 m
   let q5 := 1 + q3 + q4
   let q6 := q5 + Nat.clog 2 p
   let q7 := q2 * q6
   let q8 := shield 65536 * (1 + q4)
   let q9 := 0 + 0 + q8
   let q10 := ∑ i : I, q9
   let q11 := Finset.card (α := I) Finset.univ
   let q12 := span fun (s : I → Score m p) => ∑ i : I, Int.natAbs (s i).exp.val
   let q13 := 2 * q12
   let q14 := 1 + q13
   let q15 := 1024 * q14
   let q16 := q11 * q15
   let q17 := q10 + q16
   let q18 := 1 + Nat.clog 2 (Nat.card I * m)
   let q19 := shield 65536 * q18
   let q20 := q17 + q19
   let q21 := ∑ i : I, (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
   let q22 := p + 1
   let q23 := span fun (s : I → Score m p) => ∑ i : I, (s i).room.val
   let q24 := 16 * q23
   let q25 := q11 * q24
   let q26 := q21 + q25
   let q27 := m + 1
   let q28 := tally fun (i : Bool) => tally fun (i_1 : Bool) => q21 + q11 * (OfNat.ofNat (nat_lit 16) * span fun (s : I → Score m p) => ∑ i_2 : I, ((s i_2).log i i_1).val)
   let q29 := q26 + q28
   let q30 := q20 + q29
   let q31 := q30 + 0
   let q33 := Oom.L (Nat.clog 2 p)
   let q34 := Oom.dot (Int.ofNat 1) q33 Oom.dotZ
   let q35 := Oom.dot (Int.negSucc 71) Oom.dotU q34
   let q37 := Oom.dot (Int.negSucc 0) q33 Oom.dotZ
   let q38 := Oom.dot (Int.ofNat 11) Oom.dotU q37
   have q41 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 61)
   have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 11) (Int.negSucc 71) (Int.negSucc 0) rfl
   have q47 := fun (q32 : Oom.Miss true q35 → False) (q36 : Oom.Miss true q38 → False) => have q45 := (fun (q40 : Oom.Holds true q35) => have q44 := (Oom.fuse_pos _ _ _ _ _ _ q43 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q40 :); (q36 q44 :) :); (Oom.pivot _ _ (fun (q39 : Oom.Miss true q35) => q32 q39) q45 :)
   let q49 := Oom.dot (Int.negSucc 70) Oom.dotU q34
   have q54 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
   have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 11) (Int.negSucc 70) (Int.negSucc 0) rfl
   have q60 := fun (q48 : Oom.Miss true q49 → False) (q50 : Oom.Miss true q38 → Oom.Miss true q35 → False) (q51 : Oom.Miss true q35) => have q58 := (fun (q53 : Oom.Holds true q49) =>
     have q57 := (Oom.fuse_pos _ _ _ _ _ _ q56 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q53 :); (q50 q57 q51 :) :); (Oom.pivot _ _ (fun (q52 : Oom.Miss true q49) => q48 q52) q58 :)
   let q62 := Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) q33 Oom.dotZ)
   let q63 := Oom.dot (Int.negSucc 67) Oom.dotU q34
   let q65 := Oom.dot (Int.ofNat 79) Oom.dotU (Oom.dot (Int.negSucc 1) q33 Oom.dotZ)
   have q68 := Oom.fuse_nil (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 57)
   have q69 := Oom.fuse_cancel _ _ _ _ _ _ q68 q33 (Int.ofNat 1) (Int.ofNat 2) rfl
   have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.negSucc 67) (Int.negSucc 78) (Int.negSucc 0) rfl
   have q74 := Oom.fuse_nil (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 57)
   have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q33 (Int.negSucc 0) (Int.ofNat 2) rfl
   have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 11) (Int.negSucc 78) (Int.negSucc 0) rfl
   have q78 := Oom.fuse_nil (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 1)
   have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q33 (Int.negSucc 1) (Int.ofNat 2) rfl
   have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 79) (Int.negSucc 78) (Int.ofNat 0) rfl
   have q83 := fun (q61 : Oom.Miss true q62 → Oom.Miss true q63 → False) (q64 : Oom.Miss true q38 → Oom.Miss true q65 → Oom.Miss true q49 → False) (q66 : Oom.Miss true q49) => have q72 := (fun (q67 : Oom.Miss true q62) =>
     have q71 := (Oom.fuse_neg _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q67 :); (q61 q67 q71 :) :); have q82 := (fun (q73 : Oom.Holds true q62) =>
     have q77 := (Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q73 :); have q81 := (Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q73 :); (q64 q77 q81 q66 :) :); (Oom.pivot _ _ q72 q82 :)
   have q91 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 57)
   have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.L 1) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.negSucc 56) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q95 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 57)
   have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.negSucc 56) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q100 := fun (q84 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q85 : Oom.Miss true (Oom.dot (Int.negSucc 56) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q62 → Oom.Miss true (Oom.dot (Int.negSucc 56) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q63 → False) (q86 : Oom.Miss true q62) (q87 : Oom.Miss true q63) =>
     have q89 := (fun (q88 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q84 q88 :); have q99 := (fun (q90 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ))) => have q94 := (Oom.fuse_pos _ _ _ _ _ _ q93 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q90 :); have q98 := (Oom.fuse_pos _ _ _ _ _ _ q97 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q90 :); (q85 q94 q86 q98 q87 :) :); (Oom.pivot _ _ q89 q99 :)
   have q101 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   let q103 := Oom.L (Nat.card I)
   let q104 := Oom.dot (Int.ofNat 1) q103 Oom.dotZ
   let q105 := Oom.dot (Int.negSucc 62) Oom.dotU q104
   let q107 := Oom.dot (Int.negSucc 0) q103 Oom.dotZ
   let q108 := Oom.dot (Int.ofNat 3) Oom.dotU q107
   let q109 := Oom.dot (Int.negSucc 0) q103 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   let q110 := Oom.dot (Int.negSucc 59) Oom.dotU q109
   have q118 := Oom.fuse_cancel _ _ _ _ _ _ q54 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 3) (Int.negSucc 62) (Int.negSucc 0) rfl
   have q123 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q124 := Oom.fuse_left _ _ _ _ _ _ q123 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q125 := Oom.fuse_cancel _ _ _ _ _ _ q124 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.negSucc 59) (Int.negSucc 62) (Int.negSucc 122) rfl
   have q130 := fun (q102 : Oom.Miss true (Oom.dot (Int.negSucc 56) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q62 → Oom.Miss true (Oom.dot (Int.negSucc 56) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q63 → Oom.Miss true q105 → False) (q106 : Oom.Miss true q108 → Oom.Miss true (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q49 → Oom.Miss true q110 → False) (q111 : Oom.Miss true (Oom.dot (Int.negSucc 56) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q112 : Oom.Miss true q62) (q113 : Oom.Miss true (Oom.dot
     (Int.negSucc 56) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q114 : Oom.Miss true q63) => have q116 := (fun (q115 : Oom.Miss true q105) => q102 q111 q112 q113 q114 q115 :); have q121 := (Oom.weaken true true (Int.negSucc 58)
     (Int.negSucc 56) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q113 :); have q122 := (Oom.weaken true true (Int.negSucc 70) (Int.negSucc 67) q34 rfl q114 :); have q127 := (Oom.weaken true true (Int.negSucc 122) (Int.negSucc 56)
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q113 :); have q129 := (fun (q117 : Oom.Holds true q105) => have q120 := (Oom.fuse_pos _ _ _ _ _ _ q119 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q117 :);
     have q128 := (Oom.fuse_pos _ _ _ _ _ _ q126 rfl rfl rfl true _ q127 q117 :); (q106 q120 q121 q122 q128 :) :); (Oom.pivot _ _ q116 q129 :)
   let q132 := Oom.dot (Int.negSucc 59) Oom.dotU q104
   let q133 := Oom.dot (Int.ofNat 1) q103 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   let q134 := Oom.dot (Int.negSucc 59) Oom.dotU q133
   let q135 := Oom.dot (Int.ofNat 2) q103 Oom.dotZ
   let q136 := Oom.dot (Int.negSucc 62) Oom.dotU q135
   let q137 := Oom.dot (Int.ofNat 1) q103 q34
   let q138 := Oom.dot (Int.negSucc 70) Oom.dotU q137
   let q139 := Oom.dot (Int.negSucc 119) Oom.dotU (Oom.dot (Int.ofNat 2) q103 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))
   let q140 := Oom.dot (Int.negSucc 130) Oom.dotU (Oom.dot (Int.ofNat 2) q103 q34)
   let q142 := Oom.dot (Int.negSucc 0) Oom.dotU q107
   have q149 := Oom.fuse_cancel _ _ _ _ _ _ q68 q103 (Int.ofNat 1) (Int.ofNat 2) rfl
   have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.negSucc 59) (Int.negSucc 62) (Int.negSucc 0) rfl
   have q152 := Oom.fuse_nil (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)
   have q153 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 q103 (Int.ofNat 1) (Int.ofNat 2) rfl
   have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.negSucc 59) (Int.negSucc 62) (Int.negSucc 56) rfl
   have q157 := Oom.fuse_left _ _ _ _ _ _ q152 q33 (Int.ofNat 1) (Int.ofNat 2) rfl
   have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 q103 (Int.ofNat 1) (Int.ofNat 2) rfl
   have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.negSucc 70) (Int.negSucc 62) (Int.negSucc 78) (@Eq.refl ℤ (Int.negSucc 78))
   have q162 := Oom.fuse_nil (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2)
   have q163 := Oom.fuse_left _ _ _ _ _ _ q162 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 q103 (Int.ofNat 2) (Int.ofNat 2) rfl
   have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.negSucc 119) (Int.negSucc 62) (Int.negSucc 56) rfl
   have q167 := Oom.fuse_left _ _ _ _ _ _ q162 q33 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q103 (Int.ofNat 2) (Int.ofNat 2) rfl
   have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.negSucc 130) (Int.negSucc 62) (Int.negSucc 67) rfl
   have q174 := Oom.fuse_nil (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 65)
   have q175 := Oom.fuse_cancel _ _ _ _ _ _ q174 q103 (Int.negSucc 0) (Int.ofNat 2) rfl
   have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.negSucc 0) (Int.negSucc 62) (Int.negSucc 0) rfl
   have q179 := Oom.fuse_nil (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1)
   have q180 := Oom.fuse_left _ _ _ _ _ _ q179 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 q103 (Int.negSucc 0) (Int.ofNat 2) rfl
   have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.negSucc 59) (Int.negSucc 62) (Int.negSucc 182) rfl
   have q186 := fun (q131 : Oom.Miss true q132 → Oom.Miss true q134 → Oom.Miss true q136 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q139 → Oom.Miss true q140 → Oom.Miss true q49 → False) (q141 : Oom.Miss false q142 → Oom.Miss true (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q105 → Oom.Miss true q49 → Oom.Miss true q110 → False) (q143 : Oom.Miss true (Oom.dot (Int.negSucc 56) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q144 : Oom.Miss true q62)
     (q145 : Oom.Miss true (Oom.dot (Int.negSucc 56) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q146 : Oom.Miss true q63) (q147 : Oom.Miss true q105) => have q161 := (Oom.weaken true true (Int.negSucc 59) (Int.negSucc 56)
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q145 :); have q171 := (Oom.weaken true true (Int.negSucc 70) (Int.negSucc 67) q34 rfl q146 :); have q172 := (fun (q148 : Oom.Miss true q136) =>
     have q151 := (Oom.fuse_neg _ _ _ _ _ _ q150 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q148 :); have q156 := (Oom.fuse_neg _ _ _ _ _ _ q155 rfl rfl rfl true _ q143 q148 :); have q160 := (Oom.fuse_neg _ _ _ _ _ _ q159
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q144 q148 :); have q166 := (Oom.fuse_neg _ _ _ _ _ _ q165 rfl rfl rfl true _ q145 q148 :); have q170 := (Oom.fuse_neg _ _ _ _ _ _ q169 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q146 q148 :); (q131 q151 q156 q148 q160 q161 q166 q170 q171 :) :); have q178 := (Oom.weaken true true (Int.negSucc 58) (Int.negSucc 56) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ) rfl q145 :); have q183 := (Oom.weaken true true (Int.negSucc 182) (Int.negSucc 56) (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ) rfl q143 :); have q185 := (fun (q173 : Oom.Holds true q136) =>
     have q177 := (Oom.fuse_pos _ _ _ _ _ _ q176 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q173 :); have q184 := (Oom.fuse_pos _ _ _ _ _ _ q182 rfl rfl rfl true _ q183 q173 :); (q141 q177 q178 q147 q171 q184 :) :);
     (Oom.pivot _ _ q172 q185 :)
   let q188 := Oom.dot (Int.ofNat 0) Oom.dotU q107
   let q190 := Oom.dot (Int.negSucc 29) Oom.dotU q104
   let q191 := Oom.dot (Int.negSucc 129) Oom.dotU (Oom.dot (Int.ofNat 3) q103 Oom.dotZ)
   have q204 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 30)
   have q205 := Oom.fuse_cancel _ _ _ _ _ _ q204 q103 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q206 := Oom.fuse_both _ _ _ _ _ _ q205 Oom.dotU (Int.negSucc 29) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q208 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 63)
   have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 q103 (Int.ofNat 2) (Int.negSucc 0) rfl
   have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.negSucc 62) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q212 := Oom.fuse_left _ _ _ _ _ _ q123 q33 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q213 := Oom.fuse_cancel _ _ _ _ _ _ q212 q103 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.negSucc 70) (Int.ofNat 0) (Int.negSucc 70) rfl
   have q216 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
   have q217 := Oom.fuse_left _ _ _ _ _ _ q216 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q218 := Oom.fuse_cancel _ _ _ _ _ _ q217 q103 (Int.ofNat 2) (Int.negSucc 0) rfl
   have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.negSucc 119) (Int.ofNat 0) (Int.negSucc 119) rfl
   have q222 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 130)
   have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q103 (Int.ofNat 3) (Int.negSucc 0) rfl
   have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.negSucc 129) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q227 := Oom.fuse_left _ _ _ _ _ _ q216 q33 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q103 (Int.ofNat 2) (Int.negSucc 0) rfl
   have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.negSucc 130) (Int.ofNat 0) (Int.negSucc 130) rfl
   have q233 := fun (q187 : Oom.Miss true q132 → Oom.Miss true q134 → Oom.Miss true q136 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q188 → Oom.Miss true q139 → Oom.Miss true q140 → False) (q189 : Oom.Miss true q190 → Oom.Miss true q134 → Oom.Miss true q136 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q139 → Oom.Miss true q191 → Oom.Miss true q140 → Oom.Miss true q49 → False) (q192 : Oom.Miss true q132) (q193 : Oom.Miss true q134) (q194 : Oom.Miss true q136)
     (q195 : Oom.Miss true q138) (q196 : Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q197 : Oom.Miss true q139) (q198 : Oom.Miss true q140) (q199 : Oom.Miss true q49) =>
     have q201 := (Oom.weaken true true (Int.negSucc 60) (Int.negSucc 59) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q196 :); have q202 := (fun (q200 : Oom.Miss true q188) => q187 q192 q193 q194 q195 q201 q200 q197 q198 :);
     have q220 := (Oom.weaken true true (Int.negSucc 119) (Int.negSucc 59) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q196 :); have q226 := (Oom.weaken true true (Int.negSucc 130) (Int.negSucc 70) q34 rfl q199 :); have q232 := (fun
     (q203 : Oom.Holds true q188) => have q207 := (Oom.fuse_pos _ _ _ _ _ _ q206 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q203 :); have q211 := (Oom.fuse_pos _ _ _ _ _ _ q210 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q203 :); have q215 := (Oom.fuse_pos _ _ _ _ _ _ q214 rfl rfl rfl true _ q199 q203 :); have q221 := (Oom.fuse_pos _ _ _ _ _ _ q219 rfl rfl rfl true _ q220 q203 :);
     have q225 := (Oom.fuse_pos _ _ _ _ _ _ q224 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q203 :); have q230 := (Oom.fuse_pos _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q226 q203 :); (q189 q207 (@Oom.fuse_pos _ _ _ q134 q188 _ (@Oom.fuse_both _ _ _ q133 q107 _ (@Oom.fuse_cancel _ _ _ _ _ _ q124 q103 _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q196 q203) q211 q215 q196 q221 q225 q230 q199 :) :); (Oom.pivot _ _ q202 q232 :)
   let q235 := Oom.L q4
   let q236 := Oom.dot (Int.ofNat 1) q235 q104
   let q237 := Oom.dot (Int.negSucc 59) Oom.dotU q236
   let q238 := Oom.dot (Int.ofNat 1) q235 Oom.dotZ
   let q239 := Oom.dot (Int.negSucc 59) Oom.dotU q238
   let q241 := Oom.dot (Int.negSucc 0) q235 Oom.dotZ
   let q242 := Oom.dot (Int.negSucc 0) Oom.dotU q241
   let q243 := Oom.dot (Int.negSucc 0) q235 q104
   let q244 := Oom.dot (Int.negSucc 64) Oom.dotU q243
   let q245 := Oom.dot (Int.negSucc 0) q235 q133
   let q246 := Oom.dot (Int.negSucc 59) Oom.dotU q245
   let q247 := Oom.dot (Int.negSucc 0) q235 q137
   let q248 := Oom.dot (Int.negSucc 70) Oom.dotU q247
   let q249 := Oom.dot (Int.negSucc 0) q235 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   let q250 := Oom.dot (Int.negSucc 59) Oom.dotU q249
   let q251 := Oom.dot (Int.negSucc 0) q235 q107
   let q252 := Oom.dot (Int.negSucc 76) Oom.dotU q251
   let q253 := Oom.dot (Int.negSucc 0) q235 q34
   let q254 := Oom.dot (Int.negSucc 70) Oom.dotU q253
   let q255 := Oom.dot (Int.negSucc 0) q235 q109
   let q256 := Oom.dot (Int.negSucc 60) Oom.dotU q255
   have q266 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q267 := Oom.fuse_right _ _ _ _ _ _ q266 q103 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.negSucc 59) (Int.negSucc 59) (Int.ofNat 0) rfl
   have q273 := Oom.fuse_right _ _ _ _ _ _ q123 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.negSucc 0) (Int.negSucc 59) (Int.negSucc 60) rfl
   have q278 := Oom.fuse_both _ _ _ _ _ _ q123 q103 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q279 := Oom.fuse_cancel _ _ _ _ _ _ q278 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.negSucc 64) (Int.negSucc 59) (Int.negSucc 124) rfl
   have q283 := Oom.fuse_both _ _ _ _ _ _ q124 q103 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q285 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.negSucc 59) (Int.negSucc 59) (Int.negSucc 119) (@Eq.refl ℤ (Int.negSucc 119))
   have q287 := Oom.fuse_both _ _ _ _ _ _ q212 q103 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.negSucc 70) (Int.negSucc 59) (Int.negSucc 130) (@Eq.refl ℤ (Int.negSucc 130))
   have q291 := Oom.fuse_right _ _ _ _ _ _ q124 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.negSucc 59) (Int.negSucc 59) (Int.negSucc 119) rfl
   have q297 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 137)
   have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.negSucc 76) (Int.negSucc 59) (Int.negSucc 0) rfl
   have q302 := Oom.fuse_right _ _ _ _ _ _ q212 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q303 := Oom.fuse_cancel _ _ _ _ _ _ q302 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.negSucc 70) (Int.negSucc 59) (Int.negSucc 130) rfl
   have q307 := Oom.fuse_cancel _ _ _ _ _ _ q125 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.negSucc 60) (Int.negSucc 59) (Int.negSucc 120) rfl
   have q313 := fun (q234 : Oom.Miss true q132 → Oom.Miss true q134 → Oom.Miss true q136 → Oom.Miss true q237 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q239 → False)
     (q240 : Oom.Miss false q242 → Oom.Miss true q244 → Oom.Miss true q246 → Oom.Miss true q132 → Oom.Miss true q248 → Oom.Miss true q250 → Oom.Miss false q142 → Oom.Miss true q252 → Oom.Miss true q254 → Oom.Miss true q256 → False)
     (q257 : Oom.Miss true q132) (q258 : Oom.Miss true q134) (q259 : Oom.Miss true q136) (q260 : Oom.Miss true q138) (q261 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q262 : Oom.Miss true q188) (q263 : Oom.Miss true q139) (q264 : Oom.Miss true q140) => have q271 := (fun (q265 : Oom.Miss true q237) => have q270 := (Oom.fuse_neg _ _ _ _ _ _ q269 rfl rfl rfl true _ q262 q265 :);
     (q234 q257 q258 q259 q265 q260 q261 q270 :) :); have q276 := (Oom.weaken true true (Int.negSucc 60) (Int.negSucc 59) q104 rfl q257 :); have q281 := (Oom.weaken true true (Int.negSucc 124) (Int.negSucc 62) q135 rfl q259 :);
     have q294 := (Oom.weaken true true (Int.negSucc 119) (Int.negSucc 59) q133 rfl q258 :); have q296 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0) q107 rfl q262 :); have q305 := (Oom.weaken true true (Int.negSucc 130)
     (Int.negSucc 70) q137 rfl q260 :); have q309 := (Oom.weaken true true (Int.negSucc 120) (Int.negSucc 60) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q261 :); have q312 := (fun (q272 : Oom.Holds true q237) =>
     have q277 := (Oom.fuse_pos _ _ _ _ _ _ q275 rfl rfl rfl false _ q276 q272 :); have q282 := (Oom.fuse_pos _ _ _ _ _ _ q280 rfl rfl rfl true _ q281 q272 :); have q286 := (Oom.fuse_pos _ _ _ _ _ _ q285 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q263 q272 :); have q290 := (Oom.fuse_pos _ _ _ _ _ _ q289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q264 q272 :);
     have q295 := (Oom.fuse_pos _ _ _ _ _ _ q293 rfl rfl rfl true _ q294 q272 :); have q301 := (Oom.fuse_pos _ _ _ _ _ _ q300 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q272 :);
     have q306 := (Oom.fuse_pos _ _ _ _ _ _ q304 rfl rfl rfl true _ q305 q272 :); have q310 := (Oom.fuse_pos _ _ _ _ _ _ q308 rfl rfl rfl true _ q309 q272 :); (q240 q277 q282 q286 q257 q290 q295 q296 q301 q306 q310 :) :);
     (Oom.pivot _ _ q271 q312 :)
   let q315 := Oom.L q3
   let q316 := Oom.dot (Int.negSucc 0) q315 q104
   let q317 := Oom.dot (Int.ofNat 0) Oom.dotU q316
   let q319 := Oom.dot (Int.negSucc 64) Oom.dotU q104
   let q320 := Oom.dot (Int.ofNat 1) q315 q104
   let q321 := Oom.dot (Int.negSucc 62) Oom.dotU q320
   let q322 := Oom.dot (Int.ofNat 1) q315 Oom.dotZ
   let q323 := Oom.dot (Int.negSucc 59) Oom.dotU q322
   have q334 := Oom.fuse_cancel _ _ _ _ _ _ q278 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.negSucc 62) (Int.ofNat 0) (Int.negSucc 62) rfl
   have q337 := Oom.fuse_cancel _ _ _ _ _ _ q273 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
   have q342 := fun (q314 : Oom.Miss false q317 → False) (q318 : Oom.Miss true q319 → Oom.Miss true q134 → Oom.Miss true q321 → Oom.Miss true q237 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q323 → Oom.Miss true q239 → False) (q324 : Oom.Miss true q132) (q325 : Oom.Miss true q134) (q326 : Oom.Miss true q136) (q327 : Oom.Miss true q237) (q328 : Oom.Miss true q138)
     (q329 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q330 : Oom.Miss true q239) => have q333 := (Oom.weaken true true (Int.negSucc 64) (Int.negSucc 59) q104 rfl q324 :);
     have q340 := (fun (q332 : Oom.Holds false q317) => have q336 := (Oom.fuse_pos _ _ _ _ _ _ q335 rfl rfl rfl true _ q326 q332 :); have q339 := (Oom.fuse_pos _ _ _ _ _ _ q338 rfl rfl rfl true _ q324 q332 :);
     (q318 q333 q325 q336 q327 q328 q329 q339 q330 :) :); (Oom.pivot _ _ (fun (q331 : Oom.Miss false q317) => q314 q331) q340 :)
   let q344 := Oom.dot (Int.negSucc 0) q315 q238
   let q345 := Oom.dot (Int.ofNat 0) Oom.dotU q344
   let q347 := Oom.dot (Int.ofNat 1) q315 q241
   let q348 := Oom.dot (Int.ofNat 0) Oom.dotU q347
   let q349 := Oom.dot (Int.negSucc 69) Oom.dotU q320
   have q361 := Oom.fuse_cancel _ _ _ _ _ _ q123 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q362 := Oom.fuse_cancel _ _ _ _ _ _ q361 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q363 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q365 := Oom.fuse_left _ _ _ _ _ _ q123 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q366 := Oom.fuse_right _ _ _ _ _ _ q365 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q367 := Oom.fuse_cancel _ _ _ _ _ _ q366 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.negSucc 69) (Int.ofNat 0) (Int.negSucc 69) rfl
   have q372 := fun (q343 : Oom.Miss true q345 → Oom.Miss true q319 → Oom.Miss true q134 → Oom.Miss true q321 → Oom.Miss true q237 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q323 → False) (q346 : Oom.Miss true q348 → Oom.Miss true q319 → Oom.Miss true q134 → Oom.Miss true q349 → Oom.Miss true q237 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q239 → False) (q350 : Oom.Miss true q319) (q351 : Oom.Miss true q134) (q352 : Oom.Miss true q321) (q353 : Oom.Miss true q237) (q354 : Oom.Miss true q138) (q355 : Oom.Miss true
     (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q356 : Oom.Miss true q323) (q357 : Oom.Miss true q239) => have q359 := (fun (q358 : Oom.Miss true q345) =>
     q343 q358 q350 q351 q352 q353 q354 q355 q356 :); have q369 := (Oom.weaken true true (Int.negSucc 69) (Int.negSucc 59) q236 rfl q353 :); have q371 := (fun (q360 : Oom.Holds true q345) =>
     have q364 := (Oom.fuse_pos _ _ _ _ _ _ q363 rfl rfl rfl true _ Oom.miss_zero q360 :); have q370 := (Oom.fuse_pos _ _ _ _ _ _ q368 rfl rfl rfl true _ q369 q360 :); (q346 q364 q350 q351 q370 q353 q354 q355 q357 :) :);
     (Oom.pivot _ _ q359 q371 :)
   let q375 := Oom.dot (Int.negSucc 63) Oom.dotU q133
   let q376 := Oom.dot (Int.negSucc 68) Oom.dotU q236
   let q377 := Oom.dot (Int.negSucc 75) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) q322)
   let q378 := Oom.dot (Int.negSucc 75) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) q133)
   let q379 := Oom.dot (Int.negSucc 75) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) q236)
   have q393 := Oom.fuse_left _ _ _ _ _ _ q123 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q394 := Oom.fuse_cancel _ _ _ _ _ _ q393 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q395 := Oom.fuse_both _ _ _ _ _ _ q394 Oom.dotU (Int.negSucc 75) (Int.ofNat 16) (Int.negSucc 59) rfl
   have q397 := Oom.fuse_left _ _ _ _ _ _ q124 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q398 := Oom.fuse_cancel _ _ _ _ _ _ q397 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.negSucc 75) (Int.ofNat 16) (Int.negSucc 59) rfl
   have q401 := Oom.fuse_left _ _ _ _ _ _ q365 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q402 := Oom.fuse_cancel _ _ _ _ _ _ q401 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.negSucc 75) (Int.ofNat 16) (Int.negSucc 59) rfl
   have q407 := fun (q373 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ)) → False)
     (q374 : Oom.Miss true q345 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q321 → Oom.Miss true q376 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536))
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q377 → Oom.Miss true q378 → Oom.Miss true q379 → False) (q380 : Oom.Miss true q345) (q381 : Oom.Miss true q319) (q382 : Oom.Miss true q134) (q383 : Oom.Miss true q321)
     (q384 : Oom.Miss true q237) (q385 : Oom.Miss true q138) (q386 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q387 : Oom.Miss true q323) => have q389 := (fun (q388 : Oom.Miss false
     (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ))) => q373 q388 :); have q391 := (Oom.weaken true true (Int.negSucc 63) (Int.negSucc 59) q133 rfl q382 :); have q392 := (Oom.weaken true true
     (Int.negSucc 68) (Int.negSucc 59) q236 rfl q384 :); have q406 := (fun (q390 : Oom.Holds false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ))) => have q396 := (Oom.fuse_pos _ _ _ _ _ _ q395
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q387 q390 :); have q400 := (Oom.fuse_pos _ _ _ _ _ _ q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q382 q390 :);
     have q404 := (Oom.fuse_pos _ _ _ _ _ _ q403 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q384 q390 :); (q374 q380 q381 q391 q383 q392 q385 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
     (@Oom.fuse_cancel _ _ _ _ _ _ q124 _ _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q386 q390) q396 q400 q404 :) :); (Oom.pivot _ _ q389 q406 :)
   let q409 := Oom.L (1 + q4)
   let q410 := Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) q409 (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) q104))
   have q426 := Oom.fuse_right _ _ _ _ _ _ q291 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q427 := Oom.fuse_cancel _ _ _ _ _ _ q426 q409 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q428 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.ofNat 1) (Int.negSucc 76) (Int.negSucc 75) (@Eq.refl ℤ (Int.negSucc 75))
   have q430 := Oom.fuse_left _ _ _ _ _ _ q273 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q431 := Oom.fuse_right _ _ _ _ _ _ q430 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q432 := Oom.fuse_cancel _ _ _ _ _ _ q431 q409 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.ofNat 1) (Int.negSucc 76) (Int.negSucc 75) (@Eq.refl ℤ (Int.negSucc 75))
   have q436 := fun (q408 : Oom.Miss true q345 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q321 → Oom.Miss true q376 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q377 → Oom.Miss true q410 → False) (q411 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q409 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q409 q238)) → False) (q412 : Oom.Miss true q345) (q413 : Oom.Miss true q319) (q414 : Oom.Miss true q375) (q415 : Oom.Miss true q321)
     (q416 : Oom.Miss true q376) (q417 : Oom.Miss true q138) (q418 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q419 : Oom.Miss true q377)
     (q420 : Oom.Miss true q378) (q421 : Oom.Miss true q379) => have q424 := (fun (q422 : Oom.Miss true q410) => q408 q412 q413 q414 q415 q416 q417 q418 q419 q422 :); have q435 := (fun (q425 : Oom.Holds true q410) =>
     have q429 := (Oom.fuse_pos _ _ _ _ _ _ q428 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q420 q425 :); have q434 := (Oom.fuse_pos _ _ _ _ _ _ q433 rfl rfl rfl false _ q421 q425 :); (q411 q429 q434 :) :);
     (Oom.pivot _ _ q424 q435 :)
   let q438 := Oom.L q8
   let q439 := Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) q438 q104)
   have q454 := Oom.fuse_left _ _ _ _ _ _ q273 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q455 := Oom.fuse_left _ _ _ _ _ _ q454 q409 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q456 := Oom.fuse_cancel _ _ _ _ _ _ q455 q438 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q457 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.ofNat 0) (Int.negSucc 76) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q460 := Oom.fuse_cancel _ _ _ _ _ _ q273 q438 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.negSucc 0) (Int.negSucc 76) (Int.negSucc 77) rfl
   have q464 := fun (q437 : Oom.Miss true q345 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q321 → Oom.Miss true q376 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q377 → Oom.Miss true q439 → False) (q440 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q438 (Oom.dot (Int.ofNat 1) q409 (Oom.dot
     (Int.ofNat 1) (Oom.L (shield 65536)) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q438 Oom.dotZ)) → False) (q441 : Oom.Miss true q345) (q442 : Oom.Miss true q319) (q443 : Oom.Miss true q375)
     (q444 : Oom.Miss true q321) (q445 : Oom.Miss true q376) (q446 : Oom.Miss true q138) (q447 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))
     (q448 : Oom.Miss true q377) (q449 : Oom.Miss true q410) => have q452 := (fun (q450 : Oom.Miss true q439) => q437 q441 q442 q443 q444 q445 q446 q447 q448 q450 :); have q459 := (Oom.weaken true true (Int.negSucc 77)
     (Int.negSucc 64) q104 rfl q442 :); have q463 := (fun (q453 : Oom.Holds true q439) => have q458 := (Oom.fuse_pos _ _ _ _ _ _ q457 rfl rfl rfl false _ q449 q453 :); have q462 := (Oom.fuse_pos _ _ _ _ _ _ q461 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q459 q453 :); (q440 q458 q462 :) :); (Oom.pivot _ _ q452 q463 :)
   let q466 := peak fun (i : I) => q9
   let q467 := Oom.L q466
   let q468 := Oom.dot (Int.ofNat 1) q438 Oom.dotZ
   let q469 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q467 q468)
   let q471 := Oom.dot (Int.ofNat 1) q467 q104
   let q472 := Oom.dot (Int.negSucc 76) Oom.dotU q471
   have q484 := Oom.fuse_right _ _ _ _ _ _ q365 q438 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q485 := Oom.fuse_cancel _ _ _ _ _ _ q484 q467 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q491 := fun (q465 : Oom.Miss false q469 → False) (q470 : Oom.Miss true q345 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q321 → Oom.Miss true q376 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q377 → Oom.Miss true q472 → False) (q473 : Oom.Miss true q345) (q474 : Oom.Miss true q319) (q475 : Oom.Miss true q375)
     (q476 : Oom.Miss true q321) (q477 : Oom.Miss true q376) (q478 : Oom.Miss true q138) (q479 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))
     (q480 : Oom.Miss true q377) (q481 : Oom.Miss true q439) => have q489 := (fun (q483 : Oom.Holds false q469) => have q487 := (Oom.fuse_pos _ _ _ _ _ _ q486 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q481 q483 :); (q470 q473 q474 q475 q476 q477 q478 q479 q480 q487 :) :); (Oom.pivot _ _ (fun (q482 : Oom.Miss false q469) => q465 q482) q489 :)
   have q493 := Oom.Laws.L_leRow _ _ (peak_le (fun (q492 : I) => Nat.le_refl q9))
   have q494 := Oom.fuse_right _ _ _ _ _ _ q266 q438 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q495 := Oom.L q9
   have q496 := Oom.fuse_left _ _ _ _ _ _ q494 q495 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 q467 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q499 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
   have q500 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
   have q501 := Oom.fuse_left _ _ _ _ _ _ q266 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q502 := Oom.fuse_cancel _ _ _ _ _ _ q501 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q503 := Oom.fuse_both _ _ _ _ _ _ q502 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q504 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q505 := Oom.fuse_both _ _ _ _ _ _ q504 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q506 := Oom.fuse_pos _ _ _ _ _ _ q505 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q507 := Oom.fuse_neg _ _ _ _ _ _ q503 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q506
   have q508 := Oom.fuse_both _ _ _ _ _ _ q504 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q509 := Oom.fuse_pos _ _ _ _ _ _ q508 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q510 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q509
   have q511 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q500) q507 q510
   have q512 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q514 := Oom.fuse_pos _ _ _ _ _ _ q513 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q511)
   let q515 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q495 q468)
   have q516 := Oom.FM.Forward.constImp (Oom.Miss false q515) _ q514
   have q517 := Oom.FM.Forward.lift2 (Oom.Miss false q515) _ _ (And.right q499) (@Oom.FM.Forward.trivialImp _) q516
   have q518 := Oom.fuse_cancel _ _ _ _ _ _ q123 q438 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q519 := Oom.fuse_cancel _ _ _ _ _ _ q518 q495 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q521 := Oom.fuse_pos _ _ _ _ _ _ q520 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q517)
   have q522 := Oom.fuse_neg _ _ _ _ _ _ q498 rfl rfl rfl false false q521
   have q523 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q467 (Oom.dot (Int.ofNat 1) q495 Oom.dotZ)))) _ q493 q522
   let q525 := Oom.L (Nat.card I * q466)
   let q526 := Oom.dot (Int.ofNat 1) q525 Oom.dotZ
   let q527 := Oom.dot (Int.negSucc 76) Oom.dotU q526
   let q529 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q525 Oom.dotZ)
   have q543 := Oom.fuse_left _ _ _ _ _ _ q365 q467 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q544 := Oom.fuse_cancel _ _ _ _ _ _ q543 q525 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q545 := Oom.fuse_both _ _ _ _ _ _ q544 Oom.dotU (Int.ofNat 0) (Int.negSucc 76) (Int.negSucc 76) rfl
   have q547 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 78)
   have q548 := Oom.fuse_cancel _ _ _ _ _ _ q547 q525 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.negSucc 0) (Int.negSucc 76) (Int.negSucc 0) rfl
   have q552 := fun (q524 : Oom.Miss true q345 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q321 → Oom.Miss true q376 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q377 → Oom.Miss true q527 → False) (q528 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q525 q471)) → Oom.Miss false q529 → False)
     (q530 : Oom.Miss true q345) (q531 : Oom.Miss true q319) (q532 : Oom.Miss true q375) (q533 : Oom.Miss true q321) (q534 : Oom.Miss true q376) (q535 : Oom.Miss true q138) (q536 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q537 : Oom.Miss true q377) (q538 : Oom.Miss true q472) => have q541 := (fun (q539 : Oom.Miss true q527) =>
     q524 q530 q531 q532 q533 q534 q535 q536 q537 q539 :); have q551 := (fun (q542 : Oom.Holds true q527) => have q546 := (Oom.fuse_pos _ _ _ _ _ _ q545 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q538 q542 :);
     have q550 := (Oom.fuse_pos _ _ _ _ _ _ q549 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q542 :); (q528 q546 q550 :) :); (Oom.pivot _ _ q541 q551 :)
   let q554 := Oom.L q10
   let q555 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q554 q526)
   let q557 := Oom.dot (Int.ofNat 1) q554 Oom.dotZ
   let q558 := Oom.dot (Int.negSucc 76) Oom.dotU q557
   have q570 := Oom.fuse_right _ _ _ _ _ _ q123 q525 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q571 := Oom.fuse_cancel _ _ _ _ _ _ q570 q554 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q572 := Oom.fuse_both _ _ _ _ _ _ q571 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) rfl
   have q577 := fun (q553 : Oom.Miss false q555 → False) (q556 : Oom.Miss true q345 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q321 → Oom.Miss true q376 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q377 → Oom.Miss true q558 → False) (q559 : Oom.Miss true q345) (q560 : Oom.Miss true q319) (q561 : Oom.Miss true q375)
     (q562 : Oom.Miss true q321) (q563 : Oom.Miss true q376) (q564 : Oom.Miss true q138) (q565 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))
     (q566 : Oom.Miss true q377) (q567 : Oom.Miss true q527) => have q575 := (fun (q569 : Oom.Holds false q555) => have q573 := (Oom.fuse_pos _ _ _ _ _ _ q572 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q567 q569 :); (q556 q559 q560 q561 q562 q563 q564 q565 q566 q573 :) :); (Oom.pivot _ _ (fun (q568 : Oom.Miss false q555) => q553 q568) q575 :)
   let q579 := Oom.L q11
   let q580 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q579 q104)
   let q582 := Oom.dot (Int.ofNat 1) q579 Oom.dotZ
   let q583 := Oom.dot (Int.negSucc 64) Oom.dotU q582
   let q584 := Oom.dot (Int.ofNat 1) q579 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   let q585 := Oom.dot (Int.negSucc 63) Oom.dotU q584
   let q586 := Oom.dot (Int.ofNat 1) q579 q322
   let q587 := Oom.dot (Int.ofNat 1) q579 q238
   let q588 := Oom.dot (Int.negSucc 68) Oom.dotU q587
   let q589 := Oom.dot (Int.ofNat 1) q579 q34
   let q590 := Oom.dot (Int.negSucc 70) Oom.dotU q589
   have q602 := Oom.fuse_cancel _ _ _ _ _ _ q273 q579 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q603 := Oom.fuse_both _ _ _ _ _ _ q602 Oom.dotU (Int.negSucc 64) (Int.ofNat 0) (Int.negSucc 64) rfl
   have q605 := Oom.fuse_cancel _ _ _ _ _ _ q291 q579 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q606 := Oom.fuse_both _ _ _ _ _ _ q605 Oom.dotU (Int.negSucc 63) (Int.ofNat 0) (Int.negSucc 63) rfl
   have q608 := Oom.fuse_left _ _ _ _ _ _ q273 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q609 := Oom.fuse_cancel _ _ _ _ _ _ q608 q579 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.negSucc 62) (Int.ofNat 0) (Int.negSucc 62) rfl
   have q612 := Oom.fuse_cancel _ _ _ _ _ _ q430 q579 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q613 := Oom.fuse_both _ _ _ _ _ _ q612 Oom.dotU (Int.negSucc 68) (Int.ofNat 0) (Int.negSucc 68) rfl
   have q615 := Oom.fuse_cancel _ _ _ _ _ _ q302 q579 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q616 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.negSucc 70) (Int.ofNat 0) (Int.negSucc 70) rfl
   have q621 := fun (q578 : Oom.Miss false q580 → False) (q581 : Oom.Miss true q345 → Oom.Miss true q583 → Oom.Miss true q585 → Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU q586) → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true
     (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q377 → Oom.Miss true q558 → False) (q591 : Oom.Miss true q345) (q592 : Oom.Miss true q319)
     (q593 : Oom.Miss true q375) (q594 : Oom.Miss true q321) (q595 : Oom.Miss true q376) (q596 : Oom.Miss true q138) (q597 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q598 : Oom.Miss true q377) (q599 : Oom.Miss true q558) => have q619 := (fun (q601 : Oom.Holds false q580) => have q604 := (Oom.fuse_pos _ _ _ _ _ _ q603 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q592 q601 :); have q607 := (Oom.fuse_pos _ _ _ _ _ _ q606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q593 q601 :); have q611 := (Oom.fuse_pos _ _ _ _ _ _ q610 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q594 q601 :); have q614 := (Oom.fuse_pos _ _ _ _ _ _ q613 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q595 q601 :); have q617 := (Oom.fuse_pos _ _ _ _ _ _ q616
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q596 q601 :); (q581 q591 q604 q607 q611 q614 q617 q597 q598 q599 :) :); (Oom.pivot _ _ (fun (q600 : Oom.Miss false q580) => q578 q600) q619 :)
   have q622 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Finset.card_univ I qi1))
   have q623 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Oom.fcard I qi1))
   have q624 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Fintype.card I)) q104)) q623
   have q625 := Oom.fuse_cancel _ _ _ _ _ _ q123 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q626 := Oom.fuse_cancel _ _ _ _ _ _ q625 (Oom.L (Fintype.card I)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q627 := Oom.fuse_both _ _ _ _ _ _ q626 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q628 := Oom.fuse_pos _ _ _ _ _ _ q627 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q624
   have q629 := Oom.fuse_left _ _ _ _ _ _ q267 (Oom.L (Fintype.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q630 := Oom.fuse_cancel _ _ _ _ _ _ q629 q579 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q631 := Oom.fuse_both _ _ _ _ _ _ q630 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q632 := Oom.fuse_neg _ _ _ _ _ _ q631 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q628
   have q633 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q579 (Oom.dot (Int.ofNat 1) (Oom.L (Fintype.card I)) Oom.dotZ)))) _ q622 q632
   let q636 := Oom.dot (Int.negSucc 71) Oom.dotU q582
   let q637 := Oom.dot (Int.negSucc 68) Oom.dotU q584
   let q638 := Oom.dot (Int.negSucc 69) Oom.dotU q586
   let q639 := Oom.dot (Int.ofNat 1) (Oom.L 1024) q584
   let q640 := Oom.dot (Int.negSucc 73) Oom.dotU q639
   let q641 := Oom.dot (Int.ofNat 1) (Oom.L 1024) q582
   let q642 := Oom.dot (Int.negSucc 74) Oom.dotU q641
   let q643 := Oom.dot (Int.ofNat 1) (Oom.L 1024) q586
   have q659 := Oom.fuse_left _ _ _ _ _ _ q124 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q660 := Oom.fuse_cancel _ _ _ _ _ _ q659 (Oom.L 1024) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q661 := Oom.fuse_both _ _ _ _ _ _ q660 Oom.dotU (Int.negSucc 73) (Int.ofNat 10) (Int.negSucc 63) rfl
   have q663 := Oom.fuse_left _ _ _ _ _ _ q123 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 (Oom.L 1024) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.negSucc 74) (Int.ofNat 10) (Int.negSucc 64) rfl
   have q667 := Oom.fuse_left _ _ _ _ _ _ q393 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q668 := Oom.fuse_cancel _ _ _ _ _ _ q667 (Oom.L 1024) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q669 := Oom.fuse_both _ _ _ _ _ _ q668 Oom.dotU (Int.negSucc 72) (Int.ofNat 10) (Int.negSucc 62) rfl
   have q673 := fun (q634 : Oom.Miss false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ)) → False)
     (q635 : Oom.Miss true q345 → Oom.Miss true q636 → Oom.Miss true q637 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536))
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q377 → Oom.Miss true q558 → Oom.Miss true q640 → Oom.Miss true q642 → Oom.Miss true (Oom.dot (Int.negSucc 72) Oom.dotU q643) → False) (q644 : Oom.Miss true q345)
     (q645 : Oom.Miss true q583) (q646 : Oom.Miss true q585) (q647 : Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU q586)) (q648 : Oom.Miss true q588) (q649 : Oom.Miss true q590) (q650 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q651 : Oom.Miss true q377) (q652 : Oom.Miss true q558) => have q654 := (fun (q653 : Oom.Miss false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L 1024) Oom.dotZ))) => q634 q653 :); have q656 := (Oom.weaken true true (Int.negSucc 71) (Int.negSucc 64) q582 rfl q645 :); have q657 := (Oom.weaken true true (Int.negSucc 68) (Int.negSucc 63) q584 rfl q646 :);
     have q658 := (Oom.weaken true true (Int.negSucc 69) (Int.negSucc 62) q586 rfl q647 :); have q672 := (fun (q655 : Oom.Holds false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ))) =>
     have q662 := (Oom.fuse_pos _ _ _ _ _ _ q661 rfl rfl rfl true _ q646 q655 :); have q666 := (Oom.fuse_pos _ _ _ _ _ _ q665 rfl rfl rfl true _ q645 q655 :); have q670 := (Oom.fuse_pos _ _ _ _ _ _ q669 rfl rfl rfl true _ q647 q655 :);
     (q635 q644 q656 q657 q658 q648 q649 q650 q651 q652 q662 q666 q670 :) :); (Oom.pivot _ _ q654 q672 :)
   have q674 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1024) 10 (@Eq.refl Bool true)
   let q677 := Oom.dot (Int.negSucc 75) Oom.dotU q639
   let q678 := Oom.dot (Int.negSucc 76) Oom.dotU q641
   let q679 := Oom.dot (Int.negSucc 74) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2) q639)
   let q680 := Oom.dot (Int.ofNat 1) (Oom.L 2) q641
   let q681 := Oom.dot (Int.negSucc 75) Oom.dotU q680
   have q699 := Oom.fuse_left _ _ _ _ _ _ q659 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q700 := Oom.fuse_cancel _ _ _ _ _ _ q699 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q701 := Oom.fuse_both _ _ _ _ _ _ q700 Oom.dotU (Int.negSucc 74) (Int.ofNat 1) (Int.negSucc 73) rfl
   have q703 := Oom.fuse_left _ _ _ _ _ _ q667 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q704 := Oom.fuse_cancel _ _ _ _ _ _ q703 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q705 := Oom.fuse_both _ _ _ _ _ _ q704 Oom.dotU (Int.negSucc 73) (Int.ofNat 1) (Int.negSucc 72) rfl
   have q707 := Oom.fuse_left _ _ _ _ _ _ q663 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q708 := Oom.fuse_cancel _ _ _ _ _ _ q707 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q709 := Oom.fuse_both _ _ _ _ _ _ q708 Oom.dotU (Int.negSucc 75) (Int.ofNat 1) (Int.negSucc 74) rfl
   have q713 := fun (q675 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) → False)
     (q676 : Oom.Miss true q345 → Oom.Miss true q636 → Oom.Miss true q637 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536))
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q377 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q678 → Oom.Miss true q679 → Oom.Miss true (Oom.dot (Int.negSucc 73) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 2) q643)) → Oom.Miss true q681 → False) (q682 : Oom.Miss true q345) (q683 : Oom.Miss true q636) (q684 : Oom.Miss true q637) (q685 : Oom.Miss true q638) (q686 : Oom.Miss true q588) (q687 : Oom.Miss true q590)
     (q688 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q689 : Oom.Miss true q377) (q690 : Oom.Miss true q558) (q691 : Oom.Miss true q640)
     (q692 : Oom.Miss true q642) (q693 : Oom.Miss true (Oom.dot (Int.negSucc 72) Oom.dotU q643)) => have q695 := (fun (q694 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) => q675 q694 :);
     have q697 := (Oom.weaken true true (Int.negSucc 75) (Int.negSucc 73) q639 rfl q691 :); have q698 := (Oom.weaken true true (Int.negSucc 76) (Int.negSucc 74) q641 rfl q692 :); have q712 := (fun (q696 : Oom.Holds false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) => have q702 := (Oom.fuse_pos _ _ _ _ _ _ q701 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q691 q696 :);
     have q706 := (Oom.fuse_pos _ _ _ _ _ _ q705 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q693 q696 :); have q710 := (Oom.fuse_pos _ _ _ _ _ _ q709 rfl rfl rfl true _ q692 q696 :);
     (q676 q682 q683 q684 q685 q686 q687 q688 q689 q690 q697 q698 q702 q706 q710 :) :); (Oom.pivot _ _ q695 q712 :)
   have q714 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
   let q716 := Oom.L (q3 + q4)
   let q717 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q716 q322)
   let q718 := Oom.dot (Int.negSucc 0) q716 q238
   let q719 := Oom.dot (Int.ofNat 1) Oom.dotU q718
   let q721 := Oom.dot (Int.ofNat 1) q716 (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) Oom.dotZ)
   let q722 := Oom.dot (Int.negSucc 76) Oom.dotU q721
   let q723 := Oom.dot (Int.negSucc 74) Oom.dotU (Oom.dot (Int.ofNat 1) q716 q680)
   have q739 := Oom.fuse_left _ _ _ _ _ _ q266 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q740 := Oom.fuse_right _ _ _ _ _ _ q739 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q741 := Oom.fuse_cancel _ _ _ _ _ _ q740 q716 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q742 := Oom.fuse_both _ _ _ _ _ _ q741 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q746 := Oom.fuse_right _ _ _ _ _ _ q123 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q747 := Oom.fuse_left _ _ _ _ _ _ q746 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q748 := Oom.fuse_cancel _ _ _ _ _ _ q747 q716 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q749 := Oom.fuse_both _ _ _ _ _ _ q748 Oom.dotU (Int.negSucc 76) (Int.ofNat 1) (Int.negSucc 75) (@Eq.refl ℤ (Int.negSucc 75))
   have q751 := Oom.fuse_left _ _ _ _ _ _ q746 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q752 := Oom.fuse_left _ _ _ _ _ _ q751 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q753 := Oom.fuse_left _ _ _ _ _ _ q752 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q754 := Oom.fuse_cancel _ _ _ _ _ _ q753 q716 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.negSucc 74) (Int.ofNat 1) (Int.negSucc 73) rfl
   have q759 := fun (q715 : Oom.Miss false q717 → Oom.Miss false q719 → False) (q720 : Oom.Miss true q636 → Oom.Miss true q637 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true q722 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q678 → Oom.Miss true q679 → Oom.Miss true q723 → Oom.Miss true q681 → False) (q724 : Oom.Miss true q345) (q725 : Oom.Miss true q636)
     (q726 : Oom.Miss true q637) (q727 : Oom.Miss true q638) (q728 : Oom.Miss true q588) (q729 : Oom.Miss true q590) (q730 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q731 : Oom.Miss true q377) (q732 : Oom.Miss true q558) (q733 : Oom.Miss true q677) (q734 : Oom.Miss true q678) (q735 : Oom.Miss true q679) (q736 : Oom.Miss true (Oom.dot (Int.negSucc 73) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 2) q643))) (q737 : Oom.Miss true q681) => have q744 := (fun (q738 : Oom.Miss false q717) => have q743 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0)
     (Int.ofNat 1) q719 q717 q345 q742 rfl rfl rfl false false q724 q738 :); (q715 q738 q743 :) :); have q758 := (fun (q745 : Oom.Holds false q717) => have q750 := (Oom.fuse_pos _ _ _ _ _ _ q749 rfl rfl rfl true _ q731 q745 :);
     have q756 := (Oom.fuse_pos _ _ _ _ _ _ q755 rfl rfl rfl true _ q736 q745 :); (q720 q725 q726 q727 q728 q729 q730 q750 q732 q733 q734 q735 q756 q737 :) :); (Oom.pivot _ _ q744 q758 :)
   let q761 := Oom.L (Nat.clog 2 (Nat.card I * m))
   let q762 := Oom.dot (Int.ofNat 1) q716 Oom.dotZ
   let q763 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q761 q762)
   let q765 := Oom.dot (Int.ofNat 1) q761 (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) Oom.dotZ)
   let q766 := Oom.dot (Int.negSucc 76) Oom.dotU q765
   have q782 := Oom.fuse_left _ _ _ _ _ _ q123 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q783 := Oom.fuse_right _ _ _ _ _ _ q782 q716 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q784 := Oom.fuse_cancel _ _ _ _ _ _ q783 q761 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q785 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q790 := fun (q760 : Oom.Miss false q763 → False) (q764 : Oom.Miss true q636 → Oom.Miss true q637 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q678 → Oom.Miss true q679 → Oom.Miss true q723 → Oom.Miss true q681 → False) (q767 : Oom.Miss true q636) (q768 : Oom.Miss true q637)
     (q769 : Oom.Miss true q638) (q770 : Oom.Miss true q588) (q771 : Oom.Miss true q590) (q772 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))
     (q773 : Oom.Miss true q722) (q774 : Oom.Miss true q558) (q775 : Oom.Miss true q677) (q776 : Oom.Miss true q678) (q777 : Oom.Miss true q679) (q778 : Oom.Miss true q723) (q779 : Oom.Miss true q681) => have q788 := (fun
     (q781 : Oom.Holds false q763) => have q786 := (Oom.fuse_pos _ _ _ _ _ _ q785 rfl rfl rfl true _ q773 q781 :); (q764 q767 q768 q769 q770 q771 q772 q786 q774 q775 q776 q777 q778 q779 :) :);
     (Oom.pivot _ _ (fun (q780 : Oom.Miss false q763) => q760 q780) q788 :)
   let q792 := peak fun (s : I → Score m p) => ∑ i : I, Int.natAbs (s i).exp.val
   let q793 := Nat.clog 2 q792
   let q794 := Oom.L q793
   let q795 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q794 q762)
   let q797 := Oom.dot (Int.negSucc 74) Oom.dotU (Oom.dot (Int.ofNat 1) q794 q680)
   have q813 := Oom.fuse_left _ _ _ _ _ _ q707 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q814 := Oom.fuse_right _ _ _ _ _ _ q813 q716 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q815 := Oom.fuse_cancel _ _ _ _ _ _ q814 q794 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q816 := Oom.fuse_both _ _ _ _ _ _ q815 Oom.dotU (Int.negSucc 74) (Int.ofNat 0) (Int.negSucc 74) (@Eq.refl ℤ (Int.negSucc 74))
   have q821 := fun (q791 : Oom.Miss false q795 → False) (q796 : Oom.Miss true q636 → Oom.Miss true q637 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q678 → Oom.Miss true q679 → Oom.Miss true q797 → Oom.Miss true q681 → False) (q798 : Oom.Miss true q636) (q799 : Oom.Miss true q637)
     (q800 : Oom.Miss true q638) (q801 : Oom.Miss true q588) (q802 : Oom.Miss true q590) (q803 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))
     (q804 : Oom.Miss true q766) (q805 : Oom.Miss true q558) (q806 : Oom.Miss true q677) (q807 : Oom.Miss true q678) (q808 : Oom.Miss true q679) (q809 : Oom.Miss true q723) (q810 : Oom.Miss true q681) => have q819 := (fun
     (q812 : Oom.Holds false q795) => have q817 := (Oom.fuse_pos _ _ _ _ _ _ q816 rfl rfl rfl true _ q809 q812 :); (q796 q798 q799 q800 q801 q802 q803 q804 q805 q806 q807 q808 q817 q810 :) :);
     (Oom.pivot _ _ (fun (q811 : Oom.Miss false q795) => q791 q811) q819 :)
   have q828 := fun (q822 : I → Score m p) => have q823 := (@Oom.sum_bound I qi1 (fun i => Int.natAbs (q822 i).exp.val) :); have q826 := (fun (q824 : I) => Nat.le_trans (@Signed.bound m ((q822 q824).exp)) (Nat.le_refl m) :);
     have q827 := (Oom.Push.mul _ _ _ _ (Nat.le_refl (Nat.card I)) (peak_le q826) :); (Nat.le_trans q823 q827 :)
   have q829 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q828))
   have q830 := Oom.fuse_right _ _ _ _ _ _ q266 q716 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q831 := Oom.fuse_left _ _ _ _ _ _ q830 q761 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q832 := Oom.fuse_cancel _ _ _ _ _ _ q831 q794 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q833 := Oom.fuse_both _ _ _ _ _ _ q832 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q834 := Oom.FM.Forward.toHolds _ q763 (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ m))
   have q835 := Oom.fuse_cancel _ _ _ _ _ _ q123 q716 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q836 := Oom.fuse_cancel _ _ _ _ _ _ q835 q761 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q837 := Oom.fuse_both _ _ _ _ _ _ q836 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q838 := Oom.fuse_pos _ _ _ _ _ _ q837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q834
   have q839 := Oom.fuse_neg _ _ _ _ _ _ q833 rfl rfl rfl false false q838
   have q840 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q794 (Oom.dot (Int.ofNat 1) q761 Oom.dotZ)))) _ q829 q839
   let q843 := Oom.dot (Int.negSucc 76) Oom.dotU q582
   let q844 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) q582
   let q845 := Oom.dot (Int.negSucc 70) Oom.dotU q844
   let q846 := Oom.dot (Int.negSucc 74) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) q680)
   have q866 := fun (q841 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ)) → False)
     (q842 : Oom.Miss true q843 → Oom.Miss true q637 → Oom.Miss true q845 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536))
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q678 → Oom.Miss true q679 → Oom.Miss true q797 → Oom.Miss true q846 → False) (q847 : Oom.Miss true q636)
     (q848 : Oom.Miss true q637) (q849 : Oom.Miss true q638) (q850 : Oom.Miss true q588) (q851 : Oom.Miss true q590) (q852 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q853 : Oom.Miss true q766) (q854 : Oom.Miss true q558) (q855 : Oom.Miss true q677) (q856 : Oom.Miss true q678) (q857 : Oom.Miss true q679) (q858 : Oom.Miss true q797) (q859 : Oom.Miss true q681) =>
     have q861 := (fun (q860 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q841 q860 :); have q863 := (Oom.weaken true true (Int.negSucc 76)
     (Int.negSucc 71) q582 rfl q847 :); have q865 := (fun (q862 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q842 q863 q848 (@Oom.fuse_pos _ _ _ q845 _ q636
     (@Oom.fuse_both _ _ _ q844 _ q582 (@Oom.fuse_cancel _ _ _ q582 _ q582 q663 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q847 q862) q849 q850 q851 q852 q853 q854 q855 q856 q857 q858 (@Oom.fuse_pos _ _ _ q846 _ q681 (@Oom.fuse_both _ _ _ _ _ q680 (@Oom.fuse_cancel _ _ _ q680 _ q680 q813 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
     (@Eq.refl ℤ (Int.negSucc 75))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q859 q862) :); (Oom.pivot _ _ q861 q865 :)
   have q867 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q868 := Oom.fuse_cancel _ _ _ _ _ _ q501 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q869 := Oom.fuse_both _ _ _ _ _ _ q868 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q870 := Oom.fuse_neg _ _ _ _ _ _ q869 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q506
   have q871 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q867)) q870
   let q873 := max q793 (Nat.clog 2 1)
   let q874 := Oom.L q873
   let q875 := Oom.dot (Int.negSucc 74) Oom.dotU (Oom.dot (Int.ofNat 1) q874 q680)
   have q895 := Oom.fuse_right _ _ _ _ _ _ q123 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q896 := Oom.fuse_right _ _ _ _ _ _ q895 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q897 := Oom.fuse_right _ _ _ _ _ _ q896 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q898 := Oom.fuse_left _ _ _ _ _ _ q897 q794 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q899 := Oom.fuse_cancel _ _ _ _ _ _ q898 q874 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q900 := Oom.fuse_both _ _ _ _ _ _ q899 Oom.dotU (Int.ofNat 0) (Int.negSucc 74) (Int.negSucc 74) rfl
   have q902 := Oom.fuse_left _ _ _ _ _ _ q897 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q903 := Oom.fuse_cancel _ _ _ _ _ _ q902 q874 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q904 := Oom.fuse_both _ _ _ _ _ _ q903 Oom.dotU (Int.ofNat 0) (Int.negSucc 74) (Int.negSucc 74) (@Eq.refl ℤ (Int.negSucc 74))
   have q907 := fun (q872 : Oom.Miss true q843 → Oom.Miss true q637 → Oom.Miss true q845 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q678 → Oom.Miss true q875 → Oom.Miss true q679 → False) (q876 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q874 (Oom.dot (Int.ofNat 1) q794 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q874 (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ))) → False) (q877 : Oom.Miss true q843) (q878 : Oom.Miss true q637) (q879 : Oom.Miss true q845) (q880 : Oom.Miss true q638) (q881 : Oom.Miss true q588) (q882 : Oom.Miss true q590) (q883 : Oom.Miss true (Oom.dot
     (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q884 : Oom.Miss true q766) (q885 : Oom.Miss true q558) (q886 : Oom.Miss true q677) (q887 : Oom.Miss true q678)
     (q888 : Oom.Miss true q679) (q889 : Oom.Miss true q797) (q890 : Oom.Miss true q846) => have q893 := (fun (q891 : Oom.Miss true q875) => q872 q877 q878 q879 q880 q881 q882 q883 q884 q885 q886 q887 q891 q888 :); have q906 := (fun
     (q894 : Oom.Holds true q875) => have q901 := (Oom.fuse_pos _ _ _ _ _ _ q900 rfl rfl rfl false _ q889 q894 :); have q905 := (Oom.fuse_pos _ _ _ _ _ _ q904 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q890 q894 :); (q876 q901 q905 :) :); (Oom.pivot _ _ q893 q906 :)
   let q909 := Oom.L (q873 + 1)
   let q910 := Oom.dot (Int.negSucc 75) Oom.dotU (Oom.dot (Int.ofNat 1) q909 q680)
   have q929 := Oom.fuse_left _ _ _ _ _ _ q897 q874 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q930 := Oom.fuse_cancel _ _ _ _ _ _ q929 q909 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q931 := Oom.fuse_both _ _ _ _ _ _ q930 Oom.dotU (Int.ofNat 1) (Int.negSucc 75) (Int.negSucc 74) (@Eq.refl ℤ (Int.negSucc 74))
   have q933 := Oom.fuse_right _ _ _ _ _ _ q124 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q934 := Oom.fuse_right _ _ _ _ _ _ q933 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q935 := Oom.fuse_right _ _ _ _ _ _ q934 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q936 := Oom.fuse_cancel _ _ _ _ _ _ q935 q909 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q937 := Oom.fuse_both _ _ _ _ _ _ q936 Oom.dotU (Int.ofNat 1) (Int.negSucc 75) (Int.negSucc 74) rfl
   have q940 := fun (q908 : Oom.Miss true q843 → Oom.Miss true q637 → Oom.Miss true q845 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q910 → Oom.Miss true q678 → False) (q911 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q909 (Oom.dot (Int.ofNat 1) q874 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q909 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q912 : Oom.Miss true q843)
     (q913 : Oom.Miss true q637) (q914 : Oom.Miss true q845) (q915 : Oom.Miss true q638) (q916 : Oom.Miss true q588) (q917 : Oom.Miss true q590) (q918 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q919 : Oom.Miss true q766) (q920 : Oom.Miss true q558) (q921 : Oom.Miss true q677) (q922 : Oom.Miss true q678) (q923 : Oom.Miss true q875) (q924 : Oom.Miss true q679) =>
     have q927 := (fun (q925 : Oom.Miss true q910) => q908 q912 q913 q914 q915 q916 q917 q918 q919 q920 q921 q925 q922 :); have q939 := (fun (q928 : Oom.Holds true q910) => have q932 := (Oom.fuse_pos _ _ _ _ _ _ q931 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q923 q928 :); have q938 := (Oom.fuse_pos _ _ _ _ _ _ q937 rfl rfl rfl false _ q924 q928 :); (q911 q932 q938 :) :); (Oom.pivot _ _ q927 q939 :)
   let q942 := Oom.L q12
   let q943 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q942 (Oom.dot (Int.ofNat 1) q909 Oom.dotZ))
   let q945 := Oom.dot (Int.negSucc 75) Oom.dotU (Oom.dot (Int.ofNat 1) q942 q680)
   have q960 := Oom.fuse_right _ _ _ _ _ _ q813 q909 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q961 := Oom.fuse_cancel _ _ _ _ _ _ q960 q942 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q962 := Oom.fuse_both _ _ _ _ _ _ q961 Oom.dotU (Int.negSucc 75) (Int.ofNat 0) (Int.negSucc 75) (@Eq.refl ℤ (Int.negSucc 75))
   have q967 := fun (q941 : Oom.Miss false q943 → False) (q944 : Oom.Miss true q843 → Oom.Miss true q637 → Oom.Miss true q845 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q945 → Oom.Miss true q678 → False) (q946 : Oom.Miss true q843)
     (q947 : Oom.Miss true q637) (q948 : Oom.Miss true q845) (q949 : Oom.Miss true q638) (q950 : Oom.Miss true q588) (q951 : Oom.Miss true q590) (q952 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q953 : Oom.Miss true q766) (q954 : Oom.Miss true q558) (q955 : Oom.Miss true q677) (q956 : Oom.Miss true q910) (q957 : Oom.Miss true q678) => have q965 := (fun
     (q959 : Oom.Holds false q943) => have q963 := (Oom.fuse_pos _ _ _ _ _ _ q962 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q956 q959 :); (q944 q946 q947 q948 q949 q950 q951 q952 q953 q954 q955 q963 q957 :) :);
     (Oom.pivot _ _ (fun (q958 : Oom.Miss false q943) => q941 q958) q965 :)
   have q968 := Oom.fuse_right _ _ _ _ _ _ q266 q909 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q969 := Oom.fuse_left _ _ _ _ _ _ q968 (Oom.L (Nat.clog 2 (q792 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q970 := Oom.fuse_cancel _ _ _ _ _ _ q969 q942 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q971 := Oom.fuse_both _ _ _ _ _ _ q970 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q972 := Oom.fuse_cancel _ _ _ _ _ _ q123 q909 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q973 := Oom.fuse_cancel _ _ _ _ _ _ q972 (Oom.L (Nat.clog 2 (q792 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q974 := Oom.fuse_both _ _ _ _ _ _ q973 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q975 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (q792 + 1))) (Oom.dot (Int.ofNat 1) q909 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add q792 _))
   have q976 := Oom.fuse_pos _ _ _ _ _ _ q974 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q975
   have q977 := Oom.fuse_neg _ _ _ _ _ _ q971 rfl rfl rfl false false q976
   have q978 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q942 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (q792 + 1))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q12 _ (@Oom.eq_le q12 _ rfl)) q977
   let q980 := Oom.L q13
   let q981 := Oom.dot (Int.negSucc 75) Oom.dotU (Oom.dot (Int.ofNat 1) q980 q641)
   have q999 := Oom.fuse_left _ _ _ _ _ _ q896 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1000 := Oom.fuse_left _ _ _ _ _ _ q999 q942 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1001 := Oom.fuse_cancel _ _ _ _ _ _ q1000 q980 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1002 := Oom.fuse_both _ _ _ _ _ _ q1001 Oom.dotU (Int.ofNat 0) (Int.negSucc 75) (Int.negSucc 75) (@Eq.refl ℤ (Int.negSucc 75))
   have q1006 := fun (q979 : Oom.Miss true q843 → Oom.Miss true q637 → Oom.Miss true q845 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q981 → False) (q982 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q980 (Oom.dot (Int.ofNat 1) q942 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q980 Oom.dotZ)) → False) (q983 : Oom.Miss true q843)
     (q984 : Oom.Miss true q637) (q985 : Oom.Miss true q845) (q986 : Oom.Miss true q638) (q987 : Oom.Miss true q588) (q988 : Oom.Miss true q590) (q989 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q990 : Oom.Miss true q766) (q991 : Oom.Miss true q558) (q992 : Oom.Miss true q677) (q993 : Oom.Miss true q945) (q994 : Oom.Miss true q678) => have q997 := (fun
     (q995 : Oom.Miss true q981) => q979 q983 q984 q985 q986 q987 q988 q989 q990 q991 q992 q995 :); have q1005 := (fun (q998 : Oom.Holds true q981) => have q1003 := (Oom.fuse_pos _ _ _ _ _ _ q1002 rfl rfl rfl false _ q993 q998 :);
     (q982 q1003 (@Oom.fuse_pos _ _ _ _ q981 q678 (@Oom.fuse_both _ _ _ _ _ q641 (@Oom.fuse_cancel _ _ _ _ q641 q641 q896 q980 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 76))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q994 q998) :) :); (Oom.pivot _ _ q997 q1005 :)
   let q1008 := Oom.L q14
   let q1009 := Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) q1008 q641)
   have q1026 := Oom.fuse_left _ _ _ _ _ _ q896 q980 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1027 := Oom.fuse_cancel _ _ _ _ _ _ q1026 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1028 := Oom.fuse_both _ _ _ _ _ _ q1027 Oom.dotU (Int.ofNat 1) (Int.negSucc 76) (Int.negSucc 75) (@Eq.refl ℤ (Int.negSucc 75))
   have q1032 := fun (q1007 : Oom.Miss true q843 → Oom.Miss true q637 → Oom.Miss true q845 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q1009 → False) (q1010 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 (Oom.dot (Int.ofNat 1) q980 Oom.dotZ))) → False) (q1011 : Oom.Miss true q843) (q1012 : Oom.Miss true q637)
     (q1013 : Oom.Miss true q845) (q1014 : Oom.Miss true q638) (q1015 : Oom.Miss true q588) (q1016 : Oom.Miss true q590) (q1017 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q1018 : Oom.Miss true q766) (q1019 : Oom.Miss true q558) (q1020 : Oom.Miss true q677) (q1021 : Oom.Miss true q981) => have q1024 := (fun (q1022 : Oom.Miss true q1009) =>
     q1007 q1011 q1012 q1013 q1014 q1015 q1016 q1017 q1018 q1019 q1022 :); have q1031 := (fun (q1025 : Oom.Holds true q1009) => have q1029 := (Oom.fuse_pos _ _ _ _ _ _ q1028 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1021 q1025 :); (q1010 (@Oom.fuse_pos _ _ _ _ q1009 q677 (@Oom.fuse_both _ _ _ _ _ q639 (@Oom.fuse_cancel _ _ _ _ q641 q639 q934 q1008 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 75)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1020 q1025) q1029 :) :); (Oom.pivot _ _ q1024 q1031 :)
   let q1034 := Oom.L q15
   let q1035 := Oom.dot (Int.ofNat 1) q1034 q582
   let q1036 := Oom.dot (Int.negSucc 76) Oom.dotU q1035
   have q1052 := Oom.fuse_left _ _ _ _ _ _ q895 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1053 := Oom.fuse_left _ _ _ _ _ _ q1052 q1008 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1054 := Oom.fuse_cancel _ _ _ _ _ _ q1053 q1034 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1055 := Oom.fuse_both _ _ _ _ _ _ q1054 Oom.dotU (Int.ofNat 0) (Int.negSucc 76) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q895 q1034 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1059 := Oom.fuse_both _ _ _ _ _ _ q1058 Oom.dotU (Int.negSucc 0) (Int.negSucc 76) (Int.negSucc 77) rfl
   have q1062 := fun (q1033 : Oom.Miss true q843 → Oom.Miss true q637 → Oom.Miss true q845 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q1036 → False) (q1037 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1034 (Oom.dot
     (Int.ofNat 1) q1008 (Oom.dot (Int.ofNat 1) (Oom.L 1024) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1034 Oom.dotZ)) → False) (q1038 : Oom.Miss true q843) (q1039 : Oom.Miss true q637)
     (q1040 : Oom.Miss true q845) (q1041 : Oom.Miss true q638) (q1042 : Oom.Miss true q588) (q1043 : Oom.Miss true q590) (q1044 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q1045 : Oom.Miss true q766) (q1046 : Oom.Miss true q558) (q1047 : Oom.Miss true q1009) => have q1050 := (fun (q1048 : Oom.Miss true q1036) =>
     q1033 q1038 q1039 q1040 q1041 q1042 q1043 q1044 q1045 q1046 q1048 :); have q1057 := (Oom.weaken true true (Int.negSucc 77) (Int.negSucc 76) q582 rfl q1038 :); have q1061 := (fun (q1051 : Oom.Holds true q1036) =>
     have q1056 := (Oom.fuse_pos _ _ _ _ _ _ q1055 rfl rfl rfl false _ q1047 q1051 :); have q1060 := (Oom.fuse_pos _ _ _ _ _ _ q1059 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1057 q1051 :);
     (q1037 q1056 q1060 :) :); (Oom.pivot _ _ q1050 q1061 :)
   let q1064 := Oom.L q16
   let q1065 := Oom.dot (Int.ofNat 1) q1064 Oom.dotZ
   let q1066 := Oom.dot (Int.negSucc 76) Oom.dotU q1065
   let q1068 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1064 Oom.dotZ)
   have q1083 := Oom.fuse_left _ _ _ _ _ _ q663 q1034 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q1083 q1064 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.ofNat 0) (Int.negSucc 76) (Int.negSucc 76) rfl
   have q1087 := Oom.fuse_cancel _ _ _ _ _ _ q547 q1064 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1088 := Oom.fuse_both _ _ _ _ _ _ q1087 Oom.dotU (Int.negSucc 0) (Int.negSucc 76) (Int.negSucc 0) rfl
   have q1091 := fun (q1063 : Oom.Miss true q843 → Oom.Miss true q637 → Oom.Miss true q845 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q1066 → False) (q1067 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1064 q1035)) → Oom.Miss false q1068 → False) (q1069 : Oom.Miss true q843) (q1070 : Oom.Miss true q637) (q1071 : Oom.Miss true q845) (q1072 : Oom.Miss true q638) (q1073 : Oom.Miss true q588) (q1074 : Oom.Miss true q590)
     (q1075 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q1076 : Oom.Miss true q766) (q1077 : Oom.Miss true q558)
     (q1078 : Oom.Miss true q1036) => have q1081 := (fun (q1079 : Oom.Miss true q1066) => q1063 q1069 q1070 q1071 q1072 q1073 q1074 q1075 q1076 q1077 q1079 :); have q1090 := (fun (q1082 : Oom.Holds true q1066) =>
     have q1086 := (Oom.fuse_pos _ _ _ _ _ _ q1085 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1078 q1082 :); have q1089 := (Oom.fuse_pos _ _ _ _ _ _ q1088 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1082 :); (q1067 q1086 q1089 :) :); (Oom.pivot _ _ q1081 q1090 :)
   let q1093 := Oom.L q17
   let q1094 := Oom.dot (Int.ofNat 1) q1093 Oom.dotZ
   let q1095 := Oom.dot (Int.negSucc 77) Oom.dotU q1094
   have q1111 := Oom.fuse_left _ _ _ _ _ _ q123 q554 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1112 := Oom.fuse_cancel _ _ _ _ _ _ q1111 q1093 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1113 := Oom.fuse_both _ _ _ _ _ _ q1112 Oom.dotU (Int.ofNat 1) (Int.negSucc 77) (Int.negSucc 76) rfl
   have q1115 := Oom.fuse_left _ _ _ _ _ _ q123 q1064 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1116 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q1093 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1117 := Oom.fuse_both _ _ _ _ _ _ q1116 Oom.dotU (Int.ofNat 1) (Int.negSucc 77) (Int.negSucc 76) rfl
   have q1120 := fun (q1092 : Oom.Miss true q843 → Oom.Miss true q637 → Oom.Miss true q845 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true q1095 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → False) (q1096 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1093 q557)) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1093 q1065)) → False) (q1097 : Oom.Miss true q843) (q1098 : Oom.Miss true q637) (q1099 : Oom.Miss true q845) (q1100 : Oom.Miss true q638) (q1101 : Oom.Miss true q588)
     (q1102 : Oom.Miss true q590) (q1103 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q1104 : Oom.Miss true q766)
     (q1105 : Oom.Miss true q558) (q1106 : Oom.Miss true q1066) => have q1109 := (fun (q1107 : Oom.Miss true q1095) => q1092 q1097 q1098 q1099 q1100 q1101 q1102 q1107 q1103 q1104 :); have q1119 := (fun (q1110 : Oom.Holds true q1095) =>
     have q1114 := (Oom.fuse_pos _ _ _ _ _ _ q1113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1105 q1110 :); have q1118 := (Oom.fuse_pos _ _ _ _ _ _ q1117 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1106 q1110 :); (q1096 q1114 q1118 :) :); (Oom.pivot _ _ q1109 q1119 :)
   let q1122 := Oom.L q18
   let q1123 := Oom.dot (Int.ofNat 1) q1122 (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) Oom.dotZ)
   let q1124 := Oom.dot (Int.negSucc 77) Oom.dotU q1123
   have q1139 := Oom.fuse_right _ _ _ _ _ _ q124 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1140 := Oom.fuse_cancel _ _ _ _ _ _ q1139 q1122 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1141 := Oom.fuse_both _ _ _ _ _ _ q1140 Oom.dotU (Int.ofNat 1) (Int.negSucc 77) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q1143 := Oom.fuse_right _ _ _ _ _ _ q123 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1144 := Oom.fuse_left _ _ _ _ _ _ q1143 q761 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1145 := Oom.fuse_cancel _ _ _ _ _ _ q1144 q1122 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1146 := Oom.fuse_both _ _ _ _ _ _ q1145 Oom.dotU (Int.ofNat 1) (Int.negSucc 77) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q1149 := fun (q1121 : Oom.Miss true q843 → Oom.Miss true q637 → Oom.Miss true q845 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true q1095 → Oom.Miss true q1124 → False) (q1125 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 (Oom.dot (Int.ofNat 1) q761 Oom.dotZ))) → False)
     (q1126 : Oom.Miss true q843) (q1127 : Oom.Miss true q637) (q1128 : Oom.Miss true q845) (q1129 : Oom.Miss true q638) (q1130 : Oom.Miss true q588) (q1131 : Oom.Miss true q590) (q1132 : Oom.Miss true q1095) (q1133 : Oom.Miss true (Oom.dot
     (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q1134 : Oom.Miss true q766) => have q1137 := (fun (q1135 : Oom.Miss true q1124) =>
     q1121 q1126 q1127 q1128 q1129 q1130 q1131 q1132 q1135 :); have q1148 := (fun (q1138 : Oom.Holds true q1124) => have q1142 := (Oom.fuse_pos _ _ _ _ _ _ q1141 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1133 q1138 :); have q1147 := (Oom.fuse_pos _ _ _ _ _ _ q1146 rfl rfl rfl false _ q1134 q1138 :); (q1125 q1142 q1147 :) :); (Oom.pivot _ _ q1137 q1148 :)
   let q1151 := Oom.L q19
   let q1152 := Oom.dot (Int.ofNat 1) q1151 Oom.dotZ
   let q1153 := Oom.dot (Int.negSucc 77) Oom.dotU q1152
   have q1167 := Oom.fuse_left _ _ _ _ _ _ q782 q1122 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1168 := Oom.fuse_cancel _ _ _ _ _ _ q1167 q1151 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1169 := Oom.fuse_both _ _ _ _ _ _ q1168 Oom.dotU (Int.ofNat 0) (Int.negSucc 77) (Int.negSucc 77) rfl
   have q1171 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 79)
   have q1172 := Oom.fuse_cancel _ _ _ _ _ _ q1171 q1151 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1173 := Oom.fuse_both _ _ _ _ _ _ q1172 Oom.dotU (Int.negSucc 0) (Int.negSucc 77) (Int.negSucc 0) rfl
   have q1176 := fun (q1150 : Oom.Miss true q843 → Oom.Miss true q637 → Oom.Miss true q845 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true q1095 → Oom.Miss true q1153 → False) (q1154 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 q1123)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 Oom.dotZ)) → False) (q1155 : Oom.Miss true q843) (q1156 : Oom.Miss true q637)
     (q1157 : Oom.Miss true q845) (q1158 : Oom.Miss true q638) (q1159 : Oom.Miss true q588) (q1160 : Oom.Miss true q590) (q1161 : Oom.Miss true q1095) (q1162 : Oom.Miss true q1124) => have q1165 := (fun (q1163 : Oom.Miss true q1153) =>
     q1150 q1155 q1156 q1157 q1158 q1159 q1160 q1161 q1163 :); have q1175 := (fun (q1166 : Oom.Holds true q1153) => have q1170 := (Oom.fuse_pos _ _ _ _ _ _ q1169 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1162 q1166 :); have q1174 := (Oom.fuse_pos _ _ _ _ _ _ q1173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1166 :);
     (q1154 q1170 q1174 :) :); (Oom.pivot _ _ q1165 q1175 :)
   let q1178 := Oom.L q20
   let q1179 := Oom.dot (Int.ofNat 1) q1178 Oom.dotZ
   let q1180 := Oom.dot (Int.negSucc 78) Oom.dotU q1179
   have q1193 := Oom.fuse_left _ _ _ _ _ _ q123 q1093 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1194 := Oom.fuse_cancel _ _ _ _ _ _ q1193 q1178 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1195 := Oom.fuse_both _ _ _ _ _ _ q1194 Oom.dotU (Int.ofNat 1) (Int.negSucc 78) (Int.negSucc 77) rfl
   have q1197 := Oom.fuse_left _ _ _ _ _ _ q123 q1151 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1198 := Oom.fuse_cancel _ _ _ _ _ _ q1197 q1178 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1199 := Oom.fuse_both _ _ _ _ _ _ q1198 Oom.dotU (Int.ofNat 1) (Int.negSucc 78) (Int.negSucc 77) rfl
   have q1202 := fun (q1177 : Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q637 → Oom.Miss true q845 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → False) (q1181 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1178 q1094)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1178 q1152)) → False) (q1182 : Oom.Miss true q843) (q1183 : Oom.Miss true q637) (q1184 : Oom.Miss true q845)
     (q1185 : Oom.Miss true q638) (q1186 : Oom.Miss true q588) (q1187 : Oom.Miss true q590) (q1188 : Oom.Miss true q1095) (q1189 : Oom.Miss true q1153) => have q1191 := (fun (q1190 : Oom.Miss true q1180) =>
     q1177 q1190 q1182 q1183 q1184 q1185 q1186 q1187 :); have q1201 := (fun (q1192 : Oom.Holds true q1180) => have q1196 := (Oom.fuse_pos _ _ _ _ _ _ q1195 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1188 q1192 :); have q1200 := (Oom.fuse_pos _ _ _ _ _ _ q1199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1189 q1192 :); (q1181 q1196 q1200 :) :); (Oom.pivot _ _ q1191 q1201 :)
   let q1205 := Oom.dot (Int.ofNat 1) (Oom.L 16) q584
   let q1206 := Oom.dot (Int.negSucc 72) Oom.dotU q1205
   let q1207 := Oom.dot (Int.ofNat 1) (Oom.L 16) q844
   let q1208 := Oom.dot (Int.negSucc 74) Oom.dotU q1207
   let q1209 := Oom.dot (Int.ofNat 1) (Oom.L 16) q586
   let q1210 := Oom.dot (Int.negSucc 73) Oom.dotU q1209
   let q1211 := Oom.dot (Int.ofNat 1) (Oom.L 16) q587
   let q1212 := Oom.dot (Int.negSucc 72) Oom.dotU q1211
   let q1213 := Oom.dot (Int.ofNat 1) (Oom.L 16) q589
   have q1224 := Oom.fuse_left _ _ _ _ _ _ q663 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1225 := Oom.fuse_cancel _ _ _ _ _ _ q1224 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1226 := Oom.fuse_both _ _ _ _ _ _ q1225 Oom.dotU (Int.negSucc 74) (Int.ofNat 4) (Int.negSucc 70) rfl
   have q1228 := Oom.fuse_left _ _ _ _ _ _ q123 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1229 := Oom.fuse_left _ _ _ _ _ _ q1228 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1230 := Oom.fuse_cancel _ _ _ _ _ _ q1229 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1231 := Oom.fuse_both _ _ _ _ _ _ q1230 Oom.dotU (Int.negSucc 72) (Int.ofNat 4) (Int.negSucc 68) rfl
   have q1233 := Oom.fuse_left _ _ _ _ _ _ q212 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1234 := Oom.fuse_cancel _ _ _ _ _ _ q1233 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1235 := Oom.fuse_both _ _ _ _ _ _ q1234 Oom.dotU (Int.negSucc 74) (Int.ofNat 4) (Int.negSucc 70) rfl
   have q1239 := fun (q1203 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q1204 : Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q1206 → Oom.Miss true q1208 → Oom.Miss true q1210 → Oom.Miss true q1212 → Oom.Miss true (Oom.dot (Int.negSucc 74) Oom.dotU q1213) → False) (q1214 : Oom.Miss true q1180)
     (q1215 : Oom.Miss true q843) (q1216 : Oom.Miss true q637) (q1217 : Oom.Miss true q845) (q1218 : Oom.Miss true q638) (q1219 : Oom.Miss true q588) (q1220 : Oom.Miss true q590) => have q1222 := (fun (q1221 : Oom.Miss false (Oom.dot
     (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q1203 q1221 :); have q1238 := (fun (q1223 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) =>
     have q1227 := (Oom.fuse_pos _ _ _ _ _ _ q1226 rfl rfl rfl true _ q1217 q1223 :); have q1232 := (Oom.fuse_pos _ _ _ _ _ _ q1231 rfl rfl rfl true _ q1219 q1223 :);
     have q1236 := (Oom.fuse_pos _ _ _ _ _ _ q1235 rfl rfl rfl true _ q1220 q1223 :); (q1204 q1214 q1215 (@Oom.fuse_pos _ _ _ q1206 _ q637 (@Oom.fuse_both _ _ _ q1205 _ q584 (@Oom.fuse_cancel _ _ _ q584 _ q584 q659 _ _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1216 q1223) q1227 (@Oom.fuse_pos _ _ _ q1210 _ q638 (@Oom.fuse_both _ _ _ q1209 _ q586 (@Oom.fuse_cancel _ _ _ q586 _ q586 q667 _ _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1218 q1223) q1232 q1236 :) :); (Oom.pivot _ _ q1222 q1238 :)
   have q1240 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 16) 4 (@Eq.refl Bool true)
   let q1242 := max (Nat.clog 2 p) (Nat.clog 2 1)
   let q1243 := Oom.L q1242
   let q1244 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1243 q34)
   let q1246 := Oom.dot (Int.ofNat 1) (Oom.L 16) q582
   let q1247 := Oom.dot (Int.ofNat 1) q1243 q1246
   have q1258 := Oom.fuse_right _ _ _ _ _ _ q123 q33 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1259 := Oom.fuse_left _ _ _ _ _ _ q1258 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1260 := Oom.fuse_left _ _ _ _ _ _ q1259 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1261 := Oom.fuse_cancel _ _ _ _ _ _ q1260 q1243 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1262 := Oom.fuse_both _ _ _ _ _ _ q1261 Oom.dotU (Int.negSucc 74) (Int.ofNat 0) (Int.negSucc 74) rfl
   have q1265 := fun (q1241 : Oom.Miss false q1244 → False) (q1245 : Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q1206 → Oom.Miss true q1208 → Oom.Miss true q1210 → Oom.Miss true q1212 → Oom.Miss true (Oom.dot
     (Int.negSucc 74) Oom.dotU q1247) → False) (q1248 : Oom.Miss true q1180) (q1249 : Oom.Miss true q843) (q1250 : Oom.Miss true q1206) (q1251 : Oom.Miss true q1208) (q1252 : Oom.Miss true q1210) (q1253 : Oom.Miss true q1212)
     (q1254 : Oom.Miss true (Oom.dot (Int.negSucc 74) Oom.dotU q1213)) => have q1256 := (fun (q1255 : Oom.Miss false q1244) => q1241 q1255 :); have q1264 := (fun (q1257 : Oom.Holds false q1244) =>
     have q1263 := (Oom.fuse_pos _ _ _ _ _ _ q1262 rfl rfl rfl true _ q1254 q1257 :); (q1245 q1248 q1249 q1250 q1251 q1252 q1253 q1263 :) :); (Oom.pivot _ _ q1256 q1264 :)
   have q1266 := Oom.fuse_right _ _ _ _ _ _ q266 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1267 := Oom.fuse_left _ _ _ _ _ _ q1266 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1268 := Oom.fuse_cancel _ _ _ _ _ _ q1267 q1243 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1269 := Oom.fuse_both _ _ _ _ _ _ q1268 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1270 := Oom.fuse_left _ _ _ _ _ _ q123 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1271 := Oom.fuse_cancel _ _ _ _ _ _ q1270 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1272 := Oom.fuse_both _ _ _ _ _ _ q1271 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1273 := Oom.fuse_cancel _ _ _ _ _ _ q123 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1274 := Oom.fuse_both _ _ _ _ _ _ q1273 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1275 := Oom.fuse_pos _ _ _ _ _ _ q1274 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
   have q1276 := Oom.fuse_pos _ _ _ _ _ _ q1272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1275 (Oom.FM.Forward.toHolds _ _ q871)
   have q1277 := Oom.fuse_neg _ _ _ _ _ _ q1269 rfl rfl rfl false false q1276
   have q1278 := Oom.FM.Forward.lift2 (Oom.Miss false q1244) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1243 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _
     (@Eq.refl ℕ q1242)) (@Oom.FM.Forward.trivialImp _) q1277
   let q1280 := Oom.L (q1242 + 1)
   let q1281 := Oom.dot (Int.ofNat 1) q1280 q1246
   let q1282 := Oom.dot (Int.negSucc 75) Oom.dotU q1281
   have q1294 := Oom.fuse_right _ _ _ _ _ _ q895 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1295 := Oom.fuse_left _ _ _ _ _ _ q1294 q1243 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1296 := Oom.fuse_cancel _ _ _ _ _ _ q1295 q1280 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1297 := Oom.fuse_both _ _ _ _ _ _ q1296 Oom.dotU (Int.ofNat 1) (Int.negSucc 75) (Int.negSucc 74) (@Eq.refl ℤ (Int.negSucc 74))
   have q1300 := Oom.fuse_right _ _ _ _ _ _ q933 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1301 := Oom.fuse_cancel _ _ _ _ _ _ q1300 q1280 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1302 := Oom.fuse_both _ _ _ _ _ _ q1301 Oom.dotU (Int.ofNat 1) (Int.negSucc 75) (Int.negSucc 74) rfl
   have q1305 := fun (q1279 : Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q1206 → Oom.Miss true q1208 → Oom.Miss true q1210 → Oom.Miss true q1212 → Oom.Miss true q1282 → False) (q1283 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1280 (Oom.dot (Int.ofNat 1) q1243 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1280 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
     (q1284 : Oom.Miss true q1180) (q1285 : Oom.Miss true q843) (q1286 : Oom.Miss true q1206) (q1287 : Oom.Miss true q1208) (q1288 : Oom.Miss true q1210) (q1289 : Oom.Miss true q1212) (q1290 : Oom.Miss true (Oom.dot
     (Int.negSucc 74) Oom.dotU q1247)) => have q1292 := (fun (q1291 : Oom.Miss true q1282) => q1279 q1284 q1285 q1286 q1287 q1288 q1289 q1291 :); have q1299 := (Oom.weaken true true (Int.negSucc 74) (Int.negSucc 72) q1205 rfl q1286 :);
     have q1304 := (fun (q1293 : Oom.Holds true q1282) => have q1298 := (Oom.fuse_pos _ _ _ _ _ _ q1297 rfl rfl rfl false _ q1290 q1293 :); have q1303 := (Oom.fuse_pos _ _ _ _ _ _ q1302 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1299 q1293 :); (q1283 q1298 q1303 :) :); (Oom.pivot _ _ q1292 q1304 :)
   let q1307 := Oom.L (Nat.clog 2 q22)
   let q1308 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1307 (Oom.dot (Int.ofNat 1) q1280 Oom.dotZ))
   let q1310 := Oom.dot (Int.ofNat 1) q1307 q1246
   have q1321 := Oom.fuse_left _ _ _ _ _ _ q663 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1322 := Oom.fuse_right _ _ _ _ _ _ q1321 q1280 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1323 := Oom.fuse_cancel _ _ _ _ _ _ q1322 q1307 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1324 := Oom.fuse_both _ _ _ _ _ _ q1323 Oom.dotU (Int.negSucc 75) (Int.ofNat 0) (Int.negSucc 75) (@Eq.refl ℤ (Int.negSucc 75))
   have q1327 := fun (q1306 : Oom.Miss false q1308 → False) (q1309 : Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q1206 → Oom.Miss true q1208 → Oom.Miss true q1210 → Oom.Miss true q1212 → Oom.Miss true (Oom.dot
     (Int.negSucc 75) Oom.dotU q1310) → False) (q1311 : Oom.Miss true q1180) (q1312 : Oom.Miss true q843) (q1313 : Oom.Miss true q1206) (q1314 : Oom.Miss true q1208) (q1315 : Oom.Miss true q1210) (q1316 : Oom.Miss true q1212)
     (q1317 : Oom.Miss true q1282) => have q1319 := (fun (q1318 : Oom.Miss false q1308) => q1306 q1318 :); have q1326 := (fun (q1320 : Oom.Holds false q1308) =>
     have q1325 := (Oom.fuse_pos _ _ _ _ _ _ q1324 rfl rfl rfl true _ q1317 q1320 :); (q1309 q1311 q1312 q1313 q1314 q1315 q1316 q1325 :) :); (Oom.pivot _ _ q1319 q1326 :)
   let q1329 := Oom.L (q3 + Nat.clog 2 q22)
   let q1330 := Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) q1329 q1246)
   have q1342 := Oom.fuse_right _ _ _ _ _ _ q393 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1343 := Oom.fuse_right _ _ _ _ _ _ q1342 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1344 := Oom.fuse_cancel _ _ _ _ _ _ q1343 q1329 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1345 := Oom.fuse_both _ _ _ _ _ _ q1344 Oom.dotU (Int.ofNat 1) (Int.negSucc 76) (Int.negSucc 75) rfl
   have q1348 := Oom.fuse_left _ _ _ _ _ _ q1294 q1307 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1349 := Oom.fuse_cancel _ _ _ _ _ _ q1348 q1329 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1350 := Oom.fuse_both _ _ _ _ _ _ q1349 Oom.dotU (Int.ofNat 1) (Int.negSucc 76) (Int.negSucc 75) (@Eq.refl ℤ (Int.negSucc 75))
   have q1353 := fun (q1328 : Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q1206 → Oom.Miss true q1208 → Oom.Miss true q1210 → Oom.Miss true q1212 → Oom.Miss true q1330 → False) (q1331 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1329 q322)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1329 (Oom.dot (Int.ofNat 1) q1307 Oom.dotZ))) → False) (q1332 : Oom.Miss true q1180)
     (q1333 : Oom.Miss true q843) (q1334 : Oom.Miss true q1206) (q1335 : Oom.Miss true q1208) (q1336 : Oom.Miss true q1210) (q1337 : Oom.Miss true q1212) (q1338 : Oom.Miss true (Oom.dot (Int.negSucc 75) Oom.dotU q1310)) =>
     have q1340 := (fun (q1339 : Oom.Miss true q1330) => q1328 q1332 q1333 q1334 q1335 q1336 q1337 q1339 :); have q1346 := (Oom.weaken true true (Int.negSucc 75) (Int.negSucc 73) q1209 rfl q1336 :); have q1352 := (fun
     (q1341 : Oom.Holds true q1330) => have q1347 := (Oom.fuse_pos _ _ _ _ _ _ q1345 rfl rfl rfl false _ q1346 q1341 :); have q1351 := (Oom.fuse_pos _ _ _ _ _ _ q1350 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1338 q1341 :); (q1331 q1347 q1351 :) :); (Oom.pivot _ _ q1340 q1352 :)
   let q1355 := peak fun (s : I → Score m p) => ∑ i : I, (s i).room.val
   let q1356 := Nat.clog 2 q1355
   let q1357 := Oom.L q1356
   let q1358 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1357 (Oom.dot (Int.ofNat 1) q1329 Oom.dotZ))
   let q1360 := Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) q1357 q1246)
   have q1371 := Oom.fuse_right _ _ _ _ _ _ q1321 q1329 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1372 := Oom.fuse_cancel _ _ _ _ _ _ q1371 q1357 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1373 := Oom.fuse_both _ _ _ _ _ _ q1372 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q1376 := fun (q1354 : Oom.Miss false q1358 → False) (q1359 : Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q1206 → Oom.Miss true q1208 → Oom.Miss true q1210 → Oom.Miss true q1212 → Oom.Miss true q1360 → False)
     (q1361 : Oom.Miss true q1180) (q1362 : Oom.Miss true q843) (q1363 : Oom.Miss true q1206) (q1364 : Oom.Miss true q1208) (q1365 : Oom.Miss true q1210) (q1366 : Oom.Miss true q1212) (q1367 : Oom.Miss true q1330) => have q1369 := (fun
     (q1368 : Oom.Miss false q1358) => q1354 q1368 :); have q1375 := (fun (q1370 : Oom.Holds false q1358) => have q1374 := (Oom.fuse_pos _ _ _ _ _ _ q1373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1367 q1370 :);
     (q1359 q1361 q1362 q1363 q1364 q1365 q1366 q1374 :) :); (Oom.pivot _ _ q1369 q1375 :)
   have q1383 := fun (q1377 : I → Score m p) => have q1378 := (@Oom.sum_bound I qi1 (fun i => (q1377 i).room.val) :); have q1381 := (fun (q1379 : I) => have q1380 := (Nat.le_of_lt (@Oom.fin_lt q22 ((q1377 q1379).room)) :);
     (Nat.le_trans q1380 (Nat.le_refl q22) :) :); have q1382 := (Oom.Push.mul _ _ _ _ (Nat.le_refl (Nat.card I)) (peak_le q1381) :); (Nat.le_trans q1378 q1382 :)
   have q1384 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q1383))
   have q1385 := Oom.fuse_right _ _ _ _ _ _ q266 q1329 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1386 := Oom.fuse_left _ _ _ _ _ _ q1385 (Oom.L (Nat.clog 2 (Nat.card I * q22))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1387 := Oom.fuse_cancel _ _ _ _ _ _ q1386 q1357 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1388 := Oom.fuse_both _ _ _ _ _ _ q1387 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1389 := Oom.fuse_cancel _ _ _ _ _ _ q123 q1329 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1390 := Oom.fuse_cancel _ _ _ _ _ _ q1389 (Oom.L (Nat.clog 2 (Nat.card I * q22))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1391 := Oom.fuse_both _ _ _ _ _ _ q1390 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1392 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Nat.card I * q22))) (Oom.dot (Int.ofNat 1) q1329 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ q22))
   have q1393 := Oom.fuse_pos _ _ _ _ _ _ q1391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1392
   have q1394 := Oom.fuse_neg _ _ _ _ _ _ q1388 rfl rfl rfl false false q1393
   have q1395 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1357 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (Nat.card I * q22))) Oom.dotZ)))) _ q1384 q1394
   let q1397 := max q1356 (Nat.clog 2 1)
   let q1398 := Oom.L q1397
   let q1399 := Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) q1398 q1246)
   have q1411 := Oom.fuse_left _ _ _ _ _ _ q1294 q1357 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1412 := Oom.fuse_cancel _ _ _ _ _ _ q1411 q1398 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1413 := Oom.fuse_both _ _ _ _ _ _ q1412 Oom.dotU (Int.ofNat 0) (Int.negSucc 76) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q1415 := Oom.fuse_left _ _ _ _ _ _ q895 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1416 := Oom.fuse_right _ _ _ _ _ _ q1415 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1417 := Oom.fuse_cancel _ _ _ _ _ _ q1416 q1398 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1418 := Oom.fuse_both _ _ _ _ _ _ q1417 Oom.dotU (Int.ofNat 0) (Int.negSucc 76) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q1422 := fun (q1396 : Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q1206 → Oom.Miss true q1208 → Oom.Miss true q1210 → Oom.Miss true q1212 → Oom.Miss true q1399 → False) (q1400 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1398 (Oom.dot (Int.ofNat 1) q1357 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1398 (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ))) → False) (q1401 : Oom.Miss true q1180) (q1402 : Oom.Miss true q843) (q1403 : Oom.Miss true q1206) (q1404 : Oom.Miss true q1208) (q1405 : Oom.Miss true q1210) (q1406 : Oom.Miss true q1212)
     (q1407 : Oom.Miss true q1360) => have q1409 := (fun (q1408 : Oom.Miss true q1399) => q1396 q1401 q1402 q1403 q1404 q1405 q1406 q1408 :); have q1419 := (Oom.weaken true true (Int.negSucc 76) (Int.negSucc 74) q1207 rfl q1404 :);
     have q1421 := (fun (q1410 : Oom.Holds true q1399) => have q1414 := (Oom.fuse_pos _ _ _ _ _ _ q1413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1407 q1410 :);
     have q1420 := (Oom.fuse_pos _ _ _ _ _ _ q1418 rfl rfl rfl false _ q1419 q1410 :); (q1400 q1414 q1420 :) :); (Oom.pivot _ _ q1409 q1421 :)
   let q1424 := Oom.L (q1397 + 1)
   let q1425 := Oom.dot (Int.negSucc 77) Oom.dotU (Oom.dot (Int.ofNat 1) q1424 q1246)
   have q1437 := Oom.fuse_left _ _ _ _ _ _ q1294 q1398 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1438 := Oom.fuse_cancel _ _ _ _ _ _ q1437 q1424 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1439 := Oom.fuse_both _ _ _ _ _ _ q1438 Oom.dotU (Int.ofNat 1) (Int.negSucc 77) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q1442 := Oom.fuse_cancel _ _ _ _ _ _ q1300 q1424 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1443 := Oom.fuse_both _ _ _ _ _ _ q1442 Oom.dotU (Int.ofNat 1) (Int.negSucc 77) (Int.negSucc 76) rfl
   have q1446 := fun (q1423 : Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q1206 → Oom.Miss true q1208 → Oom.Miss true q1210 → Oom.Miss true q1212 → Oom.Miss true q1425 → False) (q1426 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1424 (Oom.dot (Int.ofNat 1) q1398 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1424 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
     (q1427 : Oom.Miss true q1180) (q1428 : Oom.Miss true q843) (q1429 : Oom.Miss true q1206) (q1430 : Oom.Miss true q1208) (q1431 : Oom.Miss true q1210) (q1432 : Oom.Miss true q1212) (q1433 : Oom.Miss true q1399) => have q1435 := (fun
     (q1434 : Oom.Miss true q1425) => q1423 q1427 q1428 q1429 q1430 q1431 q1432 q1434 :); have q1441 := (Oom.weaken true true (Int.negSucc 76) (Int.negSucc 72) q1205 rfl q1429 :); have q1445 := (fun (q1436 : Oom.Holds true q1425) =>
     have q1440 := (Oom.fuse_pos _ _ _ _ _ _ q1439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1433 q1436 :); have q1444 := (Oom.fuse_pos _ _ _ _ _ _ q1443 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1441 q1436 :); (q1426 q1440 q1444 :) :); (Oom.pivot _ _ q1435 q1445 :)
   let q1448 := Oom.L q23
   let q1449 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1448 (Oom.dot (Int.ofNat 1) q1424 Oom.dotZ))
   let q1451 := Oom.dot (Int.negSucc 77) Oom.dotU (Oom.dot (Int.ofNat 1) q1448 q1246)
   have q1462 := Oom.fuse_right _ _ _ _ _ _ q1321 q1424 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1463 := Oom.fuse_cancel _ _ _ _ _ _ q1462 q1448 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1464 := Oom.fuse_both _ _ _ _ _ _ q1463 Oom.dotU (Int.negSucc 77) (Int.ofNat 0) (Int.negSucc 77) (@Eq.refl ℤ (Int.negSucc 77))
   have q1467 := fun (q1447 : Oom.Miss false q1449 → False) (q1450 : Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q1206 → Oom.Miss true q1208 → Oom.Miss true q1210 → Oom.Miss true q1212 → Oom.Miss true q1451 → False)
     (q1452 : Oom.Miss true q1180) (q1453 : Oom.Miss true q843) (q1454 : Oom.Miss true q1206) (q1455 : Oom.Miss true q1208) (q1456 : Oom.Miss true q1210) (q1457 : Oom.Miss true q1212) (q1458 : Oom.Miss true q1425) => have q1460 := (fun
     (q1459 : Oom.Miss false q1449) => q1447 q1459 :); have q1466 := (fun (q1461 : Oom.Holds false q1449) => have q1465 := (Oom.fuse_pos _ _ _ _ _ _ q1464 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1458 q1461 :);
     (q1450 q1452 q1453 q1454 q1455 q1456 q1457 q1465 :) :); (Oom.pivot _ _ q1460 q1466 :)
   have q1468 := Oom.fuse_right _ _ _ _ _ _ q266 q1424 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1469 := Oom.fuse_left _ _ _ _ _ _ q1468 (Oom.L (Nat.clog 2 (q1355 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1470 := Oom.fuse_cancel _ _ _ _ _ _ q1469 q1448 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1471 := Oom.fuse_both _ _ _ _ _ _ q1470 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1472 := Oom.fuse_cancel _ _ _ _ _ _ q123 q1424 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1473 := Oom.fuse_cancel _ _ _ _ _ _ q1472 (Oom.L (Nat.clog 2 (q1355 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1474 := Oom.fuse_both _ _ _ _ _ _ q1473 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1475 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (q1355 + 1))) (Oom.dot (Int.ofNat 1) q1424 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add q1355 _))
   have q1476 := Oom.fuse_pos _ _ _ _ _ _ q1474 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1475
   have q1477 := Oom.fuse_neg _ _ _ _ _ _ q1471 rfl rfl rfl false false q1476
   have q1478 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1448 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (q1355 + 1))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q23 _
     (@Oom.eq_le q23 _ rfl)) q1477
   let q1480 := Oom.L q24
   let q1481 := Oom.dot (Int.ofNat 1) q1480 q582
   let q1482 := Oom.dot (Int.negSucc 77) Oom.dotU q1481
   have q1494 := Oom.fuse_left _ _ _ _ _ _ q895 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1495 := Oom.fuse_left _ _ _ _ _ _ q1494 q1448 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1496 := Oom.fuse_cancel _ _ _ _ _ _ q1495 q1480 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1497 := Oom.fuse_both _ _ _ _ _ _ q1496 Oom.dotU (Int.ofNat 0) (Int.negSucc 77) (Int.negSucc 77) (@Eq.refl ℤ (Int.negSucc 77))
   have q1500 := Oom.fuse_cancel _ _ _ _ _ _ q895 q1480 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1501 := Oom.fuse_both _ _ _ _ _ _ q1500 Oom.dotU (Int.negSucc 0) (Int.negSucc 77) (Int.negSucc 78) rfl
   have q1504 := fun (q1479 : Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q1206 → Oom.Miss true q1208 → Oom.Miss true q1210 → Oom.Miss true q1212 → Oom.Miss true q1482 → False) (q1483 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1480 (Oom.dot (Int.ofNat 1) q1448 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1480 Oom.dotZ)) → False)
     (q1484 : Oom.Miss true q1180) (q1485 : Oom.Miss true q843) (q1486 : Oom.Miss true q1206) (q1487 : Oom.Miss true q1208) (q1488 : Oom.Miss true q1210) (q1489 : Oom.Miss true q1212) (q1490 : Oom.Miss true q1451) => have q1492 := (fun
     (q1491 : Oom.Miss true q1482) => q1479 q1484 q1485 q1486 q1487 q1488 q1489 q1491 :); have q1499 := (Oom.weaken true true (Int.negSucc 78) (Int.negSucc 76) q582 rfl q1485 :); have q1503 := (fun (q1493 : Oom.Holds true q1482) =>
     have q1498 := (Oom.fuse_pos _ _ _ _ _ _ q1497 rfl rfl rfl false _ q1490 q1493 :); have q1502 := (Oom.fuse_pos _ _ _ _ _ _ q1501 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1499 q1493 :);
     (q1483 q1498 q1502 :) :); (Oom.pivot _ _ q1492 q1503 :)
   let q1506 := Oom.L q25
   let q1507 := Oom.dot (Int.ofNat 1) q1506 Oom.dotZ
   let q1508 := Oom.dot (Int.negSucc 77) Oom.dotU q1507
   let q1510 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1506 Oom.dotZ)
   have q1521 := Oom.fuse_left _ _ _ _ _ _ q663 q1480 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1522 := Oom.fuse_cancel _ _ _ _ _ _ q1521 q1506 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1523 := Oom.fuse_both _ _ _ _ _ _ q1522 Oom.dotU (Int.ofNat 0) (Int.negSucc 77) (Int.negSucc 77) rfl
   have q1525 := Oom.fuse_cancel _ _ _ _ _ _ q1171 q1506 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1526 := Oom.fuse_both _ _ _ _ _ _ q1525 Oom.dotU (Int.negSucc 0) (Int.negSucc 77) (Int.negSucc 0) rfl
   have q1529 := fun (q1505 : Oom.Miss true q1180 → Oom.Miss true q1508 → Oom.Miss true q843 → Oom.Miss true q1206 → Oom.Miss true q1208 → Oom.Miss true q1210 → Oom.Miss true q1212 → False) (q1509 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1506 q1481)) → Oom.Miss false q1510 → False) (q1511 : Oom.Miss true q1180) (q1512 : Oom.Miss true q843) (q1513 : Oom.Miss true q1206) (q1514 : Oom.Miss true q1208)
     (q1515 : Oom.Miss true q1210) (q1516 : Oom.Miss true q1212) (q1517 : Oom.Miss true q1482) => have q1519 := (fun (q1518 : Oom.Miss true q1508) => q1505 q1511 q1518 q1512 q1513 q1514 q1515 q1516 :); have q1528 := (fun
     (q1520 : Oom.Holds true q1508) => have q1524 := (Oom.fuse_pos _ _ _ _ _ _ q1523 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1517 q1520 :); have q1527 := (Oom.fuse_pos _ _ _ _ _ _ q1526 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1520 :); (q1509 q1524 q1527 :) :); (Oom.pivot _ _ q1519 q1528 :)
   let q1531 := Oom.L q26
   let q1532 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1531 q1507)
   let q1534 := Oom.dot (Int.ofNat 1) q1531 Oom.dotZ
   let q1535 := Oom.dot (Int.negSucc 77) Oom.dotU q1534
   have q1546 := Oom.fuse_right _ _ _ _ _ _ q123 q1506 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1547 := Oom.fuse_cancel _ _ _ _ _ _ q1546 q1531 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1548 := Oom.fuse_both _ _ _ _ _ _ q1547 Oom.dotU (Int.negSucc 77) (Int.ofNat 0) (Int.negSucc 77) rfl
   have q1551 := fun (q1530 : Oom.Miss false q1532 → False) (q1533 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true q843 → Oom.Miss true q1206 → Oom.Miss true q1208 → Oom.Miss true q1210 → Oom.Miss true q1212 → False)
     (q1536 : Oom.Miss true q1180) (q1537 : Oom.Miss true q1508) (q1538 : Oom.Miss true q843) (q1539 : Oom.Miss true q1206) (q1540 : Oom.Miss true q1208) (q1541 : Oom.Miss true q1210) (q1542 : Oom.Miss true q1212) => have q1544 := (fun
     (q1543 : Oom.Miss false q1532) => q1530 q1543 :); have q1550 := (fun (q1545 : Oom.Holds false q1532) => have q1549 := (Oom.fuse_pos _ _ _ _ _ _ q1548 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1537 q1545 :);
     (q1533 q1536 q1549 q1538 q1539 q1540 q1541 q1542 :) :); (Oom.pivot _ _ q1544 q1550 :)
   have q1552 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q26))
   let q1553 := peak fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
   have q1554 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card I * q1553))
   have q1556 := peak_le (fun (q1555 : I) => Nat.le_refl (0 + 0 + 0))
   have q1557 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
   have q1558 := Oom.fuse_cancel _ _ _ _ _ _ q501 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1559 := Oom.fuse_both _ _ _ _ _ _ q1558 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1560 := Oom.fuse_neg _ _ _ _ _ _ q1559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q506
   have q1561 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q514
   have q1562 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1557) q1560 q1561
   have q1563 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1564 := Oom.fuse_both _ _ _ _ _ _ q1563 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1565 := Oom.fuse_pos _ _ _ _ _ _ q1564 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1562)
   have q1566 := Oom.fuse_left _ _ _ _ _ _ q266 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1567 := Oom.fuse_cancel _ _ _ _ _ _ q1566 (Oom.L q1553) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1568 := Oom.fuse_both _ _ _ _ _ _ q1567 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1569 := Oom.fuse_neg _ _ _ _ _ _ q1568 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1565
   have q1570 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1553) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 0)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1556) q1569
   have q1571 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.L q1553) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1572 := Oom.fuse_both _ _ _ _ _ _ q1571 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1573 := Oom.fuse_pos _ _ _ _ _ _ q1572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1570)
   let q1574 := Oom.L (Nat.card I * q1553)
   let q1575 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1574 Oom.dotZ)
   have q1576 := Oom.FM.Forward.constImp (Oom.Miss false q1575) _ q1573
   have q1577 := Oom.FM.Forward.lift2 (Oom.Miss false q1575) _ _ (And.right (And.right q1554)) (@Oom.FM.Forward.trivialImp _) q1576
   have q1578 := Oom.fuse_cancel _ _ _ _ _ _ q123 q1574 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1579 := Oom.fuse_both _ _ _ _ _ _ q1578 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1580 := Oom.fuse_pos _ _ _ _ _ _ q1579 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1577)
   have q1581 := Oom.fuse_left _ _ _ _ _ _ q266 q1574 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1582 := Oom.fuse_cancel _ _ _ _ _ _ q1581 (Oom.L q21) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1583 := Oom.fuse_both _ _ _ _ _ _ q1582 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1584 := Oom.fuse_neg _ _ _ _ _ _ q1583 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1580
   have q1585 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q21) (Oom.dot (Int.ofNat 1) q1574 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q21 _ (@Oom.sum_bound I _ _)) q1584
   have q1586 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.L q21) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1587 := Oom.fuse_both _ _ _ _ _ _ q1586 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1588 := Oom.fuse_pos _ _ _ _ _ _ q1587 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1585)
   have q1589 := Oom.FM.Forward.constImp (Oom.Miss false q1532) _ q1588
   have q1590 := Oom.FM.Forward.lift2 (Oom.Miss false q1532) _ _ (And.right q1552) (@Oom.FM.Forward.trivialImp _) q1589
   let q1593 := Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) q582
   let q1594 := Oom.dot (Int.negSucc 78) Oom.dotU q1593
   let q1595 := Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) q1205
   let q1596 := Oom.dot (Int.negSucc 74) Oom.dotU q1595
   let q1597 := Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) q1207)
   let q1598 := Oom.dot (Int.negSucc 75) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) q1209)
   let q1599 := Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) q1211
   have q1610 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 77)
   have q1611 := Oom.fuse_cancel _ _ _ _ _ _ q1610 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q1612 := Oom.fuse_both _ _ _ _ _ _ q1611 Oom.dotU (Int.negSucc 78) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1614 := Oom.fuse_left _ _ _ _ _ _ q216 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1615 := Oom.fuse_cancel _ _ _ _ _ _ q1614 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q1616 := Oom.fuse_both _ _ _ _ _ _ q1615 Oom.dotU (Int.negSucc 78) (Int.ofNat 1) (Int.negSucc 76) rfl
   have q1618 := Oom.fuse_left _ _ _ _ _ _ q217 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1619 := Oom.fuse_left _ _ _ _ _ _ q1618 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1620 := Oom.fuse_cancel _ _ _ _ _ _ q1619 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q1621 := Oom.fuse_both _ _ _ _ _ _ q1620 Oom.dotU (Int.negSucc 74) (Int.ofNat 1) (Int.negSucc 72) rfl
   have q1623 := Oom.fuse_left _ _ _ _ _ _ q1614 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1624 := Oom.fuse_left _ _ _ _ _ _ q1623 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1625 := Oom.fuse_cancel _ _ _ _ _ _ q1624 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q1626 := Oom.fuse_both _ _ _ _ _ _ q1625 Oom.dotU (Int.negSucc 76) (Int.ofNat 1) (Int.negSucc 74) rfl
   have q1628 := Oom.fuse_left _ _ _ _ _ _ q216 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1629 := Oom.fuse_left _ _ _ _ _ _ q1628 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1630 := Oom.fuse_left _ _ _ _ _ _ q1629 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1631 := Oom.fuse_cancel _ _ _ _ _ _ q1630 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q1632 := Oom.fuse_both _ _ _ _ _ _ q1631 Oom.dotU (Int.negSucc 75) (Int.ofNat 1) (Int.negSucc 73) rfl
   have q1634 := Oom.fuse_left _ _ _ _ _ _ q216 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1635 := Oom.fuse_left _ _ _ _ _ _ q1634 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1636 := Oom.fuse_left _ _ _ _ _ _ q1635 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1637 := Oom.fuse_cancel _ _ _ _ _ _ q1636 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q1638 := Oom.fuse_both _ _ _ _ _ _ q1637 Oom.dotU (Int.negSucc 74) (Int.ofNat 1) (Int.negSucc 72) rfl
   have q1642 := fun (q1591 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ)) → False) (q1592 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot
     (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L
     (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true q1594 → Oom.Miss true q1596 → Oom.Miss true q1597 → Oom.Miss true q1598 → Oom.Miss true (Oom.dot (Int.negSucc 74) Oom.dotU q1599) → False) (q1600 : Oom.Miss true q1180)
     (q1601 : Oom.Miss true q1535) (q1602 : Oom.Miss true q843) (q1603 : Oom.Miss true q1206) (q1604 : Oom.Miss true q1208) (q1605 : Oom.Miss true q1210) (q1606 : Oom.Miss true q1212) => have q1608 := (fun (q1607 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) => q1591 q1607 :); have q1641 := (fun (q1609 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (Nat.card Bool)) Oom.dotZ))) => have q1613 := (Oom.fuse_pos _ _ _ _ _ _ q1612 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1609 :); have q1617 := (Oom.fuse_pos _ _ _ _ _ _ q1616 rfl rfl rfl true _ q1602 q1609 :);
     have q1622 := (Oom.fuse_pos _ _ _ _ _ _ q1621 rfl rfl rfl true _ q1603 q1609 :); have q1627 := (Oom.fuse_pos _ _ _ _ _ _ q1626 rfl rfl rfl true _ q1604 q1609 :);
     have q1633 := (Oom.fuse_pos _ _ _ _ _ _ q1632 rfl rfl rfl true _ q1605 q1609 :); have q1639 := (Oom.fuse_pos _ _ _ _ _ _ q1638 rfl rfl rfl true _ q1606 q1609 :); (q1592 q1600 q1601 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
     (@Oom.fuse_cancel _ _ _ _ _ _ q547 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 77))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q1609) q1613 q1617 q1622 q1627 q1633 q1639 :) :); (Oom.pivot _ _ q1608 q1641 :)
   have q1643 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
   have q1644 := Oom.fuse_left _ _ _ _ _ _ q266 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1645 := Oom.fuse_cancel _ _ _ _ _ _ q1644 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1646 := Oom.fuse_both _ _ _ _ _ _ q1645 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1647 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1648 := Oom.fuse_both _ _ _ _ _ _ q1647 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1649 := Oom.fuse_pos _ _ _ _ _ _ q1648 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q714)
   have q1650 := Oom.fuse_neg _ _ _ _ _ _ q1646 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1649
   have q1651 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ q1643 q1650
   let q1653 := max q4 (Nat.clog 2 1)
   let q1654 := Oom.L q1653
   let q1655 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1654 q238)
   let q1657 := Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) q1246
   let q1658 := Oom.dot (Int.ofNat 1) q1654 q1657
   have q1671 := Oom.fuse_right _ _ _ _ _ _ q123 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1672 := Oom.fuse_left _ _ _ _ _ _ q1671 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1673 := Oom.fuse_left _ _ _ _ _ _ q1672 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1674 := Oom.fuse_left _ _ _ _ _ _ q1673 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1675 := Oom.fuse_cancel _ _ _ _ _ _ q1674 q1654 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1676 := Oom.fuse_both _ _ _ _ _ _ q1675 Oom.dotU (Int.negSucc 74) (Int.ofNat 0) (Int.negSucc 74) rfl
   have q1680 := fun (q1652 : Oom.Miss false q1655 → False) (q1656 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true
     (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true q1594 → Oom.Miss true q1596 → Oom.Miss true q1597 → Oom.Miss true q1598 → Oom.Miss true (Oom.dot
     (Int.negSucc 74) Oom.dotU q1658) → False) (q1659 : Oom.Miss true q1180) (q1660 : Oom.Miss true q1535) (q1661 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)))
     (q1662 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q1663 : Oom.Miss true q1594) (q1664 : Oom.Miss true q1596) (q1665 : Oom.Miss true q1597)
     (q1666 : Oom.Miss true q1598) (q1667 : Oom.Miss true (Oom.dot (Int.negSucc 74) Oom.dotU q1599)) => have q1669 := (fun (q1668 : Oom.Miss false q1655) => q1652 q1668 :); have q1679 := (fun (q1670 : Oom.Holds false q1655) =>
     have q1677 := (Oom.fuse_pos _ _ _ _ _ _ q1676 rfl rfl rfl true _ q1667 q1670 :); (q1656 q1659 q1660 q1661 q1662 q1663 q1664 q1665 q1666 q1677 :) :); (Oom.pivot _ _ q1669 q1679 :)
   have q1681 := Oom.fuse_right _ _ _ _ _ _ q266 q235 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1682 := Oom.fuse_left _ _ _ _ _ _ q1681 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1683 := Oom.fuse_cancel _ _ _ _ _ _ q1682 q1654 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1684 := Oom.fuse_both _ _ _ _ _ _ q1683 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1685 := Oom.fuse_left _ _ _ _ _ _ q123 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1686 := Oom.fuse_cancel _ _ _ _ _ _ q1685 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1687 := Oom.fuse_both _ _ _ _ _ _ q1686 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1688 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1689 := Oom.fuse_pos _ _ _ _ _ _ q1688 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base q4))
   have q1690 := Oom.fuse_pos _ _ _ _ _ _ q1687 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1689 (Oom.FM.Forward.toHolds _ _ q871)
   have q1691 := Oom.fuse_neg _ _ _ _ _ _ q1684 rfl rfl rfl false false q1690
   have q1692 := Oom.FM.Forward.lift2 (Oom.Miss false q1655) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1654 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _
     (@Eq.refl ℕ q1653)) (@Oom.FM.Forward.trivialImp _) q1691
   let q1694 := Oom.dot (Int.negSucc 76) Oom.dotU q1595
   let q1695 := Oom.L (q1653 + 1)
   let q1696 := Oom.dot (Int.ofNat 1) q1695 q1657
   let q1697 := Oom.dot (Int.negSucc 75) Oom.dotU q1696
   have q1713 := Oom.fuse_right _ _ _ _ _ _ q1294 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1714 := Oom.fuse_left _ _ _ _ _ _ q1713 q1654 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1715 := Oom.fuse_cancel _ _ _ _ _ _ q1714 q1695 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1716 := Oom.fuse_both _ _ _ _ _ _ q1715 Oom.dotU (Int.ofNat 1) (Int.negSucc 75) (Int.negSucc 74) (@Eq.refl ℤ (Int.negSucc 74))
   have q1718 := Oom.fuse_right _ _ _ _ _ _ q1300 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1719 := Oom.fuse_cancel _ _ _ _ _ _ q1718 q1695 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1720 := Oom.fuse_both _ _ _ _ _ _ q1719 Oom.dotU (Int.ofNat 1) (Int.negSucc 75) (Int.negSucc 74) rfl
   have q1723 := fun (q1693 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot
     (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true q1594 → Oom.Miss true q1694 → Oom.Miss true q1597 → Oom.Miss true q1598 → Oom.Miss true q1697 → False) (q1698 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1695 (Oom.dot (Int.ofNat 1) q1654 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1695 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q1699 : Oom.Miss true q1180)
     (q1700 : Oom.Miss true q1535) (q1701 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q1702 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L
     (Nat.card Bool)) Oom.dotZ))) (q1703 : Oom.Miss true q1594) (q1704 : Oom.Miss true q1596) (q1705 : Oom.Miss true q1597) (q1706 : Oom.Miss true q1598) (q1707 : Oom.Miss true (Oom.dot (Int.negSucc 74) Oom.dotU q1658)) =>
     have q1709 := (Oom.weaken true true (Int.negSucc 76) (Int.negSucc 74) q1595 rfl q1704 :); have q1711 := (fun (q1708 : Oom.Miss true q1697) => q1693 q1699 q1700 q1701 q1702 q1703 q1709 q1705 q1706 q1708 :); have q1722 := (fun
     (q1712 : Oom.Holds true q1697) => have q1717 := (Oom.fuse_pos _ _ _ _ _ _ q1716 rfl rfl rfl false _ q1707 q1712 :); have q1721 := (Oom.fuse_pos _ _ _ _ _ _ q1720 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1704 q1712 :); (q1698 q1717 q1721 :) :); (Oom.pivot _ _ q1711 q1722 :)
   let q1725 := Oom.L (Nat.clog 2 q27)
   let q1726 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1725 (Oom.dot (Int.ofNat 1) q1695 Oom.dotZ))
   let q1728 := Oom.dot (Int.ofNat 1) q1725 q1657
   have q1741 := Oom.fuse_left _ _ _ _ _ _ q1321 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1742 := Oom.fuse_right _ _ _ _ _ _ q1741 q1695 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1743 := Oom.fuse_cancel _ _ _ _ _ _ q1742 q1725 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1744 := Oom.fuse_both _ _ _ _ _ _ q1743 Oom.dotU (Int.negSucc 75) (Int.ofNat 0) (Int.negSucc 75) (@Eq.refl ℤ (Int.negSucc 75))
   have q1748 := fun (q1724 : Oom.Miss false q1726 → False) (q1727 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true
     (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true q1594 → Oom.Miss true q1694 → Oom.Miss true q1597 → Oom.Miss true q1598 → Oom.Miss true (Oom.dot
     (Int.negSucc 75) Oom.dotU q1728) → False) (q1729 : Oom.Miss true q1180) (q1730 : Oom.Miss true q1535) (q1731 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)))
     (q1732 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q1733 : Oom.Miss true q1594) (q1734 : Oom.Miss true q1694) (q1735 : Oom.Miss true q1597)
     (q1736 : Oom.Miss true q1598) (q1737 : Oom.Miss true q1697) => have q1739 := (fun (q1738 : Oom.Miss false q1726) => q1724 q1738 :); have q1747 := (fun (q1740 : Oom.Holds false q1726) =>
     have q1745 := (Oom.fuse_pos _ _ _ _ _ _ q1744 rfl rfl rfl true _ q1737 q1740 :); (q1727 q1729 q1730 q1731 q1732 q1733 q1734 q1735 q1736 q1745 :) :); (Oom.pivot _ _ q1739 q1747 :)
   let q1750 := Oom.L (q3 + Nat.clog 2 q27)
   let q1751 := Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) q1750 q1657)
   have q1766 := Oom.fuse_right _ _ _ _ _ _ q1343 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1767 := Oom.fuse_cancel _ _ _ _ _ _ q1766 q1750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1768 := Oom.fuse_both _ _ _ _ _ _ q1767 Oom.dotU (Int.ofNat 1) (Int.negSucc 76) (Int.negSucc 75) (@Eq.refl ℤ (Int.negSucc 75))
   have q1770 := Oom.fuse_left _ _ _ _ _ _ q1713 q1725 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1771 := Oom.fuse_cancel _ _ _ _ _ _ q1770 q1750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1772 := Oom.fuse_both _ _ _ _ _ _ q1771 Oom.dotU (Int.ofNat 1) (Int.negSucc 76) (Int.negSucc 75) (@Eq.refl ℤ (Int.negSucc 75))
   have q1775 := fun (q1749 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot
     (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true q1594 → Oom.Miss true q1694 → Oom.Miss true q1751 → Oom.Miss true q1597 → False) (q1752 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1750 q322)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1750 (Oom.dot (Int.ofNat 1) q1725 Oom.dotZ))) → False) (q1753 : Oom.Miss true q1180) (q1754 : Oom.Miss true q1535)
     (q1755 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q1756 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)))
     (q1757 : Oom.Miss true q1594) (q1758 : Oom.Miss true q1694) (q1759 : Oom.Miss true q1597) (q1760 : Oom.Miss true q1598) (q1761 : Oom.Miss true (Oom.dot (Int.negSucc 75) Oom.dotU q1728)) => have q1764 := (fun
     (q1762 : Oom.Miss true q1751) => q1749 q1753 q1754 q1755 q1756 q1757 q1758 q1762 q1759 :); have q1774 := (fun (q1765 : Oom.Holds true q1751) => have q1769 := (Oom.fuse_pos _ _ _ _ _ _ q1768 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1760 q1765 :); have q1773 := (Oom.fuse_pos _ _ _ _ _ _ q1772 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1761 q1765 :); (q1752 q1769 q1773 :) :); (Oom.pivot _ _ q1764 q1774 :)
   let q1777 := Nat.clog 2 (Nat.card I * q27)
   let q1778 := Oom.L q1777
   let q1779 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1778 (Oom.dot (Int.ofNat 1) q1750 Oom.dotZ))
   have q1792 := Oom.fuse_right _ _ _ _ _ _ q1741 q1750 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1793 := Oom.fuse_cancel _ _ _ _ _ _ q1792 q1778 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1794 := Oom.fuse_both _ _ _ _ _ _ q1793 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q1798 := fun (q1776 : Oom.Miss false q1779 → False) (q1780 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true
     (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true q1594 → Oom.Miss true q1694 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1778 q1657)) → Oom.Miss true q1597 → False) (q1781 : Oom.Miss true q1180) (q1782 : Oom.Miss true q1535) (q1783 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)))
     (q1784 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q1785 : Oom.Miss true q1594) (q1786 : Oom.Miss true q1694) (q1787 : Oom.Miss true q1751)
     (q1788 : Oom.Miss true q1597) => have q1790 := (fun (q1789 : Oom.Miss false q1779) => q1776 q1789 :); have q1797 := (fun (q1791 : Oom.Holds false q1779) => have q1795 := (Oom.fuse_pos _ _ _ _ _ _ q1794 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1787 q1791 :); (q1780 q1781 q1782 q1783 q1784 q1785 q1786 q1795 q1788 :) :); (Oom.pivot _ _ q1790 q1797 :)
   let q1800 := max q1777 (Nat.clog 2 1)
   let q1801 := Oom.L q1800
   let q1802 := Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) q1801 q1657)
   have q1815 := Oom.fuse_left _ _ _ _ _ _ q1713 q1778 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1816 := Oom.fuse_cancel _ _ _ _ _ _ q1815 q1801 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1817 := Oom.fuse_both _ _ _ _ _ _ q1816 Oom.dotU (Int.ofNat 0) (Int.negSucc 76) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q1819 := Oom.fuse_right _ _ _ _ _ _ q1416 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1820 := Oom.fuse_cancel _ _ _ _ _ _ q1819 q1801 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1821 := Oom.fuse_both _ _ _ _ _ _ q1820 Oom.dotU (Int.ofNat 0) (Int.negSucc 76) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q1824 := fun (q1799 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot
     (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true q1594 → Oom.Miss true q1802 → Oom.Miss true q1694 → False) (q1803 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1801 (Oom.dot
     (Int.ofNat 1) q1778 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1801 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) → False) (q1804 : Oom.Miss true q1180)
     (q1805 : Oom.Miss true q1535) (q1806 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q1807 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L
     (Nat.card Bool)) Oom.dotZ))) (q1808 : Oom.Miss true q1594) (q1809 : Oom.Miss true q1694) (q1810 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) q1778 q1657))) (q1811 : Oom.Miss true q1597) =>
     have q1813 := (fun (q1812 : Oom.Miss true q1802) => q1799 q1804 q1805 q1806 q1807 q1808 q1812 q1809 :); have q1823 := (fun (q1814 : Oom.Holds true q1802) => have q1818 := (Oom.fuse_pos _ _ _ _ _ _ q1817 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1810 q1814 :); have q1822 := (Oom.fuse_pos _ _ _ _ _ _ q1821 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1811 q1814 :); (q1803 q1818 q1822 :) :);
     (Oom.pivot _ _ q1813 q1823 :)
   let q1826 := Oom.L (q1800 + 1)
   let q1827 := Oom.dot (Int.negSucc 77) Oom.dotU (Oom.dot (Int.ofNat 1) q1826 q1657)
   have q1839 := Oom.fuse_left _ _ _ _ _ _ q1713 q1801 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1840 := Oom.fuse_cancel _ _ _ _ _ _ q1839 q1826 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1841 := Oom.fuse_both _ _ _ _ _ _ q1840 Oom.dotU (Int.ofNat 1) (Int.negSucc 77) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q1845 := fun (q1825 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot
     (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true q1827 → Oom.Miss true q1594 → False) (q1828 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1826 (Oom.dot
     (Int.ofNat 1) q1801 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1826 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q1829 : Oom.Miss true q1180) (q1830 : Oom.Miss true q1535)
     (q1831 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q1832 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)))
     (q1833 : Oom.Miss true q1594) (q1834 : Oom.Miss true q1802) (q1835 : Oom.Miss true q1694) => have q1837 := (fun (q1836 : Oom.Miss true q1827) => q1825 q1829 q1830 q1831 q1832 q1836 q1833 :); have q1844 := (fun
     (q1838 : Oom.Holds true q1827) => have q1842 := (Oom.fuse_pos _ _ _ _ _ _ q1841 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1834 q1838 :); (q1828 q1842 (@Oom.fuse_pos _ _ _ _ q1827 q1694
     (@Oom.fuse_both _ _ _ _ _ q1595 (@Oom.fuse_cancel _ _ _ _ q1657 q1595 q1718 q1826 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 76))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q1835 q1838) :) :); (Oom.pivot _ _ q1837 q1844 :)
   let q1847 := Nat.clog 2 (Nat.card I * q27 + 1)
   let q1848 := Oom.L q1847
   let q1849 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1848 (Oom.dot (Int.ofNat 1) q1826 Oom.dotZ))
   have q1860 := Oom.fuse_right _ _ _ _ _ _ q1741 q1826 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1861 := Oom.fuse_cancel _ _ _ _ _ _ q1860 q1848 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1862 := Oom.fuse_both _ _ _ _ _ _ q1861 Oom.dotU (Int.negSucc 77) (Int.ofNat 0) (Int.negSucc 77) (@Eq.refl ℤ (Int.negSucc 77))
   have q1865 := fun (q1846 : Oom.Miss false q1849 → False) (q1850 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true
     (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 77) Oom.dotU (Oom.dot (Int.ofNat 1) q1848 q1657)) → Oom.Miss true q1594 → False)
     (q1851 : Oom.Miss true q1180) (q1852 : Oom.Miss true q1535) (q1853 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q1854 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU
     (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q1855 : Oom.Miss true q1827) (q1856 : Oom.Miss true q1594) => have q1858 := (fun (q1857 : Oom.Miss false q1849) => q1846 q1857 :); have q1864 := (fun
     (q1859 : Oom.Holds false q1849) => have q1863 := (Oom.fuse_pos _ _ _ _ _ _ q1862 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1855 q1859 :); (q1850 q1851 q1852 q1853 q1854 q1863 q1856 :) :);
     (Oom.pivot _ _ q1858 q1864 :)
   let q1867 := 16 * q1847
   let q1868 := Oom.L q1867
   let q1869 := Oom.dot (Int.negSucc 77) Oom.dotU (Oom.dot (Int.ofNat 1) q1868 q1593)
   have q1880 := Oom.fuse_right _ _ _ _ _ _ q1494 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1881 := Oom.fuse_left _ _ _ _ _ _ q1880 q1848 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1882 := Oom.fuse_cancel _ _ _ _ _ _ q1881 q1868 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1883 := Oom.fuse_both _ _ _ _ _ _ q1882 Oom.dotU (Int.ofNat 0) (Int.negSucc 77) (Int.negSucc 77) (@Eq.refl ℤ (Int.negSucc 77))
   have q1885 := Oom.fuse_right _ _ _ _ _ _ q895 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1886 := Oom.fuse_cancel _ _ _ _ _ _ q1885 q1868 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1887 := Oom.fuse_both _ _ _ _ _ _ q1886 Oom.dotU (Int.negSucc 0) (Int.negSucc 77) (Int.negSucc 78) rfl
   have q1890 := fun (q1866 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true q1869 → Oom.Miss true (Oom.dot
     (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)) → False) (q1870 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1868 (Oom.dot (Int.ofNat 1) q1848 (Oom.dot (Int.ofNat 1)
     (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1868 Oom.dotZ)) → False) (q1871 : Oom.Miss true q1180) (q1872 : Oom.Miss true q1535) (q1873 : Oom.Miss true (Oom.dot
     (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q1874 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q1875 : Oom.Miss true (Oom.dot
     (Int.negSucc 77) Oom.dotU (Oom.dot (Int.ofNat 1) q1848 q1657))) (q1876 : Oom.Miss true q1594) => have q1878 := (fun (q1877 : Oom.Miss true q1869) => q1866 q1871 q1872 q1873 q1877 q1874 :); have q1889 := (fun
     (q1879 : Oom.Holds true q1869) => have q1884 := (Oom.fuse_pos _ _ _ _ _ _ q1883 rfl rfl rfl false _ q1875 q1879 :); have q1888 := (Oom.fuse_pos _ _ _ _ _ _ q1887 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1876 q1879 :); (q1870 q1884 q1888 :) :); (Oom.pivot _ _ q1878 q1889 :)
   let q1892 := q11 * q1867
   let q1893 := Oom.L q1892
   let q1894 := Oom.dot (Int.negSucc 77) Oom.dotU (Oom.dot (Int.ofNat 1) q1893 (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ))
   let q1896 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1893 Oom.dotZ)
   have q1905 := Oom.fuse_right _ _ _ _ _ _ q663 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1906 := Oom.fuse_left _ _ _ _ _ _ q1905 q1868 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1907 := Oom.fuse_cancel _ _ _ _ _ _ q1906 q1893 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1908 := Oom.fuse_both _ _ _ _ _ _ q1907 Oom.dotU (Int.ofNat 0) (Int.negSucc 77) (Int.negSucc 77) (@Eq.refl ℤ (Int.negSucc 77))
   have q1910 := Oom.fuse_right _ _ _ _ _ _ q123 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1911 := Oom.fuse_cancel _ _ _ _ _ _ q1910 q1893 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1912 := Oom.fuse_both _ _ _ _ _ _ q1911 Oom.dotU (Int.negSucc 0) (Int.negSucc 77) (Int.negSucc 78) rfl
   have q1915 := fun (q1891 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true q1894 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)) → False) (q1895 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1893 (Oom.dot (Int.ofNat 1) q1868 q582))) → Oom.Miss false q1896 → False) (q1897 : Oom.Miss true q1180) (q1898 : Oom.Miss true q1535) (q1899 : Oom.Miss true (Oom.dot
     (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q1900 : Oom.Miss true q1869) (q1901 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ))) =>
     have q1903 := (fun (q1902 : Oom.Miss true q1894) => q1891 q1897 q1898 q1902 q1899 :); have q1914 := (fun (q1904 : Oom.Holds true q1894) => have q1909 := (Oom.fuse_pos _ _ _ _ _ _ q1908 rfl rfl rfl false _ q1900 q1904 :);
     have q1913 := (Oom.fuse_pos _ _ _ _ _ _ q1912 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1901 q1904 :); (q1895 q1909 q1913 :) :); (Oom.pivot _ _ q1903 q1914 :)
   let q1917 := q21 + q1892
   let q1918 := Oom.L q1917
   let q1919 := Oom.dot (Int.ofNat 1) q1893 Oom.dotZ
   let q1920 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1918 q1919)
   have q1929 := Oom.fuse_left _ _ _ _ _ _ q123 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1930 := Oom.fuse_right _ _ _ _ _ _ q1929 q1893 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1931 := Oom.fuse_cancel _ _ _ _ _ _ q1930 q1918 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1932 := Oom.fuse_both _ _ _ _ _ _ q1931 Oom.dotU (Int.negSucc 77) (Int.ofNat 0) (Int.negSucc 77) (@Eq.refl ℤ (Int.negSucc 77))
   have q1935 := fun (q1916 : Oom.Miss false q1920 → False) (q1921 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 77) Oom.dotU (Oom.dot (Int.ofNat 1) q1918 (Oom.dot (Int.ofNat 2) (Oom.L
     (Nat.card Bool)) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)) → False) (q1922 : Oom.Miss true q1180) (q1923 : Oom.Miss true q1535)
     (q1924 : Oom.Miss true q1894) (q1925 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))) => have q1927 := (fun (q1926 : Oom.Miss false q1920) => q1916 q1926 :);
     have q1934 := (fun (q1928 : Oom.Holds false q1920) => have q1933 := (Oom.fuse_pos _ _ _ _ _ _ q1932 rfl rfl rfl true _ q1924 q1928 :); (q1921 q1922 q1923 q1933 q1925 :) :); (Oom.pivot _ _ q1927 q1934 :)
   have q1936 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1917))
   have q1937 := Oom.FM.Forward.lift2 (Oom.Miss false q1920) _ _ (And.right q1936) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q1588)
   let q1939 := Oom.L (Nat.card Bool * q1917)
   let q1940 := Oom.dot (Int.negSucc 77) Oom.dotU (Oom.dot (Int.ofNat 1) q1939 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))
   let q1942 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1939 Oom.dotZ)
   have q1950 := Oom.fuse_both _ _ _ _ _ _ q123 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q1951 := Oom.fuse_left _ _ _ _ _ _ q1950 q1918 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1952 := Oom.fuse_cancel _ _ _ _ _ _ q1951 q1939 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1953 := Oom.fuse_both _ _ _ _ _ _ q1952 Oom.dotU (Int.ofNat 0) (Int.negSucc 77) (Int.negSucc 77) (@Eq.refl ℤ (Int.negSucc 77))
   have q1955 := Oom.fuse_right _ _ _ _ _ _ q123 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1956 := Oom.fuse_cancel _ _ _ _ _ _ q1955 q1939 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1957 := Oom.fuse_both _ _ _ _ _ _ q1956 Oom.dotU (Int.negSucc 0) (Int.negSucc 77) (Int.negSucc 78) rfl
   have q1960 := fun (q1938 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true q1940 → False) (q1941 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1939 (Oom.dot (Int.ofNat 1) q1918 (Oom.dot
     (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)))) → Oom.Miss false q1942 → False) (q1943 : Oom.Miss true q1180) (q1944 : Oom.Miss true q1535) (q1945 : Oom.Miss true (Oom.dot (Int.negSucc 77) Oom.dotU (Oom.dot (Int.ofNat 1) q1918
     (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)))) (q1946 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))) => have q1948 := (fun (q1947 : Oom.Miss true q1940) =>
     q1938 q1943 q1944 q1947 :); have q1959 := (fun (q1949 : Oom.Holds true q1940) => have q1954 := (Oom.fuse_pos _ _ _ _ _ _ q1953 rfl rfl rfl false _ q1945 q1949 :); have q1958 := (Oom.fuse_pos _ _ _ _ _ _ q1957 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1946 q1949 :); (q1941 q1954 q1958 :) :); (Oom.pivot _ _ q1948 q1959 :)
   let q1962 := peak fun (i : Bool) => tally fun (i_1 : Bool) => q21 + q11 * (OfNat.ofNat (nat_lit 16) * span fun (s : I → Score m p) => ∑ i_2 : I, ((s i_2).log i i_1).val)
   let q1963 := Oom.L q1962
   let q1964 := Oom.dot (Int.ofNat 1) q1939 Oom.dotZ
   let q1965 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1963 q1964)
   let q1967 := Oom.dot (Int.ofNat 1) q1963 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)
   have q1974 := Oom.fuse_left _ _ _ _ _ _ q123 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1975 := Oom.fuse_right _ _ _ _ _ _ q1974 q1939 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1976 := Oom.fuse_cancel _ _ _ _ _ _ q1975 q1963 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1977 := Oom.fuse_both _ _ _ _ _ _ q1976 Oom.dotU (Int.negSucc 77) (Int.ofNat 0) (Int.negSucc 77) (@Eq.refl ℤ (Int.negSucc 77))
   have q1980 := fun (q1961 : Oom.Miss false q1965 → False) (q1966 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 77) Oom.dotU q1967) → False) (q1968 : Oom.Miss true q1180) (q1969 : Oom.Miss true q1535)
     (q1970 : Oom.Miss true q1940) => have q1972 := (fun (q1971 : Oom.Miss false q1965) => q1961 q1971 :); have q1979 := (fun (q1973 : Oom.Holds false q1965) =>
     have q1978 := (Oom.fuse_pos _ _ _ _ _ _ q1977 rfl rfl rfl true _ q1970 q1973 :); (q1966 q1968 q1969 q1978 :) :); (Oom.pivot _ _ q1972 q1979 :)
   have q2000 := fun (q1981 : Bool) => have q1995 := (fun (q1982 : Bool) => have q1989 := (fun (q1983 : I → Score m p) => have q1984 := (@Oom.sum_bound I qi1 (fun i => ((q1983 i).log q1981 q1982).val) :); have q1987 := (fun (q1985 : I) =>
     have q1986 := (Nat.le_of_lt (@Oom.fin_lt q27 ((q1983 q1985).log q1981 q1982)) :); (Nat.le_trans q1986 (Nat.le_refl q27) :) :); have q1988 := (Oom.Push.mul _ _ _ _ (Nat.le_refl (Nat.card I)) (peak_le q1987) :);
     (Nat.le_trans q1984 q1988 :) :); have q1990 := (Oom.Push.add _ _ _ _ (peak_le q1989) (Nat.le_refl 1) :); have q1991 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : I → Score m p) =>
     ∑ i : I, ((s i).log q1981 q1982).val) + OfNat.ofNat (nat_lit 1))) :); have q1992 := (Oom.eq_le (span fun (s : I → Score m p) => ∑ i : I, ((s i).log q1981 q1982).val) _ q1991 :); have q1993 := (Oom.Push.mul _ _ _ _ (Nat.le_refl 16)
     (Nat.le_trans q1992 (Oom.Push.cLog _ _ q1990)) :); (Oom.Push.add _ _ _ _ (Nat.le_refl q21) (Oom.Push.mul _ _ _ _ (Nat.le_refl q11) q1993) :) :); have q1996 := (Oom.Push.mul _ _ _ _ (Nat.le_refl (Nat.card Bool)) (peak_le q1995) :);
     have q1997 := (@Oom.sum_bound Bool (Fintype.ofFinite Bool) (fun (i : Bool) => q21 + q11 * (OfNat.ofNat (nat_lit 16) * span fun (s : I → Score m p) => ∑ i_1 : I, ((s i_1).log q1981 i).val)) :); have q1998 := (@Eq.refl ℕ
     (@Finset.sum Bool ℕ _ (@Finset.univ Bool (Fintype.ofFinite Bool)) (fun (i : Bool) => q21 + q11 * (OfNat.ofNat (nat_lit 16) * span fun (s : I → Score m p) => ∑ i_1 : I, ((s i_1).log q1981 i).val))) :); have q1999 := (Oom.eq_le (tally
     fun (i : Bool) => q21 + q11 * (OfNat.ofNat (nat_lit 16) * span fun (s : I → Score m p) => ∑ i_1 : I, ((s i_1).log q1981 i).val)) _ q1998 :); (Nat.le_trans q1999 (Nat.le_trans q1997 q1996) :)
   let q2002 := Oom.L (Nat.card Bool * q1962)
   let q2003 := Oom.dot (Int.ofNat 1) q2002 Oom.dotZ
   let q2004 := Oom.dot (Int.negSucc 77) Oom.dotU q2003
   let q2006 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2002 Oom.dotZ)
   have q2013 := Oom.fuse_left _ _ _ _ _ _ q1974 q1963 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2014 := Oom.fuse_cancel _ _ _ _ _ _ q2013 q2002 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2015 := Oom.fuse_both _ _ _ _ _ _ q2014 Oom.dotU (Int.ofNat 0) (Int.negSucc 77) (Int.negSucc 77) rfl
   have q2017 := Oom.fuse_cancel _ _ _ _ _ _ q1171 q2002 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2018 := Oom.fuse_both _ _ _ _ _ _ q2017 Oom.dotU (Int.negSucc 0) (Int.negSucc 77) (Int.negSucc 0) rfl
   have q2021 := fun (q2001 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true q2004 → False) (q2005 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2002 q1967)) → Oom.Miss false q2006 → False)
     (q2007 : Oom.Miss true q1180) (q2008 : Oom.Miss true q1535) (q2009 : Oom.Miss true (Oom.dot (Int.negSucc 77) Oom.dotU q1967)) => have q2011 := (fun (q2010 : Oom.Miss true q2004) => q2001 q2007 q2008 q2010 :); have q2020 := (fun
     (q2012 : Oom.Holds true q2004) => have q2016 := (Oom.fuse_pos _ _ _ _ _ _ q2015 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2009 q2012 :); have q2019 := (Oom.fuse_pos _ _ _ _ _ _ q2018 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2012 :); (q2005 q2016 q2019 :) :); (Oom.pivot _ _ q2011 q2020 :)
   let q2023 := Oom.L q28
   let q2024 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2023 q2003)
   let q2026 := Oom.dot (Int.ofNat 1) q2023 Oom.dotZ
   have q2033 := Oom.fuse_right _ _ _ _ _ _ q123 q2002 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2034 := Oom.fuse_cancel _ _ _ _ _ _ q2033 q2023 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2035 := Oom.fuse_both _ _ _ _ _ _ q2034 Oom.dotU (Int.negSucc 77) (Int.ofNat 0) (Int.negSucc 77) rfl
   have q2038 := fun (q2022 : Oom.Miss false q2024 → False) (q2025 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 77) Oom.dotU q2026) → False) (q2027 : Oom.Miss true q1180) (q2028 : Oom.Miss true q1535)
     (q2029 : Oom.Miss true q2004) => have q2031 := (fun (q2030 : Oom.Miss false q2024) => q2022 q2030 :); have q2037 := (fun (q2032 : Oom.Holds false q2024) => have q2036 := (Oom.fuse_pos _ _ _ _ _ _ q2035 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2029 q2032 :); (q2025 q2027 q2028 q2036 :) :); (Oom.pivot _ _ q2031 q2037 :)
   have q2039 := Oom.fuse_right _ _ _ _ _ _ q266 q2002 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2040 := Oom.fuse_left _ _ _ _ _ _ q2039 (@Oom.L (@Finset.sum Bool ℕ _ (@Finset.univ Bool (Fintype.ofFinite Bool)) (fun (i : Bool) => tally fun (i_1 : Bool) => q21 + q11 * (OfNat.ofNat (nat_lit 16) * span fun (s : I → Score m p) =>
     ∑ i_2 : I, ((s i_2).log i i_1).val)))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2041 := Oom.fuse_cancel _ _ _ _ _ _ q2040 q2023 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2042 := Oom.fuse_both _ _ _ _ _ _ q2041 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2043 := Oom.fuse_cancel _ _ _ _ _ _ q123 q2002 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2044 := Oom.fuse_cancel _ _ _ _ _ _ q2043 (@Oom.L (@Finset.sum Bool ℕ _ (@Finset.univ Bool (Fintype.ofFinite Bool)) (fun (i : Bool) => tally fun (i_1 : Bool) => q21 + q11 * (OfNat.ofNat (nat_lit 16) * span fun
     (s : I → Score m p) => ∑ i_2 : I, ((s i_2).log i i_1).val)))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2045 := Oom.fuse_both _ _ _ _ _ _ q2044 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2046 := @Oom.sum_bound Bool (Fintype.ofFinite Bool) (fun (i : Bool) => tally fun (i_1 : Bool) => q21 + q11 * (OfNat.ofNat (nat_lit 16) * span fun (s : I → Score m p) => ∑ i_2 : I, ((s i_2).log i i_1).val))
   have q2047 := Oom.FM.Forward.toHolds _ (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum Bool ℕ _ (@Finset.univ Bool (Fintype.ofFinite Bool)) (fun (i : Bool) => tally fun (i_1 : Bool) =>
     q21 + q11 * (OfNat.ofNat (nat_lit 16) * span fun (s : I → Score m p) => ∑ i_2 : I, ((s i_2).log i i_1).val)))) q2003)) (Oom.Laws.L_leRow _ _ q2046)
   have q2048 := Oom.fuse_pos _ _ _ _ _ _ q2045 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2047
   have q2049 := Oom.fuse_neg _ _ _ _ _ _ q2042 rfl rfl rfl false false q2048
   have q2050 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) q2023 (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum Bool ℕ _ (@Finset.univ Bool (Fintype.ofFinite Bool)) (fun (i : Bool) =>
     tally fun (i_1 : Bool) => q21 + q11 * (OfNat.ofNat (nat_lit 16) * span fun (s : I → Score m p) => ∑ i_2 : I, ((s i_2).log i i_1).val)))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q28 _ (@Oom.eq_le q28 _ rfl)) q2049
   let q2052 := Oom.L q29
   let q2053 := Oom.dot (Int.ofNat 1) q2052 Oom.dotZ
   let q2054 := Oom.dot (Int.negSucc 78) Oom.dotU q2053
   have q2062 := Oom.fuse_left _ _ _ _ _ _ q123 q1531 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2063 := Oom.fuse_cancel _ _ _ _ _ _ q2062 q2052 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2064 := Oom.fuse_both _ _ _ _ _ _ q2063 Oom.dotU (Int.ofNat 1) (Int.negSucc 78) (Int.negSucc 77) rfl
   have q2066 := Oom.fuse_left _ _ _ _ _ _ q123 q2023 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2067 := Oom.fuse_cancel _ _ _ _ _ _ q2066 q2052 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2068 := Oom.fuse_both _ _ _ _ _ _ q2067 Oom.dotU (Int.ofNat 1) (Int.negSucc 78) (Int.negSucc 77) rfl
   have q2071 := fun (q2051 : Oom.Miss true q1180 → Oom.Miss true q2054 → False) (q2055 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2052 q1534)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2052 q2026)) → False) (q2056 : Oom.Miss true q1180) (q2057 : Oom.Miss true q1535) (q2058 : Oom.Miss true (Oom.dot (Int.negSucc 77) Oom.dotU q2026)) => have q2060 := (fun (q2059 : Oom.Miss true q2054) =>
     q2051 q2056 q2059 :); have q2070 := (fun (q2061 : Oom.Holds true q2054) => have q2065 := (Oom.fuse_pos _ _ _ _ _ _ q2064 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2057 q2061 :);
     have q2069 := (Oom.fuse_pos _ _ _ _ _ _ q2068 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2058 q2061 :); (q2055 q2065 q2069 :) :); (Oom.pivot _ _ q2060 q2070 :)
   let q2073 := Oom.L q30
   let q2074 := Oom.dot (Int.ofNat 1) q2073 Oom.dotZ
   let q2075 := Oom.dot (Int.negSucc 79) Oom.dotU q2074
   have q2081 := Oom.fuse_left _ _ _ _ _ _ q123 q1178 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2082 := Oom.fuse_cancel _ _ _ _ _ _ q2081 q2073 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2083 := Oom.fuse_both _ _ _ _ _ _ q2082 Oom.dotU (Int.ofNat 1) (Int.negSucc 79) (Int.negSucc 78) rfl
   have q2085 := Oom.fuse_left _ _ _ _ _ _ q123 q2052 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2086 := Oom.fuse_cancel _ _ _ _ _ _ q2085 q2073 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2087 := Oom.fuse_both _ _ _ _ _ _ q2086 Oom.dotU (Int.ofNat 1) (Int.negSucc 79) (Int.negSucc 78) rfl
   have q2091 := fun (q2072 : Oom.Miss true q2075 → False) (q2076 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2073 q1179)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2073 q2053)) → False) (q2077 : Oom.Miss true q1180) (q2078 : Oom.Miss true q2054) => have q2089 := (fun (q2080 : Oom.Holds true q2075) => have q2084 := (Oom.fuse_pos _ _ _ _ _ _ q2083 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2077 q2080 :); have q2088 := (Oom.fuse_pos _ _ _ _ _ _ q2087 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2078 q2080 :); (q2076 q2084 q2088 :) :);
     (Oom.pivot _ _ (fun (q2079 : Oom.Miss true q2075) => q2072 q2079) q2089 :)
   let q2093 := Oom.L q31
   let q2094 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2093 q2074)
   have q2100 := Oom.fuse_right _ _ _ _ _ _ q123 q2073 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2101 := Oom.fuse_cancel _ _ _ _ _ _ q2100 q2093 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2102 := Oom.fuse_both _ _ _ _ _ _ q2101 Oom.dotU (Int.negSucc 79) (Int.ofNat 0) (Int.negSucc 79) rfl
   have q2105 := fun (q2092 : Oom.Miss false q2094 → False) (q2095 : Oom.Miss true (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) q2093 Oom.dotZ)) → False) (q2096 : Oom.Miss true q2075) => have q2098 := (fun
     (q2097 : Oom.Miss false q2094) => q2092 q2097 :); have q2104 := (fun (q2099 : Oom.Holds false q2094) => have q2103 := (Oom.fuse_pos _ _ _ _ _ _ q2102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2096 q2099 :);
     (q2095 q2103 :) :); (Oom.pivot _ _ q2098 q2104 :)
   have q2106 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q31))
   have q2107 := Oom.FM.Forward.lift2 (Oom.Miss false q2094) _ _ (And.left q2106) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q509)
   let q2109 := Oom.L q7
   let q2110 := Oom.dot (Int.negSucc 0) q2109 Oom.dotZ
   let q2114 := Oom.L q6
   let q2115 := Oom.L q2
   let q2116 := Oom.dot (Int.negSucc 0) q2115 Oom.dotZ
   let q2117 := Oom.dot (Int.negSucc 0) q2114 q2116
   let q2118 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2109 q2117)
   let q2120 := Oom.dot (Int.negSucc 0) Oom.dotU q2116
   let q2122 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2114 Oom.dotZ)
   have q2124 := fun (q2113 : Oom.Miss false q2118) (q2119 : Oom.Miss false q2120) (q2121 : Oom.Miss false q2122) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2109 _ q2117 _
     (@Oom.Order.step _ _ q2115 q2114 _ q2116 rfl) rfl) q2113) q2119 q2121
   have q2125 := Oom.fuse_left _ _ _ _ _ _ q266 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2126 := Oom.fuse_left _ _ _ _ _ _ q2125 q2114 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2127 := Oom.fuse_cancel _ _ _ _ _ _ q2126 q2109 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2128 := Oom.fuse_both _ _ _ _ _ _ q2127 Oom.dotU (Int.ofNat 0) (Int.negSucc 79) (Int.ofNat 80) rfl
   let q2130 := Oom.L (1 + Nat.card I)
   let q2131 := Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)
   let q2132 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2115 q2131)
   let q2135 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 Oom.dotZ)
   have q2137 := fun (q2129 : Oom.Miss false q2132) (q2133 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) (q2134 : Oom.Miss false q2135) => Oom.Laws.L_mulRow_lo _ _ _ rfl
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2115 _ q2131 _ (@Oom.Order.step _ _ _ q2130 _ _ rfl) rfl) q2129) q2133 q2134
   have q2138 := Oom.fuse_left _ _ _ _ _ _ q266 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2139 := Oom.fuse_left _ _ _ _ _ _ q2138 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2140 := Oom.fuse_cancel _ _ _ _ _ _ q2139 q2115 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2141 := Oom.fuse_both _ _ _ _ _ _ q2140 Oom.dotU (Int.ofNat 0) (Int.negSucc 79) (Int.ofNat 80) rfl
   have q2142 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 80 :))
   have q2143 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 80)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 80)))
   have q2144 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.V (shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2145 := Oom.fuse_both _ _ _ _ _ _ q2144 Oom.dotU (Int.ofNat 80) (Int.negSucc 79) (Int.ofNat 0) rfl
   have q2146 := Oom.fuse_pos _ _ _ _ _ _ q2145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2143
   have q2147 := Oom.fuse_left _ _ _ _ _ _ q266 (Oom.V (shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2148 := Oom.fuse_cancel _ _ _ _ _ _ q2147 (Oom.L (2 ^ shield 80) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2149 := Oom.fuse_both _ _ _ _ _ _ q2148 Oom.dotU (Int.ofNat 0) (Int.negSucc 79) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q2150 := Oom.fuse_neg _ _ _ _ _ _ q2149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2146
   have q2151 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 80)) Oom.dotZ))) :) _ q2142 q2150
   have q2152 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2153 := Oom.fuse_both _ _ _ _ _ _ q2152 Oom.dotU (Int.ofNat 80) (Int.negSucc 79) (Int.ofNat 0) rfl
   have q2154 := Oom.fuse_pos _ _ _ _ _ _ q2153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2151)
   have q2155 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + Nat.card I))
   have q2156 := Oom.fuse_left _ _ _ _ _ _ q266 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2157 := Oom.fuse_cancel _ _ _ _ _ _ q2156 q2130 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2158 := Oom.fuse_both _ _ _ _ _ _ q2157 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2159 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2160 := Oom.fuse_both _ _ _ _ _ _ q2159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2161 := Oom.fuse_pos _ _ _ _ _ _ q2160 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)))
   have q2162 := Oom.fuse_neg _ _ _ _ _ _ q2158 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2161
   have q2163 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2130 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ (And.left q2155) q2162
   have q2164 := Oom.fuse_left _ _ _ _ _ _ q123 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2165 := Oom.fuse_cancel _ _ _ _ _ _ q2164 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2166 := Oom.fuse_both _ _ _ _ _ _ q2165 Oom.dotU (Int.ofNat 80) (Int.ofNat 0) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q2167 := Oom.fuse_pos _ _ _ _ _ _ q2166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2154 (Oom.FM.Forward.toHolds _ _ q2163)
   have q2168 := Oom.fuse_neg _ _ _ _ _ _ q2141 rfl rfl rfl false false q2167
   have q2169 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 81)
   have q2170 := Oom.fuse_cancel _ _ _ _ _ _ q2169 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2171 := Oom.fuse_both _ _ _ _ _ _ q2170 Oom.dotU (Int.negSucc 0) (Int.negSucc 79) (Int.negSucc 0) rfl
   have q2172 := Oom.fuse_pos _ _ _ _ _ _ q2171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2151)
   let q2173 := Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) q2115 Oom.dotZ)
   have q2174 := Oom.FM.Forward.constImp (Oom.Miss false q2173) _ q2172
   have q2175 := Oom.fuse_cancel _ _ _ _ _ _ q123 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2176 := Oom.fuse_both _ _ _ _ _ _ q2175 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2177 := Oom.fuse_pos _ _ _ _ _ _ q2176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2163)
   have q2178 := Oom.FM.Forward.constImp (Oom.Miss false q2173) _ q2177
   have q2179 := Oom.FM.Forward.lift3 _ _ _ _ q2137 q2168 q2174 q2178
   have q2180 := Oom.fuse_cancel _ _ _ _ _ _ q123 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2181 := Oom.fuse_both _ _ _ _ _ _ q2180 Oom.dotU (Int.ofNat 80) (Int.negSucc 79) (Int.ofNat 0) rfl
   have q2182 := Oom.fuse_pos _ _ _ _ _ _ q2181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2179)
   have q2183 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q6))
   have q2184 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q5))
   have q2185 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + q3)))
   let q2186 := Oom.L (1 + q3)
   have q2187 := Oom.fuse_cancel _ _ _ _ _ _ q2156 q2186 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2188 := Oom.fuse_both _ _ _ _ _ _ q2187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2189 := Oom.fuse_neg _ _ _ _ _ _ q2188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2161
   have q2190 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2186 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q2185 q2189
   have q2191 := Oom.fuse_cancel _ _ _ _ _ _ q123 q2186 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2192 := Oom.fuse_both _ _ _ _ _ _ q2191 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2193 := Oom.fuse_pos _ _ _ _ _ _ q2192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2190)
   have q2194 := Oom.fuse_left _ _ _ _ _ _ q266 q2186 (Int.negSucc 0) (Int.negSucc 0) rfl
   let q2195 := Oom.L q5
   have q2196 := Oom.fuse_cancel _ _ _ _ _ _ q2194 q2195 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2197 := Oom.fuse_both _ _ _ _ _ _ q2196 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2198 := Oom.fuse_neg _ _ _ _ _ _ q2197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2193
   let q2199 := Oom.dot (Int.negSucc 0) q2186 Oom.dotZ
   let q2200 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2195 q2199)
   have q2201 := Oom.FM.Forward.lift1 (Oom.Miss false q2200) _ q2184 q2198
   have q2202 := Oom.fuse_cancel _ _ _ _ _ _ q123 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2203 := Oom.fuse_both _ _ _ _ _ _ q2202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2204 := Oom.fuse_pos _ _ _ _ _ _ q2203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2201)
   have q2205 := Oom.fuse_left _ _ _ _ _ _ q266 q2195 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2206 := Oom.fuse_cancel _ _ _ _ _ _ q2205 q2114 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2207 := Oom.fuse_both _ _ _ _ _ _ q2206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2208 := Oom.fuse_neg _ _ _ _ _ _ q2207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2204
   let q2209 := Oom.dot (Int.negSucc 0) q2195 Oom.dotZ
   let q2210 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2114 q2209)
   have q2211 := Oom.FM.Forward.lift1 (Oom.Miss false q2210) _ q2183 q2208
   have q2212 := Oom.fuse_left _ _ _ _ _ _ q123 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2213 := Oom.fuse_cancel _ _ _ _ _ _ q2212 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2214 := Oom.fuse_both _ _ _ _ _ _ q2213 Oom.dotU (Int.ofNat 80) (Int.ofNat 0) (Int.ofNat 80) rfl
   have q2215 := Oom.fuse_pos _ _ _ _ _ _ q2214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2182 (Oom.FM.Forward.toHolds _ _ q2211)
   have q2216 := Oom.fuse_neg _ _ _ _ _ _ q2128 rfl rfl rfl false false q2215
   have q2217 := Oom.fuse_cancel _ _ _ _ _ _ q2169 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2218 := Oom.fuse_both _ _ _ _ _ _ q2217 Oom.dotU (Int.negSucc 0) (Int.negSucc 79) (Int.negSucc 0) rfl
   have q2219 := Oom.fuse_pos _ _ _ _ _ _ q2218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2179)
   let q2220 := Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) q2109 Oom.dotZ)
   have q2221 := Oom.FM.Forward.constImp (Oom.Miss false q2220) _ q2219
   have q2222 := Oom.fuse_cancel _ _ _ _ _ _ q123 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2223 := Oom.fuse_both _ _ _ _ _ _ q2222 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2224 := Oom.fuse_pos _ _ _ _ _ _ q2223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2211)
   have q2225 := Oom.FM.Forward.constImp (Oom.Miss false q2220) _ q2224
   have q2226 := Oom.FM.Forward.lift3 _ _ _ _ q2124 q2216 q2221 q2225
   have q2227 := Oom.fuse_cancel _ _ _ _ _ _ q123 q2109 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2228 := Oom.fuse_both _ _ _ _ _ _ q2227 Oom.dotU (Int.ofNat 80) (Int.negSucc 79) (Int.ofNat 0) rfl
   have q2229 := Oom.fuse_pos _ _ _ _ _ _ q2228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2226)
   have q2230 := Oom.fuse_left _ _ _ _ _ _ q266 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2231 := Oom.fuse_cancel _ _ _ _ _ _ q2230 q2093 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2232 := Oom.fuse_both _ _ _ _ _ _ q2231 Oom.dotU (Int.ofNat 0) (Int.negSucc 79) (Int.ofNat 80) rfl
   have q2233 := Oom.fuse_neg _ _ _ _ _ _ q2232 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q2229
   have q2235 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q30))
   have q2236 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q29))
   have q2241 := fun (q2238 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2002 q1967))) (q2239 : Oom.Miss false q2006) => And.left (@Oom.Laws.L_mulRow_up _ q1962 _ rfl) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.ins _ q2002 _ q1967 _ (@Oom.Order.step _ _ _ q1963 _ _ rfl) rfl) q2238) q2239
   have q2247 := fun (q2244 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1939 (Oom.dot (Int.ofNat 1) q1918 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))))) (q2245 : Oom.Miss false q1942) => And.left
     (@Oom.Laws.L_mulRow_up _ q1917 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1939 _ _ _ (@Oom.Order.step _ _ _ q1918 _ _ rfl) rfl) q2244) q2245
   have q2252 := fun (q2249 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1893 (Oom.dot (Int.ofNat 1) q1868 q582)))) (q2250 : Oom.Miss false q1896) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1892))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1893 _ _ _ (@Oom.Order.step _ _ q579 q1868 _ q582 rfl) rfl) q2249) q2250
   have q2256 := fun (q2253 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1868 (Oom.dot (Int.ofNat 1) q1848 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ))))) (q2254 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1868 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1867)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1868 _ _ _
     (@Oom.Order.step _ _ _ q1848 _ _ rfl) rfl) q2253) q2254
   have q2259 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1800 + 1)))
   have q2262 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q3 + Nat.clog 2 q27))
   have q2264 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1653 + 1)))
   have q2270 := fun (q2267 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1506 q1481))) (q2268 : Oom.Miss false q1510) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q25)) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.ins _ q1506 _ q1481 _ (@Oom.Order.step _ _ q579 q1480 _ q582 rfl) rfl) q2267) q2268
   have q2274 := fun (q2271 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1480 (Oom.dot (Int.ofNat 1) q1448 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ))))) (q2272 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1480 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q24)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1480 _ _ _
     (@Oom.Order.step _ _ _ q1448 _ _ rfl) rfl) q2271) q2272
   have q2276 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1397 + 1)))
   have q2279 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q3 + Nat.clog 2 q22))
   have q2282 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1242 + 1)))
   have q2284 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q20))
   have q2289 := fun (q2286 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 q1123))) (q2287 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 Oom.dotZ))) => And.left
     (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q19)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1151 _ q1123 _ (@Oom.Order.step _ _ _ q1122 _ _ rfl) rfl) q2286) q2287
   have q2290 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q18))
   have q2292 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q17))
   have q2296 := fun (q2293 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1064 q1035))) (q2294 : Oom.Miss false q1068) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q16)) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.ins _ q1064 _ q1035 _ (@Oom.Order.step _ _ q579 q1034 _ q582 rfl) rfl) q2293) q2294
   have q2301 := fun (q2298 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1034 (Oom.dot (Int.ofNat 1) q1008 (Oom.dot (Int.ofNat 1) (Oom.L 1024) Oom.dotZ))))) (q2299 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1034 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q15)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1034 _ _ _
     (@Oom.Order.step _ _ _ q1008 _ _ rfl) rfl) q2298) q2299
   have q2302 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q14))
   have q2307 := fun (q2304 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q980 (Oom.dot (Int.ofNat 1) q942 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q2305 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q980 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q13)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q980 _ _ _ (@Oom.Order.step _ _ _ q942 _ _ rfl) rfl) q2304) q2305
   have q2309 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q873 + 1)))
   have q2319 := fun (q2316 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q525 q471))) (q2317 : Oom.Miss false q529) => And.left (@Oom.Laws.L_mulRow_up _ q466 _ rfl) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.ins _ q525 _ q471 _ (@Oom.Order.step _ _ q103 q467 _ q104 rfl) rfl) q2316) q2317
   have q2324 := fun (q2321 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q438 (Oom.dot (Int.ofNat 1) q409 (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) Oom.dotZ))))) (q2322 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q438 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q8)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q438 _ _ _ (@Oom.Order.step _ _ _ q409 _ _ rfl) rfl) q2321) q2322
   have q2325 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + q4)))
   let q2330 := Oom.dot (Int.negSucc 62) Oom.dotU q236
   let q2331 := Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) q238
   let q2332 := Oom.dot (Int.negSucc 75) Oom.dotU q2331
   have q2348 := fun (q2328 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ)) → False)
     (q2329 : Oom.Miss true q348 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q349 → Oom.Miss true q2330 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536))
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q2332 → Oom.Miss true q378 → Oom.Miss true q379 → False) (q2333 : Oom.Miss true q348) (q2334 : Oom.Miss true q319) (q2335 : Oom.Miss true q134) (q2336 : Oom.Miss true q349)
     (q2337 : Oom.Miss true q237) (q2338 : Oom.Miss true q138) (q2339 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q2340 : Oom.Miss true q239) => have q2342 := (fun (q2341 : Oom.Miss false
     (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ))) => q2328 q2341 :); have q2344 := (Oom.weaken true true (Int.negSucc 63) (Int.negSucc 59) q133 rfl q2335 :);
     have q2345 := (Oom.weaken true true (Int.negSucc 62) (Int.negSucc 59) q236 rfl q2337 :); have q2347 := (fun (q2343 : Oom.Holds false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ))) =>
     q2329 q2333 q2334 q2344 q2336 q2345 q2338 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q124 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q2339 q2343) (@Oom.fuse_pos _ _ _ q2332 _ q239 (@Oom.fuse_both _ _ _ q2331 _ q238 (@Oom.fuse_cancel _ _ _ q238 _ q238 q1228 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2340 q2343) (@Oom.fuse_pos _ _ _ q378 _ q134 q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2335 q2343) (@Oom.fuse_pos _ _ _ q379 _ q237 q403 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2337 q2343) :); (Oom.pivot _ _ q2342 q2347 :)
   have q2367 := fun (q2349 : Oom.Miss true q348 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q349 → Oom.Miss true q2330 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q2332 → Oom.Miss true q410 → False) (q2350 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q409 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q409 q238)) → False) (q2351 : Oom.Miss true q348) (q2352 : Oom.Miss true q319) (q2353 : Oom.Miss true q375) (q2354 : Oom.Miss true q349)
     (q2355 : Oom.Miss true q2330) (q2356 : Oom.Miss true q138) (q2357 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))
     (q2358 : Oom.Miss true q2332) (q2359 : Oom.Miss true q378) (q2360 : Oom.Miss true q379) => have q2363 := (fun (q2361 : Oom.Miss true q410) => q2349 q2351 q2352 q2353 q2354 q2355 q2356 q2357 q2358 q2361 :); have q2366 := (fun
     (q2364 : Oom.Holds true q410) => q2350 (@Oom.fuse_pos _ _ _ _ q410 q378 q428 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2359 q2364) (@Oom.fuse_pos _ _ _ _ q410 q379 q433 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2360 q2364) :); (Oom.pivot _ _ q2363 q2366 :)
   have q2387 := fun (q2368 : Oom.Miss true q348 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q349 → Oom.Miss true q2330 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q2332 → Oom.Miss true q439 → False) (q2369 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q438 (Oom.dot (Int.ofNat 1) q409 (Oom.dot
     (Int.ofNat 1) (Oom.L (shield 65536)) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q438 Oom.dotZ)) → False) (q2370 : Oom.Miss true q348) (q2371 : Oom.Miss true q319)
     (q2372 : Oom.Miss true q375) (q2373 : Oom.Miss true q349) (q2374 : Oom.Miss true q2330) (q2375 : Oom.Miss true q138) (q2376 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q2377 : Oom.Miss true q2332) (q2378 : Oom.Miss true q410) => have q2381 := (fun (q2379 : Oom.Miss true q439) => q2368 q2370 q2371 q2372 q2373 q2374 q2375 q2376 q2377 q2379 :);
     have q2384 := (Oom.weaken true true (Int.negSucc 77) (Int.negSucc 64) q104 rfl q2371 :); have q2386 := (fun (q2382 : Oom.Holds true q439) => have q2383 := (Oom.fuse_pos _ _ _ _ _ _ q457 rfl rfl rfl false _ q2378 q2382 :);
     have q2385 := (Oom.fuse_pos _ _ _ _ _ _ q461 rfl rfl rfl false _ q2384 q2382 :); (q2369 q2383 q2385 :) :); (Oom.pivot _ _ q2381 q2386 :)
   have q2405 := fun (q2388 : Oom.Miss false q469 → False) (q2389 : Oom.Miss true q348 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q349 → Oom.Miss true q2330 → Oom.Miss true q138 → Oom.Miss true (Oom.dot
     (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q2332 → Oom.Miss true q472 → False) (q2390 : Oom.Miss true q348) (q2391 : Oom.Miss true q319)
     (q2392 : Oom.Miss true q375) (q2393 : Oom.Miss true q349) (q2394 : Oom.Miss true q2330) (q2395 : Oom.Miss true q138) (q2396 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q2397 : Oom.Miss true q2332) (q2398 : Oom.Miss true q439) => have q2403 := (fun (q2400 : Oom.Holds false q469) => have q2401 := (Oom.fuse_pos _ _ _ _ _ _ q486 rfl rfl rfl true _ q2398 q2400 :);
     (q2389 q2390 q2391 q2392 q2393 q2394 q2395 q2396 q2397 q2401 :) :); (Oom.pivot _ _ (fun (q2399 : Oom.Miss false q469) => q2388 q2399) q2403 :)
   have q2424 := fun (q2406 : Oom.Miss true q348 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q349 → Oom.Miss true q2330 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q2332 → Oom.Miss true q527 → False) (q2407 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q525 q471)) → Oom.Miss false q529 → False) (q2408 : Oom.Miss true q348) (q2409 : Oom.Miss true q319) (q2410 : Oom.Miss true q375) (q2411 : Oom.Miss true q349) (q2412 : Oom.Miss true q2330) (q2413 : Oom.Miss true q138)
     (q2414 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q2415 : Oom.Miss true q2332) (q2416 : Oom.Miss true q472) => have q2419 := (fun
     (q2417 : Oom.Miss true q527) => q2406 q2408 q2409 q2410 q2411 q2412 q2413 q2414 q2415 q2417 :); have q2423 := (fun (q2420 : Oom.Holds true q527) => have q2421 := (Oom.fuse_pos _ _ _ _ _ _ q549 rfl rfl rfl false _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q2420 :); (q2407 (@Oom.fuse_pos _ _ _ _ q527 q472 q545 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2416 q2420) q2421 :) :); (Oom.pivot _ _ q2419 q2423 :)
   have q2442 := fun (q2425 : Oom.Miss false q555 → False) (q2426 : Oom.Miss true q348 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q349 → Oom.Miss true q2330 → Oom.Miss true q138 → Oom.Miss true (Oom.dot
     (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q2332 → Oom.Miss true q558 → False) (q2427 : Oom.Miss true q348) (q2428 : Oom.Miss true q319)
     (q2429 : Oom.Miss true q375) (q2430 : Oom.Miss true q349) (q2431 : Oom.Miss true q2330) (q2432 : Oom.Miss true q138) (q2433 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q2434 : Oom.Miss true q2332) (q2435 : Oom.Miss true q527) => have q2440 := (fun (q2437 : Oom.Holds false q555) => have q2438 := (Oom.fuse_pos _ _ _ _ _ _ q572 rfl rfl rfl true _ q2435 q2437 :);
     (q2426 q2427 q2428 q2429 q2430 q2431 q2432 q2433 q2434 q2438 :) :); (Oom.pivot _ _ (fun (q2436 : Oom.Miss false q555) => q2425 q2436) q2440 :)
   have q2458 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.negSucc 69) (Int.ofNat 0) (Int.negSucc 69) rfl
   have q2464 := fun (q2443 : Oom.Miss false q580 → False) (q2444 : Oom.Miss true q348 → Oom.Miss true q583 → Oom.Miss true q585 → Oom.Miss true q638 → Oom.Miss true (Oom.dot
     (Int.negSucc 62) Oom.dotU q587) → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true q2332 → Oom.Miss true q558 → False) (q2445 : Oom.Miss true q348) (q2446 : Oom.Miss true q319) (q2447 : Oom.Miss true q375) (q2448 : Oom.Miss true q349) (q2449 : Oom.Miss true q2330)
     (q2450 : Oom.Miss true q138) (q2451 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q2452 : Oom.Miss true q2332)
     (q2453 : Oom.Miss true q558) => have q2462 := (fun (q2455 : Oom.Holds false q580) => have q2456 := (Oom.fuse_pos _ _ _ _ _ _ q603 rfl rfl rfl true _ q2446 q2455 :);
     have q2457 := (Oom.fuse_pos _ _ _ _ _ _ q606 rfl rfl rfl true _ q2447 q2455 :); have q2459 := (Oom.fuse_pos _ _ _ _ _ _ q2458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2448 q2455 :);
     have q2460 := (Oom.fuse_pos _ _ _ _ _ _ q616 rfl rfl rfl true _ q2450 q2455 :); (q2444 q2445 q2456 q2457 q2459 (@Oom.fuse_pos _ _ _ _ q580 q2330 (@Oom.fuse_both _ _ _ q587 _ q236 q612 _ _ _ _ rfl) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2449 q2455) q2460 q2451 q2452 q2453 :) :); (Oom.pivot _ _ (fun (q2454 : Oom.Miss false q580) => q2443 q2454) q2462 :)
   let q2467 := Oom.dot (Int.ofNat 1) (Oom.L 1024) q587
   have q2485 := fun (q2465 : Oom.Miss false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ)) → False)
     (q2466 : Oom.Miss true q348 → Oom.Miss true q636 → Oom.Miss true q637 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536))
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q2332 → Oom.Miss true q558 → Oom.Miss true q640 → Oom.Miss true q642 → Oom.Miss true (Oom.dot (Int.negSucc 72) Oom.dotU q2467) → False) (q2468 : Oom.Miss true q348)
     (q2469 : Oom.Miss true q583) (q2470 : Oom.Miss true q585) (q2471 : Oom.Miss true q638) (q2472 : Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU q587)) (q2473 : Oom.Miss true q590) (q2474 : Oom.Miss true (Oom.dot
     (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q2475 : Oom.Miss true q2332) (q2476 : Oom.Miss true q558) => have q2478 := (fun (q2477 : Oom.Miss false (Oom.dot
     (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ))) => q2465 q2477 :); have q2480 := (Oom.weaken true true (Int.negSucc 71) (Int.negSucc 64) q582 rfl q2469 :); have q2481 := (Oom.weaken true true (Int.negSucc 68)
     (Int.negSucc 63) q584 rfl q2470 :); have q2482 := (Oom.weaken true true (Int.negSucc 68) (Int.negSucc 62) q587 rfl q2472 :); have q2484 := (fun (q2479 : Oom.Holds false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1024) Oom.dotZ))) => q2466 q2468 q2480 q2481 q2471 q2482 q2473 q2474 q2475 q2476 (@Oom.fuse_pos _ _ _ q640 _ q585 q661 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2470 q2479)
     (@Oom.fuse_pos _ _ _ q642 _ q583 q665 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2469 q2479) (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q2467 _ q587 (@Oom.fuse_cancel _ _ _ q587 _ q587 q1229 _ _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2472 q2479) :); (Oom.pivot _ _ q2478 q2484 :)
   let q2488 := Oom.dot (Int.ofNat 1) (Oom.L 2) q2467
   have q2506 := Oom.fuse_left _ _ _ _ _ _ q1229 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2507 := Oom.fuse_cancel _ _ _ _ _ _ q2506 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2508 := Oom.fuse_both _ _ _ _ _ _ q2507 Oom.dotU (Int.negSucc 73) (Int.ofNat 1) (Int.negSucc 72) rfl
   have q2512 := fun (q2486 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) → False)
     (q2487 : Oom.Miss true q348 → Oom.Miss true q636 → Oom.Miss true q637 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536))
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q2332 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q678 → Oom.Miss true q679 → Oom.Miss true (Oom.dot
     (Int.negSucc 73) Oom.dotU q2488) → Oom.Miss true q681 → False) (q2489 : Oom.Miss true q348) (q2490 : Oom.Miss true q636) (q2491 : Oom.Miss true q637) (q2492 : Oom.Miss true q638) (q2493 : Oom.Miss true q588)
     (q2494 : Oom.Miss true q590) (q2495 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q2496 : Oom.Miss true q2332)
     (q2497 : Oom.Miss true q558) (q2498 : Oom.Miss true q640) (q2499 : Oom.Miss true q642) (q2500 : Oom.Miss true (Oom.dot (Int.negSucc 72) Oom.dotU q2467)) => have q2502 := (fun (q2501 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) => q2486 q2501 :); have q2504 := (Oom.weaken true true (Int.negSucc 75) (Int.negSucc 73) q639 rfl q2498 :); have q2505 := (Oom.weaken true true (Int.negSucc 76)
     (Int.negSucc 74) q641 rfl q2499 :); have q2511 := (fun (q2503 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) =>
     have q2509 := (Oom.fuse_pos _ _ _ _ _ _ q2508 rfl rfl rfl true _ q2500 q2503 :); (q2487 q2489 q2490 q2491 q2492 q2493 q2494 q2495 q2496 q2497 q2504 q2505 (@Oom.fuse_pos _ _ _ q679 _ q640 q701 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q2498 q2503) q2509 (@Oom.fuse_pos _ _ _ q681 _ q642 q709 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2499 q2503) :) :); (Oom.pivot _ _ q2502 q2511 :)
   have q2533 := Oom.fuse_left _ _ _ _ _ _ q1671 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2534 := Oom.fuse_cancel _ _ _ _ _ _ q2533 q716 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2535 := Oom.fuse_both _ _ _ _ _ _ q2534 Oom.dotU (Int.negSucc 76) (Int.ofNat 1) (Int.negSucc 75) (@Eq.refl ℤ (Int.negSucc 75))
   have q2537 := Oom.fuse_left _ _ _ _ _ _ q1672 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2538 := Oom.fuse_left _ _ _ _ _ _ q2537 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2539 := Oom.fuse_cancel _ _ _ _ _ _ q2538 q716 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2540 := Oom.fuse_both _ _ _ _ _ _ q2539 Oom.dotU (Int.negSucc 74) (Int.ofNat 1) (Int.negSucc 73) rfl
   have q2544 := fun (q2513 : Oom.Miss false q717 → Oom.Miss false q719 → False) (q2514 : Oom.Miss true q636 → Oom.Miss true q637 → Oom.Miss true q638 → Oom.Miss true q588 → Oom.Miss true q590 → Oom.Miss true (Oom.dot
     (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true q722 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q678 → Oom.Miss true q679 → Oom.Miss true q723 → Oom.Miss true q681 → False) (q2515 : Oom.Miss true q348) (q2516 : Oom.Miss true q636)
     (q2517 : Oom.Miss true q637) (q2518 : Oom.Miss true q638) (q2519 : Oom.Miss true q588) (q2520 : Oom.Miss true q590) (q2521 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q2522 : Oom.Miss true q2332) (q2523 : Oom.Miss true q558) (q2524 : Oom.Miss true q677) (q2525 : Oom.Miss true q678) (q2526 : Oom.Miss true q679) (q2527 : Oom.Miss true (Oom.dot
     (Int.negSucc 73) Oom.dotU q2488)) (q2528 : Oom.Miss true q681) => have q2531 := (fun (q2529 : Oom.Miss false q719) => have q2530 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) q717 q719 q348
     (@Oom.fuse_both _ _ _ _ q718 q347 (@Oom.fuse_cancel _ _ _ q322 q238 q347 (@Oom.fuse_left _ _ _ _ q238 q241 q1681 q315 _ _ (@Eq.refl ℤ (Int.ofNat 1))) q716 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) rfl rfl rfl false false q2515 q2529 :); (q2513 q2530 q2529 :) :); have q2543 := (fun (q2532 : Oom.Holds false q719) => have q2536 := (Oom.fuse_pos _ _ _ _ _ _ q2535 rfl rfl rfl true _ q2522 q2532 :);
     have q2541 := (Oom.fuse_pos _ _ _ _ _ _ q2540 rfl rfl rfl true _ q2527 q2532 :); (q2514 q2516 q2517 q2518 q2519 q2520 q2521 q2536 q2523 q2524 q2525 q2526 q2541 q2528 :) :); (Oom.pivot _ _ q2531 q2543 :)
   let q2553 := Oom.dot (Int.ofNat 1) q315 q243
   let q2554 := Oom.dot (Int.negSucc 60) Oom.dotU q249
   let q2556 := Oom.dot (Int.negSucc 0) q315 Oom.dotZ
   let q2557 := Oom.dot (Int.negSucc 0) Oom.dotU q2556
   let q2558 := Oom.dot (Int.negSucc 0) q315 q107
   let q2559 := Oom.dot (Int.negSucc 0) q315 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   let q2560 := Oom.dot (Int.negSucc 0) q315 q34
   let q2561 := Oom.dot (Int.negSucc 0) q315 q109
   have q2573 := Oom.fuse_left _ _ _ _ _ _ q266 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2574 := Oom.fuse_cancel _ _ _ _ _ _ q2573 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2575 := Oom.fuse_cancel _ _ _ _ _ _ q2574 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2576 := Oom.fuse_both _ _ _ _ _ _ q2575 Oom.dotU (Int.negSucc 69) (Int.ofNat 0) (Int.negSucc 69) rfl
   have q2583 := Oom.fuse_right _ _ _ _ _ _ q123 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2584 := Oom.fuse_cancel _ _ _ _ _ _ q2583 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2585 := Oom.fuse_both _ _ _ _ _ _ q2584 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2588 := Oom.fuse_cancel _ _ _ _ _ _ q123 q235 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2589 := Oom.fuse_cancel _ _ _ _ _ _ q2588 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2590 := Oom.fuse_both _ _ _ _ _ _ q2589 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2592 := Oom.fuse_left _ _ _ _ _ _ q123 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2593 := Oom.fuse_right _ _ _ _ _ _ q2592 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2594 := Oom.fuse_cancel _ _ _ _ _ _ q2593 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2595 := Oom.fuse_both _ _ _ _ _ _ q2594 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) rfl
   have q2597 := Oom.fuse_right _ _ _ _ _ _ q124 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2598 := Oom.fuse_cancel _ _ _ _ _ _ q2597 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2599 := Oom.fuse_both _ _ _ _ _ _ q2598 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
   have q2601 := Oom.fuse_right _ _ _ _ _ _ q212 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2602 := Oom.fuse_cancel _ _ _ _ _ _ q2601 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2603 := Oom.fuse_both _ _ _ _ _ _ q2602 Oom.dotU (Int.negSucc 70) (Int.ofNat 0) (Int.negSucc 70) rfl
   have q2605 := Oom.fuse_left _ _ _ _ _ _ q124 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2606 := Oom.fuse_right _ _ _ _ _ _ q2605 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2607 := Oom.fuse_cancel _ _ _ _ _ _ q2606 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2608 := Oom.fuse_both _ _ _ _ _ _ q2607 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
   have q2611 := fun (q2552 : Oom.Miss false q242 → Oom.Miss true q348 → Oom.Miss true q244 → Oom.Miss true q246 → Oom.Miss true (Oom.dot
     (Int.negSucc 69) Oom.dotU q2553) → Oom.Miss true q132 → Oom.Miss true q248 → Oom.Miss true q2554 → False) (q2555 : Oom.Miss false q142 → Oom.Miss false q2557 → Oom.Miss true q345 → Oom.Miss true (Oom.dot
     (Int.negSucc 76) Oom.dotU q2558) → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU q2559) → Oom.Miss true (Oom.dot (Int.negSucc 70) Oom.dotU q2560) → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU q2561) → False)
     (q2562 : Oom.Miss false q242) (q2563 : Oom.Miss true q244) (q2564 : Oom.Miss true q246) (q2565 : Oom.Miss true q132) (q2566 : Oom.Miss true q248) (q2567 : Oom.Miss true q250) (q2568 : Oom.Miss false q142) (q2569 : Oom.Miss true q252)
     (q2570 : Oom.Miss true q254) (q2571 : Oom.Miss true q256) => have q2577 := (Oom.weaken true true (Int.negSucc 69) (Int.negSucc 59) q104 rfl q2565 :); have q2579 := (Oom.weaken true true (Int.negSucc 60)
     (Int.negSucc 59) q249 rfl q2567 :); have q2581 := (fun (q2572 : Oom.Miss true q348) => have q2578 := (Oom.fuse_neg _ _ _ _ _ _ q2576 rfl rfl rfl true _ q2577 q2572 :); (q2552 q2562 q2572 q2563 q2564 q2578 q2565 q2566 q2579 :) :);
     have q2586 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q241 rfl q2562 :); have q2610 := (fun (q2582 : Oom.Holds true q348) => have q2587 := (Oom.fuse_pos _ _ _ _ _ _ q2585 rfl rfl rfl false _ q2586 q2582 :);
     have q2591 := (Oom.fuse_pos _ _ _ _ _ _ q2590 rfl rfl rfl true _ Oom.miss_zero q2582 :); have q2596 := (Oom.fuse_pos _ _ _ _ _ _ q2595 rfl rfl rfl true _ q2569 q2582 :);
     have q2600 := (Oom.fuse_pos _ _ _ _ _ _ q2599 rfl rfl rfl true _ q2567 q2582 :); have q2604 := (Oom.fuse_pos _ _ _ _ _ _ q2603 rfl rfl rfl true _ q2570 q2582 :);
     have q2609 := (Oom.fuse_pos _ _ _ _ _ _ q2608 rfl rfl rfl true _ q2571 q2582 :); (q2555 q2568 q2587 q2591 q2596 q2600 q2604 q2609 :) :); (Oom.pivot _ _ q2581 q2610 :)
   let q2614 := Oom.dot (Int.ofNat 20) Oom.dotU q2116
   let q2615 := Oom.dot (Int.negSucc 0) q2115 q241
   let q2616 := Oom.dot (Int.ofNat 3) Oom.dotU q2615
   let q2617 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q243)
   let q2618 := Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q245)
   let q2619 := Oom.dot (Int.negSucc 0) q2115 q104
   let q2620 := Oom.dot (Int.ofNat 20) Oom.dotU q2619
   let q2621 := Oom.dot (Int.negSucc 0) q2115 q247
   let q2622 := Oom.dot (Int.negSucc 0) q2115 q249
   let q2623 := Oom.dot (Int.ofNat 19) Oom.dotU q2622
   have q2635 := Oom.fuse_cancel _ _ _ _ _ _ q54 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2636 := Oom.fuse_both _ _ _ _ _ _ q2635 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 0) rfl
   have q2638 := Oom.fuse_left _ _ _ _ _ _ q365 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2639 := Oom.fuse_cancel _ _ _ _ _ _ q2638 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2640 := Oom.fuse_both _ _ _ _ _ _ q2639 Oom.dotU (Int.ofNat 15) (Int.negSucc 79) (Int.negSucc 64) rfl
   have q2642 := Oom.fuse_left _ _ _ _ _ _ q397 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2643 := Oom.fuse_cancel _ _ _ _ _ _ q2642 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2644 := Oom.fuse_both _ _ _ _ _ _ q2643 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q2646 := Oom.fuse_left _ _ _ _ _ _ q2638 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2647 := Oom.fuse_cancel _ _ _ _ _ _ q2646 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2648 := Oom.fuse_both _ _ _ _ _ _ q2647 Oom.dotU (Int.ofNat 10) (Int.negSucc 79) (Int.negSucc 69) rfl
   have q2650 := Oom.fuse_cancel _ _ _ _ _ _ q365 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2651 := Oom.fuse_both _ _ _ _ _ _ q2650 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q2653 := Oom.fuse_left _ _ _ _ _ _ q212 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2654 := Oom.fuse_left _ _ _ _ _ _ q2653 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2655 := Oom.fuse_cancel _ _ _ _ _ _ q2654 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2656 := Oom.fuse_both _ _ _ _ _ _ q2655 Oom.dotU (Int.ofNat 9) (Int.negSucc 79) (Int.negSucc 70) rfl
   have q2658 := Oom.fuse_left _ _ _ _ _ _ q124 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2659 := Oom.fuse_cancel _ _ _ _ _ _ q2658 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2660 := Oom.fuse_both _ _ _ _ _ _ q2659 Oom.dotU (Int.ofNat 19) (Int.negSucc 79) (Int.negSucc 60) rfl
   have q2663 := Oom.fuse_cancel _ _ _ _ _ _ q1685 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2664 := Oom.fuse_both _ _ _ _ _ _ q2663 Oom.dotU (Int.ofNat 3) (Int.negSucc 79) (Int.negSucc 76) rfl
   have q2668 := fun (q2612 : Oom.Miss false q2173 → False) (q2613 : Oom.Miss true q2614 → Oom.Miss false q242 → Oom.Miss true q348 → Oom.Miss true q2616 → Oom.Miss true q2617 → Oom.Miss true q2618 → Oom.Miss true (Oom.dot
     (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q2553)) → Oom.Miss true q2620 → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU q2621) → Oom.Miss true q2623 → False) (q2624 : Oom.Miss false q242) (q2625 : Oom.Miss true q348)
     (q2626 : Oom.Miss true q244) (q2627 : Oom.Miss true q246) (q2628 : Oom.Miss true (Oom.dot (Int.negSucc 69) Oom.dotU q2553)) (q2629 : Oom.Miss true q132) (q2630 : Oom.Miss true q248) (q2631 : Oom.Miss true q2554) => have q2633 := (fun
     (q2632 : Oom.Miss false q2173) => q2612 q2632 :); have q2662 := (Oom.weaken true false (Int.negSucc 76) (Int.negSucc 0) q241 rfl q2624 :); have q2667 := (fun (q2634 : Oom.Holds false q2173) =>
     have q2637 := (Oom.fuse_pos _ _ _ _ _ _ q2636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2634 :); have q2641 := (Oom.fuse_pos _ _ _ _ _ _ q2640 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2626 q2634 :); have q2645 := (Oom.fuse_pos _ _ _ _ _ _ q2644 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2627 q2634 :);
     have q2649 := (Oom.fuse_pos _ _ _ _ _ _ q2648 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2628 q2634 :); have q2652 := (Oom.fuse_pos _ _ _ _ _ _ q2651 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2629 q2634 :); have q2657 := (Oom.fuse_pos _ _ _ _ _ _ q2656 rfl rfl rfl true _ q2630 q2634 :); have q2661 := (Oom.fuse_pos _ _ _ _ _ _ q2660 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2631 q2634 :); have q2665 := (Oom.fuse_pos _ _ _ _ _ _ q2664 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2662 q2634 :);
     (q2613 q2637 q2624 q2625 q2665 q2641 q2645 q2649 q2652 q2657 q2661 :) :); (Oom.pivot _ _ q2633 q2667 :)
   let q2670 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2195 q241)
   let q2672 := Oom.dot (Int.negSucc 0) Oom.dotU q2209
   let q2673 := Oom.dot (Int.negSucc 0) q2195 q2116
   let q2674 := Oom.dot (Int.ofNat 3) Oom.dotU q2673
   let q2675 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q2195 q2619)
   let q2676 := Oom.dot (Int.negSucc 0) q2115 q133
   let q2677 := Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2195 q2676)
   let q2678 := Oom.dot (Int.negSucc 0) q2115 q320
   let q2679 := Oom.dot (Int.negSucc 0) q2195 q2678
   let q2680 := Oom.dot (Int.negSucc 0) q2115 q236
   let q2681 := Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2195 q2680)
   let q2682 := Oom.dot (Int.negSucc 0) q2115 q137
   let q2683 := Oom.dot (Int.negSucc 0) q2195 q2682
   let q2684 := Oom.dot (Int.ofNat 9) Oom.dotU q2683
   let q2685 := Oom.dot (Int.negSucc 0) q2115 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   let q2686 := Oom.dot (Int.negSucc 0) q2195 q2685
   let q2687 := Oom.dot (Int.ofNat 19) Oom.dotU q2686
   let q2688 := Oom.dot (Int.negSucc 0) q2115 q238
   let q2689 := Oom.dot (Int.negSucc 0) q2195 q2688
   have q2704 := Oom.fuse_cancel _ _ _ _ _ _ q2583 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2705 := Oom.fuse_both _ _ _ _ _ _ q2704 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2707 := Oom.fuse_left _ _ _ _ _ _ q2583 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2708 := Oom.fuse_cancel _ _ _ _ _ _ q2707 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2709 := Oom.fuse_both _ _ _ _ _ _ q2708 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q2711 := Oom.fuse_right _ _ _ _ _ _ q365 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2712 := Oom.fuse_left _ _ _ _ _ _ q2711 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2713 := Oom.fuse_cancel _ _ _ _ _ _ q2712 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2714 := Oom.fuse_both _ _ _ _ _ _ q2713 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q2716 := Oom.fuse_right _ _ _ _ _ _ q397 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2717 := Oom.fuse_left _ _ _ _ _ _ q2716 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2718 := Oom.fuse_cancel _ _ _ _ _ _ q2717 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2719 := Oom.fuse_both _ _ _ _ _ _ q2718 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q2721 := Oom.fuse_left _ _ _ _ _ _ q2711 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2722 := Oom.fuse_left _ _ _ _ _ _ q2721 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2723 := Oom.fuse_cancel _ _ _ _ _ _ q2722 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2724 := Oom.fuse_both _ _ _ _ _ _ q2723 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
   have q2726 := Oom.fuse_cancel _ _ _ _ _ _ q365 q235 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2727 := Oom.fuse_left _ _ _ _ _ _ q2726 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2728 := Oom.fuse_cancel _ _ _ _ _ _ q2727 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2729 := Oom.fuse_both _ _ _ _ _ _ q2728 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q2731 := Oom.fuse_right _ _ _ _ _ _ q2653 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2732 := Oom.fuse_left _ _ _ _ _ _ q2731 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2733 := Oom.fuse_cancel _ _ _ _ _ _ q2732 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2734 := Oom.fuse_both _ _ _ _ _ _ q2733 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
   have q2736 := Oom.fuse_left _ _ _ _ _ _ q2597 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2737 := Oom.fuse_cancel _ _ _ _ _ _ q2736 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2738 := Oom.fuse_both _ _ _ _ _ _ q2737 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) rfl
   have q2740 := Oom.fuse_left _ _ _ _ _ _ q2588 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2741 := Oom.fuse_cancel _ _ _ _ _ _ q2740 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2742 := Oom.fuse_both _ _ _ _ _ _ q2741 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q2746 := fun (q2669 : Oom.Miss false q2670 → False) (q2671 : Oom.Miss false q2120 → Oom.Miss false q2672 → Oom.Miss true q348 → Oom.Miss true q2674 → Oom.Miss true q2675 → Oom.Miss true q2677 → Oom.Miss true (Oom.dot
     (Int.ofNat 10) Oom.dotU q2679) → Oom.Miss true q2681 → Oom.Miss true q2684 → Oom.Miss true q2687 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU q2689) → False) (q2690 : Oom.Miss true q2614) (q2691 : Oom.Miss false q242)
     (q2692 : Oom.Miss true q348) (q2693 : Oom.Miss true q2616) (q2694 : Oom.Miss true q2617) (q2695 : Oom.Miss true q2618) (q2696 : Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q2553)))
     (q2697 : Oom.Miss true q2620) (q2698 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU q2621)) (q2699 : Oom.Miss true q2623) => have q2701 := (fun (q2700 : Oom.Miss false q2670) => q2669 q2700 :); have q2703 := (Oom.weaken false true
     (Int.negSucc 0) (Int.ofNat 20) q2116 rfl q2690 :); have q2745 := (fun (q2702 : Oom.Holds false q2670) => have q2706 := (Oom.fuse_pos _ _ _ _ _ _ q2705 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2691 q2702 :); have q2710 := (Oom.fuse_pos _ _ _ _ _ _ q2709 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2693 q2702 :);
     have q2715 := (Oom.fuse_pos _ _ _ _ _ _ q2714 rfl rfl rfl true _ q2694 q2702 :); have q2720 := (Oom.fuse_pos _ _ _ _ _ _ q2719 rfl rfl rfl true _ q2695 q2702 :);
     have q2725 := (Oom.fuse_pos _ _ _ _ _ _ q2724 rfl rfl rfl true _ q2696 q2702 :); have q2730 := (Oom.fuse_pos _ _ _ _ _ _ q2729 rfl rfl rfl true _ q2697 q2702 :);
     have q2735 := (Oom.fuse_pos _ _ _ _ _ _ q2734 rfl rfl rfl true _ q2698 q2702 :); have q2739 := (Oom.fuse_pos _ _ _ _ _ _ q2738 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2699 q2702 :);
     have q2743 := (Oom.fuse_pos _ _ _ _ _ _ q2742 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2690 q2702 :); (q2671 q2703 q2706 q2692 q2710 q2715 q2720 q2725 q2730 q2735 q2739 q2743 :) :);
     (Oom.pivot _ _ q2701 q2745 :)
   have q2747 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q5))
   let q2750 := Oom.dot (Int.ofNat 3) Oom.dotU q2117
   let q2751 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q2114 q2619)
   let q2752 := Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2114 q2676)
   let q2753 := Oom.dot (Int.negSucc 0) q2114 q2678
   let q2754 := Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2114 q2680)
   let q2755 := Oom.dot (Int.negSucc 0) q2114 q2682
   let q2756 := Oom.dot (Int.ofNat 9) Oom.dotU q2755
   let q2757 := Oom.dot (Int.negSucc 0) q2114 q2685
   let q2758 := Oom.dot (Int.ofNat 19) Oom.dotU q2757
   let q2759 := Oom.dot (Int.negSucc 0) q2114 q2688
   have q2774 := Oom.fuse_right _ _ _ _ _ _ q123 q2195 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2775 := Oom.fuse_cancel _ _ _ _ _ _ q2774 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2776 := Oom.fuse_both _ _ _ _ _ _ q2775 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2778 := Oom.fuse_right _ _ _ _ _ _ q2212 q2195 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2779 := Oom.fuse_cancel _ _ _ _ _ _ q2778 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2780 := Oom.fuse_both _ _ _ _ _ _ q2779 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q2782 := Oom.fuse_left _ _ _ _ _ _ q365 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2783 := Oom.fuse_right _ _ _ _ _ _ q2782 q2195 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2784 := Oom.fuse_cancel _ _ _ _ _ _ q2783 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2785 := Oom.fuse_both _ _ _ _ _ _ q2784 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q2787 := Oom.fuse_left _ _ _ _ _ _ q397 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2788 := Oom.fuse_right _ _ _ _ _ _ q2787 q2195 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2789 := Oom.fuse_cancel _ _ _ _ _ _ q2788 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2790 := Oom.fuse_both _ _ _ _ _ _ q2789 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q2792 := Oom.fuse_left _ _ _ _ _ _ q365 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2793 := Oom.fuse_left _ _ _ _ _ _ q2792 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2794 := Oom.fuse_right _ _ _ _ _ _ q2793 q2195 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2795 := Oom.fuse_cancel _ _ _ _ _ _ q2794 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2796 := Oom.fuse_both _ _ _ _ _ _ q2795 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 10) rfl
   have q2798 := Oom.fuse_left _ _ _ _ _ _ q401 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2799 := Oom.fuse_right _ _ _ _ _ _ q2798 q2195 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2800 := Oom.fuse_cancel _ _ _ _ _ _ q2799 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2801 := Oom.fuse_both _ _ _ _ _ _ q2800 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q2803 := Oom.fuse_left _ _ _ _ _ _ q2653 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2804 := Oom.fuse_right _ _ _ _ _ _ q2803 q2195 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2805 := Oom.fuse_cancel _ _ _ _ _ _ q2804 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2806 := Oom.fuse_both _ _ _ _ _ _ q2805 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
   have q2808 := Oom.fuse_left _ _ _ _ _ _ q124 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2809 := Oom.fuse_right _ _ _ _ _ _ q2808 q2195 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2810 := Oom.fuse_cancel _ _ _ _ _ _ q2809 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2811 := Oom.fuse_both _ _ _ _ _ _ q2810 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) rfl
   have q2813 := Oom.fuse_left _ _ _ _ _ _ q1228 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2814 := Oom.fuse_right _ _ _ _ _ _ q2813 q2195 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2815 := Oom.fuse_cancel _ _ _ _ _ _ q2814 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2816 := Oom.fuse_both _ _ _ _ _ _ q2815 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q2820 := fun (q2748 : Oom.Miss false q2210 → False) (q2749 : Oom.Miss false q2120 → Oom.Miss false q2122 → Oom.Miss true q348 → Oom.Miss true q2750 → Oom.Miss true q2751 → Oom.Miss true q2752 → Oom.Miss true (Oom.dot
     (Int.ofNat 10) Oom.dotU q2753) → Oom.Miss true q2754 → Oom.Miss true q2756 → Oom.Miss true q2758 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU q2759) → False) (q2760 : Oom.Miss false q2120) (q2761 : Oom.Miss false q2672)
     (q2762 : Oom.Miss true q348) (q2763 : Oom.Miss true q2674) (q2764 : Oom.Miss true q2675) (q2765 : Oom.Miss true q2677) (q2766 : Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU q2679)) (q2767 : Oom.Miss true q2681)
     (q2768 : Oom.Miss true q2684) (q2769 : Oom.Miss true q2687) (q2770 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU q2689)) => have q2772 := (fun (q2771 : Oom.Miss false q2210) => q2748 q2771 :); have q2819 := (fun
     (q2773 : Oom.Holds false q2210) => have q2777 := (Oom.fuse_pos _ _ _ _ _ _ q2776 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2761 q2773 :); have q2781 := (Oom.fuse_pos _ _ _ _ _ _ q2780 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2763 q2773 :); have q2786 := (Oom.fuse_pos _ _ _ _ _ _ q2785 rfl rfl rfl true _ q2764 q2773 :); have q2791 := (Oom.fuse_pos _ _ _ _ _ _ q2790 rfl rfl rfl true _ q2765 q2773 :);
     have q2797 := (Oom.fuse_pos _ _ _ _ _ _ q2796 rfl rfl rfl true _ q2766 q2773 :); have q2802 := (Oom.fuse_pos _ _ _ _ _ _ q2801 rfl rfl rfl true _ q2767 q2773 :);
     have q2807 := (Oom.fuse_pos _ _ _ _ _ _ q2806 rfl rfl rfl true _ q2768 q2773 :); have q2812 := (Oom.fuse_pos _ _ _ _ _ _ q2811 rfl rfl rfl true _ q2769 q2773 :);
     have q2817 := (Oom.fuse_pos _ _ _ _ _ _ q2816 rfl rfl rfl true _ q2770 q2773 :); (q2749 q2760 q2777 q2762 q2781 q2786 q2791 q2797 q2802 q2807 q2812 q2817 :) :); (Oom.pivot _ _ q2772 q2819 :)
   let q2823 := Oom.dot (Int.ofNat 3) Oom.dotU q2110
   let q2824 := Oom.dot (Int.negSucc 0) q2109 q104
   let q2825 := Oom.dot (Int.ofNat 15) Oom.dotU q2824
   let q2826 := Oom.dot (Int.negSucc 0) q2109 q133
   let q2827 := Oom.dot (Int.ofNat 20) Oom.dotU q2826
   let q2828 := Oom.dot (Int.negSucc 0) q2109 q320
   let q2829 := Oom.dot (Int.ofNat 10) Oom.dotU q2828
   let q2830 := Oom.dot (Int.negSucc 0) q2109 q236
   let q2831 := Oom.dot (Int.ofNat 20) Oom.dotU q2830
   let q2832 := Oom.dot (Int.negSucc 0) q2109 q137
   let q2833 := Oom.dot (Int.ofNat 9) Oom.dotU q2832
   let q2834 := Oom.dot (Int.negSucc 0) q2109 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   let q2835 := Oom.dot (Int.ofNat 19) Oom.dotU q2834
   let q2836 := Oom.dot (Int.negSucc 0) q2109 q238
   have q2851 := Oom.fuse_right _ _ _ _ _ _ q123 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2852 := Oom.fuse_right _ _ _ _ _ _ q2851 q2114 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2853 := Oom.fuse_cancel _ _ _ _ _ _ q2852 q2109 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2854 := Oom.fuse_both _ _ _ _ _ _ q2853 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q2856 := Oom.fuse_right _ _ _ _ _ _ q365 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2857 := Oom.fuse_right _ _ _ _ _ _ q2856 q2114 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2858 := Oom.fuse_cancel _ _ _ _ _ _ q2857 q2109 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2859 := Oom.fuse_both _ _ _ _ _ _ q2858 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q2861 := Oom.fuse_right _ _ _ _ _ _ q397 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2862 := Oom.fuse_right _ _ _ _ _ _ q2861 q2114 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2863 := Oom.fuse_cancel _ _ _ _ _ _ q2862 q2109 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2864 := Oom.fuse_both _ _ _ _ _ _ q2863 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q2866 := Oom.fuse_right _ _ _ _ _ _ q2792 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2867 := Oom.fuse_right _ _ _ _ _ _ q2866 q2114 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2868 := Oom.fuse_cancel _ _ _ _ _ _ q2867 q2109 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2869 := Oom.fuse_both _ _ _ _ _ _ q2868 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 10) rfl
   have q2871 := Oom.fuse_right _ _ _ _ _ _ q401 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2872 := Oom.fuse_right _ _ _ _ _ _ q2871 q2114 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2873 := Oom.fuse_cancel _ _ _ _ _ _ q2872 q2109 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2874 := Oom.fuse_both _ _ _ _ _ _ q2873 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q2876 := Oom.fuse_right _ _ _ _ _ _ q2653 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2877 := Oom.fuse_right _ _ _ _ _ _ q2876 q2114 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2878 := Oom.fuse_cancel _ _ _ _ _ _ q2877 q2109 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2879 := Oom.fuse_both _ _ _ _ _ _ q2878 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
   have q2881 := Oom.fuse_right _ _ _ _ _ _ q124 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2882 := Oom.fuse_right _ _ _ _ _ _ q2881 q2114 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2883 := Oom.fuse_cancel _ _ _ _ _ _ q2882 q2109 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2884 := Oom.fuse_both _ _ _ _ _ _ q2883 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) rfl
   have q2886 := Oom.fuse_right _ _ _ _ _ _ q1228 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2887 := Oom.fuse_right _ _ _ _ _ _ q2886 q2114 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2888 := Oom.fuse_cancel _ _ _ _ _ _ q2887 q2109 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2889 := Oom.fuse_both _ _ _ _ _ _ q2888 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q2893 := fun (q2821 : Oom.Miss false q2118 → Oom.Miss false q2120 → Oom.Miss false q2122 → False)
     (q2822 : Oom.Miss true q348 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2827 → Oom.Miss true q2829 → Oom.Miss true q2831 → Oom.Miss true q2833 → Oom.Miss true q2835 → Oom.Miss true (Oom.dot
     (Int.ofNat 20) Oom.dotU q2836) → False) (q2837 : Oom.Miss false q2120) (q2838 : Oom.Miss false q2122) (q2839 : Oom.Miss true q348) (q2840 : Oom.Miss true q2750) (q2841 : Oom.Miss true q2751) (q2842 : Oom.Miss true q2752)
     (q2843 : Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU q2753)) (q2844 : Oom.Miss true q2754) (q2845 : Oom.Miss true q2756) (q2846 : Oom.Miss true q2758) (q2847 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU q2759)) =>
     have q2849 := (fun (q2848 : Oom.Miss false q2118) => q2821 q2848 q2837 q2838 :); have q2892 := (fun (q2850 : Oom.Holds false q2118) => have q2855 := (Oom.fuse_pos _ _ _ _ _ _ q2854 rfl rfl rfl true _ q2840 q2850 :);
     have q2860 := (Oom.fuse_pos _ _ _ _ _ _ q2859 rfl rfl rfl true _ q2841 q2850 :); have q2865 := (Oom.fuse_pos _ _ _ _ _ _ q2864 rfl rfl rfl true _ q2842 q2850 :);
     have q2870 := (Oom.fuse_pos _ _ _ _ _ _ q2869 rfl rfl rfl true _ q2843 q2850 :); have q2875 := (Oom.fuse_pos _ _ _ _ _ _ q2874 rfl rfl rfl true _ q2844 q2850 :);
     have q2880 := (Oom.fuse_pos _ _ _ _ _ _ q2879 rfl rfl rfl true _ q2845 q2850 :); have q2885 := (Oom.fuse_pos _ _ _ _ _ _ q2884 rfl rfl rfl true _ q2846 q2850 :);
     have q2890 := (Oom.fuse_pos _ _ _ _ _ _ q2889 rfl rfl rfl true _ q2847 q2850 :); (q2822 q2839 q2855 q2860 q2865 q2870 q2875 q2880 q2885 q2890 :) :); (Oom.pivot _ _ q2849 q2892 :)
   let q2896 := Oom.dot (Int.ofNat 16) Oom.dotU q2826
   let q2897 := Oom.dot (Int.ofNat 17) Oom.dotU q2830
   let q2898 := Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) q2834
   let q2899 := Oom.dot (Int.ofNat 3) Oom.dotU q2898
   let q2900 := Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) q2836
   let q2901 := Oom.dot (Int.ofNat 4) Oom.dotU q2900
   let q2902 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) q2826)
   let q2903 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) q2830)
   have q2918 := Oom.fuse_left _ _ _ _ _ _ q124 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2919 := Oom.fuse_cancel _ _ _ _ _ _ q2918 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2920 := Oom.fuse_both _ _ _ _ _ _ q2919 Oom.dotU (Int.ofNat 3) (Int.ofNat 16) (Int.ofNat 19) rfl
   have q2922 := Oom.fuse_left _ _ _ _ _ _ q1228 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2923 := Oom.fuse_cancel _ _ _ _ _ _ q2922 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2924 := Oom.fuse_both _ _ _ _ _ _ q2923 Oom.dotU (Int.ofNat 4) (Int.ofNat 16) (Int.ofNat 20) rfl
   have q2926 := Oom.fuse_left _ _ _ _ _ _ q397 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2927 := Oom.fuse_cancel _ _ _ _ _ _ q2926 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2928 := Oom.fuse_both _ _ _ _ _ _ q2927 Oom.dotU (Int.ofNat 4) (Int.ofNat 16) (Int.ofNat 20) rfl
   have q2930 := Oom.fuse_left _ _ _ _ _ _ q401 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2931 := Oom.fuse_cancel _ _ _ _ _ _ q2930 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2932 := Oom.fuse_both _ _ _ _ _ _ q2931 Oom.dotU (Int.ofNat 4) (Int.ofNat 16) (Int.ofNat 20) rfl
   have q2936 := fun (q2894 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ)) → False)
     (q2895 : Oom.Miss true q348 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q2829 → Oom.Miss true q2897 → Oom.Miss true q2833 → Oom.Miss true q2899 → Oom.Miss true q2901 → Oom.Miss true q2902 → Oom.Miss true q2903 → False)
     (q2904 : Oom.Miss true q348) (q2905 : Oom.Miss true q2823) (q2906 : Oom.Miss true q2825) (q2907 : Oom.Miss true q2827) (q2908 : Oom.Miss true q2829) (q2909 : Oom.Miss true q2831) (q2910 : Oom.Miss true q2833)
     (q2911 : Oom.Miss true q2835) (q2912 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU q2836)) => have q2914 := (fun (q2913 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ))) =>
     q2894 q2913 :); have q2916 := (Oom.weaken true true (Int.ofNat 16) (Int.ofNat 20) q2826 rfl q2907 :); have q2917 := (Oom.weaken true true (Int.ofNat 17) (Int.ofNat 20) q2830 rfl q2909 :); have q2935 := (fun (q2915 : Oom.Holds false
     (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ))) => have q2921 := (Oom.fuse_pos _ _ _ _ _ _ q2920 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2911 q2915 :);
     have q2925 := (Oom.fuse_pos _ _ _ _ _ _ q2924 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2912 q2915 :); have q2929 := (Oom.fuse_pos _ _ _ _ _ _ q2928 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2907 q2915 :); have q2933 := (Oom.fuse_pos _ _ _ _ _ _ q2932 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2909 q2915 :);
     (q2895 q2904 q2905 q2906 q2916 q2908 q2917 q2910 q2921 q2925 q2929 q2933 :) :); (Oom.pivot _ _ q2914 q2935 :)
   let q2938 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q409 (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) q2824))
   have q2955 := Oom.fuse_right _ _ _ _ _ _ q291 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2956 := Oom.fuse_right _ _ _ _ _ _ q2955 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2957 := Oom.fuse_cancel _ _ _ _ _ _ q2956 q409 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2958 := Oom.fuse_both _ _ _ _ _ _ q2957 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2960 := Oom.fuse_right _ _ _ _ _ _ q430 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2961 := Oom.fuse_right _ _ _ _ _ _ q2960 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2962 := Oom.fuse_cancel _ _ _ _ _ _ q2961 q409 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2963 := Oom.fuse_both _ _ _ _ _ _ q2962 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2966 := fun (q2937 : Oom.Miss true q348 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q2829 → Oom.Miss true q2897 → Oom.Miss true q2833 → Oom.Miss true q2899 → Oom.Miss true q2901 → Oom.Miss true q2938 → False)
     (q2939 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q409 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q409 q238)) → False)
     (q2940 : Oom.Miss true q348) (q2941 : Oom.Miss true q2823) (q2942 : Oom.Miss true q2825) (q2943 : Oom.Miss true q2896) (q2944 : Oom.Miss true q2829) (q2945 : Oom.Miss true q2897) (q2946 : Oom.Miss true q2833)
     (q2947 : Oom.Miss true q2899) (q2948 : Oom.Miss true q2901) (q2949 : Oom.Miss true q2902) (q2950 : Oom.Miss true q2903) => have q2953 := (fun (q2951 : Oom.Miss true q2938) =>
     q2937 q2940 q2941 q2942 q2943 q2944 q2945 q2946 q2947 q2948 q2951 :); have q2965 := (fun (q2954 : Oom.Holds true q2938) => have q2959 := (Oom.fuse_pos _ _ _ _ _ _ q2958 rfl rfl rfl false _ q2949 q2954 :);
     have q2964 := (Oom.fuse_pos _ _ _ _ _ _ q2963 rfl rfl rfl false _ q2950 q2954 :); (q2939 q2959 q2964 :) :); (Oom.pivot _ _ q2953 q2965 :)
   let q2968 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q438 q2824)
   have q2984 := Oom.fuse_right _ _ _ _ _ _ q273 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2985 := Oom.fuse_left _ _ _ _ _ _ q2984 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2986 := Oom.fuse_left _ _ _ _ _ _ q2985 q409 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2987 := Oom.fuse_cancel _ _ _ _ _ _ q2986 q438 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2988 := Oom.fuse_both _ _ _ _ _ _ q2987 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) rfl
   have q2991 := Oom.fuse_cancel _ _ _ _ _ _ q2984 q438 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2992 := Oom.fuse_both _ _ _ _ _ _ q2991 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) rfl
   have q2995 := fun (q2967 : Oom.Miss true q348 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q2829 → Oom.Miss true q2897 → Oom.Miss true q2833 → Oom.Miss true q2899 → Oom.Miss true q2901 → Oom.Miss true q2968 → False)
     (q2969 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q438 (Oom.dot (Int.ofNat 1) q409 (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q438 Oom.dotZ)) → False) (q2970 : Oom.Miss true q348) (q2971 : Oom.Miss true q2823) (q2972 : Oom.Miss true q2825) (q2973 : Oom.Miss true q2896) (q2974 : Oom.Miss true q2829) (q2975 : Oom.Miss true q2897)
     (q2976 : Oom.Miss true q2833) (q2977 : Oom.Miss true q2899) (q2978 : Oom.Miss true q2901) (q2979 : Oom.Miss true q2938) => have q2982 := (fun (q2980 : Oom.Miss true q2968) =>
     q2967 q2970 q2971 q2972 q2973 q2974 q2975 q2976 q2977 q2978 q2980 :); have q2990 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 15) q2824 rfl q2972 :); have q2994 := (fun (q2983 : Oom.Holds true q2968) =>
     have q2989 := (Oom.fuse_pos _ _ _ _ _ _ q2988 rfl rfl rfl false _ q2979 q2983 :); have q2993 := (Oom.fuse_pos _ _ _ _ _ _ q2992 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2990 q2983 :);
     (q2969 q2989 q2993 :) :); (Oom.pivot _ _ q2982 q2994 :)
   let q2998 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q467 q2824)
   have q3011 := Oom.fuse_left _ _ _ _ _ _ q365 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3012 := Oom.fuse_right _ _ _ _ _ _ q3011 q438 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3013 := Oom.fuse_cancel _ _ _ _ _ _ q3012 q467 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3014 := Oom.fuse_both _ _ _ _ _ _ q3013 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3019 := fun (q2996 : Oom.Miss false q469 → False)
     (q2997 : Oom.Miss true q348 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q2829 → Oom.Miss true q2897 → Oom.Miss true q2833 → Oom.Miss true q2899 → Oom.Miss true q2901 → Oom.Miss true q2998 → False)
     (q2999 : Oom.Miss true q348) (q3000 : Oom.Miss true q2823) (q3001 : Oom.Miss true q2825) (q3002 : Oom.Miss true q2896) (q3003 : Oom.Miss true q2829) (q3004 : Oom.Miss true q2897) (q3005 : Oom.Miss true q2833)
     (q3006 : Oom.Miss true q2899) (q3007 : Oom.Miss true q2901) (q3008 : Oom.Miss true q2968) => have q3017 := (fun (q3010 : Oom.Holds false q469) => have q3015 := (Oom.fuse_pos _ _ _ _ _ _ q3014 rfl rfl rfl true _ q3008 q3010 :);
     (q2997 q2999 q3000 q3001 q3002 q3003 q3004 q3005 q3006 q3007 q3015 :) :); (Oom.pivot _ _ (fun (q3009 : Oom.Miss false q469) => q2996 q3009) q3017 :)
   let q3021 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q525 q2110)
   have q3037 := Oom.fuse_right _ _ _ _ _ _ q365 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3038 := Oom.fuse_left _ _ _ _ _ _ q3037 q467 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3039 := Oom.fuse_cancel _ _ _ _ _ _ q3038 q525 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3040 := Oom.fuse_both _ _ _ _ _ _ q3039 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3043 := Oom.fuse_right _ _ _ _ _ _ q123 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3044 := Oom.fuse_cancel _ _ _ _ _ _ q3043 q525 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3045 := Oom.fuse_both _ _ _ _ _ _ q3044 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) rfl
   have q3048 := fun (q3020 : Oom.Miss true q348 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q2829 → Oom.Miss true q2897 → Oom.Miss true q2833 → Oom.Miss true q2899 → Oom.Miss true q2901 → Oom.Miss true q3021 → False)
     (q3022 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q525 q471)) → Oom.Miss false q529 → False) (q3023 : Oom.Miss true q348) (q3024 : Oom.Miss true q2823) (q3025 : Oom.Miss true q2825)
     (q3026 : Oom.Miss true q2896) (q3027 : Oom.Miss true q2829) (q3028 : Oom.Miss true q2897) (q3029 : Oom.Miss true q2833) (q3030 : Oom.Miss true q2899) (q3031 : Oom.Miss true q2901) (q3032 : Oom.Miss true q2998) => have q3035 := (fun
     (q3033 : Oom.Miss true q3021) => q3020 q3023 q3024 q3025 q3026 q3027 q3028 q3029 q3030 q3031 q3033 :); have q3042 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 3) q2110 rfl q3024 :); have q3047 := (fun
     (q3036 : Oom.Holds true q3021) => have q3041 := (Oom.fuse_pos _ _ _ _ _ _ q3040 rfl rfl rfl false _ q3032 q3036 :); have q3046 := (Oom.fuse_pos _ _ _ _ _ _ q3045 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q3042 q3036 :); (q3022 q3041 q3046 :) :); (Oom.pivot _ _ q3035 q3047 :)
   let q3051 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q554 q2110)
   have q3064 := Oom.fuse_left _ _ _ _ _ _ q123 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3065 := Oom.fuse_right _ _ _ _ _ _ q3064 q525 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3066 := Oom.fuse_cancel _ _ _ _ _ _ q3065 q554 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3067 := Oom.fuse_both _ _ _ _ _ _ q3066 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3072 := fun (q3049 : Oom.Miss false q555 → False)
     (q3050 : Oom.Miss true q348 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q2829 → Oom.Miss true q2897 → Oom.Miss true q2833 → Oom.Miss true q2899 → Oom.Miss true q2901 → Oom.Miss true q3051 → False)
     (q3052 : Oom.Miss true q348) (q3053 : Oom.Miss true q2823) (q3054 : Oom.Miss true q2825) (q3055 : Oom.Miss true q2896) (q3056 : Oom.Miss true q2829) (q3057 : Oom.Miss true q2897) (q3058 : Oom.Miss true q2833)
     (q3059 : Oom.Miss true q2899) (q3060 : Oom.Miss true q2901) (q3061 : Oom.Miss true q3021) => have q3070 := (fun (q3063 : Oom.Holds false q555) => have q3068 := (Oom.fuse_pos _ _ _ _ _ _ q3067 rfl rfl rfl true _ q3061 q3063 :);
     (q3050 q3052 q3053 q3054 q3055 q3056 q3057 q3058 q3059 q3060 q3068 :) :); (Oom.pivot _ _ (fun (q3062 : Oom.Miss false q555) => q3049 q3062) q3070 :)
   let q3075 := Oom.dot (Int.ofNat 1) q579 q2110
   let q3076 := Oom.dot (Int.ofNat 15) Oom.dotU q3075
   let q3077 := Oom.dot (Int.ofNat 1) q579 q2834
   let q3078 := Oom.dot (Int.ofNat 16) Oom.dotU q3077
   let q3079 := Oom.dot (Int.negSucc 0) q2109 q322
   let q3080 := Oom.dot (Int.ofNat 1) q579 q3079
   let q3081 := Oom.dot (Int.ofNat 10) Oom.dotU q3080
   let q3082 := Oom.dot (Int.ofNat 1) q579 q2836
   let q3083 := Oom.dot (Int.ofNat 1) q579 (Oom.dot (Int.negSucc 0) q2109 q34)
   let q3084 := Oom.dot (Int.ofNat 9) Oom.dotU q3083
   have q3097 := Oom.fuse_left _ _ _ _ _ _ q273 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3098 := Oom.fuse_cancel _ _ _ _ _ _ q3097 q579 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3099 := Oom.fuse_both _ _ _ _ _ _ q3098 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q3101 := Oom.fuse_left _ _ _ _ _ _ q291 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3102 := Oom.fuse_cancel _ _ _ _ _ _ q3101 q579 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3103 := Oom.fuse_both _ _ _ _ _ _ q3102 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q3105 := Oom.fuse_left _ _ _ _ _ _ q608 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3106 := Oom.fuse_cancel _ _ _ _ _ _ q3105 q579 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3107 := Oom.fuse_both _ _ _ _ _ _ q3106 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 10) rfl
   have q3109 := Oom.fuse_left _ _ _ _ _ _ q430 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3110 := Oom.fuse_cancel _ _ _ _ _ _ q3109 q579 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3111 := Oom.fuse_both _ _ _ _ _ _ q3110 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q3113 := Oom.fuse_left _ _ _ _ _ _ q302 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3114 := Oom.fuse_cancel _ _ _ _ _ _ q3113 q579 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3115 := Oom.fuse_both _ _ _ _ _ _ q3114 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q3120 := fun (q3073 : Oom.Miss false q580 → False) (q3074 : Oom.Miss true q348 → Oom.Miss true q2823 → Oom.Miss true q3076 → Oom.Miss true q3078 → Oom.Miss true q3081 → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q3082) → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q2901 → Oom.Miss true q3051 → False) (q3085 : Oom.Miss true q348) (q3086 : Oom.Miss true q2823) (q3087 : Oom.Miss true q2825)
     (q3088 : Oom.Miss true q2896) (q3089 : Oom.Miss true q2829) (q3090 : Oom.Miss true q2897) (q3091 : Oom.Miss true q2833) (q3092 : Oom.Miss true q2899) (q3093 : Oom.Miss true q2901) (q3094 : Oom.Miss true q3051) => have q3118 := (fun
     (q3096 : Oom.Holds false q580) => have q3100 := (Oom.fuse_pos _ _ _ _ _ _ q3099 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3087 q3096 :); have q3104 := (Oom.fuse_pos _ _ _ _ _ _ q3103 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3088 q3096 :); have q3108 := (Oom.fuse_pos _ _ _ _ _ _ q3107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3089 q3096 :);
     have q3112 := (Oom.fuse_pos _ _ _ _ _ _ q3111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3090 q3096 :); have q3116 := (Oom.fuse_pos _ _ _ _ _ _ q3115 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q3091 q3096 :); (q3074 q3085 q3086 q3100 q3104 q3108 q3112 q3116 q3092 q3093 q3094 :) :); (Oom.pivot _ _ (fun (q3095 : Oom.Miss false q580) => q3073 q3095) q3118 :)
   let q3123 := Oom.dot (Int.ofNat 8) Oom.dotU q3075
   let q3124 := Oom.dot (Int.ofNat 11) Oom.dotU q3077
   let q3125 := Oom.dot (Int.ofNat 11) Oom.dotU q3082
   let q3126 := Oom.dot (Int.ofNat 1) (Oom.L 1024) q3077
   let q3127 := Oom.dot (Int.ofNat 6) Oom.dotU q3126
   let q3128 := Oom.dot (Int.ofNat 1) (Oom.L 1024) q3075
   let q3129 := Oom.dot (Int.ofNat 5) Oom.dotU q3128
   let q3130 := Oom.dot (Int.ofNat 1) (Oom.L 1024) q3082
   have q3147 := Oom.fuse_left _ _ _ _ _ _ q2918 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3148 := Oom.fuse_cancel _ _ _ _ _ _ q3147 (Oom.L 1024) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3149 := Oom.fuse_both _ _ _ _ _ _ q3148 Oom.dotU (Int.ofNat 6) (Int.ofNat 10) (Int.ofNat 16) rfl
   have q3151 := Oom.fuse_left _ _ _ _ _ _ q3064 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3152 := Oom.fuse_cancel _ _ _ _ _ _ q3151 (Oom.L 1024) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3153 := Oom.fuse_both _ _ _ _ _ _ q3152 Oom.dotU (Int.ofNat 5) (Int.ofNat 10) (Int.ofNat 15) rfl
   have q3155 := Oom.fuse_left _ _ _ _ _ _ q2922 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3156 := Oom.fuse_cancel _ _ _ _ _ _ q3155 (Oom.L 1024) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3157 := Oom.fuse_both _ _ _ _ _ _ q3156 Oom.dotU (Int.ofNat 7) (Int.ofNat 10) (Int.ofNat 17) rfl
   have q3161 := fun (q3121 : Oom.Miss false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ)) → False)
     (q3122 : Oom.Miss true q348 → Oom.Miss true q2823 → Oom.Miss true q3123 → Oom.Miss true q3124 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q2901 → Oom.Miss true q3051 → Oom.Miss true q3127 → Oom.Miss true q3129 → Oom.Miss true
     (Oom.dot (Int.ofNat 7) Oom.dotU q3130) → False) (q3131 : Oom.Miss true q348) (q3132 : Oom.Miss true q2823) (q3133 : Oom.Miss true q3076) (q3134 : Oom.Miss true q3078) (q3135 : Oom.Miss true q3081) (q3136 : Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q3082)) (q3137 : Oom.Miss true q3084) (q3138 : Oom.Miss true q2899) (q3139 : Oom.Miss true q2901) (q3140 : Oom.Miss true q3051) => have q3142 := (fun (q3141 : Oom.Miss false (Oom.dot (Int.ofNat 10) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ))) => q3121 q3141 :); have q3144 := (Oom.weaken true true (Int.ofNat 8) (Int.ofNat 15) q3075 rfl q3133 :); have q3145 := (Oom.weaken true true (Int.ofNat 11)
     (Int.ofNat 16) q3077 rfl q3134 :); have q3146 := (Oom.weaken true true (Int.ofNat 11) (Int.ofNat 17) q3082 rfl q3136 :); have q3160 := (fun (q3143 : Oom.Holds false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1024) Oom.dotZ))) => have q3150 := (Oom.fuse_pos _ _ _ _ _ _ q3149 rfl rfl rfl true _ q3134 q3143 :); have q3154 := (Oom.fuse_pos _ _ _ _ _ _ q3153 rfl rfl rfl true _ q3133 q3143 :);
     have q3158 := (Oom.fuse_pos _ _ _ _ _ _ q3157 rfl rfl rfl true _ q3136 q3143 :); (q3122 q3131 q3132 q3144 q3145 q3135 q3146 q3137 q3138 q3139 q3140 q3150 q3154 q3158 :) :); (Oom.pivot _ _ q3142 q3160 :)
   let q3164 := Oom.dot (Int.ofNat 4) Oom.dotU q3126
   let q3165 := Oom.dot (Int.ofNat 3) Oom.dotU q3128
   let q3166 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2) q3126)
   let q3167 := Oom.dot (Int.ofNat 1) (Oom.L 2) q3130
   let q3168 := Oom.dot (Int.ofNat 1) (Oom.L 2) q3128
   let q3169 := Oom.dot (Int.ofNat 4) Oom.dotU q3168
   have q3188 := Oom.fuse_left _ _ _ _ _ _ q3147 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3189 := Oom.fuse_cancel _ _ _ _ _ _ q3188 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3190 := Oom.fuse_both _ _ _ _ _ _ q3189 Oom.dotU (Int.ofNat 5) (Int.ofNat 1) (Int.ofNat 6) rfl
   have q3192 := Oom.fuse_left _ _ _ _ _ _ q3155 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3193 := Oom.fuse_cancel _ _ _ _ _ _ q3192 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3194 := Oom.fuse_both _ _ _ _ _ _ q3193 Oom.dotU (Int.ofNat 6) (Int.ofNat 1) (Int.ofNat 7) rfl
   have q3196 := Oom.fuse_left _ _ _ _ _ _ q3151 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3197 := Oom.fuse_cancel _ _ _ _ _ _ q3196 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3198 := Oom.fuse_both _ _ _ _ _ _ q3197 Oom.dotU (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 5) rfl
   have q3202 := fun (q3162 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) → False)
     (q3163 : Oom.Miss true q348 → Oom.Miss true q2823 → Oom.Miss true q3123 → Oom.Miss true q3124 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q2901 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3165 → Oom.Miss true q3166 → Oom.Miss true
     (Oom.dot (Int.ofNat 6) Oom.dotU q3167) → Oom.Miss true q3169 → False) (q3170 : Oom.Miss true q348) (q3171 : Oom.Miss true q2823) (q3172 : Oom.Miss true q3123) (q3173 : Oom.Miss true q3124) (q3174 : Oom.Miss true q3081)
     (q3175 : Oom.Miss true q3125) (q3176 : Oom.Miss true q3084) (q3177 : Oom.Miss true q2899) (q3178 : Oom.Miss true q2901) (q3179 : Oom.Miss true q3051) (q3180 : Oom.Miss true q3127) (q3181 : Oom.Miss true q3129) (q3182 : Oom.Miss true
     (Oom.dot (Int.ofNat 7) Oom.dotU q3130)) => have q3184 := (fun (q3183 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) => q3162 q3183 :); have q3186 := (Oom.weaken true true (Int.ofNat 4)
     (Int.ofNat 6) q3126 rfl q3180 :); have q3187 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 5) q3128 rfl q3181 :); have q3201 := (fun (q3185 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 2) Oom.dotZ))) => have q3191 := (Oom.fuse_pos _ _ _ _ _ _ q3190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3180 q3185 :);
     have q3195 := (Oom.fuse_pos _ _ _ _ _ _ q3194 rfl rfl rfl true _ q3182 q3185 :); have q3199 := (Oom.fuse_pos _ _ _ _ _ _ q3198 rfl rfl rfl true _ q3181 q3185 :);
     (q3163 q3170 q3171 q3172 q3173 q3174 q3175 q3176 q3177 q3178 q3179 q3186 q3187 q3191 q3195 q3199 :) :); (Oom.pivot _ _ q3184 q3201 :)
   let q3205 := Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) q2110
   let q3206 := Oom.dot (Int.ofNat 1) q716 q3205
   let q3207 := Oom.dot (Int.ofNat 3) Oom.dotU q3206
   let q3208 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q716 q3168)
   have q3228 := Oom.fuse_left _ _ _ _ _ _ q1671 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3229 := Oom.fuse_left _ _ _ _ _ _ q3228 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3230 := Oom.fuse_cancel _ _ _ _ _ _ q3229 q716 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3231 := Oom.fuse_both _ _ _ _ _ _ q3230 Oom.dotU (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 4) rfl
   have q3233 := Oom.fuse_left _ _ _ _ _ _ q3228 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3234 := Oom.fuse_left _ _ _ _ _ _ q3233 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3235 := Oom.fuse_left _ _ _ _ _ _ q3234 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3236 := Oom.fuse_cancel _ _ _ _ _ _ q3235 q716 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3237 := Oom.fuse_both _ _ _ _ _ _ q3236 Oom.dotU (Int.ofNat 5) (Int.ofNat 1) (Int.ofNat 6) rfl
   have q3241 := fun (q3203 : Oom.Miss false q717 → Oom.Miss false q719 → False)
     (q3204 : Oom.Miss true q2823 → Oom.Miss true q3123 → Oom.Miss true q3124 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q3207 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3165 → Oom.Miss true q3166 → Oom.Miss true q3208 → Oom.Miss true q3169 → False)
     (q3209 : Oom.Miss true q348) (q3210 : Oom.Miss true q2823) (q3211 : Oom.Miss true q3123) (q3212 : Oom.Miss true q3124) (q3213 : Oom.Miss true q3081) (q3214 : Oom.Miss true q3125) (q3215 : Oom.Miss true q3084)
     (q3216 : Oom.Miss true q2899) (q3217 : Oom.Miss true q2901) (q3218 : Oom.Miss true q3051) (q3219 : Oom.Miss true q3164) (q3220 : Oom.Miss true q3165) (q3221 : Oom.Miss true q3166) (q3222 : Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU q3167)) (q3223 : Oom.Miss true q3169) => have q3226 := (fun (q3224 : Oom.Miss false q719) => have q3225 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) q717 q719 q348
     (@Oom.fuse_both _ _ _ _ q718 q347 (@Oom.fuse_cancel _ _ _ q322 q238 q347 (@Oom.fuse_left _ _ _ _ q238 q241 q1681 q315 _ _ (@Eq.refl ℤ (Int.ofNat 1))) q716 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) rfl rfl rfl false false q3209 q3224 :); (q3203 q3225 q3224 :) :); have q3240 := (fun (q3227 : Oom.Holds false q719) => have q3232 := (Oom.fuse_pos _ _ _ _ _ _ q3231 rfl rfl rfl true _ q3217 q3227 :);
     have q3238 := (Oom.fuse_pos _ _ _ _ _ _ q3237 rfl rfl rfl true _ q3222 q3227 :); (q3204 q3210 q3211 q3212 q3213 q3214 q3215 q3216 q3232 q3218 q3219 q3220 q3221 q3238 q3223 :) :); (Oom.pivot _ _ q3226 q3240 :)
   let q3244 := Oom.dot (Int.ofNat 1) q761 q3205
   let q3245 := Oom.dot (Int.ofNat 3) Oom.dotU q3244
   have q3262 := Oom.fuse_left _ _ _ _ _ _ q3064 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3263 := Oom.fuse_right _ _ _ _ _ _ q3262 q716 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3264 := Oom.fuse_cancel _ _ _ _ _ _ q3263 q761 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3265 := Oom.fuse_both _ _ _ _ _ _ q3264 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q3270 := fun (q3242 : Oom.Miss false q763 → False)
     (q3243 : Oom.Miss true q2823 → Oom.Miss true q3123 → Oom.Miss true q3124 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3165 → Oom.Miss true q3166 → Oom.Miss true q3208 → Oom.Miss true q3169 → False)
     (q3246 : Oom.Miss true q2823) (q3247 : Oom.Miss true q3123) (q3248 : Oom.Miss true q3124) (q3249 : Oom.Miss true q3081) (q3250 : Oom.Miss true q3125) (q3251 : Oom.Miss true q3084) (q3252 : Oom.Miss true q2899)
     (q3253 : Oom.Miss true q3207) (q3254 : Oom.Miss true q3051) (q3255 : Oom.Miss true q3164) (q3256 : Oom.Miss true q3165) (q3257 : Oom.Miss true q3166) (q3258 : Oom.Miss true q3208) (q3259 : Oom.Miss true q3169) => have q3268 := (fun
     (q3261 : Oom.Holds false q763) => have q3266 := (Oom.fuse_pos _ _ _ _ _ _ q3265 rfl rfl rfl true _ q3253 q3261 :); (q3243 q3246 q3247 q3248 q3249 q3250 q3251 q3252 q3266 q3254 q3255 q3256 q3257 q3258 q3259 :) :);
     (Oom.pivot _ _ (fun (q3260 : Oom.Miss false q763) => q3242 q3260) q3268 :)
   let q3273 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q794 q3168)
   have q3290 := Oom.fuse_left _ _ _ _ _ _ q3196 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3291 := Oom.fuse_right _ _ _ _ _ _ q3290 q716 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3292 := Oom.fuse_cancel _ _ _ _ _ _ q3291 q794 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3293 := Oom.fuse_both _ _ _ _ _ _ q3292 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q3298 := fun (q3271 : Oom.Miss false q795 → False)
     (q3272 : Oom.Miss true q2823 → Oom.Miss true q3123 → Oom.Miss true q3124 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3165 → Oom.Miss true q3166 → Oom.Miss true q3273 → Oom.Miss true q3169 → False)
     (q3274 : Oom.Miss true q2823) (q3275 : Oom.Miss true q3123) (q3276 : Oom.Miss true q3124) (q3277 : Oom.Miss true q3081) (q3278 : Oom.Miss true q3125) (q3279 : Oom.Miss true q3084) (q3280 : Oom.Miss true q2899)
     (q3281 : Oom.Miss true q3245) (q3282 : Oom.Miss true q3051) (q3283 : Oom.Miss true q3164) (q3284 : Oom.Miss true q3165) (q3285 : Oom.Miss true q3166) (q3286 : Oom.Miss true q3208) (q3287 : Oom.Miss true q3169) => have q3296 := (fun
     (q3289 : Oom.Holds false q795) => have q3294 := (Oom.fuse_pos _ _ _ _ _ _ q3293 rfl rfl rfl true _ q3286 q3289 :); (q3272 q3274 q3275 q3276 q3277 q3278 q3279 q3280 q3281 q3282 q3283 q3284 q3285 q3294 q3287 :) :);
     (Oom.pivot _ _ (fun (q3288 : Oom.Miss false q795) => q3271 q3288) q3296 :)
   let q3301 := Oom.dot (Int.ofNat 3) Oom.dotU q3075
   let q3302 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) q3075
   let q3303 := Oom.dot (Int.ofNat 9) Oom.dotU q3302
   let q3304 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) q3168)
   have q3325 := fun (q3299 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ)) → False)
     (q3300 : Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3124 → Oom.Miss true q3303 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3165 → Oom.Miss true q3166 → Oom.Miss true q3273 → Oom.Miss true q3304 → False)
     (q3305 : Oom.Miss true q2823) (q3306 : Oom.Miss true q3123) (q3307 : Oom.Miss true q3124) (q3308 : Oom.Miss true q3081) (q3309 : Oom.Miss true q3125) (q3310 : Oom.Miss true q3084) (q3311 : Oom.Miss true q2899)
     (q3312 : Oom.Miss true q3245) (q3313 : Oom.Miss true q3051) (q3314 : Oom.Miss true q3164) (q3315 : Oom.Miss true q3165) (q3316 : Oom.Miss true q3166) (q3317 : Oom.Miss true q3273) (q3318 : Oom.Miss true q3169) => have q3320 := (fun
     (q3319 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q3299 q3319 :); have q3322 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 8) q3075 rfl q3306 :);
     have q3324 := (fun (q3321 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q3300 q3305 q3322 q3307 (@Oom.fuse_pos _ _ _ q3303 _ q3123 (@Oom.fuse_both _ _ _ q3302 _ q3075
     (@Oom.fuse_cancel _ _ _ q3075 _ q3075 q3151 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3306 q3321) q3308 q3309 q3310 q3311 q3312 q3313 q3314 q3315 q3316 q3317
     (@Oom.fuse_pos _ _ _ q3304 _ q3169 (@Oom.fuse_both _ _ _ _ _ q3168 (@Oom.fuse_cancel _ _ _ q3168 _ q3168 q3290 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q3318 q3321) :); (Oom.pivot _ _ q3320 q3324 :)
   let q3327 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q874 q3168)
   have q3348 := Oom.fuse_right _ _ _ _ _ _ q3043 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3349 := Oom.fuse_right _ _ _ _ _ _ q3348 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3350 := Oom.fuse_right _ _ _ _ _ _ q3349 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3351 := Oom.fuse_left _ _ _ _ _ _ q3350 q794 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3352 := Oom.fuse_cancel _ _ _ _ _ _ q3351 q874 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3353 := Oom.fuse_both _ _ _ _ _ _ q3352 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) rfl
   have q3355 := Oom.fuse_left _ _ _ _ _ _ q3350 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3356 := Oom.fuse_cancel _ _ _ _ _ _ q3355 q874 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3357 := Oom.fuse_both _ _ _ _ _ _ q3356 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q3360 := fun (q3326 : Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3124 → Oom.Miss true q3303 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3165 → Oom.Miss true q3327 → Oom.Miss true q3166 → False)
     (q3328 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q874 (Oom.dot (Int.ofNat 1) q794 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q874 (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ))) → False) (q3329 : Oom.Miss true q2823) (q3330 : Oom.Miss true q3301) (q3331 : Oom.Miss true q3124) (q3332 : Oom.Miss true q3303) (q3333 : Oom.Miss true q3081) (q3334 : Oom.Miss true q3125)
     (q3335 : Oom.Miss true q3084) (q3336 : Oom.Miss true q2899) (q3337 : Oom.Miss true q3245) (q3338 : Oom.Miss true q3051) (q3339 : Oom.Miss true q3164) (q3340 : Oom.Miss true q3165) (q3341 : Oom.Miss true q3166)
     (q3342 : Oom.Miss true q3273) (q3343 : Oom.Miss true q3304) => have q3346 := (fun (q3344 : Oom.Miss true q3327) => q3326 q3329 q3330 q3331 q3332 q3333 q3334 q3335 q3336 q3337 q3338 q3339 q3340 q3344 q3341 :); have q3359 := (fun
     (q3347 : Oom.Holds true q3327) => have q3354 := (Oom.fuse_pos _ _ _ _ _ _ q3353 rfl rfl rfl false _ q3342 q3347 :); have q3358 := (Oom.fuse_pos _ _ _ _ _ _ q3357 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q3343 q3347 :); (q3328 q3354 q3358 :) :); (Oom.pivot _ _ q3346 q3359 :)
   let q3362 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q909 q3168)
   have q3382 := Oom.fuse_left _ _ _ _ _ _ q3350 q874 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3383 := Oom.fuse_cancel _ _ _ _ _ _ q3382 q909 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3384 := Oom.fuse_both _ _ _ _ _ _ q3383 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q3386 := Oom.fuse_right _ _ _ _ _ _ q124 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3387 := Oom.fuse_right _ _ _ _ _ _ q3386 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3388 := Oom.fuse_right _ _ _ _ _ _ q3387 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3389 := Oom.fuse_right _ _ _ _ _ _ q3388 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3390 := Oom.fuse_cancel _ _ _ _ _ _ q3389 q909 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3391 := Oom.fuse_both _ _ _ _ _ _ q3390 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) rfl
   have q3394 := fun (q3361 : Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3124 → Oom.Miss true q3303 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3362 → Oom.Miss true q3165 → False)
     (q3363 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q909 (Oom.dot (Int.ofNat 1) q874 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q909 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q3364 : Oom.Miss true q2823) (q3365 : Oom.Miss true q3301) (q3366 : Oom.Miss true q3124) (q3367 : Oom.Miss true q3303) (q3368 : Oom.Miss true q3081) (q3369 : Oom.Miss true q3125)
     (q3370 : Oom.Miss true q3084) (q3371 : Oom.Miss true q2899) (q3372 : Oom.Miss true q3245) (q3373 : Oom.Miss true q3051) (q3374 : Oom.Miss true q3164) (q3375 : Oom.Miss true q3165) (q3376 : Oom.Miss true q3327)
     (q3377 : Oom.Miss true q3166) => have q3380 := (fun (q3378 : Oom.Miss true q3362) => q3361 q3364 q3365 q3366 q3367 q3368 q3369 q3370 q3371 q3372 q3373 q3374 q3378 q3375 :); have q3393 := (fun (q3381 : Oom.Holds true q3362) =>
     have q3385 := (Oom.fuse_pos _ _ _ _ _ _ q3384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3376 q3381 :); have q3392 := (Oom.fuse_pos _ _ _ _ _ _ q3391 rfl rfl rfl false _ q3377 q3381 :);
     (q3363 q3385 q3392 :) :); (Oom.pivot _ _ q3380 q3393 :)
   let q3397 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q942 q3168)
   have q3413 := Oom.fuse_right _ _ _ _ _ _ q3290 q909 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3414 := Oom.fuse_cancel _ _ _ _ _ _ q3413 q942 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3415 := Oom.fuse_both _ _ _ _ _ _ q3414 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q3420 := fun (q3395 : Oom.Miss false q943 → False)
     (q3396 : Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3124 → Oom.Miss true q3303 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3397 → Oom.Miss true q3165 → False)
     (q3398 : Oom.Miss true q2823) (q3399 : Oom.Miss true q3301) (q3400 : Oom.Miss true q3124) (q3401 : Oom.Miss true q3303) (q3402 : Oom.Miss true q3081) (q3403 : Oom.Miss true q3125) (q3404 : Oom.Miss true q3084)
     (q3405 : Oom.Miss true q2899) (q3406 : Oom.Miss true q3245) (q3407 : Oom.Miss true q3051) (q3408 : Oom.Miss true q3164) (q3409 : Oom.Miss true q3362) (q3410 : Oom.Miss true q3165) => have q3418 := (fun (q3412 : Oom.Holds false q943) =>
     have q3416 := (Oom.fuse_pos _ _ _ _ _ _ q3415 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3409 q3412 :); (q3396 q3398 q3399 q3400 q3401 q3402 q3403 q3404 q3405 q3406 q3407 q3408 q3416 q3410 :) :);
     (Oom.pivot _ _ (fun (q3411 : Oom.Miss false q943) => q3395 q3411) q3418 :)
   let q3422 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q980 q3128)
   have q3441 := Oom.fuse_left _ _ _ _ _ _ q3349 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3442 := Oom.fuse_left _ _ _ _ _ _ q3441 q942 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3443 := Oom.fuse_cancel _ _ _ _ _ _ q3442 q980 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3444 := Oom.fuse_both _ _ _ _ _ _ q3443 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q3448 := fun (q3421 : Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3124 → Oom.Miss true q3303 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3422 → False)
     (q3423 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q980 (Oom.dot (Int.ofNat 1) q942 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q980 Oom.dotZ)) → False) (q3424 : Oom.Miss true q2823) (q3425 : Oom.Miss true q3301) (q3426 : Oom.Miss true q3124) (q3427 : Oom.Miss true q3303) (q3428 : Oom.Miss true q3081) (q3429 : Oom.Miss true q3125)
     (q3430 : Oom.Miss true q3084) (q3431 : Oom.Miss true q2899) (q3432 : Oom.Miss true q3245) (q3433 : Oom.Miss true q3051) (q3434 : Oom.Miss true q3164) (q3435 : Oom.Miss true q3397) (q3436 : Oom.Miss true q3165) => have q3439 := (fun
     (q3437 : Oom.Miss true q3422) => q3421 q3424 q3425 q3426 q3427 q3428 q3429 q3430 q3431 q3432 q3433 q3434 q3437 :); have q3447 := (fun (q3440 : Oom.Holds true q3422) =>
     have q3445 := (Oom.fuse_pos _ _ _ _ _ _ q3444 rfl rfl rfl false _ q3435 q3440 :); (q3423 q3445 (@Oom.fuse_pos _ _ _ _ q3422 q3165 (@Oom.fuse_both _ _ _ _ _ q3128 (@Oom.fuse_cancel _ _ _ _ q3128 q3128 q3349 q980 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3436 q3440) :) :); (Oom.pivot _ _ q3439 q3447 :)
   let q3450 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1008 q3128)
   have q3468 := Oom.fuse_left _ _ _ _ _ _ q3349 q980 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3469 := Oom.fuse_cancel _ _ _ _ _ _ q3468 q1008 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3470 := Oom.fuse_both _ _ _ _ _ _ q3469 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q3474 := fun (q3449 : Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3124 → Oom.Miss true q3303 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3450 → False)
     (q3451 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 (Oom.dot
     (Int.ofNat 1) q980 Oom.dotZ))) → False) (q3452 : Oom.Miss true q2823) (q3453 : Oom.Miss true q3301) (q3454 : Oom.Miss true q3124) (q3455 : Oom.Miss true q3303) (q3456 : Oom.Miss true q3081) (q3457 : Oom.Miss true q3125)
     (q3458 : Oom.Miss true q3084) (q3459 : Oom.Miss true q2899) (q3460 : Oom.Miss true q3245) (q3461 : Oom.Miss true q3051) (q3462 : Oom.Miss true q3164) (q3463 : Oom.Miss true q3422) => have q3466 := (fun (q3464 : Oom.Miss true q3450) =>
     q3449 q3452 q3453 q3454 q3455 q3456 q3457 q3458 q3459 q3460 q3461 q3464 :); have q3473 := (fun (q3467 : Oom.Holds true q3450) => have q3471 := (Oom.fuse_pos _ _ _ _ _ _ q3470 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q3463 q3467 :); (q3451 (@Oom.fuse_pos _ _ _ _ q3450 q3164 (@Oom.fuse_both _ _ _ _ _ q3126 (@Oom.fuse_cancel _ _ _ _ q3128 q3126 q3388 q1008 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3462 q3467) q3471 :) :); (Oom.pivot _ _ q3466 q3473 :)
   let q3476 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1034 q3075)
   have q3493 := Oom.fuse_left _ _ _ _ _ _ q3348 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3494 := Oom.fuse_left _ _ _ _ _ _ q3493 q1008 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3495 := Oom.fuse_cancel _ _ _ _ _ _ q3494 q1034 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3496 := Oom.fuse_both _ _ _ _ _ _ q3495 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3499 := Oom.fuse_cancel _ _ _ _ _ _ q3348 q1034 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3500 := Oom.fuse_both _ _ _ _ _ _ q3499 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) rfl
   have q3503 := fun (q3475 : Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3124 → Oom.Miss true q3303 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3476 → False)
     (q3477 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1034 (Oom.dot (Int.ofNat 1) q1008 (Oom.dot (Int.ofNat 1) (Oom.L 1024) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1034 Oom.dotZ)) → False) (q3478 : Oom.Miss true q2823) (q3479 : Oom.Miss true q3301) (q3480 : Oom.Miss true q3124) (q3481 : Oom.Miss true q3303) (q3482 : Oom.Miss true q3081) (q3483 : Oom.Miss true q3125)
     (q3484 : Oom.Miss true q3084) (q3485 : Oom.Miss true q2899) (q3486 : Oom.Miss true q3245) (q3487 : Oom.Miss true q3051) (q3488 : Oom.Miss true q3450) => have q3491 := (fun (q3489 : Oom.Miss true q3476) =>
     q3475 q3478 q3479 q3480 q3481 q3482 q3483 q3484 q3485 q3486 q3487 q3489 :); have q3498 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 3) q3075 rfl q3479 :); have q3502 := (fun (q3492 : Oom.Holds true q3476) =>
     have q3497 := (Oom.fuse_pos _ _ _ _ _ _ q3496 rfl rfl rfl false _ q3488 q3492 :); have q3501 := (Oom.fuse_pos _ _ _ _ _ _ q3500 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3498 q3492 :);
     (q3477 q3497 q3501 :) :); (Oom.pivot _ _ q3491 q3502 :)
   let q3505 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1064 q2110)
   have q3522 := Oom.fuse_left _ _ _ _ _ _ q3043 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3523 := Oom.fuse_left _ _ _ _ _ _ q3522 q1034 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3524 := Oom.fuse_cancel _ _ _ _ _ _ q3523 q1064 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3525 := Oom.fuse_both _ _ _ _ _ _ q3524 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3528 := Oom.fuse_cancel _ _ _ _ _ _ q3043 q1064 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3529 := Oom.fuse_both _ _ _ _ _ _ q3528 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) rfl
   have q3532 := fun (q3504 : Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3124 → Oom.Miss true q3303 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3505 → False)
     (q3506 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1064 q1035)) → Oom.Miss false q1068 → False) (q3507 : Oom.Miss true q2823) (q3508 : Oom.Miss true q3301) (q3509 : Oom.Miss true q3124)
     (q3510 : Oom.Miss true q3303) (q3511 : Oom.Miss true q3081) (q3512 : Oom.Miss true q3125) (q3513 : Oom.Miss true q3084) (q3514 : Oom.Miss true q2899) (q3515 : Oom.Miss true q3245) (q3516 : Oom.Miss true q3051)
     (q3517 : Oom.Miss true q3476) => have q3520 := (fun (q3518 : Oom.Miss true q3505) => q3504 q3507 q3508 q3509 q3510 q3511 q3512 q3513 q3514 q3515 q3516 q3518 :); have q3527 := (Oom.weaken true true (Int.ofNat 2)
     (Int.ofNat 3) q2110 rfl q3507 :); have q3531 := (fun (q3521 : Oom.Holds true q3505) => have q3526 := (Oom.fuse_pos _ _ _ _ _ _ q3525 rfl rfl rfl false _ q3517 q3521 :); have q3530 := (Oom.fuse_pos _ _ _ _ _ _ q3529 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3527 q3521 :); (q3506 q3526 q3530 :) :); (Oom.pivot _ _ q3520 q3531 :)
   let q3534 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1093 q2110)
   have q3551 := Oom.fuse_left _ _ _ _ _ _ q3043 q554 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3552 := Oom.fuse_cancel _ _ _ _ _ _ q3551 q1093 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3553 := Oom.fuse_both _ _ _ _ _ _ q3552 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3555 := Oom.fuse_left _ _ _ _ _ _ q3043 q1064 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3556 := Oom.fuse_cancel _ _ _ _ _ _ q3555 q1093 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3557 := Oom.fuse_both _ _ _ _ _ _ q3556 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3560 := fun (q3533 : Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3124 → Oom.Miss true q3303 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q3534 → Oom.Miss true q2899 → Oom.Miss true q3245 → False)
     (q3535 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1093 q557)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1093 q1065)) → False) (q3536 : Oom.Miss true q2823)
     (q3537 : Oom.Miss true q3301) (q3538 : Oom.Miss true q3124) (q3539 : Oom.Miss true q3303) (q3540 : Oom.Miss true q3081) (q3541 : Oom.Miss true q3125) (q3542 : Oom.Miss true q3084) (q3543 : Oom.Miss true q2899)
     (q3544 : Oom.Miss true q3245) (q3545 : Oom.Miss true q3051) (q3546 : Oom.Miss true q3505) => have q3549 := (fun (q3547 : Oom.Miss true q3534) => q3533 q3536 q3537 q3538 q3539 q3540 q3541 q3542 q3547 q3543 q3544 :); have q3559 := (fun
     (q3550 : Oom.Holds true q3534) => have q3554 := (Oom.fuse_pos _ _ _ _ _ _ q3553 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3545 q3550 :); have q3558 := (Oom.fuse_pos _ _ _ _ _ _ q3557 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3546 q3550 :); (q3535 q3554 q3558 :) :); (Oom.pivot _ _ q3549 q3559 :)
   let q3562 := Oom.dot (Int.ofNat 1) q1122 q3205
   let q3563 := Oom.dot (Int.ofNat 2) Oom.dotU q3562
   have q3579 := Oom.fuse_right _ _ _ _ _ _ q3386 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3580 := Oom.fuse_cancel _ _ _ _ _ _ q3579 q1122 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3581 := Oom.fuse_both _ _ _ _ _ _ q3580 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
   have q3583 := Oom.fuse_right _ _ _ _ _ _ q3043 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3584 := Oom.fuse_left _ _ _ _ _ _ q3583 q761 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3585 := Oom.fuse_cancel _ _ _ _ _ _ q3584 q1122 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3586 := Oom.fuse_both _ _ _ _ _ _ q3585 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3589 := fun (q3561 : Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3124 → Oom.Miss true q3303 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q3534 → Oom.Miss true q3563 → False)
     (q3564 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 (Oom.dot
     (Int.ofNat 1) q761 Oom.dotZ))) → False) (q3565 : Oom.Miss true q2823) (q3566 : Oom.Miss true q3301) (q3567 : Oom.Miss true q3124) (q3568 : Oom.Miss true q3303) (q3569 : Oom.Miss true q3081) (q3570 : Oom.Miss true q3125)
     (q3571 : Oom.Miss true q3084) (q3572 : Oom.Miss true q3534) (q3573 : Oom.Miss true q2899) (q3574 : Oom.Miss true q3245) => have q3577 := (fun (q3575 : Oom.Miss true q3563) =>
     q3561 q3565 q3566 q3567 q3568 q3569 q3570 q3571 q3572 q3575 :); have q3588 := (fun (q3578 : Oom.Holds true q3563) => have q3582 := (Oom.fuse_pos _ _ _ _ _ _ q3581 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q3573 q3578 :); have q3587 := (Oom.fuse_pos _ _ _ _ _ _ q3586 rfl rfl rfl false _ q3574 q3578 :); (q3564 q3582 q3587 :) :); (Oom.pivot _ _ q3577 q3588 :)
   let q3591 := Oom.dot (Int.ofNat 1) q1151 q2110
   let q3592 := Oom.dot (Int.ofNat 2) Oom.dotU q3591
   have q3607 := Oom.fuse_left _ _ _ _ _ _ q3043 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3608 := Oom.fuse_left _ _ _ _ _ _ q3607 q1122 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3609 := Oom.fuse_cancel _ _ _ _ _ _ q3608 q1151 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3610 := Oom.fuse_both _ _ _ _ _ _ q3609 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q3613 := Oom.fuse_cancel _ _ _ _ _ _ q3043 q1151 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3614 := Oom.fuse_both _ _ _ _ _ _ q3613 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q3617 := fun (q3590 : Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3124 → Oom.Miss true q3303 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q3534 → Oom.Miss true q3592 → False)
     (q3593 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 q1123)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 Oom.dotZ)) → False) (q3594 : Oom.Miss true q2823)
     (q3595 : Oom.Miss true q3301) (q3596 : Oom.Miss true q3124) (q3597 : Oom.Miss true q3303) (q3598 : Oom.Miss true q3081) (q3599 : Oom.Miss true q3125) (q3600 : Oom.Miss true q3084) (q3601 : Oom.Miss true q3534)
     (q3602 : Oom.Miss true q3563) => have q3605 := (fun (q3603 : Oom.Miss true q3592) => q3590 q3594 q3595 q3596 q3597 q3598 q3599 q3600 q3601 q3603 :); have q3612 := (Oom.weaken true true (Int.ofNat 1) (Int.ofNat 3) q2110 rfl q3594 :);
     have q3616 := (fun (q3606 : Oom.Holds true q3592) => have q3611 := (Oom.fuse_pos _ _ _ _ _ _ q3610 rfl rfl rfl false _ q3602 q3606 :); have q3615 := (Oom.fuse_pos _ _ _ _ _ _ q3614 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q3612 q3606 :); (q3593 q3611 q3615 :) :); (Oom.pivot _ _ q3605 q3616 :)
   let q3619 := Oom.dot (Int.ofNat 1) q1178 q2110
   let q3620 := Oom.dot (Int.ofNat 1) Oom.dotU q3619
   have q3635 := Oom.fuse_left _ _ _ _ _ _ q3043 q1093 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3636 := Oom.fuse_cancel _ _ _ _ _ _ q3635 q1178 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3637 := Oom.fuse_both _ _ _ _ _ _ q3636 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3639 := Oom.fuse_left _ _ _ _ _ _ q3043 q1151 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3640 := Oom.fuse_cancel _ _ _ _ _ _ q3639 q1178 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3641 := Oom.fuse_both _ _ _ _ _ _ q3640 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q3644 := fun (q3618 : Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3124 → Oom.Miss true q3303 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → False) (q3621 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1178 q1094)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1178 q1152)) → False) (q3622 : Oom.Miss true q2823) (q3623 : Oom.Miss true q3301)
     (q3624 : Oom.Miss true q3124) (q3625 : Oom.Miss true q3303) (q3626 : Oom.Miss true q3081) (q3627 : Oom.Miss true q3125) (q3628 : Oom.Miss true q3084) (q3629 : Oom.Miss true q3534) (q3630 : Oom.Miss true q3592) => have q3633 := (fun
     (q3631 : Oom.Miss true q3620) => q3618 q3631 q3622 q3623 q3624 q3625 q3626 q3627 q3628 :); have q3643 := (fun (q3634 : Oom.Holds true q3620) => have q3638 := (Oom.fuse_pos _ _ _ _ _ _ q3637 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q3629 q3634 :); have q3642 := (Oom.fuse_pos _ _ _ _ _ _ q3641 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3630 q3634 :); (q3621 q3638 q3642 :) :); (Oom.pivot _ _ q3633 q3643 :)
   let q3647 := Oom.dot (Int.ofNat 1) (Oom.L 16) q3077
   let q3648 := Oom.dot (Int.ofNat 7) Oom.dotU q3647
   let q3649 := Oom.dot (Int.ofNat 1) (Oom.L 16) q3302
   let q3650 := Oom.dot (Int.ofNat 5) Oom.dotU q3649
   let q3651 := Oom.dot (Int.ofNat 1) (Oom.L 16) q3080
   let q3652 := Oom.dot (Int.ofNat 6) Oom.dotU q3651
   let q3653 := Oom.dot (Int.ofNat 1) (Oom.L 16) q3082
   let q3654 := Oom.dot (Int.ofNat 7) Oom.dotU q3653
   let q3655 := Oom.dot (Int.ofNat 1) (Oom.L 16) q3083
   have q3667 := Oom.fuse_left _ _ _ _ _ _ q3151 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3668 := Oom.fuse_cancel _ _ _ _ _ _ q3667 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3669 := Oom.fuse_both _ _ _ _ _ _ q3668 Oom.dotU (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 9) rfl
   have q3671 := Oom.fuse_left _ _ _ _ _ _ q393 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3672 := Oom.fuse_left _ _ _ _ _ _ q3671 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3673 := Oom.fuse_cancel _ _ _ _ _ _ q3672 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3674 := Oom.fuse_both _ _ _ _ _ _ q3673 Oom.dotU (Int.ofNat 6) (Int.ofNat 4) (Int.ofNat 10) rfl
   have q3676 := Oom.fuse_left _ _ _ _ _ _ q212 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3677 := Oom.fuse_left _ _ _ _ _ _ q3676 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3678 := Oom.fuse_cancel _ _ _ _ _ _ q3677 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3679 := Oom.fuse_both _ _ _ _ _ _ q3678 Oom.dotU (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 9) rfl
   have q3683 := fun (q3645 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q3646 : Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3648 → Oom.Miss true q3650 → Oom.Miss true q3652 → Oom.Miss true q3654 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q3655) → False)
     (q3656 : Oom.Miss true q3620) (q3657 : Oom.Miss true q2823) (q3658 : Oom.Miss true q3301) (q3659 : Oom.Miss true q3124) (q3660 : Oom.Miss true q3303) (q3661 : Oom.Miss true q3081) (q3662 : Oom.Miss true q3125)
     (q3663 : Oom.Miss true q3084) => have q3665 := (fun (q3664 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q3645 q3664 :); have q3682 := (fun (q3666 : Oom.Holds false (Oom.dot
     (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => have q3670 := (Oom.fuse_pos _ _ _ _ _ _ q3669 rfl rfl rfl true _ q3660 q3666 :); have q3675 := (Oom.fuse_pos _ _ _ _ _ _ q3674 rfl rfl rfl true _ q3661 q3666 :);
     have q3680 := (Oom.fuse_pos _ _ _ _ _ _ q3679 rfl rfl rfl true _ q3663 q3666 :); (q3646 q3656 q3657 q3658 (@Oom.fuse_pos _ _ _ q3648 _ q3124 (@Oom.fuse_both _ _ _ q3647 _ q3077 (@Oom.fuse_cancel _ _ _ q3077 _ q3077 q3147 _ _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3659 q3666) q3670 q3675 (@Oom.fuse_pos _ _ _ q3654 _ q3125 (@Oom.fuse_both _ _ _ q3653 _ q3082
     (@Oom.fuse_cancel _ _ _ q3082 _ q3082 q3155 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3662 q3666) q3680 :) :); (Oom.pivot _ _ q3665 q3682 :)
   let q3686 := Oom.dot (Int.ofNat 1) (Oom.L 16) q3075
   let q3687 := Oom.dot (Int.ofNat 1) q1243 q3686
   have q3699 := Oom.fuse_left _ _ _ _ _ _ q1258 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3700 := Oom.fuse_left _ _ _ _ _ _ q3699 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3701 := Oom.fuse_left _ _ _ _ _ _ q3700 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3702 := Oom.fuse_cancel _ _ _ _ _ _ q3701 q1243 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3703 := Oom.fuse_both _ _ _ _ _ _ q3702 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
   have q3707 := fun (q3684 : Oom.Miss false q1244 → False) (q3685 : Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3648 → Oom.Miss true q3650 → Oom.Miss true q3652 → Oom.Miss true q3654 → Oom.Miss true
     (Oom.dot (Int.ofNat 5) Oom.dotU q3687) → False) (q3688 : Oom.Miss true q3620) (q3689 : Oom.Miss true q2823) (q3690 : Oom.Miss true q3301) (q3691 : Oom.Miss true q3648) (q3692 : Oom.Miss true q3650) (q3693 : Oom.Miss true q3652)
     (q3694 : Oom.Miss true q3654) (q3695 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q3655)) => have q3697 := (fun (q3696 : Oom.Miss false q1244) => q3684 q3696 :); have q3706 := (fun (q3698 : Oom.Holds false q1244) =>
     have q3704 := (Oom.fuse_pos _ _ _ _ _ _ q3703 rfl rfl rfl true _ q3695 q3698 :); (q3685 q3688 q3689 q3690 q3691 q3692 q3693 q3694 q3704 :) :); (Oom.pivot _ _ q3697 q3706 :)
   let q3709 := Oom.dot (Int.ofNat 1) q1280 q3686
   let q3710 := Oom.dot (Int.ofNat 4) Oom.dotU q3709
   have q3724 := Oom.fuse_right _ _ _ _ _ _ q3348 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3725 := Oom.fuse_left _ _ _ _ _ _ q3724 q1243 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3726 := Oom.fuse_cancel _ _ _ _ _ _ q3725 q1280 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3727 := Oom.fuse_both _ _ _ _ _ _ q3726 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q3730 := Oom.fuse_right _ _ _ _ _ _ q3387 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3731 := Oom.fuse_cancel _ _ _ _ _ _ q3730 q1280 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3732 := Oom.fuse_both _ _ _ _ _ _ q3731 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) rfl
   have q3735 := fun (q3708 : Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3648 → Oom.Miss true q3650 → Oom.Miss true q3652 → Oom.Miss true q3654 → Oom.Miss true q3710 → False) (q3711 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1280 (Oom.dot (Int.ofNat 1) q1243 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1280 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q3712 : Oom.Miss true q3620) (q3713 : Oom.Miss true q2823) (q3714 : Oom.Miss true q3301) (q3715 : Oom.Miss true q3648) (q3716 : Oom.Miss true q3650) (q3717 : Oom.Miss true q3652)
     (q3718 : Oom.Miss true q3654) (q3719 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q3687)) => have q3722 := (fun (q3720 : Oom.Miss true q3710) => q3708 q3712 q3713 q3714 q3715 q3716 q3717 q3718 q3720 :);
     have q3729 := (Oom.weaken true true (Int.ofNat 5) (Int.ofNat 7) q3647 rfl q3715 :); have q3734 := (fun (q3723 : Oom.Holds true q3710) => have q3728 := (Oom.fuse_pos _ _ _ _ _ _ q3727 rfl rfl rfl false _ q3719 q3723 :);
     have q3733 := (Oom.fuse_pos _ _ _ _ _ _ q3732 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3729 q3723 :); (q3711 q3728 q3733 :) :); (Oom.pivot _ _ q3722 q3734 :)
   let q3738 := Oom.dot (Int.ofNat 1) q1307 q3686
   have q3750 := Oom.fuse_left _ _ _ _ _ _ q3151 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3751 := Oom.fuse_right _ _ _ _ _ _ q3750 q1280 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3752 := Oom.fuse_cancel _ _ _ _ _ _ q3751 q1307 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3753 := Oom.fuse_both _ _ _ _ _ _ q3752 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q3757 := fun (q3736 : Oom.Miss false q1308 → False) (q3737 : Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3648 → Oom.Miss true q3650 → Oom.Miss true q3652 → Oom.Miss true q3654 → Oom.Miss true
     (Oom.dot (Int.ofNat 4) Oom.dotU q3738) → False) (q3739 : Oom.Miss true q3620) (q3740 : Oom.Miss true q2823) (q3741 : Oom.Miss true q3301) (q3742 : Oom.Miss true q3648) (q3743 : Oom.Miss true q3650) (q3744 : Oom.Miss true q3652)
     (q3745 : Oom.Miss true q3654) (q3746 : Oom.Miss true q3710) => have q3748 := (fun (q3747 : Oom.Miss false q1308) => q3736 q3747 :); have q3756 := (fun (q3749 : Oom.Holds false q1308) =>
     have q3754 := (Oom.fuse_pos _ _ _ _ _ _ q3753 rfl rfl rfl true _ q3746 q3749 :); (q3737 q3739 q3740 q3741 q3742 q3743 q3744 q3745 q3754 :) :); (Oom.pivot _ _ q3748 q3756 :)
   let q3759 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1329 q3686)
   have q3773 := Oom.fuse_right _ _ _ _ _ _ q393 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3774 := Oom.fuse_right _ _ _ _ _ _ q3773 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3775 := Oom.fuse_right _ _ _ _ _ _ q3774 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3776 := Oom.fuse_cancel _ _ _ _ _ _ q3775 q1329 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3777 := Oom.fuse_both _ _ _ _ _ _ q3776 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) rfl
   have q3780 := Oom.fuse_left _ _ _ _ _ _ q3724 q1307 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3781 := Oom.fuse_cancel _ _ _ _ _ _ q3780 q1329 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3782 := Oom.fuse_both _ _ _ _ _ _ q3781 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q3785 := fun (q3758 : Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3648 → Oom.Miss true q3650 → Oom.Miss true q3652 → Oom.Miss true q3654 → Oom.Miss true q3759 → False) (q3760 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1329 q322)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1329 (Oom.dot (Int.ofNat 1) q1307 Oom.dotZ))) → False) (q3761 : Oom.Miss true q3620)
     (q3762 : Oom.Miss true q2823) (q3763 : Oom.Miss true q3301) (q3764 : Oom.Miss true q3648) (q3765 : Oom.Miss true q3650) (q3766 : Oom.Miss true q3652) (q3767 : Oom.Miss true q3654) (q3768 : Oom.Miss true (Oom.dot
     (Int.ofNat 4) Oom.dotU q3738)) => have q3771 := (fun (q3769 : Oom.Miss true q3759) => q3758 q3761 q3762 q3763 q3764 q3765 q3766 q3767 q3769 :); have q3778 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 6) q3651 rfl q3766 :);
     have q3784 := (fun (q3772 : Oom.Holds true q3759) => have q3779 := (Oom.fuse_pos _ _ _ _ _ _ q3777 rfl rfl rfl false _ q3778 q3772 :); have q3783 := (Oom.fuse_pos _ _ _ _ _ _ q3782 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q3768 q3772 :); (q3760 q3779 q3783 :) :); (Oom.pivot _ _ q3771 q3784 :)
   let q3788 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1357 q3686)
   have q3800 := Oom.fuse_right _ _ _ _ _ _ q3750 q1329 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3801 := Oom.fuse_cancel _ _ _ _ _ _ q3800 q1357 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3802 := Oom.fuse_both _ _ _ _ _ _ q3801 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3806 := fun (q3786 : Oom.Miss false q1358 → False)
     (q3787 : Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3648 → Oom.Miss true q3650 → Oom.Miss true q3652 → Oom.Miss true q3654 → Oom.Miss true q3788 → False) (q3789 : Oom.Miss true q3620)
     (q3790 : Oom.Miss true q2823) (q3791 : Oom.Miss true q3301) (q3792 : Oom.Miss true q3648) (q3793 : Oom.Miss true q3650) (q3794 : Oom.Miss true q3652) (q3795 : Oom.Miss true q3654) (q3796 : Oom.Miss true q3759) => have q3798 := (fun
     (q3797 : Oom.Miss false q1358) => q3786 q3797 :); have q3805 := (fun (q3799 : Oom.Holds false q1358) => have q3803 := (Oom.fuse_pos _ _ _ _ _ _ q3802 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3796 q3799 :);
     (q3787 q3789 q3790 q3791 q3792 q3793 q3794 q3795 q3803 :) :); (Oom.pivot _ _ q3798 q3805 :)
   let q3808 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1398 q3686)
   have q3822 := Oom.fuse_left _ _ _ _ _ _ q3724 q1357 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3823 := Oom.fuse_cancel _ _ _ _ _ _ q3822 q1398 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3824 := Oom.fuse_both _ _ _ _ _ _ q3823 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3826 := Oom.fuse_left _ _ _ _ _ _ q3348 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3827 := Oom.fuse_right _ _ _ _ _ _ q3826 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3828 := Oom.fuse_cancel _ _ _ _ _ _ q3827 q1398 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3829 := Oom.fuse_both _ _ _ _ _ _ q3828 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3833 := fun (q3807 : Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3648 → Oom.Miss true q3650 → Oom.Miss true q3652 → Oom.Miss true q3654 → Oom.Miss true q3808 → False) (q3809 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1398 (Oom.dot (Int.ofNat 1) q1357 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1398 (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ))) → False) (q3810 : Oom.Miss true q3620) (q3811 : Oom.Miss true q2823) (q3812 : Oom.Miss true q3301) (q3813 : Oom.Miss true q3648) (q3814 : Oom.Miss true q3650) (q3815 : Oom.Miss true q3652)
     (q3816 : Oom.Miss true q3654) (q3817 : Oom.Miss true q3788) => have q3820 := (fun (q3818 : Oom.Miss true q3808) => q3807 q3810 q3811 q3812 q3813 q3814 q3815 q3816 q3818 :); have q3830 := (Oom.weaken true true (Int.ofNat 3)
     (Int.ofNat 5) q3649 rfl q3814 :); have q3832 := (fun (q3821 : Oom.Holds true q3808) => have q3825 := (Oom.fuse_pos _ _ _ _ _ _ q3824 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3817 q3821 :);
     have q3831 := (Oom.fuse_pos _ _ _ _ _ _ q3829 rfl rfl rfl false _ q3830 q3821 :); (q3809 q3825 q3831 :) :); (Oom.pivot _ _ q3820 q3832 :)
   let q3835 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1424 q3686)
   have q3849 := Oom.fuse_left _ _ _ _ _ _ q3724 q1398 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3850 := Oom.fuse_cancel _ _ _ _ _ _ q3849 q1424 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3851 := Oom.fuse_both _ _ _ _ _ _ q3850 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3854 := Oom.fuse_cancel _ _ _ _ _ _ q3730 q1424 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3855 := Oom.fuse_both _ _ _ _ _ _ q3854 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
   have q3858 := fun (q3834 : Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3648 → Oom.Miss true q3650 → Oom.Miss true q3652 → Oom.Miss true q3654 → Oom.Miss true q3835 → False) (q3836 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1424 (Oom.dot (Int.ofNat 1) q1398 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1424 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q3837 : Oom.Miss true q3620) (q3838 : Oom.Miss true q2823) (q3839 : Oom.Miss true q3301) (q3840 : Oom.Miss true q3648) (q3841 : Oom.Miss true q3650) (q3842 : Oom.Miss true q3652)
     (q3843 : Oom.Miss true q3654) (q3844 : Oom.Miss true q3808) => have q3847 := (fun (q3845 : Oom.Miss true q3835) => q3834 q3837 q3838 q3839 q3840 q3841 q3842 q3843 q3845 :); have q3853 := (Oom.weaken true true (Int.ofNat 3)
     (Int.ofNat 7) q3647 rfl q3840 :); have q3857 := (fun (q3848 : Oom.Holds true q3835) => have q3852 := (Oom.fuse_pos _ _ _ _ _ _ q3851 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3844 q3848 :);
     have q3856 := (Oom.fuse_pos _ _ _ _ _ _ q3855 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3853 q3848 :); (q3836 q3852 q3856 :) :); (Oom.pivot _ _ q3847 q3857 :)
   let q3861 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1448 q3686)
   have q3873 := Oom.fuse_right _ _ _ _ _ _ q3750 q1424 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3874 := Oom.fuse_cancel _ _ _ _ _ _ q3873 q1448 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3875 := Oom.fuse_both _ _ _ _ _ _ q3874 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3879 := fun (q3859 : Oom.Miss false q1449 → False)
     (q3860 : Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3648 → Oom.Miss true q3650 → Oom.Miss true q3652 → Oom.Miss true q3654 → Oom.Miss true q3861 → False) (q3862 : Oom.Miss true q3620)
     (q3863 : Oom.Miss true q2823) (q3864 : Oom.Miss true q3301) (q3865 : Oom.Miss true q3648) (q3866 : Oom.Miss true q3650) (q3867 : Oom.Miss true q3652) (q3868 : Oom.Miss true q3654) (q3869 : Oom.Miss true q3835) => have q3871 := (fun
     (q3870 : Oom.Miss false q1449) => q3859 q3870 :); have q3878 := (fun (q3872 : Oom.Holds false q1449) => have q3876 := (Oom.fuse_pos _ _ _ _ _ _ q3875 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3869 q3872 :);
     (q3860 q3862 q3863 q3864 q3865 q3866 q3867 q3868 q3876 :) :); (Oom.pivot _ _ q3871 q3878 :)
   let q3881 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1480 q3075)
   have q3895 := Oom.fuse_left _ _ _ _ _ _ q3348 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3896 := Oom.fuse_left _ _ _ _ _ _ q3895 q1448 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3897 := Oom.fuse_cancel _ _ _ _ _ _ q3896 q1480 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3898 := Oom.fuse_both _ _ _ _ _ _ q3897 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3901 := Oom.fuse_cancel _ _ _ _ _ _ q3348 q1480 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3902 := Oom.fuse_both _ _ _ _ _ _ q3901 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q3905 := fun (q3880 : Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3648 → Oom.Miss true q3650 → Oom.Miss true q3652 → Oom.Miss true q3654 → Oom.Miss true q3881 → False) (q3882 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1480 (Oom.dot (Int.ofNat 1) q1448 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1480 Oom.dotZ)) → False) (q3883 : Oom.Miss true q3620) (q3884 : Oom.Miss true q2823) (q3885 : Oom.Miss true q3301) (q3886 : Oom.Miss true q3648) (q3887 : Oom.Miss true q3650) (q3888 : Oom.Miss true q3652)
     (q3889 : Oom.Miss true q3654) (q3890 : Oom.Miss true q3861) => have q3893 := (fun (q3891 : Oom.Miss true q3881) => q3880 q3883 q3884 q3885 q3886 q3887 q3888 q3889 q3891 :); have q3900 := (Oom.weaken true true (Int.ofNat 1)
     (Int.ofNat 3) q3075 rfl q3885 :); have q3904 := (fun (q3894 : Oom.Holds true q3881) => have q3899 := (Oom.fuse_pos _ _ _ _ _ _ q3898 rfl rfl rfl false _ q3890 q3894 :); have q3903 := (Oom.fuse_pos _ _ _ _ _ _ q3902 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3900 q3894 :); (q3882 q3899 q3903 :) :); (Oom.pivot _ _ q3893 q3904 :)
   let q3907 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1506 q2110)
   have q3921 := Oom.fuse_left _ _ _ _ _ _ q3522 q1480 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3922 := Oom.fuse_cancel _ _ _ _ _ _ q3921 q1506 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3923 := Oom.fuse_both _ _ _ _ _ _ q3922 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3926 := Oom.fuse_cancel _ _ _ _ _ _ q3043 q1506 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3927 := Oom.fuse_both _ _ _ _ _ _ q3926 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q3930 := fun (q3906 : Oom.Miss true q3620 → Oom.Miss true q3907 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3648 → Oom.Miss true q3650 → Oom.Miss true q3652 → Oom.Miss true q3654 → False) (q3908 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1506 q1481)) → Oom.Miss false q1510 → False) (q3909 : Oom.Miss true q3620) (q3910 : Oom.Miss true q2823) (q3911 : Oom.Miss true q3301) (q3912 : Oom.Miss true q3648)
     (q3913 : Oom.Miss true q3650) (q3914 : Oom.Miss true q3652) (q3915 : Oom.Miss true q3654) (q3916 : Oom.Miss true q3881) => have q3919 := (fun (q3917 : Oom.Miss true q3907) => q3906 q3909 q3917 q3910 q3911 q3912 q3913 q3914 q3915 :);
     have q3925 := (Oom.weaken true true (Int.ofNat 1) (Int.ofNat 3) q2110 rfl q3910 :); have q3929 := (fun (q3920 : Oom.Holds true q3907) => have q3924 := (Oom.fuse_pos _ _ _ _ _ _ q3923 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q3916 q3920 :); have q3928 := (Oom.fuse_pos _ _ _ _ _ _ q3927 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3925 q3920 :); (q3908 q3924 q3928 :) :); (Oom.pivot _ _ q3919 q3929 :)
   let q3933 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1531 q2110)
   have q3945 := Oom.fuse_right _ _ _ _ _ _ q3064 q1506 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3946 := Oom.fuse_cancel _ _ _ _ _ _ q3945 q1531 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3947 := Oom.fuse_both _ _ _ _ _ _ q3946 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3951 := fun (q3931 : Oom.Miss false q1532 → False)
     (q3932 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q3648 → Oom.Miss true q3650 → Oom.Miss true q3652 → Oom.Miss true q3654 → False) (q3934 : Oom.Miss true q3620)
     (q3935 : Oom.Miss true q3907) (q3936 : Oom.Miss true q2823) (q3937 : Oom.Miss true q3301) (q3938 : Oom.Miss true q3648) (q3939 : Oom.Miss true q3650) (q3940 : Oom.Miss true q3652) (q3941 : Oom.Miss true q3654) => have q3943 := (fun
     (q3942 : Oom.Miss false q1532) => q3931 q3942 :); have q3950 := (fun (q3944 : Oom.Holds false q1532) => have q3948 := (Oom.fuse_pos _ _ _ _ _ _ q3947 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3935 q3944 :);
     (q3932 q3934 q3948 q3936 q3937 q3938 q3939 q3940 q3941 :) :); (Oom.pivot _ _ q3943 q3950 :)
   let q3954 := Oom.dot (Int.ofNat 1) Oom.dotU q2110
   let q3955 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) q2110
   let q3956 := Oom.dot (Int.ofNat 1) Oom.dotU q3955
   let q3957 := Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) q2110
   let q3958 := Oom.dot (Int.ofNat 1) Oom.dotU q3957
   let q3959 := Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) q3075
   let q3960 := Oom.dot (Int.ofNat 1) Oom.dotU q3959
   let q3961 := Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) q3647
   let q3962 := Oom.dot (Int.ofNat 5) Oom.dotU q3961
   let q3963 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) q3649)
   let q3964 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) q3651)
   let q3965 := Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) q3653
   have q3978 := Oom.fuse_left _ _ _ _ _ _ q216 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3979 := Oom.fuse_cancel _ _ _ _ _ _ q3978 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q3980 := Oom.fuse_both _ _ _ _ _ _ q3979 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3) rfl
   have q3982 := Oom.fuse_left _ _ _ _ _ _ q3978 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3983 := Oom.fuse_cancel _ _ _ _ _ _ q3982 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q3984 := Oom.fuse_both _ _ _ _ _ _ q3983 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3) rfl
   have q3986 := Oom.fuse_left _ _ _ _ _ _ q217 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3987 := Oom.fuse_left _ _ _ _ _ _ q3986 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3988 := Oom.fuse_left _ _ _ _ _ _ q3987 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3989 := Oom.fuse_cancel _ _ _ _ _ _ q3988 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q3990 := Oom.fuse_both _ _ _ _ _ _ q3989 Oom.dotU (Int.ofNat 5) (Int.ofNat 1) (Int.ofNat 7) rfl
   have q3992 := Oom.fuse_left _ _ _ _ _ _ q3982 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3993 := Oom.fuse_left _ _ _ _ _ _ q3992 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3994 := Oom.fuse_cancel _ _ _ _ _ _ q3993 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q3995 := Oom.fuse_both _ _ _ _ _ _ q3994 Oom.dotU (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 5) rfl
   have q3997 := Oom.fuse_left _ _ _ _ _ _ q1628 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3998 := Oom.fuse_left _ _ _ _ _ _ q3997 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3999 := Oom.fuse_left _ _ _ _ _ _ q3998 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4000 := Oom.fuse_cancel _ _ _ _ _ _ q3999 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q4001 := Oom.fuse_both _ _ _ _ _ _ q4000 Oom.dotU (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 6) rfl
   have q4003 := Oom.fuse_left _ _ _ _ _ _ q1634 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4004 := Oom.fuse_left _ _ _ _ _ _ q4003 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4005 := Oom.fuse_left _ _ _ _ _ _ q4004 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4006 := Oom.fuse_cancel _ _ _ _ _ _ q4005 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q4007 := Oom.fuse_both _ _ _ _ _ _ q4006 Oom.dotU (Int.ofNat 5) (Int.ofNat 1) (Int.ofNat 7) rfl
   have q4009 := Oom.fuse_cancel _ _ _ _ _ _ q3064 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4010 := Oom.fuse_both _ _ _ _ _ _ q4009 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q4015 := fun (q3952 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ)) → False)
     (q3953 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q3956 → Oom.Miss true q3958 → Oom.Miss true q3960 → Oom.Miss true q3962 → Oom.Miss true q3963 → Oom.Miss true q3964 → Oom.Miss true (Oom.dot
     (Int.ofNat 5) Oom.dotU q3965) → False) (q3966 : Oom.Miss true q3620) (q3967 : Oom.Miss true q3933) (q3968 : Oom.Miss true q2823) (q3969 : Oom.Miss true q3301) (q3970 : Oom.Miss true q3648) (q3971 : Oom.Miss true q3650)
     (q3972 : Oom.Miss true q3652) (q3973 : Oom.Miss true q3654) => have q3975 := (fun (q3974 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) => q3952 q3974 :);
     have q3977 := (Oom.weaken true true (Int.ofNat 1) (Int.ofNat 3) q2110 rfl q3968 :); have q4011 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 3) q2110 rfl q3968 :); have q4014 := (fun (q3976 : Oom.Holds false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) => have q3981 := (Oom.fuse_pos _ _ _ _ _ _ q3980 rfl rfl rfl true _ q3968 q3976 :);
     have q3985 := (Oom.fuse_pos _ _ _ _ _ _ q3984 rfl rfl rfl true _ q3969 q3976 :); have q3991 := (Oom.fuse_pos _ _ _ _ _ _ q3990 rfl rfl rfl true _ q3970 q3976 :);
     have q3996 := (Oom.fuse_pos _ _ _ _ _ _ q3995 rfl rfl rfl true _ q3971 q3976 :); have q4002 := (Oom.fuse_pos _ _ _ _ _ _ q4001 rfl rfl rfl true _ q3972 q3976 :);
     have q4008 := (Oom.fuse_pos _ _ _ _ _ _ q4007 rfl rfl rfl true _ q3973 q3976 :); have q4012 := (Oom.fuse_pos _ _ _ _ _ _ q4010 rfl rfl rfl true _ q4011 q3976 :); (q3953 q3966 q3967 q3977 q4012 q3981 q3985 q3991 q3996 q4002 q4008 :) :);
     (Oom.pivot _ _ q3975 q4014 :)
   let q4018 := Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) q3686
   let q4019 := Oom.dot (Int.ofNat 1) q1654 q4018
   have q4033 := Oom.fuse_left _ _ _ _ _ _ q3233 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4034 := Oom.fuse_left _ _ _ _ _ _ q4033 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q4035 := Oom.fuse_cancel _ _ _ _ _ _ q4034 q1654 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4036 := Oom.fuse_both _ _ _ _ _ _ q4035 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
   have q4040 := fun (q4016 : Oom.Miss false q1655 → False)
     (q4017 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q3956 → Oom.Miss true q3958 → Oom.Miss true q3960 → Oom.Miss true q3962 → Oom.Miss true q3963 → Oom.Miss true q3964 → Oom.Miss true (Oom.dot
     (Int.ofNat 5) Oom.dotU q4019) → False) (q4020 : Oom.Miss true q3620) (q4021 : Oom.Miss true q3933) (q4022 : Oom.Miss true q3954) (q4023 : Oom.Miss true q3956) (q4024 : Oom.Miss true q3958) (q4025 : Oom.Miss true q3960)
     (q4026 : Oom.Miss true q3962) (q4027 : Oom.Miss true q3963) (q4028 : Oom.Miss true q3964) (q4029 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q3965)) => have q4031 := (fun (q4030 : Oom.Miss false q1655) => q4016 q4030 :);
     have q4039 := (fun (q4032 : Oom.Holds false q1655) => have q4037 := (Oom.fuse_pos _ _ _ _ _ _ q4036 rfl rfl rfl true _ q4029 q4032 :); (q4017 q4020 q4021 q4022 q4023 q4024 q4025 q4026 q4027 q4028 q4037 :) :);
     (Oom.pivot _ _ q4031 q4039 :)
   let q4042 := Oom.dot (Int.ofNat 3) Oom.dotU q3961
   let q4043 := Oom.dot (Int.ofNat 1) q1695 q4018
   let q4044 := Oom.dot (Int.ofNat 4) Oom.dotU q4043
   have q4061 := Oom.fuse_right _ _ _ _ _ _ q3724 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q4062 := Oom.fuse_left _ _ _ _ _ _ q4061 q1654 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4063 := Oom.fuse_cancel _ _ _ _ _ _ q4062 q1695 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4064 := Oom.fuse_both _ _ _ _ _ _ q4063 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q4066 := Oom.fuse_right _ _ _ _ _ _ q3730 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q4067 := Oom.fuse_cancel _ _ _ _ _ _ q4066 q1695 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4068 := Oom.fuse_both _ _ _ _ _ _ q4067 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) rfl
   have q4071 := fun (q4041 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q3956 → Oom.Miss true q3958 → Oom.Miss true q3960 → Oom.Miss true q4042 → Oom.Miss true q3963 → Oom.Miss true q3964 → Oom.Miss true q4044 → False)
     (q4045 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1695 (Oom.dot (Int.ofNat 1) q1654 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1695 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q4046 : Oom.Miss true q3620) (q4047 : Oom.Miss true q3933) (q4048 : Oom.Miss true q3954) (q4049 : Oom.Miss true q3956) (q4050 : Oom.Miss true q3958) (q4051 : Oom.Miss true q3960)
     (q4052 : Oom.Miss true q3962) (q4053 : Oom.Miss true q3963) (q4054 : Oom.Miss true q3964) (q4055 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q4019)) => have q4057 := (Oom.weaken true true (Int.ofNat 3)
     (Int.ofNat 5) q3961 rfl q4052 :); have q4059 := (fun (q4056 : Oom.Miss true q4044) => q4041 q4046 q4047 q4048 q4049 q4050 q4051 q4057 q4053 q4054 q4056 :); have q4070 := (fun (q4060 : Oom.Holds true q4044) =>
     have q4065 := (Oom.fuse_pos _ _ _ _ _ _ q4064 rfl rfl rfl false _ q4055 q4060 :); have q4069 := (Oom.fuse_pos _ _ _ _ _ _ q4068 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4052 q4060 :);
     (q4045 q4065 q4069 :) :); (Oom.pivot _ _ q4059 q4070 :)
   let q4074 := Oom.dot (Int.ofNat 1) q1725 q4018
   have q4088 := Oom.fuse_left _ _ _ _ _ _ q3750 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q4089 := Oom.fuse_right _ _ _ _ _ _ q4088 q1695 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4090 := Oom.fuse_cancel _ _ _ _ _ _ q4089 q1725 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4091 := Oom.fuse_both _ _ _ _ _ _ q4090 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q4095 := fun (q4072 : Oom.Miss false q1726 → False)
     (q4073 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q3956 → Oom.Miss true q3958 → Oom.Miss true q3960 → Oom.Miss true q4042 → Oom.Miss true q3963 → Oom.Miss true q3964 → Oom.Miss true (Oom.dot
     (Int.ofNat 4) Oom.dotU q4074) → False) (q4075 : Oom.Miss true q3620) (q4076 : Oom.Miss true q3933) (q4077 : Oom.Miss true q3954) (q4078 : Oom.Miss true q3956) (q4079 : Oom.Miss true q3958) (q4080 : Oom.Miss true q3960)
     (q4081 : Oom.Miss true q4042) (q4082 : Oom.Miss true q3963) (q4083 : Oom.Miss true q3964) (q4084 : Oom.Miss true q4044) => have q4086 := (fun (q4085 : Oom.Miss false q1726) => q4072 q4085 :); have q4094 := (fun
     (q4087 : Oom.Holds false q1726) => have q4092 := (Oom.fuse_pos _ _ _ _ _ _ q4091 rfl rfl rfl true _ q4084 q4087 :); (q4073 q4075 q4076 q4077 q4078 q4079 q4080 q4081 q4082 q4083 q4092 :) :); (Oom.pivot _ _ q4086 q4094 :)
   let q4097 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1750 q4018)
   have q4113 := Oom.fuse_right _ _ _ _ _ _ q3775 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q4114 := Oom.fuse_cancel _ _ _ _ _ _ q4113 q1750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4115 := Oom.fuse_both _ _ _ _ _ _ q4114 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q4117 := Oom.fuse_left _ _ _ _ _ _ q4061 q1725 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4118 := Oom.fuse_cancel _ _ _ _ _ _ q4117 q1750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4119 := Oom.fuse_both _ _ _ _ _ _ q4118 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q4122 := fun (q4096 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q3956 → Oom.Miss true q3958 → Oom.Miss true q3960 → Oom.Miss true q4042 → Oom.Miss true q4097 → Oom.Miss true q3963 → False)
     (q4098 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1750 q322)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1750 (Oom.dot (Int.ofNat 1) q1725 Oom.dotZ))) → False)
     (q4099 : Oom.Miss true q3620) (q4100 : Oom.Miss true q3933) (q4101 : Oom.Miss true q3954) (q4102 : Oom.Miss true q3956) (q4103 : Oom.Miss true q3958) (q4104 : Oom.Miss true q3960) (q4105 : Oom.Miss true q4042)
     (q4106 : Oom.Miss true q3963) (q4107 : Oom.Miss true q3964) (q4108 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q4074)) => have q4111 := (fun (q4109 : Oom.Miss true q4097) =>
     q4096 q4099 q4100 q4101 q4102 q4103 q4104 q4105 q4109 q4106 :); have q4121 := (fun (q4112 : Oom.Holds true q4097) => have q4116 := (Oom.fuse_pos _ _ _ _ _ _ q4115 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q4107 q4112 :); have q4120 := (Oom.fuse_pos _ _ _ _ _ _ q4119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4108 q4112 :); (q4098 q4116 q4120 :) :); (Oom.pivot _ _ q4111 q4121 :)
   have q4137 := Oom.fuse_right _ _ _ _ _ _ q4088 q1750 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4138 := Oom.fuse_cancel _ _ _ _ _ _ q4137 q1778 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4139 := Oom.fuse_both _ _ _ _ _ _ q4138 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q4143 := fun (q4123 : Oom.Miss false q1779 → False) (q4124 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q3956 → Oom.Miss true q3958 → Oom.Miss true q3960 → Oom.Miss true q4042 → Oom.Miss true
     (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1778 q4018)) → Oom.Miss true q3963 → False) (q4125 : Oom.Miss true q3620) (q4126 : Oom.Miss true q3933) (q4127 : Oom.Miss true q3954) (q4128 : Oom.Miss true q3956)
     (q4129 : Oom.Miss true q3958) (q4130 : Oom.Miss true q3960) (q4131 : Oom.Miss true q4042) (q4132 : Oom.Miss true q4097) (q4133 : Oom.Miss true q3963) => have q4135 := (fun (q4134 : Oom.Miss false q1779) => q4123 q4134 :);
     have q4142 := (fun (q4136 : Oom.Holds false q1779) => have q4140 := (Oom.fuse_pos _ _ _ _ _ _ q4139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4132 q4136 :);
     (q4124 q4125 q4126 q4127 q4128 q4129 q4130 q4131 q4140 q4133 :) :); (Oom.pivot _ _ q4135 q4142 :)
   let q4145 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1801 q4018)
   have q4160 := Oom.fuse_left _ _ _ _ _ _ q4061 q1778 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4161 := Oom.fuse_cancel _ _ _ _ _ _ q4160 q1801 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4162 := Oom.fuse_both _ _ _ _ _ _ q4161 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q4164 := Oom.fuse_right _ _ _ _ _ _ q3827 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q4165 := Oom.fuse_cancel _ _ _ _ _ _ q4164 q1801 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4166 := Oom.fuse_both _ _ _ _ _ _ q4165 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q4169 := fun (q4144 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q3956 → Oom.Miss true q3958 → Oom.Miss true q3960 → Oom.Miss true q4145 → Oom.Miss true q4042 → False) (q4146 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1801 (Oom.dot (Int.ofNat 1) q1778 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1801 (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ))) → False) (q4147 : Oom.Miss true q3620) (q4148 : Oom.Miss true q3933) (q4149 : Oom.Miss true q3954) (q4150 : Oom.Miss true q3956) (q4151 : Oom.Miss true q3958) (q4152 : Oom.Miss true q3960)
     (q4153 : Oom.Miss true q4042) (q4154 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1778 q4018))) (q4155 : Oom.Miss true q3963) => have q4158 := (fun (q4156 : Oom.Miss true q4145) =>
     q4144 q4147 q4148 q4149 q4150 q4151 q4152 q4156 q4153 :); have q4168 := (fun (q4159 : Oom.Holds true q4145) => have q4163 := (Oom.fuse_pos _ _ _ _ _ _ q4162 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q4154 q4159 :); have q4167 := (Oom.fuse_pos _ _ _ _ _ _ q4166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4155 q4159 :); (q4146 q4163 q4167 :) :); (Oom.pivot _ _ q4158 q4168 :)
   let q4171 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1826 q4018)
   have q4184 := Oom.fuse_left _ _ _ _ _ _ q4061 q1801 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4185 := Oom.fuse_cancel _ _ _ _ _ _ q4184 q1826 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4186 := Oom.fuse_both _ _ _ _ _ _ q4185 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q4190 := fun (q4170 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q3956 → Oom.Miss true q3958 → Oom.Miss true q4171 → Oom.Miss true q3960 → False) (q4172 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1826 (Oom.dot (Int.ofNat 1) q1801 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1826 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
     (q4173 : Oom.Miss true q3620) (q4174 : Oom.Miss true q3933) (q4175 : Oom.Miss true q3954) (q4176 : Oom.Miss true q3956) (q4177 : Oom.Miss true q3958) (q4178 : Oom.Miss true q3960) (q4179 : Oom.Miss true q4145)
     (q4180 : Oom.Miss true q4042) => have q4182 := (fun (q4181 : Oom.Miss true q4171) => q4170 q4173 q4174 q4175 q4176 q4177 q4181 q4178 :); have q4189 := (fun (q4183 : Oom.Holds true q4171) => have q4187 := (Oom.fuse_pos _ _ _ _ _ _ q4186
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4179 q4183 :); (q4172 q4187 (@Oom.fuse_pos _ _ _ _ q4171 q4042 (@Oom.fuse_both _ _ _ _ _ q3961 (@Oom.fuse_cancel _ _ _ _ q4018 q3961 q4066 q1826 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4180 q4183) :) :); (Oom.pivot _ _ q4182 q4189 :)
   have q4203 := Oom.fuse_right _ _ _ _ _ _ q4088 q1826 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4204 := Oom.fuse_cancel _ _ _ _ _ _ q4203 q1848 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4205 := Oom.fuse_both _ _ _ _ _ _ q4204 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4208 := fun (q4191 : Oom.Miss false q1849 → False) (q4192 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q3956 → Oom.Miss true q3958 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1848 q4018)) → Oom.Miss true q3960 → False) (q4193 : Oom.Miss true q3620) (q4194 : Oom.Miss true q3933) (q4195 : Oom.Miss true q3954) (q4196 : Oom.Miss true q3956) (q4197 : Oom.Miss true q3958)
     (q4198 : Oom.Miss true q4171) (q4199 : Oom.Miss true q3960) => have q4201 := (fun (q4200 : Oom.Miss false q1849) => q4191 q4200 :); have q4207 := (fun (q4202 : Oom.Holds false q1849) => have q4206 := (Oom.fuse_pos _ _ _ _ _ _ q4205
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4198 q4202 :); (q4192 q4193 q4194 q4195 q4196 q4197 q4206 q4199 :) :); (Oom.pivot _ _ q4201 q4207 :)
   let q4210 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1868 q3959)
   have q4222 := Oom.fuse_right _ _ _ _ _ _ q3895 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q4223 := Oom.fuse_left _ _ _ _ _ _ q4222 q1848 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4224 := Oom.fuse_cancel _ _ _ _ _ _ q4223 q1868 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4225 := Oom.fuse_both _ _ _ _ _ _ q4224 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4227 := Oom.fuse_right _ _ _ _ _ _ q3348 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q4228 := Oom.fuse_cancel _ _ _ _ _ _ q4227 q1868 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4229 := Oom.fuse_both _ _ _ _ _ _ q4228 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q4232 := fun (q4209 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q3956 → Oom.Miss true q4210 → Oom.Miss true q3958 → False) (q4211 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1868 (Oom.dot (Int.ofNat 1) q1848 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1868 Oom.dotZ)) → False) (q4212 : Oom.Miss true q3620)
     (q4213 : Oom.Miss true q3933) (q4214 : Oom.Miss true q3954) (q4215 : Oom.Miss true q3956) (q4216 : Oom.Miss true q3958) (q4217 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1848 q4018)))
     (q4218 : Oom.Miss true q3960) => have q4220 := (fun (q4219 : Oom.Miss true q4210) => q4209 q4212 q4213 q4214 q4215 q4219 q4216 :); have q4231 := (fun (q4221 : Oom.Holds true q4210) =>
     have q4226 := (Oom.fuse_pos _ _ _ _ _ _ q4225 rfl rfl rfl false _ q4217 q4221 :); have q4230 := (Oom.fuse_pos _ _ _ _ _ _ q4229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4218 q4221 :);
     (q4211 q4226 q4230 :) :); (Oom.pivot _ _ q4220 q4231 :)
   let q4234 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1893 q3957)
   have q4245 := Oom.fuse_right _ _ _ _ _ _ q3522 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q4246 := Oom.fuse_left _ _ _ _ _ _ q4245 q1868 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4247 := Oom.fuse_cancel _ _ _ _ _ _ q4246 q1893 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4248 := Oom.fuse_both _ _ _ _ _ _ q4247 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4250 := Oom.fuse_right _ _ _ _ _ _ q3043 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q4251 := Oom.fuse_cancel _ _ _ _ _ _ q4250 q1893 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4252 := Oom.fuse_both _ _ _ _ _ _ q4251 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q4255 := fun (q4233 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q4234 → Oom.Miss true q3956 → False) (q4235 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1893
     (Oom.dot (Int.ofNat 1) q1868 q582))) → Oom.Miss false q1896 → False) (q4236 : Oom.Miss true q3620) (q4237 : Oom.Miss true q3933) (q4238 : Oom.Miss true q3954) (q4239 : Oom.Miss true q3956) (q4240 : Oom.Miss true q4210)
     (q4241 : Oom.Miss true q3958) => have q4243 := (fun (q4242 : Oom.Miss true q4234) => q4233 q4236 q4237 q4238 q4242 q4239 :); have q4254 := (fun (q4244 : Oom.Holds true q4234) =>
     have q4249 := (Oom.fuse_pos _ _ _ _ _ _ q4248 rfl rfl rfl false _ q4240 q4244 :); have q4253 := (Oom.fuse_pos _ _ _ _ _ _ q4252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4241 q4244 :);
     (q4235 q4249 q4253 :) :); (Oom.pivot _ _ q4243 q4254 :)
   have q4266 := Oom.fuse_left _ _ _ _ _ _ q3064 (Oom.L (Nat.card Bool)) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q4267 := Oom.fuse_right _ _ _ _ _ _ q4266 q1893 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4268 := Oom.fuse_cancel _ _ _ _ _ _ q4267 q1918 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4269 := Oom.fuse_both _ _ _ _ _ _ q4268 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4272 := fun (q4256 : Oom.Miss false q1920 → False) (q4257 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1918 q3957)) → Oom.Miss true q3956 → False) (q4258 : Oom.Miss true q3620) (q4259 : Oom.Miss true q3933) (q4260 : Oom.Miss true q3954) (q4261 : Oom.Miss true q4234) (q4262 : Oom.Miss true q3956) => have q4264 := (fun
     (q4263 : Oom.Miss false q1920) => q4256 q4263 :); have q4271 := (fun (q4265 : Oom.Holds false q1920) => have q4270 := (Oom.fuse_pos _ _ _ _ _ _ q4269 rfl rfl rfl true _ q4261 q4265 :); (q4257 q4258 q4259 q4260 q4270 q4262 :) :);
     (Oom.pivot _ _ q4264 q4271 :)
   let q4274 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1939 q3955)
   have q4284 := Oom.fuse_both _ _ _ _ _ _ q3043 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q4285 := Oom.fuse_left _ _ _ _ _ _ q4284 q1918 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4286 := Oom.fuse_cancel _ _ _ _ _ _ q4285 q1939 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4287 := Oom.fuse_both _ _ _ _ _ _ q4286 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4289 := Oom.fuse_right _ _ _ _ _ _ q3043 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4290 := Oom.fuse_cancel _ _ _ _ _ _ q4289 q1939 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4291 := Oom.fuse_both _ _ _ _ _ _ q4290 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q4294 := fun (q4273 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q4274 → Oom.Miss true q3954 → False) (q4275 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1939 (Oom.dot (Int.ofNat 1) q1918
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)))) → Oom.Miss false q1942 → False) (q4276 : Oom.Miss true q3620) (q4277 : Oom.Miss true q3933) (q4278 : Oom.Miss true q3954) (q4279 : Oom.Miss true (Oom.dot
     (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1918 q3957))) (q4280 : Oom.Miss true q3956) => have q4282 := (fun (q4281 : Oom.Miss true q4274) => q4273 q4276 q4277 q4281 q4278 :); have q4293 := (fun (q4283 : Oom.Holds true q4274) =>
     have q4288 := (Oom.fuse_pos _ _ _ _ _ _ q4287 rfl rfl rfl false _ q4279 q4283 :); have q4292 := (Oom.fuse_pos _ _ _ _ _ _ q4291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4280 q4283 :);
     (q4275 q4288 q4292 :) :); (Oom.pivot _ _ q4282 q4293 :)
   have q4304 := Oom.fuse_left _ _ _ _ _ _ q3064 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4305 := Oom.fuse_right _ _ _ _ _ _ q4304 q1939 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4306 := Oom.fuse_cancel _ _ _ _ _ _ q4305 q1963 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4307 := Oom.fuse_both _ _ _ _ _ _ q4306 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4310 := fun (q4295 : Oom.Miss false q1965 → False) (q4296 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1963 q3955)) → Oom.Miss true q3954 → False)
     (q4297 : Oom.Miss true q3620) (q4298 : Oom.Miss true q3933) (q4299 : Oom.Miss true q4274) (q4300 : Oom.Miss true q3954) => have q4302 := (fun (q4301 : Oom.Miss false q1965) => q4295 q4301 :); have q4309 := (fun
     (q4303 : Oom.Holds false q1965) => have q4308 := (Oom.fuse_pos _ _ _ _ _ _ q4307 rfl rfl rfl true _ q4299 q4303 :); (q4296 q4297 q4298 q4308 q4300 :) :); (Oom.pivot _ _ q4302 q4309 :)
   let q4312 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2002 q2110)
   have q4321 := Oom.fuse_left _ _ _ _ _ _ q3043 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4322 := Oom.fuse_left _ _ _ _ _ _ q4321 q1963 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4323 := Oom.fuse_cancel _ _ _ _ _ _ q4322 q2002 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4324 := Oom.fuse_both _ _ _ _ _ _ q4323 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4326 := Oom.fuse_cancel _ _ _ _ _ _ q3043 q2002 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4327 := Oom.fuse_both _ _ _ _ _ _ q4326 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q4330 := fun (q4311 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q4312 → False) (q4313 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2002 q1967)) → Oom.Miss false q2006 → False)
     (q4314 : Oom.Miss true q3620) (q4315 : Oom.Miss true q3933) (q4316 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1963 q3955))) (q4317 : Oom.Miss true q3954) => have q4319 := (fun
     (q4318 : Oom.Miss true q4312) => q4311 q4314 q4315 q4318 :); have q4329 := (fun (q4320 : Oom.Holds true q4312) => have q4325 := (Oom.fuse_pos _ _ _ _ _ _ q4324 rfl rfl rfl false _ q4316 q4320 :);
     have q4328 := (Oom.fuse_pos _ _ _ _ _ _ q4327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4317 q4320 :); (q4313 q4325 q4328 :) :); (Oom.pivot _ _ q4319 q4329 :)
   have q4339 := Oom.fuse_right _ _ _ _ _ _ q3064 q2002 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4340 := Oom.fuse_cancel _ _ _ _ _ _ q4339 q2023 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4341 := Oom.fuse_both _ _ _ _ _ _ q4340 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4344 := fun (q4331 : Oom.Miss false q2024 → False) (q4332 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2023 q2110)) → False) (q4333 : Oom.Miss true q3620)
     (q4334 : Oom.Miss true q3933) (q4335 : Oom.Miss true q4312) => have q4337 := (fun (q4336 : Oom.Miss false q2024) => q4331 q4336 :); have q4343 := (fun (q4338 : Oom.Holds false q2024) => have q4342 := (Oom.fuse_pos _ _ _ _ _ _ q4341
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4335 q4338 :); (q4332 q4333 q4334 q4342 :) :); (Oom.pivot _ _ q4337 q4343 :)
   let q4346 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2052 q2110)
   have q4354 := Oom.fuse_left _ _ _ _ _ _ q3043 q1531 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4355 := Oom.fuse_cancel _ _ _ _ _ _ q4354 q2052 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4356 := Oom.fuse_both _ _ _ _ _ _ q4355 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4358 := Oom.fuse_left _ _ _ _ _ _ q3043 q2023 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4359 := Oom.fuse_cancel _ _ _ _ _ _ q4358 q2052 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4360 := Oom.fuse_both _ _ _ _ _ _ q4359 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4363 := fun (q4345 : Oom.Miss true q3620 → Oom.Miss true q4346 → False) (q4347 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2052 q1534)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2052 q2026)) → False) (q4348 : Oom.Miss true q3620) (q4349 : Oom.Miss true q3933) (q4350 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2023 q2110))) => have q4352 := (fun
     (q4351 : Oom.Miss true q4346) => q4345 q4348 q4351 :); have q4362 := (fun (q4353 : Oom.Holds true q4346) => have q4357 := (Oom.fuse_pos _ _ _ _ _ _ q4356 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q4349 q4353 :); have q4361 := (Oom.fuse_pos _ _ _ _ _ _ q4360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4350 q4353 :); (q4347 q4357 q4361 :) :); (Oom.pivot _ _ q4352 q4362 :)
   let q4365 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2073 q2110)
   have q4371 := Oom.fuse_left _ _ _ _ _ _ q3043 q1178 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4372 := Oom.fuse_cancel _ _ _ _ _ _ q4371 q2073 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4373 := Oom.fuse_both _ _ _ _ _ _ q4372 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q4375 := Oom.fuse_left _ _ _ _ _ _ q3043 q2052 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4376 := Oom.fuse_cancel _ _ _ _ _ _ q4375 q2073 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4377 := Oom.fuse_both _ _ _ _ _ _ q4376 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q4381 := fun (q4364 : Oom.Miss true q4365 → False) (q4366 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2073 q1179)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2073 q2053)) → False) (q4367 : Oom.Miss true q3620) (q4368 : Oom.Miss true q4346) => have q4379 := (fun (q4370 : Oom.Holds true q4365) => have q4374 := (Oom.fuse_pos _ _ _ _ _ _ q4373 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4367 q4370 :); have q4378 := (Oom.fuse_pos _ _ _ _ _ _ q4377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4368 q4370 :); (q4366 q4374 q4378 :) :);
     (Oom.pivot _ _ (fun (q4369 : Oom.Miss true q4365) => q4364 q4369) q4379 :)
   have q4388 := Oom.fuse_right _ _ _ _ _ _ q3064 q2073 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4389 := Oom.fuse_cancel _ _ _ _ _ _ q4388 q2093 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4390 := Oom.fuse_both _ _ _ _ _ _ q4389 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q4393 := fun (q4382 : Oom.Miss false q2094 → False) (q4383 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2093 q2110)) → False) (q4384 : Oom.Miss true q4365) => have q4386 := (fun
     (q4385 : Oom.Miss false q2094) => q4382 q4385 :); have q4392 := (fun (q4387 : Oom.Holds false q2094) => have q4391 := (Oom.fuse_pos _ _ _ _ _ _ q4390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4384 q4387 :);
     (q4383 q4391 :) :); (Oom.pivot _ _ q4386 q4392 :)
   let q4429 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q107
   let q4430 := Oom.dot (Int.ofNat 20) Oom.dotU q4429
   let q4431 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q2556
   let q4432 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q2559
   have q4443 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 63)
   have q4444 := Oom.fuse_cancel _ _ _ _ _ _ q4443 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4445 := Oom.fuse_both _ _ _ _ _ _ q4444 Oom.dotU (Int.ofNat 17) (Int.negSucc 79) (Int.negSucc 0) rfl
   have q4447 := Oom.fuse_left _ _ _ _ _ _ q2592 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4448 := Oom.fuse_cancel _ _ _ _ _ _ q4447 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4449 := Oom.fuse_both _ _ _ _ _ _ q4448 Oom.dotU (Int.ofNat 3) (Int.negSucc 79) (Int.negSucc 76) rfl
   have q4452 := Oom.fuse_left _ _ _ _ _ _ q123 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4453 := Oom.fuse_cancel _ _ _ _ _ _ q4452 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4454 := Oom.fuse_both _ _ _ _ _ _ q4453 Oom.dotU (Int.ofNat 15) (Int.negSucc 79) (Int.negSucc 64) rfl
   have q4456 := Oom.fuse_left _ _ _ _ _ _ q124 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4457 := Oom.fuse_cancel _ _ _ _ _ _ q4456 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4458 := Oom.fuse_both _ _ _ _ _ _ q4457 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q4461 := Oom.fuse_left _ _ _ _ _ _ q1228 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4462 := Oom.fuse_cancel _ _ _ _ _ _ q4461 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4463 := Oom.fuse_both _ _ _ _ _ _ q4462 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q4465 := Oom.fuse_left _ _ _ _ _ _ q212 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4466 := Oom.fuse_cancel _ _ _ _ _ _ q4465 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4467 := Oom.fuse_both _ _ _ _ _ _ q4466 Oom.dotU (Int.ofNat 9) (Int.negSucc 79) (Int.negSucc 70) rfl
   have q4469 := Oom.fuse_left _ _ _ _ _ _ q2605 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4470 := Oom.fuse_cancel _ _ _ _ _ _ q4469 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4471 := Oom.fuse_both _ _ _ _ _ _ q4470 Oom.dotU (Int.ofNat 19) (Int.negSucc 79) (Int.negSucc 60) rfl
   have q4474 := Oom.fuse_cancel _ _ _ _ _ _ q2592 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4475 := Oom.fuse_both _ _ _ _ _ _ q4474 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q4479 := fun (q4427 : (Oom.Miss false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → False :)) (q4428 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q142 → Oom.Miss true q4430 → Oom.Miss false q2557 → Oom.Miss true q345 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) q2558)) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q4431) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU q4432) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) q344)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q2560)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) q2561)) → False :)) (q4433 : Oom.Miss false q142) (q4434 : Oom.Miss false q2557) (q4435 : Oom.Miss true q345) (q4436 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU q2558)) (q4437 : Oom.Miss true (Oom.dot
     (Int.negSucc 59) Oom.dotU q2559)) (q4438 : Oom.Miss true (Oom.dot (Int.negSucc 70) Oom.dotU q2560)) (q4439 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU q2561)) => have q4441 := (fun (q4440 : (Oom.Miss false (Oom.dot
     (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) => q4427 q4440 :); have q4451 := (Oom.weaken true false (Int.negSucc 64) (Int.negSucc 0) q2556 rfl q4434 :); have q4460 := (Oom.weaken true true
     (Int.negSucc 59) (Int.ofNat 0) q344 rfl q4435 :); have q4473 := (Oom.weaken true false (Int.negSucc 59) (Int.negSucc 0) q107 rfl q4433 :); have q4478 := (fun (q4442 : (Oom.Holds false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) => have q4446 := (Oom.fuse_pos _ _ _ _ _ _ q4445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q4442 :);
     have q4450 := (Oom.fuse_pos _ _ _ _ _ _ q4449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4436 q4442 :); have q4455 := (Oom.fuse_pos _ _ _ _ _ _ q4454 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q4451 q4442 :); have q4459 := (Oom.fuse_pos _ _ _ _ _ _ q4458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4437 q4442 :); have q4464 := (Oom.fuse_pos _ _ _ _ _ _ q4463
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4460 q4442 :); have q4468 := (Oom.fuse_pos _ _ _ _ _ _ q4467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4438 q4442 :);
     have q4472 := (Oom.fuse_pos _ _ _ _ _ _ q4471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4439 q4442 :); have q4476 := (Oom.fuse_pos _ _ _ _ _ _ q4475 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q4473 q4442 :); (q4428 q4446 q4433 q4476 q4434 q4435 q4450 q4455 q4459 q4464 q4468 q4472 :) :); (Oom.pivot _ _ q4441 q4478 :)
   let q4481 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2130 q107)
   let q4483 := Oom.dot (Int.ofNat 20) Oom.dotU q2131
   let q4484 := Oom.dot (Int.negSucc 0) q315 q133
   let q4485 := Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q104)
   let q4486 := Oom.dot (Int.negSucc 0) q315 q236
   let q4487 := Oom.dot (Int.negSucc 0) q315 q137
   have q4502 := Oom.fuse_right _ _ _ _ _ _ q123 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4503 := Oom.fuse_cancel _ _ _ _ _ _ q4502 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4504 := Oom.fuse_both _ _ _ _ _ _ q4503 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q4506 := Oom.fuse_left _ _ _ _ _ _ q4502 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4507 := Oom.fuse_cancel _ _ _ _ _ _ q4506 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4508 := Oom.fuse_both _ _ _ _ _ _ q4507 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q4510 := Oom.fuse_left _ _ _ _ _ _ q4502 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4511 := Oom.fuse_left _ _ _ _ _ _ q4510 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4512 := Oom.fuse_cancel _ _ _ _ _ _ q4511 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4513 := Oom.fuse_both _ _ _ _ _ _ q4512 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q4515 := Oom.fuse_cancel _ _ _ _ _ _ q123 q103 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4516 := Oom.fuse_left _ _ _ _ _ _ q4515 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4517 := Oom.fuse_left _ _ _ _ _ _ q4516 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4518 := Oom.fuse_cancel _ _ _ _ _ _ q4517 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4519 := Oom.fuse_both _ _ _ _ _ _ q4518 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q4521 := Oom.fuse_cancel _ _ _ _ _ _ q124 q103 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4522 := Oom.fuse_left _ _ _ _ _ _ q4521 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4523 := Oom.fuse_left _ _ _ _ _ _ q4522 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4524 := Oom.fuse_cancel _ _ _ _ _ _ q4523 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4525 := Oom.fuse_both _ _ _ _ _ _ q4524 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q4527 := Oom.fuse_left _ _ _ _ _ _ q4515 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4528 := Oom.fuse_cancel _ _ _ _ _ _ q4527 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4529 := Oom.fuse_both _ _ _ _ _ _ q4528 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q4531 := Oom.fuse_left _ _ _ _ _ _ q4515 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4532 := Oom.fuse_left _ _ _ _ _ _ q4531 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4533 := Oom.fuse_left _ _ _ _ _ _ q4532 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4534 := Oom.fuse_cancel _ _ _ _ _ _ q4533 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4535 := Oom.fuse_both _ _ _ _ _ _ q4534 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q4537 := Oom.fuse_left _ _ _ _ _ _ q213 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4538 := Oom.fuse_left _ _ _ _ _ _ q4537 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4539 := Oom.fuse_cancel _ _ _ _ _ _ q4538 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4540 := Oom.fuse_both _ _ _ _ _ _ q4539 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q4542 := Oom.fuse_right _ _ _ _ _ _ q124 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4543 := Oom.fuse_left _ _ _ _ _ _ q4542 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4544 := Oom.fuse_left _ _ _ _ _ _ q4543 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4545 := Oom.fuse_cancel _ _ _ _ _ _ q4544 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4546 := Oom.fuse_both _ _ _ _ _ _ q4545 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) rfl
   have q4551 := fun (q4480 : Oom.Miss false q4481 → False) (q4482 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q2135 → Oom.Miss true q4483 → Oom.Miss false q2557 → Oom.Miss true q345 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 q4431)) → Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q316))) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) q4484))) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q4485) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q4486))) → Oom.Miss true
     (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q4487))) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 q4432)) → False :))
     (q4488 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) (q4489 : Oom.Miss false q142) (q4490 : Oom.Miss true q4430) (q4491 : Oom.Miss false q2557)
     (q4492 : Oom.Miss true q345) (q4493 : (Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q2558)) :)) (q4494 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q4431)) (q4495 : Oom.Miss true
     (Oom.dot (Int.ofNat 20) Oom.dotU q4432)) (q4496 : (Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q344)) :)) (q4497 : (Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q2560)) :)) (q4498 : (Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q2561)) :)) => have q4500 := (fun (q4499 : Oom.Miss false q4481) =>
     q4480 q4499 :); have q4548 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 17) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ :) rfl q4488 :); have q4550 := (fun (q4501 : Oom.Holds false q4481) =>
     have q4505 := (Oom.fuse_pos _ _ _ _ _ _ q4504 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4489 q4501 :); have q4509 := (Oom.fuse_pos _ _ _ _ _ _ q4508 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q4490 q4501 :); have q4514 := (Oom.fuse_pos _ _ _ _ _ _ q4513 rfl rfl rfl true _ q4493 q4501 :); have q4520 := (Oom.fuse_pos _ _ _ _ _ _ q4519 rfl rfl rfl true _ q4494 q4501 :);
     have q4526 := (Oom.fuse_pos _ _ _ _ _ _ q4525 rfl rfl rfl true _ q4495 q4501 :); have q4530 := (Oom.fuse_pos _ _ _ _ _ _ q4529 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4488 q4501 :);
     have q4536 := (Oom.fuse_pos _ _ _ _ _ _ q4535 rfl rfl rfl true _ q4496 q4501 :); have q4541 := (Oom.fuse_pos _ _ _ _ _ _ q4540 rfl rfl rfl true _ q4497 q4501 :);
     have q4547 := (Oom.fuse_pos _ _ _ _ _ _ q4546 rfl rfl rfl true _ q4498 q4501 :); (q4482 q4548 q4505 q4509 q4491 q4492 q4514 q4520 q4526 q4530 q4536 q4541 q4547 :) :); (Oom.pivot _ _ q4500 q4550 :)
   have q4569 := Oom.fuse_right _ _ _ _ _ _ q123 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4570 := Oom.fuse_right _ _ _ _ _ _ q4569 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4571 := Oom.fuse_cancel _ _ _ _ _ _ q4570 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4572 := Oom.fuse_both _ _ _ _ _ _ q4571 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q4574 := Oom.fuse_right _ _ _ _ _ _ q4452 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4575 := Oom.fuse_right _ _ _ _ _ _ q4574 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4576 := Oom.fuse_cancel _ _ _ _ _ _ q4575 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4577 := Oom.fuse_both _ _ _ _ _ _ q4576 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q4579 := Oom.fuse_left _ _ _ _ _ _ q365 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4580 := Oom.fuse_right _ _ _ _ _ _ q4579 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4581 := Oom.fuse_right _ _ _ _ _ _ q4580 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4582 := Oom.fuse_cancel _ _ _ _ _ _ q4581 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4583 := Oom.fuse_both _ _ _ _ _ _ q4582 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q4585 := Oom.fuse_left _ _ _ _ _ _ q397 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4586 := Oom.fuse_right _ _ _ _ _ _ q4585 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4587 := Oom.fuse_right _ _ _ _ _ _ q4586 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4588 := Oom.fuse_cancel _ _ _ _ _ _ q4587 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4589 := Oom.fuse_both _ _ _ _ _ _ q4588 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q4591 := Oom.fuse_right _ _ _ _ _ _ q365 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4592 := Oom.fuse_right _ _ _ _ _ _ q4591 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4593 := Oom.fuse_cancel _ _ _ _ _ _ q4592 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4594 := Oom.fuse_both _ _ _ _ _ _ q4593 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q4596 := Oom.fuse_left _ _ _ _ _ _ q401 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4597 := Oom.fuse_right _ _ _ _ _ _ q4596 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4598 := Oom.fuse_right _ _ _ _ _ _ q4597 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4599 := Oom.fuse_cancel _ _ _ _ _ _ q4598 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4600 := Oom.fuse_both _ _ _ _ _ _ q4599 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q4602 := Oom.fuse_left _ _ _ _ _ _ q2653 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4603 := Oom.fuse_right _ _ _ _ _ _ q4602 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4604 := Oom.fuse_right _ _ _ _ _ _ q4603 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4605 := Oom.fuse_cancel _ _ _ _ _ _ q4604 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4606 := Oom.fuse_both _ _ _ _ _ _ q4605 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
   have q4608 := Oom.fuse_right _ _ _ _ _ _ q4456 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4609 := Oom.fuse_right _ _ _ _ _ _ q4608 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4610 := Oom.fuse_cancel _ _ _ _ _ _ q4609 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4611 := Oom.fuse_both _ _ _ _ _ _ q4610 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q4615 := fun (q4552 : (Oom.Miss false q2132 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q2135 → False :))
     (q4553 : Oom.Miss true q2614 → Oom.Miss false q2557 → Oom.Miss true q345 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q2556)) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2115 q316)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q4484)) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2619) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2115 q4486)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q4487)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q2559)) → False)
     (q4554 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) (q4555 : Oom.Miss false q2135) (q4556 : Oom.Miss true q4483) (q4557 : Oom.Miss false q2557)
     (q4558 : Oom.Miss true q345) (q4559 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 q4431))) (q4560 : (Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q316))) :)) (q4561 : (Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q4484))) :)) (q4562 : Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q4485)) (q4563 : (Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q4486))) :)) (q4564 : (Oom.Miss true (Oom.dot
     (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q4487))) :)) (q4565 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 q4432))) => have q4567 := (fun
     (q4566 : Oom.Miss false q2132) => q4552 q4566 q4554 q4555 :); have q4614 := (fun (q4568 : Oom.Holds false q2132) => have q4573 := (Oom.fuse_pos _ _ _ _ _ _ q4572 rfl rfl rfl true _ q4556 q4568 :);
     have q4578 := (Oom.fuse_pos _ _ _ _ _ _ q4577 rfl rfl rfl true _ q4559 q4568 :); have q4584 := (Oom.fuse_pos _ _ _ _ _ _ q4583 rfl rfl rfl true _ q4560 q4568 :);
     have q4590 := (Oom.fuse_pos _ _ _ _ _ _ q4589 rfl rfl rfl true _ q4561 q4568 :); have q4595 := (Oom.fuse_pos _ _ _ _ _ _ q4594 rfl rfl rfl true _ q4562 q4568 :);
     have q4601 := (Oom.fuse_pos _ _ _ _ _ _ q4600 rfl rfl rfl true _ q4563 q4568 :); have q4607 := (Oom.fuse_pos _ _ _ _ _ _ q4606 rfl rfl rfl true _ q4564 q4568 :);
     have q4612 := (Oom.fuse_pos _ _ _ _ _ _ q4611 rfl rfl rfl true _ q4565 q4568 :); (q4553 q4573 q4557 q4558 q4578 q4584 q4590 q4595 q4601 q4607 q4612 :) :); (Oom.pivot _ _ q4567 q4614 :)
   let q4617 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2186 q2556)
   let q4619 := Oom.dot (Int.negSucc 0) q2115 q322
   have q4634 := Oom.fuse_right _ _ _ _ _ _ q123 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4635 := Oom.fuse_cancel _ _ _ _ _ _ q4634 q2186 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4636 := Oom.fuse_both _ _ _ _ _ _ q4635 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q4638 := Oom.fuse_left _ _ _ _ _ _ q4634 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4639 := Oom.fuse_cancel _ _ _ _ _ _ q4638 q2186 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4640 := Oom.fuse_both _ _ _ _ _ _ q4639 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q4642 := Oom.fuse_right _ _ _ _ _ _ q365 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4643 := Oom.fuse_left _ _ _ _ _ _ q4642 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4644 := Oom.fuse_cancel _ _ _ _ _ _ q4643 q2186 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4645 := Oom.fuse_both _ _ _ _ _ _ q4644 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q4647 := Oom.fuse_right _ _ _ _ _ _ q397 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4648 := Oom.fuse_left _ _ _ _ _ _ q4647 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4649 := Oom.fuse_cancel _ _ _ _ _ _ q4648 q2186 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4650 := Oom.fuse_both _ _ _ _ _ _ q4649 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q4652 := Oom.fuse_cancel _ _ _ _ _ _ q365 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4653 := Oom.fuse_left _ _ _ _ _ _ q4652 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4654 := Oom.fuse_cancel _ _ _ _ _ _ q4653 q2186 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4655 := Oom.fuse_both _ _ _ _ _ _ q4654 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q4657 := Oom.fuse_right _ _ _ _ _ _ q401 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4658 := Oom.fuse_left _ _ _ _ _ _ q4657 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4659 := Oom.fuse_cancel _ _ _ _ _ _ q4658 q2186 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4660 := Oom.fuse_both _ _ _ _ _ _ q4659 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q4662 := Oom.fuse_right _ _ _ _ _ _ q2653 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4663 := Oom.fuse_left _ _ _ _ _ _ q4662 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4664 := Oom.fuse_cancel _ _ _ _ _ _ q4663 q2186 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4665 := Oom.fuse_both _ _ _ _ _ _ q4664 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q4667 := Oom.fuse_right _ _ _ _ _ _ q124 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4668 := Oom.fuse_left _ _ _ _ _ _ q4667 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4669 := Oom.fuse_cancel _ _ _ _ _ _ q4668 q2186 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4670 := Oom.fuse_both _ _ _ _ _ _ q4669 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q4672 := Oom.fuse_cancel _ _ _ _ _ _ q123 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4673 := Oom.fuse_left _ _ _ _ _ _ q4672 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4674 := Oom.fuse_cancel _ _ _ _ _ _ q4673 q2186 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4675 := Oom.fuse_both _ _ _ _ _ _ q4674 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q4679 := fun (q4616 : Oom.Miss false q4617 → False) (q4618 : Oom.Miss false q2120 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q2199) → Oom.Miss true q345 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2186 q2116)) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2619)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2676)) → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2678)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2680)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2186 q2682)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2685)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q4619)) → False)
     (q4620 : Oom.Miss true q2614) (q4621 : Oom.Miss false q2557) (q4622 : Oom.Miss true q345) (q4623 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q2556))) (q4624 : Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q316))) (q4625 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q4484))) (q4626 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2619))
     (q4627 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q4486))) (q4628 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q4487))) (q4629 : Oom.Miss true (Oom.dot
     (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q2559))) => have q4631 := (fun (q4630 : Oom.Miss false q4617) => q4616 q4630 :); have q4633 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 20) q2116 rfl q4620 :);
     have q4678 := (fun (q4632 : Oom.Holds false q4617) => have q4637 := (Oom.fuse_pos _ _ _ _ _ _ q4636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4621 q4632 :); have q4641 := (Oom.fuse_pos _ _ _ _ _ _ q4640
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4623 q4632 :); have q4646 := (Oom.fuse_pos _ _ _ _ _ _ q4645 rfl rfl rfl true _ q4624 q4632 :);
     have q4651 := (Oom.fuse_pos _ _ _ _ _ _ q4650 rfl rfl rfl true _ q4625 q4632 :); have q4656 := (Oom.fuse_pos _ _ _ _ _ _ q4655 rfl rfl rfl true _ q4626 q4632 :);
     have q4661 := (Oom.fuse_pos _ _ _ _ _ _ q4660 rfl rfl rfl true _ q4627 q4632 :); have q4666 := (Oom.fuse_pos _ _ _ _ _ _ q4665 rfl rfl rfl true _ q4628 q4632 :);
     have q4671 := (Oom.fuse_pos _ _ _ _ _ _ q4670 rfl rfl rfl true _ q4629 q4632 :); have q4676 := (Oom.fuse_pos _ _ _ _ _ _ q4675 rfl rfl rfl true _ q4620 q4632 :);
     (q4618 q4633 q4637 q4622 q4641 q4646 q4651 q4656 q4661 q4666 q4671 q4676 :) :); (Oom.pivot _ _ q4631 q4678 :)
   have q4680 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + q3)))
   have q4697 := Oom.fuse_right _ _ _ _ _ _ q123 q2186 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4698 := Oom.fuse_cancel _ _ _ _ _ _ q4697 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4699 := Oom.fuse_both _ _ _ _ _ _ q4698 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q4701 := Oom.fuse_right _ _ _ _ _ _ q2212 q2186 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4702 := Oom.fuse_cancel _ _ _ _ _ _ q4701 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4703 := Oom.fuse_both _ _ _ _ _ _ q4702 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q4705 := Oom.fuse_right _ _ _ _ _ _ q2782 q2186 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4706 := Oom.fuse_cancel _ _ _ _ _ _ q4705 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4707 := Oom.fuse_both _ _ _ _ _ _ q4706 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q4709 := Oom.fuse_right _ _ _ _ _ _ q2787 q2186 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4710 := Oom.fuse_cancel _ _ _ _ _ _ q4709 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4711 := Oom.fuse_both _ _ _ _ _ _ q4710 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q4713 := Oom.fuse_right _ _ _ _ _ _ q2793 q2186 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4714 := Oom.fuse_cancel _ _ _ _ _ _ q4713 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4715 := Oom.fuse_both _ _ _ _ _ _ q4714 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q4717 := Oom.fuse_right _ _ _ _ _ _ q2798 q2186 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4718 := Oom.fuse_cancel _ _ _ _ _ _ q4717 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4719 := Oom.fuse_both _ _ _ _ _ _ q4718 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q4721 := Oom.fuse_right _ _ _ _ _ _ q2803 q2186 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4722 := Oom.fuse_cancel _ _ _ _ _ _ q4721 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4723 := Oom.fuse_both _ _ _ _ _ _ q4722 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q4725 := Oom.fuse_right _ _ _ _ _ _ q2808 q2186 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4726 := Oom.fuse_cancel _ _ _ _ _ _ q4725 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4727 := Oom.fuse_both _ _ _ _ _ _ q4726 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q4729 := Oom.fuse_left _ _ _ _ _ _ q393 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4730 := Oom.fuse_right _ _ _ _ _ _ q4729 q2186 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4731 := Oom.fuse_cancel _ _ _ _ _ _ q4730 q2195 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4732 := Oom.fuse_both _ _ _ _ _ _ q4731 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q4736 := fun (q4681 : Oom.Miss false q2200 → False) (q4682 : Oom.Miss false q2120 → Oom.Miss false q2672 → Oom.Miss true q345 → Oom.Miss true q2674 → Oom.Miss true q2675 → Oom.Miss true q2677 → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q2679) → Oom.Miss true q2681 → Oom.Miss true q2684 → Oom.Miss true q2687 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2195 q4619)) → False) (q4683 : Oom.Miss false q2120)
     (q4684 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q2199)) (q4685 : Oom.Miss true q345) (q4686 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2116))) (q4687 : Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2619))) (q4688 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2676))) (q4689 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2186 q2678))) (q4690 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2680))) (q4691 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2682)))
     (q4692 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2685))) (q4693 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q4619))) => have q4695 := (fun
     (q4694 : Oom.Miss false q2200) => q4681 q4694 :); have q4735 := (fun (q4696 : Oom.Holds false q2200) => have q4700 := (Oom.fuse_pos _ _ _ _ _ _ q4699 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q4684 q4696 :); have q4704 := (Oom.fuse_pos _ _ _ _ _ _ q4703 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4686 q4696 :); have q4708 := (Oom.fuse_pos _ _ _ _ _ _ q4707
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4687 q4696 :); have q4712 := (Oom.fuse_pos _ _ _ _ _ _ q4711 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4688 q4696 :);
     have q4716 := (Oom.fuse_pos _ _ _ _ _ _ q4715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4689 q4696 :); have q4720 := (Oom.fuse_pos _ _ _ _ _ _ q4719 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q4690 q4696 :); have q4724 := (Oom.fuse_pos _ _ _ _ _ _ q4723 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4691 q4696 :); have q4728 := (Oom.fuse_pos _ _ _ _ _ _ q4727
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4692 q4696 :); have q4733 := (Oom.fuse_pos _ _ _ _ _ _ q4732 rfl rfl rfl true _ q4693 q4696 :);
     (q4682 q4683 q4700 q4685 q4704 q4708 q4712 q4716 q4720 q4724 q4728 q4733 :) :); (Oom.pivot _ _ q4695 q4735 :)
   have q4760 := Oom.fuse_right _ _ _ _ _ _ q4729 q2195 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4761 := Oom.fuse_cancel _ _ _ _ _ _ q4760 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4762 := Oom.fuse_both _ _ _ _ _ _ q4761 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q4766 := fun (q4737 : Oom.Miss false q2210 → False) (q4738 : Oom.Miss false q2120 → Oom.Miss false q2122 → Oom.Miss true q345 → Oom.Miss true q2750 → Oom.Miss true q2751 → Oom.Miss true q2752 → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q2753) → Oom.Miss true q2754 → Oom.Miss true q2756 → Oom.Miss true q2758 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2114 q4619)) → False) (q4739 : Oom.Miss false q2120)
     (q4740 : Oom.Miss false q2672) (q4741 : Oom.Miss true q345) (q4742 : Oom.Miss true q2674) (q4743 : Oom.Miss true q2675) (q4744 : Oom.Miss true q2677) (q4745 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2679))
     (q4746 : Oom.Miss true q2681) (q4747 : Oom.Miss true q2684) (q4748 : Oom.Miss true q2687) (q4749 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2195 q4619))) => have q4751 := (fun
     (q4750 : Oom.Miss false q2210) => q4737 q4750 :); have q4765 := (fun (q4752 : Oom.Holds false q2210) => have q4753 := (Oom.fuse_pos _ _ _ _ _ _ q2776 rfl rfl rfl false _ q4740 q4752 :);
     have q4754 := (Oom.fuse_pos _ _ _ _ _ _ q2780 rfl rfl rfl true _ q4742 q4752 :); have q4755 := (Oom.fuse_pos _ _ _ _ _ _ q2785 rfl rfl rfl true _ q4743 q4752 :);
     have q4756 := (Oom.fuse_pos _ _ _ _ _ _ q2790 rfl rfl rfl true _ q4744 q4752 :); have q4757 := (Oom.fuse_pos _ _ _ _ _ _ q2801 rfl rfl rfl true _ q4746 q4752 :);
     have q4758 := (Oom.fuse_pos _ _ _ _ _ _ q2806 rfl rfl rfl true _ q4747 q4752 :); have q4759 := (Oom.fuse_pos _ _ _ _ _ _ q2811 rfl rfl rfl true _ q4748 q4752 :); have q4763 := (Oom.fuse_pos _ _ _ _ _ _ q4762 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4749 q4752 :); (q4738 q4739 q4753 q4741 q4754 q4755 q4756 (@Oom.fuse_pos _ _ _ _ q2210 _ (@Oom.fuse_both _ _ _ q2753 _ q2679 q2795 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4745 q4752) q4757 q4758 q4759 q4763 :) :); (Oom.pivot _ _ q4751 q4765 :)
   let q4769 := Oom.dot (Int.ofNat 17) Oom.dotU q2828
   have q4790 := Oom.fuse_right _ _ _ _ _ _ q393 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4791 := Oom.fuse_right _ _ _ _ _ _ q4790 q2114 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4792 := Oom.fuse_cancel _ _ _ _ _ _ q4791 q2109 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4793 := Oom.fuse_both _ _ _ _ _ _ q4792 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q4795 := Oom.fuse_both _ _ _ _ _ _ q2868 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q4799 := fun (q4767 : Oom.Miss false q2118 → Oom.Miss false q2120 → Oom.Miss false q2122 → False)
     (q4768 : Oom.Miss true q345 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2827 → Oom.Miss true q4769 → Oom.Miss true q2831 → Oom.Miss true q2833 → Oom.Miss true q2835 → Oom.Miss true (Oom.dot
     (Int.ofNat 20) Oom.dotU q3079) → False) (q4770 : Oom.Miss false q2120) (q4771 : Oom.Miss false q2122) (q4772 : Oom.Miss true q345) (q4773 : Oom.Miss true q2750) (q4774 : Oom.Miss true q2751) (q4775 : Oom.Miss true q2752)
     (q4776 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2753)) (q4777 : Oom.Miss true q2754) (q4778 : Oom.Miss true q2756) (q4779 : Oom.Miss true q2758) (q4780 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2114 q4619))) => have q4782 := (fun (q4781 : Oom.Miss false q2118) => q4767 q4781 q4770 q4771 :); have q4798 := (fun (q4783 : Oom.Holds false q2118) =>
     have q4784 := (Oom.fuse_pos _ _ _ _ _ _ q2854 rfl rfl rfl true _ q4773 q4783 :); have q4785 := (Oom.fuse_pos _ _ _ _ _ _ q2859 rfl rfl rfl true _ q4774 q4783 :);
     have q4786 := (Oom.fuse_pos _ _ _ _ _ _ q2864 rfl rfl rfl true _ q4775 q4783 :); have q4787 := (Oom.fuse_pos _ _ _ _ _ _ q2874 rfl rfl rfl true _ q4777 q4783 :);
     have q4788 := (Oom.fuse_pos _ _ _ _ _ _ q2879 rfl rfl rfl true _ q4778 q4783 :); have q4789 := (Oom.fuse_pos _ _ _ _ _ _ q2884 rfl rfl rfl true _ q4779 q4783 :);
     have q4794 := (Oom.fuse_pos _ _ _ _ _ _ q4793 rfl rfl rfl true _ q4780 q4783 :); have q4796 := (Oom.fuse_pos _ _ _ _ _ _ q4795 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4776 q4783 :);
     (q4768 q4772 q4784 q4785 q4786 q4796 q4787 q4788 q4789 q4794 :) :); (Oom.pivot _ _ q4782 q4798 :)
   let q4802 := Oom.dot (Int.ofNat 11) Oom.dotU q2830
   let q4803 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) q3079)
   have q4820 := fun (q4800 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ)) → False)
     (q4801 : Oom.Miss true q345 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q4769 → Oom.Miss true q4802 → Oom.Miss true q2833 → Oom.Miss true q2899 → Oom.Miss true q4803 → Oom.Miss true q2902 → Oom.Miss true q2903 → False)
     (q4804 : Oom.Miss true q345) (q4805 : Oom.Miss true q2823) (q4806 : Oom.Miss true q2825) (q4807 : Oom.Miss true q2827) (q4808 : Oom.Miss true q4769) (q4809 : Oom.Miss true q2831) (q4810 : Oom.Miss true q2833)
     (q4811 : Oom.Miss true q2835) (q4812 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU q3079)) => have q4814 := (fun (q4813 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ))) =>
     q4800 q4813 :); have q4816 := (Oom.weaken true true (Int.ofNat 16) (Int.ofNat 20) q2826 rfl q4807 :); have q4817 := (Oom.weaken true true (Int.ofNat 11) (Int.ofNat 20) q2830 rfl q4809 :); have q4819 := (fun (q4815 : Oom.Holds false
     (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ))) => q4801 q4804 q4805 q4806 q4816 q4808 q4817 q4810 (@Oom.fuse_pos _ _ _ q2899 _ q2835 q2920 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q4811 q4815) (@Oom.fuse_pos _ _ _ q4803 _ _ (@Oom.fuse_both _ _ _ _ _ q3079 (@Oom.fuse_cancel _ _ _ q3079 _ q3079 q3671 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 20)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4812 q4815) (@Oom.fuse_pos _ _ _ q2902 _ q2827 q2928 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4807 q4815)
     (@Oom.fuse_pos _ _ _ q2903 _ q2831 q2932 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4809 q4815) :); (Oom.pivot _ _ q4814 q4819 :)
   have q4840 := fun (q4821 : Oom.Miss true q345 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q4769 → Oom.Miss true q4802 → Oom.Miss true q2833 → Oom.Miss true q2899 → Oom.Miss true q4803 → Oom.Miss true q2938 → False)
     (q4822 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q409 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q409 q238)) → False)
     (q4823 : Oom.Miss true q345) (q4824 : Oom.Miss true q2823) (q4825 : Oom.Miss true q2825) (q4826 : Oom.Miss true q2896) (q4827 : Oom.Miss true q4769) (q4828 : Oom.Miss true q4802) (q4829 : Oom.Miss true q2833)
     (q4830 : Oom.Miss true q2899) (q4831 : Oom.Miss true q4803) (q4832 : Oom.Miss true q2902) (q4833 : Oom.Miss true q2903) => have q4836 := (fun (q4834 : Oom.Miss true q2938) =>
     q4821 q4823 q4824 q4825 q4826 q4827 q4828 q4829 q4830 q4831 q4834 :); have q4839 := (fun (q4837 : Oom.Holds true q2938) => q4822 (@Oom.fuse_pos _ _ _ _ q2938 q2902 q2958 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q4832 q4837) (@Oom.fuse_pos _ _ _ _ q2938 q2903 q2963 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4833 q4837) :); (Oom.pivot _ _ q4836 q4839 :)
   have q4861 := fun (q4841 : Oom.Miss true q345 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q4769 → Oom.Miss true q4802 → Oom.Miss true q2833 → Oom.Miss true q2899 → Oom.Miss true q4803 → Oom.Miss true q2968 → False)
     (q4842 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q438 (Oom.dot (Int.ofNat 1) q409 (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q438 Oom.dotZ)) → False) (q4843 : Oom.Miss true q345) (q4844 : Oom.Miss true q2823) (q4845 : Oom.Miss true q2825) (q4846 : Oom.Miss true q2896) (q4847 : Oom.Miss true q4769) (q4848 : Oom.Miss true q4802)
     (q4849 : Oom.Miss true q2833) (q4850 : Oom.Miss true q2899) (q4851 : Oom.Miss true q4803) (q4852 : Oom.Miss true q2938) => have q4855 := (fun (q4853 : Oom.Miss true q2968) =>
     q4841 q4843 q4844 q4845 q4846 q4847 q4848 q4849 q4850 q4851 q4853 :); have q4858 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 15) q2824 rfl q4845 :); have q4860 := (fun (q4856 : Oom.Holds true q2968) =>
     have q4857 := (Oom.fuse_pos _ _ _ _ _ _ q2988 rfl rfl rfl false _ q4852 q4856 :); have q4859 := (Oom.fuse_pos _ _ _ _ _ _ q2992 rfl rfl rfl false _ q4858 q4856 :); (q4842 q4857 q4859 :) :); (Oom.pivot _ _ q4855 q4860 :)
   have q4880 := fun (q4862 : Oom.Miss false q469 → False)
     (q4863 : Oom.Miss true q345 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q4769 → Oom.Miss true q4802 → Oom.Miss true q2833 → Oom.Miss true q2899 → Oom.Miss true q4803 → Oom.Miss true q2998 → False)
     (q4864 : Oom.Miss true q345) (q4865 : Oom.Miss true q2823) (q4866 : Oom.Miss true q2825) (q4867 : Oom.Miss true q2896) (q4868 : Oom.Miss true q4769) (q4869 : Oom.Miss true q4802) (q4870 : Oom.Miss true q2833)
     (q4871 : Oom.Miss true q2899) (q4872 : Oom.Miss true q4803) (q4873 : Oom.Miss true q2968) => have q4878 := (fun (q4875 : Oom.Holds false q469) => have q4876 := (Oom.fuse_pos _ _ _ _ _ _ q3014 rfl rfl rfl true _ q4873 q4875 :);
     (q4863 q4864 q4865 q4866 q4867 q4868 q4869 q4870 q4871 q4872 q4876 :) :); (Oom.pivot _ _ (fun (q4874 : Oom.Miss false q469) => q4862 q4874) q4878 :)
   have q4901 := fun (q4881 : Oom.Miss true q345 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q4769 → Oom.Miss true q4802 → Oom.Miss true q2833 → Oom.Miss true q2899 → Oom.Miss true q4803 → Oom.Miss true q3021 → False)
     (q4882 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q525 q471)) → Oom.Miss false q529 → False) (q4883 : Oom.Miss true q345) (q4884 : Oom.Miss true q2823) (q4885 : Oom.Miss true q2825)
     (q4886 : Oom.Miss true q2896) (q4887 : Oom.Miss true q4769) (q4888 : Oom.Miss true q4802) (q4889 : Oom.Miss true q2833) (q4890 : Oom.Miss true q2899) (q4891 : Oom.Miss true q4803) (q4892 : Oom.Miss true q2998) => have q4895 := (fun
     (q4893 : Oom.Miss true q3021) => q4881 q4883 q4884 q4885 q4886 q4887 q4888 q4889 q4890 q4891 q4893 :); have q4898 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 3) q2110 rfl q4884 :); have q4900 := (fun
     (q4896 : Oom.Holds true q3021) => have q4897 := (Oom.fuse_pos _ _ _ _ _ _ q3040 rfl rfl rfl false _ q4892 q4896 :); have q4899 := (Oom.fuse_pos _ _ _ _ _ _ q3045 rfl rfl rfl false _ q4898 q4896 :); (q4882 q4897 q4899 :) :);
     (Oom.pivot _ _ q4895 q4900 :)
   have q4920 := fun (q4902 : Oom.Miss false q555 → False)
     (q4903 : Oom.Miss true q345 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q4769 → Oom.Miss true q4802 → Oom.Miss true q2833 → Oom.Miss true q2899 → Oom.Miss true q4803 → Oom.Miss true q3051 → False)
     (q4904 : Oom.Miss true q345) (q4905 : Oom.Miss true q2823) (q4906 : Oom.Miss true q2825) (q4907 : Oom.Miss true q2896) (q4908 : Oom.Miss true q4769) (q4909 : Oom.Miss true q4802) (q4910 : Oom.Miss true q2833)
     (q4911 : Oom.Miss true q2899) (q4912 : Oom.Miss true q4803) (q4913 : Oom.Miss true q3021) => have q4918 := (fun (q4915 : Oom.Holds false q555) => have q4916 := (Oom.fuse_pos _ _ _ _ _ _ q3067 rfl rfl rfl true _ q4913 q4915 :);
     (q4903 q4904 q4905 q4906 q4907 q4908 q4909 q4910 q4911 q4912 q4916 :) :); (Oom.pivot _ _ (fun (q4914 : Oom.Miss false q555) => q4902 q4914) q4918 :)
   have q4937 := Oom.fuse_both _ _ _ _ _ _ q3110 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) rfl
   have q4943 := fun (q4921 : Oom.Miss false q580 → False) (q4922 : Oom.Miss true q345 → Oom.Miss true q2823 → Oom.Miss true q3076 → Oom.Miss true q3078 → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q3080) → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q4803 → Oom.Miss true q3051 → False) (q4923 : Oom.Miss true q345) (q4924 : Oom.Miss true q2823)
     (q4925 : Oom.Miss true q2825) (q4926 : Oom.Miss true q2896) (q4927 : Oom.Miss true q4769) (q4928 : Oom.Miss true q4802) (q4929 : Oom.Miss true q2833) (q4930 : Oom.Miss true q2899) (q4931 : Oom.Miss true q4803)
     (q4932 : Oom.Miss true q3051) => have q4941 := (fun (q4934 : Oom.Holds false q580) => have q4935 := (Oom.fuse_pos _ _ _ _ _ _ q3099 rfl rfl rfl true _ q4925 q4934 :);
     have q4936 := (Oom.fuse_pos _ _ _ _ _ _ q3103 rfl rfl rfl true _ q4926 q4934 :); have q4938 := (Oom.fuse_pos _ _ _ _ _ _ q4937 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4928 q4934 :);
     have q4939 := (Oom.fuse_pos _ _ _ _ _ _ q3115 rfl rfl rfl true _ q4929 q4934 :); (q4922 q4923 q4924 q4935 q4936 (@Oom.fuse_pos _ _ _ _ q580 q4769 (@Oom.fuse_both _ _ _ q3080 _ q2828 q3106 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4927 q4934) q4938 q4939 q4930 q4931 q4932 :) :); (Oom.pivot _ _ (fun (q4933 : Oom.Miss false q580) => q4921 q4933) q4941 :)
   let q4946 := Oom.dot (Int.ofNat 1) (Oom.L 1024) q3080
   have q4965 := fun (q4944 : Oom.Miss false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ)) → False)
     (q4945 : Oom.Miss true q345 → Oom.Miss true q2823 → Oom.Miss true q3123 → Oom.Miss true q3124 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q4803 → Oom.Miss true q3051 → Oom.Miss true q3127 → Oom.Miss true q3129 → Oom.Miss true
     (Oom.dot (Int.ofNat 7) Oom.dotU q4946) → False) (q4947 : Oom.Miss true q345) (q4948 : Oom.Miss true q2823) (q4949 : Oom.Miss true q3076) (q4950 : Oom.Miss true q3078) (q4951 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q3080))
     (q4952 : Oom.Miss true q3125) (q4953 : Oom.Miss true q3084) (q4954 : Oom.Miss true q2899) (q4955 : Oom.Miss true q4803) (q4956 : Oom.Miss true q3051) => have q4958 := (fun (q4957 : Oom.Miss false (Oom.dot (Int.ofNat 10) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ))) => q4944 q4957 :); have q4960 := (Oom.weaken true true (Int.ofNat 8) (Int.ofNat 15) q3075 rfl q4949 :); have q4961 := (Oom.weaken true true (Int.ofNat 11)
     (Int.ofNat 16) q3077 rfl q4950 :); have q4962 := (Oom.weaken true true (Int.ofNat 10) (Int.ofNat 17) q3080 rfl q4951 :); have q4964 := (fun (q4959 : Oom.Holds false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1024) Oom.dotZ))) => q4945 q4947 q4948 q4960 q4961 q4962 q4952 q4953 q4954 q4955 q4956 (@Oom.fuse_pos _ _ _ q3127 _ q3078 q3149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4950 q4959)
     (@Oom.fuse_pos _ _ _ q3129 _ q3076 q3153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4949 q4959) (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q4946 _ q3080 (@Oom.fuse_cancel _ _ _ q3080 _ q3080 q3672 _ _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4951 q4959) :); (Oom.pivot _ _ q4958 q4964 :)
   have q4986 := Oom.fuse_left _ _ _ _ _ _ q3672 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4987 := Oom.fuse_cancel _ _ _ _ _ _ q4986 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4988 := Oom.fuse_both _ _ _ _ _ _ q4987 Oom.dotU (Int.ofNat 6) (Int.ofNat 1) (Int.ofNat 7) rfl
   have q4992 := fun (q4966 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) → False)
     (q4967 : Oom.Miss true q345 → Oom.Miss true q2823 → Oom.Miss true q3123 → Oom.Miss true q3124 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q4803 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3165 → Oom.Miss true q3166 → Oom.Miss true
     (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2) q4946)) → Oom.Miss true q3169 → False) (q4968 : Oom.Miss true q345) (q4969 : Oom.Miss true q2823) (q4970 : Oom.Miss true q3123) (q4971 : Oom.Miss true q3124)
     (q4972 : Oom.Miss true q3081) (q4973 : Oom.Miss true q3125) (q4974 : Oom.Miss true q3084) (q4975 : Oom.Miss true q2899) (q4976 : Oom.Miss true q4803) (q4977 : Oom.Miss true q3051) (q4978 : Oom.Miss true q3127)
     (q4979 : Oom.Miss true q3129) (q4980 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q4946)) => have q4982 := (fun (q4981 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) =>
     q4966 q4981 :); have q4984 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 6) q3126 rfl q4978 :); have q4985 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 5) q3128 rfl q4979 :); have q4991 := (fun (q4983 : Oom.Holds false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) => have q4989 := (Oom.fuse_pos _ _ _ _ _ _ q4988 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4980 q4983 :);
     (q4967 q4968 q4969 q4970 q4971 q4972 q4973 q4974 q4975 q4976 q4977 q4984 q4985 (@Oom.fuse_pos _ _ _ q3166 _ q3127 q3190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4978 q4983) q4989
     (@Oom.fuse_pos _ _ _ q3169 _ q3129 q3198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4979 q4983) :) :); (Oom.pivot _ _ q4982 q4991 :)
   have q5014 := Oom.fuse_left _ _ _ _ _ _ q746 q2109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5015 := Oom.fuse_left _ _ _ _ _ _ q5014 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5016 := Oom.fuse_cancel _ _ _ _ _ _ q5015 q716 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5017 := Oom.fuse_both _ _ _ _ _ _ q5016 Oom.dotU (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q5019 := Oom.fuse_left _ _ _ _ _ _ q5014 q579 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5020 := Oom.fuse_left _ _ _ _ _ _ q5019 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5021 := Oom.fuse_left _ _ _ _ _ _ q5020 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5022 := Oom.fuse_cancel _ _ _ _ _ _ q5021 q716 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5023 := Oom.fuse_both _ _ _ _ _ _ q5022 Oom.dotU (Int.ofNat 5) (Int.ofNat 1) (Int.ofNat 6) rfl
   have q5027 := fun (q4993 : Oom.Miss false q717 → Oom.Miss false q719 → False)
     (q4994 : Oom.Miss true q2823 → Oom.Miss true q3123 → Oom.Miss true q3124 → Oom.Miss true q3081 → Oom.Miss true q3125 → Oom.Miss true q3084 → Oom.Miss true q2899 → Oom.Miss true q3207 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3165 → Oom.Miss true q3166 → Oom.Miss true q3208 → Oom.Miss true q3169 → False)
     (q4995 : Oom.Miss true q345) (q4996 : Oom.Miss true q2823) (q4997 : Oom.Miss true q3123) (q4998 : Oom.Miss true q3124) (q4999 : Oom.Miss true q3081) (q5000 : Oom.Miss true q3125) (q5001 : Oom.Miss true q3084)
     (q5002 : Oom.Miss true q2899) (q5003 : Oom.Miss true q4803) (q5004 : Oom.Miss true q3051) (q5005 : Oom.Miss true q3164) (q5006 : Oom.Miss true q3165) (q5007 : Oom.Miss true q3166) (q5008 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 2) q4946))) (q5009 : Oom.Miss true q3169) => have q5012 := (fun (q5010 : Oom.Miss false q717) => have q5011 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0)
     (Int.ofNat 1) q719 q717 q345 q742 rfl rfl rfl false false q4995 q5010 :); (q4993 q5010 q5011 :) :); have q5026 := (fun (q5013 : Oom.Holds false q717) => have q5018 := (Oom.fuse_pos _ _ _ _ _ _ q5017 rfl rfl rfl true _ q5003 q5013 :);
     have q5024 := (Oom.fuse_pos _ _ _ _ _ _ q5023 rfl rfl rfl true _ q5008 q5013 :); (q4994 q4996 q4997 q4998 q4999 q5000 q5001 q5002 q5018 q5004 q5005 q5006 q5007 q5024 q5009 :) :); (Oom.pivot _ _ q5012 q5026 :)
   let q5040 := Oom.dot (Int.ofNat 0) Oom.dotU q104
   have q5055 := Oom.fuse_both _ _ _ _ _ _ q4515 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5060 := Oom.fuse_both _ _ _ _ _ _ q4521 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
   have q5068 := fun (q5038 : Oom.Miss true q190 → Oom.Miss true q134 → Oom.Miss true q136 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q188 → Oom.Miss true q139 → Oom.Miss true q191 → Oom.Miss true q140 → False) (q5039 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q5040 → Oom.Miss true q134 → Oom.Miss true q138 → Oom.Miss true q136 → Oom.Miss true q139 → Oom.Miss true q191 → Oom.Miss true q140 → False) (q5041 : Oom.Miss true q190) (q5042 : Oom.Miss true q134)
     (q5043 : Oom.Miss true q136) (q5044 : Oom.Miss true q138) (q5045 : Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5046 : Oom.Miss true q139) (q5047 : Oom.Miss true q191)
     (q5048 : Oom.Miss true q140) (q5049 : Oom.Miss true q49) => have q5051 := (Oom.weaken true true (Int.negSucc 60) (Int.negSucc 59) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q5045 :); have q5053 := (fun
     (q5050 : Oom.Miss true q188) => q5038 q5041 q5042 q5043 q5044 q5051 q5050 q5046 q5047 q5048 :); have q5062 := (Oom.weaken true true (Int.negSucc 119) (Int.negSucc 59) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q5045 :);
     have q5064 := (Oom.weaken true true (Int.negSucc 130) (Int.negSucc 70) q34 rfl q5049 :); have q5067 := (fun (q5054 : Oom.Holds true q188) => have q5056 := (Oom.fuse_pos _ _ _ _ _ _ q5055 rfl rfl rfl true _ Oom.miss_zero q5054 :);
     have q5057 := (Oom.fuse_pos _ _ _ _ _ _ q214 rfl rfl rfl true _ q5049 q5054 :); have q5058 := (Oom.fuse_pos _ _ _ _ _ _ q210 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q5054 :);
     have q5059 := (Oom.fuse_pos _ _ _ _ _ _ q224 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q5054 :); have q5061 := (Oom.fuse_pos _ _ _ _ _ _ q5060 rfl rfl rfl true _ q5045 q5054 :);
     have q5063 := (Oom.fuse_pos _ _ _ _ _ _ q219 rfl rfl rfl true _ q5062 q5054 :); have q5065 := (Oom.fuse_pos _ _ _ _ _ _ q229 rfl rfl rfl true _ q5064 q5054 :); (q5039 q5051 q5056 q5061 q5057 q5058 q5063 q5059 q5065 :) :);
     (Oom.pivot _ _ q5053 q5067 :)
   let q5071 := Oom.dot (Int.ofNat 0) Oom.dotU q243
   have q5086 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
   have q5087 := Oom.fuse_both _ _ _ _ _ _ q5086 q103 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5088 := Oom.fuse_cancel _ _ _ _ _ _ q5087 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5089 := Oom.fuse_both _ _ _ _ _ _ q5088 Oom.dotU (Int.ofNat 0) (Int.negSucc 59) (Int.negSucc 29) rfl
   have q5092 := Oom.fuse_both _ _ _ _ _ _ q123 q103 (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 3) rfl
   have q5093 := Oom.fuse_cancel _ _ _ _ _ _ q5092 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5094 := Oom.fuse_both _ _ _ _ _ _ q5093 Oom.dotU (Int.negSucc 69) (Int.negSucc 59) (Int.negSucc 129) rfl
   have q5099 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.negSucc 60) (Int.negSucc 59) (Int.negSucc 120) rfl
   have q5103 := fun (q5069 : Oom.Miss true q132 → Oom.Miss true q134 → Oom.Miss true q136 → Oom.Miss true q237 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q239 → False) (q5070 : Oom.Miss false q242 → Oom.Miss true q5071 → Oom.Miss true q246 → Oom.Miss true (Oom.dot (Int.negSucc 69) Oom.dotU (Oom.dot
     (Int.negSucc 0) q235 q135)) → Oom.Miss true q132 → Oom.Miss true q248 → Oom.Miss true q2554 → False) (q5072 : Oom.Miss true q190) (q5073 : Oom.Miss true q134) (q5074 : Oom.Miss true q136) (q5075 : Oom.Miss true q138)
     (q5076 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5077 : Oom.Miss true q188) (q5078 : Oom.Miss true q139) (q5079 : Oom.Miss true q191) (q5080 : Oom.Miss true q140) =>
     have q5082 := (Oom.weaken true true (Int.negSucc 59) (Int.negSucc 29) q104 rfl q5072 :); have q5084 := (fun (q5081 : Oom.Miss true q237) => have q5083 := (Oom.fuse_neg _ _ _ _ _ _ q269 rfl rfl rfl true _ q5077 q5081 :);
     (q5069 q5082 q5073 q5074 q5081 q5075 q5076 q5083 :) :); have q5097 := (Oom.weaken true true (Int.negSucc 60) (Int.negSucc 29) q104 rfl q5072 :); have q5100 := (Oom.weaken true true (Int.negSucc 120) (Int.negSucc 59) q133 rfl q5073 :);
     have q5102 := (fun (q5085 : Oom.Holds true q237) => have q5090 := (Oom.fuse_pos _ _ _ _ _ _ q5089 rfl rfl rfl true _ q5072 q5085 :); have q5091 := (Oom.fuse_pos _ _ _ _ _ _ q285 rfl rfl rfl true _ q5078 q5085 :);
     have q5095 := (Oom.fuse_pos _ _ _ _ _ _ q5094 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5079 q5085 :); have q5096 := (Oom.fuse_pos _ _ _ _ _ _ q289 rfl rfl rfl true _ q5080 q5085 :);
     have q5098 := (Oom.fuse_pos _ _ _ _ _ _ q275 rfl rfl rfl false _ q5097 q5085 :); have q5101 := (Oom.fuse_pos _ _ _ _ _ _ q5099 rfl rfl rfl true _ q5100 q5085 :); (q5070 q5098 q5090 q5091 q5095 q5082 q5096 q5101 :) :);
     (Oom.pivot _ _ q5084 q5102 :)
   have q5115 := Oom.fuse_left _ _ _ _ _ _ q273 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5116 := Oom.fuse_cancel _ _ _ _ _ _ q5115 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5117 := Oom.fuse_both _ _ _ _ _ _ q5116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5120 := Oom.fuse_left _ _ _ _ _ _ q278 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5121 := Oom.fuse_cancel _ _ _ _ _ _ q5120 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5122 := Oom.fuse_both _ _ _ _ _ _ q5121 Oom.dotU (Int.negSucc 69) (Int.ofNat 0) (Int.negSucc 69) (@Eq.refl ℤ (Int.negSucc 69))
   have q5127 := fun (q5104 : Oom.Miss false q317 → False) (q5105 : Oom.Miss false q242 → Oom.Miss true q348 → Oom.Miss true q244 → Oom.Miss true q246 → Oom.Miss true (Oom.dot
     (Int.negSucc 69) Oom.dotU q2553) → Oom.Miss true q132 → Oom.Miss true q248 → Oom.Miss true q2554 → False) (q5106 : Oom.Miss false q242) (q5107 : Oom.Miss true q5071) (q5108 : Oom.Miss true q246) (q5109 : Oom.Miss true (Oom.dot
     (Int.negSucc 69) Oom.dotU (Oom.dot (Int.negSucc 0) q235 q135))) (q5110 : Oom.Miss true q132) (q5111 : Oom.Miss true q248) (q5112 : Oom.Miss true q2554) => have q5119 := (Oom.weaken true true (Int.negSucc 64)
     (Int.ofNat 0) q243 rfl q5107 :); have q5125 := (fun (q5114 : Oom.Holds false q317) => have q5118 := (Oom.fuse_pos _ _ _ _ _ _ q5117 rfl rfl rfl true _ q5107 q5114 :); have q5123 := (Oom.fuse_pos _ _ _ _ _ _ q5122 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5109 q5114 :); (q5105 q5106 q5118 q5119 q5108 q5123 q5110 q5111 q5112 :) :); (Oom.pivot _ _ (fun (q5113 : Oom.Miss false q317) => q5104 q5113) q5125 :)
   have q5143 := Oom.fuse_both _ _ _ _ _ _ q625 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5147 := fun (q5129 : Oom.Miss false q5040 → Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False)
     (q5130 : Oom.Miss true q5040 → Oom.Miss true q134 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q188 → Oom.Miss true q136 → Oom.Miss true q139 → Oom.Miss true q191 → Oom.Miss true q140 → False) (q5131 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) (q5132 : Oom.Miss true q5040) (q5133 : Oom.Miss true q134) (q5134 : Oom.Miss true q138) (q5135 : Oom.Miss true q136) (q5136 : Oom.Miss true q139) (q5137 : Oom.Miss true q191) (q5138 : Oom.Miss true q140) =>
     have q5140 := (Oom.weaken true true (Int.negSucc 62) (Int.negSucc 60) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q5131 :); have q5141 := (fun (q5139 : Oom.Miss false q5040) => q5129 q5139 q5140 :); have q5146 := (fun
     (q5142 : Oom.Holds false q5040) => have q5144 := (Oom.fuse_pos _ _ _ _ _ _ q5143 rfl rfl rfl true _ Oom.miss_zero q5142 :); (q5130 q5132 q5133 q5134 q5131 q5144 q5135 q5136 q5137 q5138 :) :); (Oom.pivot _ _ q5141 q5146 :)
   let q5149 := Oom.dot (Int.negSucc 62) Oom.dotU q238
   let q5151 := Oom.dot (Int.negSucc 62) Oom.dotU q249
   have q5157 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 64)
   have q5158 := Oom.fuse_cancel _ _ _ _ _ _ q5157 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5159 := Oom.fuse_both _ _ _ _ _ _ q5158 Oom.dotU (Int.negSucc 0) (Int.negSucc 62) (Int.negSucc 0) rfl
   have q5161 := Oom.fuse_cancel _ _ _ _ _ _ q124 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5162 := Oom.fuse_both _ _ _ _ _ _ q5161 Oom.dotU (Int.negSucc 62) (Int.negSucc 62) (Int.negSucc 125) rfl
   have q5166 := fun (q5148 : Oom.Miss false q5040 → Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q5149 → False)
     (q5150 : Oom.Miss false q242 → Oom.Miss false q5040 → Oom.Miss true q5151 → False) (q5152 : Oom.Miss false q5040) (q5153 : Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) =>
     have q5155 := (fun (q5154 : Oom.Miss true q5149) => q5148 q5152 q5153 q5154 :); have q5163 := (Oom.weaken true true (Int.negSucc 125) (Int.negSucc 62) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q5153 :); have q5165 := (fun
     (q5156 : Oom.Holds true q5149) => have q5160 := (Oom.fuse_pos _ _ _ _ _ _ q5159 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q5156 :); have q5164 := (Oom.fuse_pos _ _ _ _ _ _ q5162 rfl rfl rfl true _ q5163 q5156 :);
     (q5150 q5160 q5152 q5164 :) :); (Oom.pivot _ _ q5155 q5165 :)
   let q5168 := Oom.dot (Int.ofNat 0) Oom.dotU q322
   have q5176 := Oom.fuse_cancel _ _ _ _ _ _ q365 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5177 := Oom.fuse_both _ _ _ _ _ _ q5176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5180 := fun (q5167 : Oom.Miss false q5040 → Oom.Miss false q5168 → Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q5149 → False) (q5169 : Oom.Miss false q317 → False)
     (q5170 : Oom.Miss false q5040) (q5171 : Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5172 : Oom.Miss true q5149) => have q5174 := (fun (q5173 : Oom.Miss false q5168) =>
     q5167 q5170 q5173 q5171 q5172 :); have q5179 := (fun (q5175 : Oom.Holds false q5168) => have q5178 := (Oom.fuse_pos _ _ _ _ _ _ q5177 rfl rfl rfl false _ q5170 q5175 :); (q5169 q5178 :) :); (Oom.pivot _ _ q5174 q5179 :)
   let q5183 := Oom.dot (Int.negSucc 78) Oom.dotU q2331
   have q5193 := fun (q5181 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ)) → False) (q5182 : Oom.Miss false q5040 → Oom.Miss false q5168 → Oom.Miss true (Oom.dot
     (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5183 → False) (q5184 : Oom.Miss false q5040) (q5185 : Oom.Miss false q5168) (q5186 : Oom.Miss true
     (Oom.dot (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5187 : Oom.Miss true q5149) => have q5189 := (fun (q5188 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (shield 65536)) Oom.dotZ))) => q5181 q5188 :); have q5192 := (fun (q5190 : Oom.Holds false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ))) => q5182 q5184 q5185 (@Oom.fuse_pos _ _ _ _ _ _
     (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q124 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5186 q5190) (@Oom.fuse_pos _ _ _ q5183 _ q5149
     (@Oom.fuse_both _ _ _ q2331 _ q238 (@Oom.fuse_cancel _ _ _ q238 _ q238 q1228 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5187 q5190) :);
     (Oom.pivot _ _ q5189 q5192 :)
   let q5196 := Oom.dot (Int.ofNat 0) Oom.dotU q526
   have q5204 := Oom.fuse_cancel _ _ _ _ _ _ q123 q525 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5205 := Oom.fuse_both _ _ _ _ _ _ q5204 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5208 := fun (q5194 : Oom.Miss false q529 → Oom.Miss false q5040 → False) (q5195 : Oom.Miss false q5168 → Oom.Miss false q5040 → Oom.Miss false q5196 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5183 → False) (q5197 : Oom.Miss false q5040) (q5198 : Oom.Miss false q5168) (q5199 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q5200 : Oom.Miss true q5183) => have q5202 := (fun (q5201 : Oom.Miss false q529) => q5194 q5201 q5197 :); have q5207 := (fun (q5203 : Oom.Holds false q529) =>
     have q5206 := (Oom.fuse_pos _ _ _ _ _ _ q5205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5203 :); (q5195 q5198 q5197 q5206 q5199 q5200 :) :);
     (Oom.pivot _ _ q5202 q5207 :)
   have q5209 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card I * q466))
   let q5212 := Oom.dot (Int.ofNat 0) Oom.dotU q557
   have q5220 := Oom.fuse_both _ _ _ _ _ _ q571 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5224 := fun (q5210 : Oom.Miss false q555 → False) (q5211 : Oom.Miss false q5168 → Oom.Miss false q5040 → Oom.Miss false q5212 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5183 → False) (q5213 : Oom.Miss false q5168) (q5214 : Oom.Miss false q5040) (q5215 : Oom.Miss false q5196) (q5216 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q5217 : Oom.Miss true q5183) => have q5222 := (fun (q5219 : Oom.Holds false q555) => have q5221 := (Oom.fuse_pos _ _ _ _ _ _ q5220 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q5215 q5219 :); (q5211 q5213 q5214 q5221 q5216 q5217 :) :); (Oom.pivot _ _ (fun (q5218 : Oom.Miss false q555) => q5210 q5218) q5222 :)
   let q5227 := Oom.dot (Int.ofNat 0) Oom.dotU q582
   have q5235 := Oom.fuse_both _ _ _ _ _ _ q602 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5239 := fun (q5225 : Oom.Miss false q580 → False) (q5226 : Oom.Miss false q5168 → Oom.Miss false q5227 → Oom.Miss false q5212 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5183 → False) (q5228 : Oom.Miss false q5168) (q5229 : Oom.Miss false q5040) (q5230 : Oom.Miss false q5212) (q5231 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q5232 : Oom.Miss true q5183) => have q5237 := (fun (q5234 : Oom.Holds false q580) => have q5236 := (Oom.fuse_pos _ _ _ _ _ _ q5235 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q5229 q5234 :); (q5226 q5228 q5236 q5230 q5231 q5232 :) :); (Oom.pivot _ _ (fun (q5233 : Oom.Miss false q580) => q5225 q5233) q5237 :)
   let q5241 := Oom.dot (Int.ofNat 0) Oom.dotU q718
   have q5253 := fun (q5240 : Oom.Miss false q5241 → Oom.Miss false q5168 → False) (q5242 : Oom.Miss false q5227 → Oom.Miss false q5212 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536))
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU q721) → False) (q5243 : Oom.Miss false q5168) (q5244 : Oom.Miss false q5227) (q5245 : Oom.Miss false q5212) (q5246 : Oom.Miss true (Oom.dot
     (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q5247 : Oom.Miss true q5183) => have q5249 := (fun (q5248 : Oom.Miss false q5241) => q5240 q5248 q5243 :);
     have q5252 := (fun (q5250 : Oom.Holds false q5241) => q5242 q5244 q5245 q5246 (@Oom.fuse_pos _ _ _ _ q5241 q5183 (@Oom.fuse_both _ _ _ q721 q718 q2331 q2534 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 78))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5247 q5250) :); (Oom.pivot _ _ q5249 q5252 :)
   have q5254 := And.right (And.right (@Oom.Laws.L_add_up q3 q4 _ rfl))
   let q5257 := Oom.dot (Int.negSucc 78) Oom.dotU q765
   have q5264 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.negSucc 78) (Int.ofNat 0) (Int.negSucc 78) rfl
   have q5268 := fun (q5255 : Oom.Miss false q763 → False) (q5256 : Oom.Miss false q5227 → Oom.Miss false q5212 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5257 → False) (q5258 : Oom.Miss false q5227) (q5259 : Oom.Miss false q5212) (q5260 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q5261 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU q721)) => have q5266 := (fun (q5263 : Oom.Holds false q763) => have q5265 := (Oom.fuse_pos _ _ _ _ _ _ q5264 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5261 q5263 :); (q5256 q5258 q5259 q5260 q5265 :) :); (Oom.pivot _ _ (fun (q5262 : Oom.Miss false q763) => q5255 q5262) q5266 :)
   let q5271 := Oom.dot (Int.ofNat 0) Oom.dotU q1065
   have q5279 := Oom.fuse_cancel _ _ _ _ _ _ q123 q1064 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5280 := Oom.fuse_both _ _ _ _ _ _ q5279 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5283 := fun (q5269 : Oom.Miss false q1068 → Oom.Miss false q5227 → False) (q5270 : Oom.Miss false q5271 → Oom.Miss false q5212 → Oom.Miss false q5227 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5257 → False) (q5272 : Oom.Miss false q5227) (q5273 : Oom.Miss false q5212) (q5274 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q5275 : Oom.Miss true q5257) => have q5277 := (fun (q5276 : Oom.Miss false q1068) => q5269 q5276 q5272 :); have q5282 := (fun (q5278 : Oom.Holds false q1068) =>
     have q5281 := (Oom.fuse_pos _ _ _ _ _ _ q5280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5278 :); (q5270 q5281 q5273 q5272 q5274 q5275 :) :);
     (Oom.pivot _ _ q5277 q5282 :)
   have q5284 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q16))
   let q5286 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1093 q557)
   let q5288 := Oom.dot (Int.ofNat 0) Oom.dotU q1094
   have q5297 := Oom.fuse_right _ _ _ _ _ _ q123 q554 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5298 := Oom.fuse_cancel _ _ _ _ _ _ q5297 q1093 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5299 := Oom.fuse_both _ _ _ _ _ _ q5298 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5302 := fun (q5285 : Oom.Miss false q5286 → Oom.Miss false q5271 → False) (q5287 : Oom.Miss false q5288 → Oom.Miss false q5227 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536))
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5257 → False) (q5289 : Oom.Miss false q5271) (q5290 : Oom.Miss false q5212) (q5291 : Oom.Miss false q5227) (q5292 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q5293 : Oom.Miss true q5257) => have q5295 := (fun (q5294 : Oom.Miss false q5286) => q5285 q5294 q5289 :); have q5301 := (fun
     (q5296 : Oom.Holds false q5286) => have q5300 := (Oom.fuse_pos _ _ _ _ _ _ q5299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q5290 q5296 :); (q5287 q5300 q5291 q5292 q5293 :) :); (Oom.pivot _ _ q5295 q5301 :)
   have q5303 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q17))
   let q5305 := Oom.dot (Int.negSucc 79) Oom.dotU q1123
   have q5316 := fun (q5304 : Oom.Miss false q5288 → Oom.Miss false q5227 → Oom.Miss true q5305 → False) (q5306 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 (Oom.dot (Int.ofNat 1) q761 Oom.dotZ))) → False) (q5307 : Oom.Miss false q5288) (q5308 : Oom.Miss false q5227) (q5309 : Oom.Miss true
     (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q5310 : Oom.Miss true q5257) => have q5312 := (fun (q5311 : Oom.Miss true q5305) =>
     q5304 q5307 q5308 q5311 :); have q5315 := (fun (q5313 : Oom.Holds true q5305) => q5306 (@Oom.fuse_pos _ _ _ _ q5305 _ (@Oom.fuse_both _ _ _ _ q1123 _ q1140 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 78))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5309 q5313) (@Oom.fuse_pos _ _ _ _ q5305 q5257 (@Oom.fuse_both _ _ _ _ q1123 q765 q1145 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 78))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5310 q5313) :); (Oom.pivot _ _ q5312 q5315 :)
   let q5318 := Oom.dot (Int.negSucc 79) Oom.dotU q1152
   have q5328 := fun (q5317 : Oom.Miss false q5288 → Oom.Miss false q5227 → Oom.Miss true q5318 → False) (q5319 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 q1123)) → Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 Oom.dotZ)) → False) (q5320 : Oom.Miss false q5288) (q5321 : Oom.Miss false q5227) (q5322 : Oom.Miss true q5305) => have q5324 := (fun (q5323 : Oom.Miss true q5318) =>
     q5317 q5320 q5321 q5323 :); have q5327 := (fun (q5325 : Oom.Holds true q5318) => q5319 (@Oom.fuse_pos _ _ _ _ q5318 q5305 (@Oom.fuse_both _ _ _ _ q1152 q1123 q1168 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5322 q5325) (@Oom.fuse_pos _ _ _ _ q5318 _ (@Oom.fuse_both _ _ _ _ q1152 _ (@Oom.fuse_cancel _ _ _ _ _ _ q2169 q1151 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q5325) :); (Oom.pivot _ _ q5324 q5327 :)
   let q5330 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1178 q1152)
   let q5332 := Oom.dot (Int.negSucc 79) Oom.dotU q1179
   have q5339 := Oom.fuse_right _ _ _ _ _ _ q123 q1151 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5340 := Oom.fuse_cancel _ _ _ _ _ _ q5339 q1178 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5341 := Oom.fuse_both _ _ _ _ _ _ q5340 Oom.dotU (Int.negSucc 79) (Int.ofNat 0) (Int.negSucc 79) rfl
   have q5344 := fun (q5329 : Oom.Miss false q5330 → Oom.Miss false q5288 → False) (q5331 : Oom.Miss false q5227 → Oom.Miss true q5332 → False) (q5333 : Oom.Miss false q5288) (q5334 : Oom.Miss false q5227) (q5335 : Oom.Miss true q5318) =>
     have q5337 := (fun (q5336 : Oom.Miss false q5330) => q5329 q5336 q5333 :); have q5343 := (fun (q5338 : Oom.Holds false q5330) => have q5342 := (Oom.fuse_pos _ _ _ _ _ _ q5341 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q5335 q5338 :); (q5331 q5334 q5342 :) :); (Oom.pivot _ _ q5337 q5343 :)
   have q5345 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q20))
   let q5348 := Oom.dot (Int.ofNat 0) Oom.dotU q1507
   have q5354 := Oom.fuse_cancel _ _ _ _ _ _ q123 q1506 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5355 := Oom.fuse_both _ _ _ _ _ _ q5354 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5358 := fun (q5346 : Oom.Miss false q1510 → Oom.Miss false q5227 → False) (q5347 : Oom.Miss false q5227 → Oom.Miss false q5348 → Oom.Miss true q5332 → False) (q5349 : Oom.Miss false q5227) (q5350 : Oom.Miss true q5332) =>
     have q5352 := (fun (q5351 : Oom.Miss false q1510) => q5346 q5351 q5349 :); have q5357 := (fun (q5353 : Oom.Holds false q1510) => have q5356 := (Oom.fuse_pos _ _ _ _ _ _ q5355 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5353 :); (q5347 q5349 q5356 q5350 :) :); (Oom.pivot _ _ q5352 q5357 :)
   have q5359 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q25))
   let q5362 := Oom.dot (Int.ofNat 0) Oom.dotU q1534
   have q5369 := Oom.fuse_both _ _ _ _ _ _ q1547 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5372 := fun (q5360 : Oom.Miss false q1532 → False) (q5361 : Oom.Miss false q5227 → Oom.Miss false q5362 → Oom.Miss true q5332 → False) (q5363 : Oom.Miss false q5227) (q5364 : Oom.Miss false q5348) (q5365 : Oom.Miss true q5332) =>
     have q5367 := (fun (q5366 : Oom.Miss false q1532) => q5360 q5366 :); have q5371 := (fun (q5368 : Oom.Holds false q1532) => have q5370 := (Oom.fuse_pos _ _ _ _ _ _ q5369 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q5364 q5368 :); (q5361 q5363 q5370 q5365 :) :); (Oom.pivot _ _ q5367 q5371 :)
   let q5375 := Oom.dot (Int.ofNat 0) Oom.dotU q1919
   have q5382 := Oom.fuse_cancel _ _ _ _ _ _ q123 q1893 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5383 := Oom.fuse_both _ _ _ _ _ _ q5382 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5386 := fun (q5373 : Oom.Miss false q1896 → Oom.Miss false q5227 → False) (q5374 : Oom.Miss false q5375 → Oom.Miss false q5362 → Oom.Miss true q5332 → False) (q5376 : Oom.Miss false q5227) (q5377 : Oom.Miss false q5362)
     (q5378 : Oom.Miss true q5332) => have q5380 := (fun (q5379 : Oom.Miss false q1896) => q5373 q5379 q5376 :); have q5385 := (fun (q5381 : Oom.Holds false q1896) => have q5384 := (Oom.fuse_pos _ _ _ _ _ _ q5383 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5381 :); (q5374 q5384 q5377 q5378 :) :); (Oom.pivot _ _ q5380 q5385 :)
   have q5387 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1892))
   let q5390 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1918 Oom.dotZ)
   have q5397 := Oom.fuse_right _ _ _ _ _ _ q123 q1893 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5398 := Oom.fuse_cancel _ _ _ _ _ _ q5397 q1918 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5399 := Oom.fuse_both _ _ _ _ _ _ q5398 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5402 := fun (q5388 : Oom.Miss false q1920 → False) (q5389 : Oom.Miss false q5390 → Oom.Miss false q5362 → Oom.Miss true q5332 → False) (q5391 : Oom.Miss false q5375) (q5392 : Oom.Miss false q5362) (q5393 : Oom.Miss true q5332) =>
     have q5395 := (fun (q5394 : Oom.Miss false q1920) => q5388 q5394 :); have q5401 := (fun (q5396 : Oom.Holds false q1920) => have q5400 := (Oom.fuse_pos _ _ _ _ _ _ q5399 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q5391 q5396 :); (q5389 q5400 q5392 q5393 :) :); (Oom.pivot _ _ q5395 q5401 :)
   let q5405 := Oom.dot (Int.ofNat 0) Oom.dotU q1964
   have q5412 := Oom.fuse_cancel _ _ _ _ _ _ q123 q1939 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5413 := Oom.fuse_both _ _ _ _ _ _ q5412 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5416 := fun (q5403 : Oom.Miss false q1942 → Oom.Miss false q5390 → False) (q5404 : Oom.Miss false q5405 → Oom.Miss false q5362 → Oom.Miss true q5332 → False) (q5406 : Oom.Miss false q5390) (q5407 : Oom.Miss false q5362)
     (q5408 : Oom.Miss true q5332) => have q5410 := (fun (q5409 : Oom.Miss false q1942) => q5403 q5409 q5406 :); have q5415 := (fun (q5411 : Oom.Holds false q1942) => have q5414 := (Oom.fuse_pos _ _ _ _ _ _ q5413 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5411 :); (q5404 q5414 q5407 q5408 :) :); (Oom.pivot _ _ q5410 q5415 :)
   have q5417 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card Bool * q1917))
   let q5420 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1963 Oom.dotZ)
   have q5427 := Oom.fuse_right _ _ _ _ _ _ q123 q1939 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5428 := Oom.fuse_cancel _ _ _ _ _ _ q5427 q1963 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5429 := Oom.fuse_both _ _ _ _ _ _ q5428 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5432 := fun (q5418 : Oom.Miss false q1965 → False) (q5419 : Oom.Miss false q5420 → Oom.Miss false q5362 → Oom.Miss true q5332 → False) (q5421 : Oom.Miss false q5405) (q5422 : Oom.Miss false q5362) (q5423 : Oom.Miss true q5332) =>
     have q5425 := (fun (q5424 : Oom.Miss false q1965) => q5418 q5424 :); have q5431 := (fun (q5426 : Oom.Holds false q1965) => have q5430 := (Oom.fuse_pos _ _ _ _ _ _ q5429 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q5421 q5426 :); (q5419 q5430 q5422 q5423 :) :); (Oom.pivot _ _ q5425 q5431 :)
   let q5435 := Oom.dot (Int.ofNat 0) Oom.dotU q2003
   have q5442 := Oom.fuse_cancel _ _ _ _ _ _ q123 q2002 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5443 := Oom.fuse_both _ _ _ _ _ _ q5442 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5446 := fun (q5433 : Oom.Miss false q2006 → Oom.Miss false q5420 → False) (q5434 : Oom.Miss false q5435 → Oom.Miss false q5362 → Oom.Miss true q5332 → False) (q5436 : Oom.Miss false q5420) (q5437 : Oom.Miss false q5362)
     (q5438 : Oom.Miss true q5332) => have q5440 := (fun (q5439 : Oom.Miss false q2006) => q5433 q5439 q5436 :); have q5445 := (fun (q5441 : Oom.Holds false q2006) => have q5444 := (Oom.fuse_pos _ _ _ _ _ _ q5443 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5441 :); (q5434 q5444 q5437 q5438 :) :); (Oom.pivot _ _ q5440 q5445 :)
   have q5447 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card Bool * q1962))
   let q5450 := Oom.dot (Int.ofNat 0) Oom.dotU q2026
   have q5457 := Oom.fuse_both _ _ _ _ _ _ q2034 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5460 := fun (q5448 : Oom.Miss false q2024 → False) (q5449 : Oom.Miss false q5450 → Oom.Miss false q5362 → Oom.Miss true q5332 → False) (q5451 : Oom.Miss false q5435) (q5452 : Oom.Miss false q5362) (q5453 : Oom.Miss true q5332) =>
     have q5455 := (fun (q5454 : Oom.Miss false q2024) => q5448 q5454 :); have q5459 := (fun (q5456 : Oom.Holds false q2024) => have q5458 := (Oom.fuse_pos _ _ _ _ _ _ q5457 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q5451 q5456 :); (q5449 q5458 q5452 q5453 :) :); (Oom.pivot _ _ q5455 q5459 :)
   let q5462 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2052 q1534)
   let q5464 := Oom.dot (Int.ofNat 0) Oom.dotU q2053
   have q5471 := Oom.fuse_right _ _ _ _ _ _ q123 q1531 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5472 := Oom.fuse_cancel _ _ _ _ _ _ q5471 q2052 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5473 := Oom.fuse_both _ _ _ _ _ _ q5472 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5476 := fun (q5461 : Oom.Miss false q5462 → Oom.Miss false q5450 → False) (q5463 : Oom.Miss false q5464 → Oom.Miss true q5332 → False) (q5465 : Oom.Miss false q5450) (q5466 : Oom.Miss false q5362) (q5467 : Oom.Miss true q5332) =>
     have q5469 := (fun (q5468 : Oom.Miss false q5462) => q5461 q5468 q5465 :); have q5475 := (fun (q5470 : Oom.Holds false q5462) => have q5474 := (Oom.fuse_pos _ _ _ _ _ _ q5473 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q5466 q5470 :); (q5463 q5474 q5467 :) :); (Oom.pivot _ _ q5469 q5475 :)
   have q5477 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q29))
   let q5479 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2073 q1179)
   have q5486 := Oom.fuse_right _ _ _ _ _ _ q123 q1178 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5487 := Oom.fuse_cancel _ _ _ _ _ _ q5486 q2073 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5488 := Oom.fuse_both _ _ _ _ _ _ q5487 Oom.dotU (Int.negSucc 79) (Int.ofNat 0) (Int.negSucc 79) rfl
   have q5491 := fun (q5478 : Oom.Miss false q5479 → Oom.Miss false q5464 → False) (q5480 : Oom.Miss true q2075 → False) (q5481 : Oom.Miss false q5464) (q5482 : Oom.Miss true q5332) => have q5484 := (fun (q5483 : Oom.Miss false q5479) =>
     q5478 q5483 q5481 :); have q5490 := (fun (q5485 : Oom.Holds false q5479) => have q5489 := (Oom.fuse_pos _ _ _ _ _ _ q5488 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5482 q5485 :); (q5480 q5489 :) :);
     (Oom.pivot _ _ q5484 q5490 :)
   have q5492 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q30))
   have q5517 := fun (q5507 : Oom.Miss false q242 → Oom.Miss false q5040 → Oom.Miss false q5168 → Oom.Miss true q5151 → False) (q5508 : Oom.Miss false q317 → False) (q5509 : Oom.Miss false q242) (q5510 : Oom.Miss false q5040)
     (q5511 : Oom.Miss true q5151) => have q5513 := (fun (q5512 : Oom.Miss false q5168) => q5507 q5509 q5510 q5512 q5511 :); have q5516 := (fun (q5514 : Oom.Holds false q5168) =>
     have q5515 := (Oom.fuse_pos _ _ _ _ _ _ q5177 rfl rfl rfl false _ q5510 q5514 :); (q5508 q5515 :) :); (Oom.pivot _ _ q5513 q5516 :)
   have q5527 := Oom.fuse_cancel _ _ _ _ _ _ q4443 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5528 := Oom.fuse_both _ _ _ _ _ _ q5527 Oom.dotU (Int.ofNat 17) (Int.negSucc 79) (Int.negSucc 0) rfl
   have q5531 := Oom.fuse_both _ _ _ _ _ _ q2663 Oom.dotU (Int.negSucc 0) (Int.negSucc 79) (Int.negSucc 80) rfl
   have q5533 := Oom.fuse_both _ _ _ _ _ _ q2659 Oom.dotU (Int.ofNat 17) (Int.negSucc 79) (Int.negSucc 62) rfl
   have q5536 := fun (q5518 : Oom.Miss false q2173 → False) (q5519 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2116) → Oom.Miss false q242 → Oom.Miss false q5040 → Oom.Miss false q5168 → Oom.Miss true (Oom.dot
     (Int.negSucc 0) Oom.dotU q2615) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2622) → False) (q5520 : Oom.Miss false q242) (q5521 : Oom.Miss false q5040) (q5522 : Oom.Miss false q5168) (q5523 : Oom.Miss true q5151) =>
     have q5525 := (fun (q5524 : Oom.Miss false q2173) => q5518 q5524 :); have q5530 := (Oom.weaken true false (Int.negSucc 80) (Int.negSucc 0) q241 rfl q5520 :); have q5535 := (fun (q5526 : Oom.Holds false q2173) =>
     have q5529 := (Oom.fuse_pos _ _ _ _ _ _ q5528 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q5526 :); have q5532 := (Oom.fuse_pos _ _ _ _ _ _ q5531 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5530 q5526 :); have q5534 := (Oom.fuse_pos _ _ _ _ _ _ q5533 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5523 q5526 :);
     (q5519 q5529 q5520 q5521 q5522 q5532 q5534 :) :); (Oom.pivot _ _ q5525 q5535 :)
   have q5552 := fun (q5537 : Oom.Miss false q2670 → False) (q5538 : Oom.Miss false q2120 → Oom.Miss false q2672 → Oom.Miss false q5040 → Oom.Miss false q5168 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q2673) → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q2686) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2689) → False) (q5539 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2116)) (q5540 : Oom.Miss false q242) (q5541 : Oom.Miss false q5040)
     (q5542 : Oom.Miss false q5168) (q5543 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q2615)) (q5544 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2622)) => have q5546 := (fun (q5545 : Oom.Miss false q2670) => q5537 q5545 :);
     have q5548 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 17) q2116 rfl q5539 :); have q5551 := (fun (q5547 : Oom.Holds false q2670) => have q5549 := (Oom.fuse_pos _ _ _ _ _ _ q2705 rfl rfl rfl false _ q5540 q5547 :);
     (q5538 q5548 q5549 q5541 q5542 (@Oom.fuse_pos _ _ _ _ q2670 _ (@Oom.fuse_both _ _ _ q2673 _ q2615 q2708 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5543 q5547)
     (@Oom.fuse_pos _ _ _ _ q2670 _ (@Oom.fuse_both _ _ _ q2686 _ q2622 q2737 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5544 q5547) (@Oom.fuse_pos _ _ _ _ q2670 _
     (@Oom.fuse_both _ _ _ q2689 _ q2116 q2741 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5539 q5547) :) :); (Oom.pivot _ _ q5546 q5551 :)
   have q5568 := fun (q5553 : Oom.Miss false q2210 → False) (q5554 : Oom.Miss false q2120 → Oom.Miss false q2122 → Oom.Miss false q5040 → Oom.Miss false q5168 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q2117) → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q2757) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2759) → False) (q5555 : Oom.Miss false q2120) (q5556 : Oom.Miss false q2672) (q5557 : Oom.Miss false q5040) (q5558 : Oom.Miss false q5168)
     (q5559 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q2673)) (q5560 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2686)) (q5561 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2689)) => have q5563 := (fun
     (q5562 : Oom.Miss false q2210) => q5553 q5562 :); have q5567 := (fun (q5564 : Oom.Holds false q2210) => have q5565 := (Oom.fuse_pos _ _ _ _ _ _ q2776 rfl rfl rfl false _ q5556 q5564 :); (q5554 q5555 q5565 q5557 q5558
     (@Oom.fuse_pos _ _ _ _ q2210 _ (@Oom.fuse_both _ _ _ q2117 _ q2673 q2779 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5559 q5564) (@Oom.fuse_pos _ _ _ _ q2210 _
     (@Oom.fuse_both _ _ _ q2757 _ q2686 q2810 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5560 q5564) (@Oom.fuse_pos _ _ _ _ q2210 _
     (@Oom.fuse_both _ _ _ q2759 _ q2689 q2815 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5561 q5564) :) :); (Oom.pivot _ _ q5563 q5567 :)
   let q5571 := Oom.dot (Int.negSucc 0) Oom.dotU q2110
   have q5582 := Oom.fuse_both _ _ _ _ _ _ q2853 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q5584 := Oom.fuse_both _ _ _ _ _ _ q2883 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q5586 := Oom.fuse_both _ _ _ _ _ _ q2888 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q5589 := fun (q5569 : Oom.Miss false q2118 → Oom.Miss false q2120 → Oom.Miss false q2122 → False) (q5570 : Oom.Miss false q5040 → Oom.Miss false q5168 → Oom.Miss true q5571 → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q2834) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2836) → False) (q5572 : Oom.Miss false q2120) (q5573 : Oom.Miss false q2122) (q5574 : Oom.Miss false q5040) (q5575 : Oom.Miss false q5168)
     (q5576 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q2117)) (q5577 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2757)) (q5578 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2759)) => have q5580 := (fun
     (q5579 : Oom.Miss false q2118) => q5569 q5579 q5572 q5573 :); have q5588 := (fun (q5581 : Oom.Holds false q2118) => have q5583 := (Oom.fuse_pos _ _ _ _ _ _ q5582 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q5576 q5581 :); have q5585 := (Oom.fuse_pos _ _ _ _ _ _ q5584 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5577 q5581 :); have q5587 := (Oom.fuse_pos _ _ _ _ _ _ q5586
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5578 q5581 :); (q5570 q5574 q5575 q5583 q5585 q5587 :) :); (Oom.pivot _ _ q5580 q5588 :)
   let q5592 := Oom.dot (Int.ofNat 1) Oom.dotU q2898
   let q5593 := Oom.dot (Int.ofNat 1) Oom.dotU q2900
   have q5604 := fun (q5590 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ)) → False)
     (q5591 : Oom.Miss false q5040 → Oom.Miss false q5168 → Oom.Miss true q5571 → Oom.Miss true q5592 → Oom.Miss true q5593 → False) (q5594 : Oom.Miss false q5040) (q5595 : Oom.Miss false q5168) (q5596 : Oom.Miss true q5571)
     (q5597 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2834)) (q5598 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2836)) => have q5600 := (fun (q5599 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L (shield 65536)) Oom.dotZ))) => q5590 q5599 :); have q5603 := (fun (q5601 : Oom.Holds false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ))) => q5591 q5594 q5595 q5596
     (@Oom.fuse_pos _ _ _ q5592 _ _ (@Oom.fuse_both _ _ _ q2898 _ q2834 q2919 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5597 q5601) (@Oom.fuse_pos _ _ _ q5593 _ _
     (@Oom.fuse_both _ _ _ q2900 _ q2836 q2923 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5598 q5601) :); (Oom.pivot _ _ q5600 q5603 :)
   have q5617 := fun (q5605 : Oom.Miss false q529 → Oom.Miss false q5040 → False) (q5606 : Oom.Miss false q5168 → Oom.Miss false q5040 → Oom.Miss false q5196 → Oom.Miss true q5571 → Oom.Miss true q5592 → Oom.Miss true q5593 → False)
     (q5607 : Oom.Miss false q5040) (q5608 : Oom.Miss false q5168) (q5609 : Oom.Miss true q5571) (q5610 : Oom.Miss true q5592) (q5611 : Oom.Miss true q5593) => have q5613 := (fun (q5612 : Oom.Miss false q529) => q5605 q5612 q5607 :);
     have q5616 := (fun (q5614 : Oom.Holds false q529) => have q5615 := (Oom.fuse_pos _ _ _ _ _ _ q5205 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5614 :); (q5606 q5608 q5607 q5615 q5609 q5610 q5611 :) :);
     (Oom.pivot _ _ q5613 q5616 :)
   have q5631 := fun (q5618 : Oom.Miss false q555 → False) (q5619 : Oom.Miss false q5168 → Oom.Miss false q5040 → Oom.Miss false q5212 → Oom.Miss true q5571 → Oom.Miss true q5592 → Oom.Miss true q5593 → False) (q5620 : Oom.Miss false q5168)
     (q5621 : Oom.Miss false q5040) (q5622 : Oom.Miss false q5196) (q5623 : Oom.Miss true q5571) (q5624 : Oom.Miss true q5592) (q5625 : Oom.Miss true q5593) => have q5629 := (fun (q5627 : Oom.Holds false q555) =>
     have q5628 := (Oom.fuse_pos _ _ _ _ _ _ q5220 rfl rfl rfl false _ q5622 q5627 :); (q5619 q5620 q5621 q5628 q5623 q5624 q5625 :) :); (Oom.pivot _ _ (fun (q5626 : Oom.Miss false q555) => q5618 q5626) q5629 :)
   have q5645 := fun (q5632 : Oom.Miss false q580 → False) (q5633 : Oom.Miss false q5168 → Oom.Miss false q5227 → Oom.Miss false q5212 → Oom.Miss true q5571 → Oom.Miss true q5592 → Oom.Miss true q5593 → False) (q5634 : Oom.Miss false q5168)
     (q5635 : Oom.Miss false q5040) (q5636 : Oom.Miss false q5212) (q5637 : Oom.Miss true q5571) (q5638 : Oom.Miss true q5592) (q5639 : Oom.Miss true q5593) => have q5643 := (fun (q5641 : Oom.Holds false q580) =>
     have q5642 := (Oom.fuse_pos _ _ _ _ _ _ q5235 rfl rfl rfl false _ q5635 q5641 :); (q5633 q5634 q5642 q5636 q5637 q5638 q5639 :) :); (Oom.pivot _ _ (fun (q5640 : Oom.Miss false q580) => q5632 q5640) q5643 :)
   have q5659 := fun (q5646 : Oom.Miss false q5241 → Oom.Miss false q5168 → False) (q5647 : Oom.Miss false q5227 → Oom.Miss false q5212 → Oom.Miss true q5571 → Oom.Miss true q5592 → Oom.Miss true (Oom.dot
     (Int.ofNat 1) Oom.dotU q3206) → False) (q5648 : Oom.Miss false q5168) (q5649 : Oom.Miss false q5227) (q5650 : Oom.Miss false q5212) (q5651 : Oom.Miss true q5571) (q5652 : Oom.Miss true q5592) (q5653 : Oom.Miss true q5593) =>
     have q5655 := (fun (q5654 : Oom.Miss false q5241) => q5646 q5654 q5648 :); have q5658 := (fun (q5656 : Oom.Holds false q5241) => q5647 q5649 q5650 q5651 q5652 (@Oom.fuse_pos _ _ _ _ q5241 q5593
     (@Oom.fuse_both _ _ _ q3206 q718 q2900 q3230 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5653 q5656) :); (Oom.pivot _ _ q5655 q5658 :)
   let q5662 := Oom.dot (Int.ofNat 1) Oom.dotU q3244
   have q5670 := Oom.fuse_both _ _ _ _ _ _ q3264 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q5674 := fun (q5660 : Oom.Miss false q763 → False) (q5661 : Oom.Miss false q5227 → Oom.Miss false q5212 → Oom.Miss true q5571 → Oom.Miss true q5592 → Oom.Miss true q5662 → False) (q5663 : Oom.Miss false q5227)
     (q5664 : Oom.Miss false q5212) (q5665 : Oom.Miss true q5571) (q5666 : Oom.Miss true q5592) (q5667 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q3206)) => have q5672 := (fun (q5669 : Oom.Holds false q763) =>
     have q5671 := (Oom.fuse_pos _ _ _ _ _ _ q5670 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5667 q5669 :); (q5661 q5663 q5664 q5665 q5666 q5671 :) :);
     (Oom.pivot _ _ (fun (q5668 : Oom.Miss false q763) => q5660 q5668) q5672 :)
   have q5687 := fun (q5675 : Oom.Miss false q1068 → Oom.Miss false q5227 → False) (q5676 : Oom.Miss false q5271 → Oom.Miss false q5212 → Oom.Miss false q5227 → Oom.Miss true q5571 → Oom.Miss true q5592 → Oom.Miss true q5662 → False)
     (q5677 : Oom.Miss false q5227) (q5678 : Oom.Miss false q5212) (q5679 : Oom.Miss true q5571) (q5680 : Oom.Miss true q5592) (q5681 : Oom.Miss true q5662) => have q5683 := (fun (q5682 : Oom.Miss false q1068) => q5675 q5682 q5677 :);
     have q5686 := (fun (q5684 : Oom.Holds false q1068) => have q5685 := (Oom.fuse_pos _ _ _ _ _ _ q5280 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5684 :); (q5676 q5685 q5678 q5677 q5679 q5680 q5681 :) :);
     (Oom.pivot _ _ q5683 q5686 :)
   have q5701 := fun (q5688 : Oom.Miss false q5286 → Oom.Miss false q5271 → False) (q5689 : Oom.Miss false q5288 → Oom.Miss false q5227 → Oom.Miss true q5571 → Oom.Miss true q5592 → Oom.Miss true q5662 → False)
     (q5690 : Oom.Miss false q5271) (q5691 : Oom.Miss false q5212) (q5692 : Oom.Miss false q5227) (q5693 : Oom.Miss true q5571) (q5694 : Oom.Miss true q5592) (q5695 : Oom.Miss true q5662) => have q5697 := (fun
     (q5696 : Oom.Miss false q5286) => q5688 q5696 q5690 :); have q5700 := (fun (q5698 : Oom.Holds false q5286) => have q5699 := (Oom.fuse_pos _ _ _ _ _ _ q5299 rfl rfl rfl false _ q5691 q5698 :); (q5689 q5699 q5692 q5693 q5694 q5695 :) :);
     (Oom.pivot _ _ q5697 q5700 :)
   let q5703 := Oom.dot (Int.ofNat 0) Oom.dotU q3562
   have q5715 := fun (q5702 : Oom.Miss false q5288 → Oom.Miss false q5227 → Oom.Miss true q5703 → Oom.Miss true q5571 → False) (q5704 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 (Oom.dot (Int.ofNat 1) q761 Oom.dotZ))) → False) (q5705 : Oom.Miss false q5288) (q5706 : Oom.Miss false q5227)
     (q5707 : Oom.Miss true q5571) (q5708 : Oom.Miss true q5592) (q5709 : Oom.Miss true q5662) => have q5711 := (fun (q5710 : Oom.Miss true q5703) => q5702 q5705 q5706 q5710 q5707 :); have q5714 := (fun (q5712 : Oom.Holds true q5703) =>
     q5704 (@Oom.fuse_pos _ _ _ _ q5703 q5592 (@Oom.fuse_both _ _ _ _ q3562 q2898 q3580 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5708 q5712) (@Oom.fuse_pos _ _ _ _ q5703 q5662
     (@Oom.fuse_both _ _ _ _ q3562 q3244 q3585 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5709 q5712) :); (Oom.pivot _ _ q5711 q5714 :)
   let q5717 := Oom.dot (Int.ofNat 0) Oom.dotU q3591
   have q5728 := fun (q5716 : Oom.Miss false q5288 → Oom.Miss false q5227 → Oom.Miss true q5717 → False) (q5718 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 q1123)) → Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 Oom.dotZ)) → False) (q5719 : Oom.Miss false q5288) (q5720 : Oom.Miss false q5227) (q5721 : Oom.Miss true q5703) (q5722 : Oom.Miss true q5571) => have q5724 := (fun
     (q5723 : Oom.Miss true q5717) => q5716 q5719 q5720 q5723 :); have q5727 := (fun (q5725 : Oom.Holds true q5717) => q5718 (@Oom.fuse_pos _ _ _ _ q5717 q5703 (@Oom.fuse_both _ _ _ _ q3591 q3562 q3609 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5721 q5725) (@Oom.fuse_pos _ _ _ _ q5717 q5571 (@Oom.fuse_both _ _ _ _ q3591 q2110 q3613 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5722 q5725) :); (Oom.pivot _ _ q5724 q5727 :)
   let q5731 := Oom.dot (Int.ofNat 0) Oom.dotU q3619
   have q5738 := Oom.fuse_right _ _ _ _ _ _ q3064 q1151 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5739 := Oom.fuse_cancel _ _ _ _ _ _ q5738 q1178 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5740 := Oom.fuse_both _ _ _ _ _ _ q5739 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5743 := fun (q5729 : Oom.Miss false q5330 → Oom.Miss false q5288 → False) (q5730 : Oom.Miss false q5227 → Oom.Miss true q5731 → False) (q5732 : Oom.Miss false q5288) (q5733 : Oom.Miss false q5227) (q5734 : Oom.Miss true q5717) =>
     have q5736 := (fun (q5735 : Oom.Miss false q5330) => q5729 q5735 q5732 :); have q5742 := (fun (q5737 : Oom.Holds false q5330) => have q5741 := (Oom.fuse_pos _ _ _ _ _ _ q5740 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q5734 q5737 :); (q5730 q5733 q5741 :) :); (Oom.pivot _ _ q5736 q5742 :)
   have q5753 := fun (q5744 : Oom.Miss false q1510 → Oom.Miss false q5227 → False) (q5745 : Oom.Miss false q5227 → Oom.Miss false q5348 → Oom.Miss true q5731 → False) (q5746 : Oom.Miss false q5227) (q5747 : Oom.Miss true q5731) =>
     have q5749 := (fun (q5748 : Oom.Miss false q1510) => q5744 q5748 q5746 :); have q5752 := (fun (q5750 : Oom.Holds false q1510) => have q5751 := (Oom.fuse_pos _ _ _ _ _ _ q5355 rfl rfl rfl false _ (Oom.miss_neg false
     (Int.negSucc 0) rfl) q5750 :); (q5745 q5746 q5751 q5747 :) :); (Oom.pivot _ _ q5749 q5752 :)
   have q5764 := fun (q5754 : Oom.Miss false q1532 → False) (q5755 : Oom.Miss false q5227 → Oom.Miss false q5362 → Oom.Miss true q5731 → False) (q5756 : Oom.Miss false q5227) (q5757 : Oom.Miss false q5348) (q5758 : Oom.Miss true q5731) =>
     have q5760 := (fun (q5759 : Oom.Miss false q1532) => q5754 q5759 :); have q5763 := (fun (q5761 : Oom.Holds false q1532) => have q5762 := (Oom.fuse_pos _ _ _ _ _ _ q5369 rfl rfl rfl false _ q5757 q5761 :);
     (q5755 q5756 q5762 q5758 :) :); (Oom.pivot _ _ q5760 q5763 :)
   have q5775 := fun (q5765 : Oom.Miss false q1896 → Oom.Miss false q5227 → False) (q5766 : Oom.Miss false q5375 → Oom.Miss false q5362 → Oom.Miss true q5731 → False) (q5767 : Oom.Miss false q5227) (q5768 : Oom.Miss false q5362)
     (q5769 : Oom.Miss true q5731) => have q5771 := (fun (q5770 : Oom.Miss false q1896) => q5765 q5770 q5767 :); have q5774 := (fun (q5772 : Oom.Holds false q1896) => have q5773 := (Oom.fuse_pos _ _ _ _ _ _ q5383 rfl rfl rfl false _
     (Oom.miss_neg false (Int.negSucc 0) rfl) q5772 :); (q5766 q5773 q5768 q5769 :) :); (Oom.pivot _ _ q5771 q5774 :)
   have q5786 := fun (q5776 : Oom.Miss false q1920 → False) (q5777 : Oom.Miss false q5390 → Oom.Miss false q5362 → Oom.Miss true q5731 → False) (q5778 : Oom.Miss false q5375) (q5779 : Oom.Miss false q5362) (q5780 : Oom.Miss true q5731) =>
     have q5782 := (fun (q5781 : Oom.Miss false q1920) => q5776 q5781 :); have q5785 := (fun (q5783 : Oom.Holds false q1920) => have q5784 := (Oom.fuse_pos _ _ _ _ _ _ q5399 rfl rfl rfl false _ q5778 q5783 :);
     (q5777 q5784 q5779 q5780 :) :); (Oom.pivot _ _ q5782 q5785 :)
   have q5797 := fun (q5787 : Oom.Miss false q1942 → Oom.Miss false q5390 → False) (q5788 : Oom.Miss false q5405 → Oom.Miss false q5362 → Oom.Miss true q5731 → False) (q5789 : Oom.Miss false q5390) (q5790 : Oom.Miss false q5362)
     (q5791 : Oom.Miss true q5731) => have q5793 := (fun (q5792 : Oom.Miss false q1942) => q5787 q5792 q5789 :); have q5796 := (fun (q5794 : Oom.Holds false q1942) => have q5795 := (Oom.fuse_pos _ _ _ _ _ _ q5413 rfl rfl rfl false _
     (Oom.miss_neg false (Int.negSucc 0) rfl) q5794 :); (q5788 q5795 q5790 q5791 :) :); (Oom.pivot _ _ q5793 q5796 :)
   have q5808 := fun (q5798 : Oom.Miss false q1965 → False) (q5799 : Oom.Miss false q5420 → Oom.Miss false q5362 → Oom.Miss true q5731 → False) (q5800 : Oom.Miss false q5405) (q5801 : Oom.Miss false q5362) (q5802 : Oom.Miss true q5731) =>
     have q5804 := (fun (q5803 : Oom.Miss false q1965) => q5798 q5803 :); have q5807 := (fun (q5805 : Oom.Holds false q1965) => have q5806 := (Oom.fuse_pos _ _ _ _ _ _ q5429 rfl rfl rfl false _ q5800 q5805 :);
     (q5799 q5806 q5801 q5802 :) :); (Oom.pivot _ _ q5804 q5807 :)
   have q5819 := fun (q5809 : Oom.Miss false q2006 → Oom.Miss false q5420 → False) (q5810 : Oom.Miss false q5435 → Oom.Miss false q5362 → Oom.Miss true q5731 → False) (q5811 : Oom.Miss false q5420) (q5812 : Oom.Miss false q5362)
     (q5813 : Oom.Miss true q5731) => have q5815 := (fun (q5814 : Oom.Miss false q2006) => q5809 q5814 q5811 :); have q5818 := (fun (q5816 : Oom.Holds false q2006) => have q5817 := (Oom.fuse_pos _ _ _ _ _ _ q5443 rfl rfl rfl false _
     (Oom.miss_neg false (Int.negSucc 0) rfl) q5816 :); (q5810 q5817 q5812 q5813 :) :); (Oom.pivot _ _ q5815 q5818 :)
   have q5830 := fun (q5820 : Oom.Miss false q2024 → False) (q5821 : Oom.Miss false q5450 → Oom.Miss false q5362 → Oom.Miss true q5731 → False) (q5822 : Oom.Miss false q5435) (q5823 : Oom.Miss false q5362) (q5824 : Oom.Miss true q5731) =>
     have q5826 := (fun (q5825 : Oom.Miss false q2024) => q5820 q5825 :); have q5829 := (fun (q5827 : Oom.Holds false q2024) => have q5828 := (Oom.fuse_pos _ _ _ _ _ _ q5457 rfl rfl rfl false _ q5822 q5827 :);
     (q5821 q5828 q5823 q5824 :) :); (Oom.pivot _ _ q5826 q5829 :)
   have q5841 := fun (q5831 : Oom.Miss false q5462 → Oom.Miss false q5450 → False) (q5832 : Oom.Miss false q5464 → Oom.Miss true q5731 → False) (q5833 : Oom.Miss false q5450) (q5834 : Oom.Miss false q5362) (q5835 : Oom.Miss true q5731) =>
     have q5837 := (fun (q5836 : Oom.Miss false q5462) => q5831 q5836 q5833 :); have q5840 := (fun (q5838 : Oom.Holds false q5462) => have q5839 := (Oom.fuse_pos _ _ _ _ _ _ q5473 rfl rfl rfl false _ q5834 q5838 :);
     (q5832 q5839 q5835 :) :); (Oom.pivot _ _ q5837 q5840 :)
   have q5849 := Oom.fuse_right _ _ _ _ _ _ q3064 q1178 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5850 := Oom.fuse_cancel _ _ _ _ _ _ q5849 q2073 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5851 := Oom.fuse_both _ _ _ _ _ _ q5850 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5854 := fun (q5842 : Oom.Miss false q5479 → Oom.Miss false q5464 → False) (q5843 : Oom.Miss true q4365 → False) (q5844 : Oom.Miss false q5464) (q5845 : Oom.Miss true q5731) => have q5847 := (fun (q5846 : Oom.Miss false q5479) =>
     q5842 q5846 q5844 :); have q5853 := (fun (q5848 : Oom.Holds false q5479) => have q5852 := (Oom.fuse_pos _ _ _ _ _ _ q5851 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5845 q5848 :); (q5843 q5852 :) :);
     (Oom.pivot _ _ q5847 q5853 :)
   have q5898 := fun (q5872 : Oom.Miss true q5040 → Oom.Miss true q134 → Oom.Miss true q237 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q239 → Oom.Miss true q136 → False) (q5873 : Oom.Miss false q242 → Oom.Miss true q5071 → Oom.Miss true q246 → Oom.Miss true (Oom.dot (Int.negSucc 69) Oom.dotU (Oom.dot
     (Int.negSucc 0) q235 q135)) → Oom.Miss true q132 → Oom.Miss true q248 → Oom.Miss true q2554 → False) (q5874 : Oom.Miss true q5040) (q5875 : Oom.Miss true q134) (q5876 : Oom.Miss true q138) (q5877 : Oom.Miss true (Oom.dot
     (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5878 : Oom.Miss true q188) (q5879 : Oom.Miss true q136) (q5880 : Oom.Miss true q139) (q5881 : Oom.Miss true q191) (q5882 : Oom.Miss true q140) =>
     have q5885 := (fun (q5883 : Oom.Miss true q237) => have q5884 := (Oom.fuse_neg _ _ _ _ _ _ q269 rfl rfl rfl true _ q5878 q5883 :); (q5872 q5874 q5875 q5883 q5876 q5877 q5884 q5879 :) :); have q5887 := (Oom.weaken true true
     (Int.negSucc 29) (Int.ofNat 0) q104 rfl q5874 :); have q5890 := (Oom.weaken true true (Int.negSucc 59) (Int.ofNat 0) q104 rfl q5874 :); have q5892 := (Oom.weaken true true (Int.negSucc 60) (Int.ofNat 0) q104 rfl q5874 :);
     have q5895 := (Oom.weaken true true (Int.negSucc 120) (Int.negSucc 59) q133 rfl q5875 :); have q5897 := (fun (q5886 : Oom.Holds true q237) => have q5888 := (Oom.fuse_pos _ _ _ _ _ _ q5089 rfl rfl rfl true _ q5887 q5886 :);
     have q5889 := (Oom.fuse_pos _ _ _ _ _ _ q285 rfl rfl rfl true _ q5880 q5886 :); have q5891 := (Oom.fuse_pos _ _ _ _ _ _ q289 rfl rfl rfl true _ q5882 q5886 :);
     have q5893 := (Oom.fuse_pos _ _ _ _ _ _ q275 rfl rfl rfl false _ q5892 q5886 :); have q5894 := (Oom.fuse_pos _ _ _ _ _ _ q5094 rfl rfl rfl true _ q5881 q5886 :);
     have q5896 := (Oom.fuse_pos _ _ _ _ _ _ q5099 rfl rfl rfl true _ q5895 q5886 :); (q5873 q5893 q5888 q5889 q5894 q5890 q5891 q5896 :) :); (Oom.pivot _ _ q5885 q5897 :)
   let q5901 := Oom.dot (Int.ofNat 0) Oom.dotU q238
   have q5914 := Oom.fuse_cancel _ _ _ _ _ _ q5087 q235 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5915 := Oom.fuse_both _ _ _ _ _ _ q5914 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 29) rfl
   have q5918 := Oom.fuse_cancel _ _ _ _ _ _ q273 q235 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5919 := Oom.fuse_both _ _ _ _ _ _ q5918 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5922 := fun (q5899 : Oom.Miss true q5071 → Oom.Miss true (Oom.dot (Int.negSucc 34) Oom.dotU q104) → Oom.Miss true q134 → Oom.Miss true q237 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q239 → False) (q5900 : Oom.Miss true q132 → Oom.Miss true q134 → Oom.Miss true q237 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q5901 → Oom.Miss true q136 → False) (q5902 : Oom.Miss true q5040) (q5903 : Oom.Miss true q134) (q5904 : Oom.Miss true q237) (q5905 : Oom.Miss true q138) (q5906 : Oom.Miss true (Oom.dot
     (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5907 : Oom.Miss true q239) (q5908 : Oom.Miss true q136) => have q5910 := (Oom.weaken true true (Int.negSucc 34) (Int.ofNat 0) q104 rfl q5902 :);
     have q5911 := (fun (q5909 : Oom.Miss true q5071) => q5899 q5909 q5910 q5903 q5904 q5905 q5906 q5907 :); have q5913 := (Oom.weaken true true (Int.negSucc 59) (Int.ofNat 0) q104 rfl q5902 :); have q5916 := (Oom.weaken true true
     (Int.negSucc 29) (Int.ofNat 0) q104 rfl q5902 :); have q5921 := (fun (q5912 : Oom.Holds true q5071) => have q5917 := (Oom.fuse_pos _ _ _ _ _ _ q5915 rfl rfl rfl true _ q5916 q5912 :);
     have q5920 := (Oom.fuse_pos _ _ _ _ _ _ q5919 rfl rfl rfl true _ q5902 q5912 :); (q5900 q5913 q5903 q5917 q5905 q5906 q5920 q5908 :) :); (Oom.pivot _ _ q5911 q5921 :)
   have q5936 := Oom.fuse_cancel _ _ _ _ _ _ q5087 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5937 := Oom.fuse_both _ _ _ _ _ _ q5936 Oom.dotU (Int.negSucc 69) (Int.ofNat 0) (Int.negSucc 34) rfl
   have q5942 := fun (q5923 : Oom.Miss false q317 → False) (q5924 : Oom.Miss true q348 → Oom.Miss true q319 → Oom.Miss true q134 → Oom.Miss true q349 → Oom.Miss true q237 → Oom.Miss true q138 → Oom.Miss true (Oom.dot
     (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q239 → False) (q5925 : Oom.Miss true q5071) (q5926 : Oom.Miss true (Oom.dot (Int.negSucc 34) Oom.dotU q104)) (q5927 : Oom.Miss true q134)
     (q5928 : Oom.Miss true q237) (q5929 : Oom.Miss true q138) (q5930 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5931 : Oom.Miss true q239) => have q5935 := (Oom.weaken true true
     (Int.negSucc 64) (Int.negSucc 34) q104 rfl q5926 :); have q5940 := (fun (q5933 : Oom.Holds false q317) => have q5934 := (Oom.fuse_pos _ _ _ _ _ _ q5117 rfl rfl rfl true _ q5925 q5933 :);
     have q5938 := (Oom.fuse_pos _ _ _ _ _ _ q5937 rfl rfl rfl true _ q5926 q5933 :); (q5924 q5934 q5935 q5927 q5938 q5928 q5929 q5930 q5931 :) :); (Oom.pivot _ _ (fun (q5932 : Oom.Miss false q317) => q5923 q5932) q5940 :)
   have q5961 := fun (q5944 : Oom.Miss false q317 → False) (q5945 : Oom.Miss true q319 → Oom.Miss true q134 → Oom.Miss true q237 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q5901 → Oom.Miss true q321 → Oom.Miss true q323 → False) (q5946 : Oom.Miss true q132) (q5947 : Oom.Miss true q134) (q5948 : Oom.Miss true q237) (q5949 : Oom.Miss true q138) (q5950 : Oom.Miss true
     (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5951 : Oom.Miss true q5901) (q5952 : Oom.Miss true q136) => have q5955 := (Oom.weaken true true (Int.negSucc 64) (Int.negSucc 59) q104 rfl q5946 :);
     have q5959 := (fun (q5954 : Oom.Holds false q317) => have q5956 := (Oom.fuse_pos _ _ _ _ _ _ q335 rfl rfl rfl true _ q5952 q5954 :); have q5957 := (Oom.fuse_pos _ _ _ _ _ _ q338 rfl rfl rfl true _ q5946 q5954 :);
     (q5945 q5955 q5947 q5948 q5949 q5950 q5951 q5956 q5957 :) :); (Oom.pivot _ _ (fun (q5953 : Oom.Miss false q317) => q5944 q5953) q5959 :)
   let q5963 := Oom.dot (Int.negSucc 71) Oom.dotU q137
   have q5978 := Oom.fuse_cancel _ _ _ _ _ _ q1228 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5979 := Oom.fuse_both _ _ _ _ _ _ q5978 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q5983 := fun (q5962 : Oom.Miss false q5168 → Oom.Miss true q319 → Oom.Miss true q134 → Oom.Miss true q237 → Oom.Miss true q5963 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU q238) → False) (q5964 : Oom.Miss true q345 → Oom.Miss true q319 → Oom.Miss true q134 → Oom.Miss true q321 → Oom.Miss true q237 → Oom.Miss true q138 → Oom.Miss true
     (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q323 → False) (q5965 : Oom.Miss true q319) (q5966 : Oom.Miss true q134) (q5967 : Oom.Miss true q237) (q5968 : Oom.Miss true q138)
     (q5969 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5970 : Oom.Miss true q5901) (q5971 : Oom.Miss true q321) (q5972 : Oom.Miss true q323) => have q5974 := (Oom.weaken true true
     (Int.negSucc 71) (Int.negSucc 70) q137 rfl q5968 :); have q5975 := (Oom.weaken true true (Int.negSucc 60) (Int.ofNat 0) q238 rfl q5970 :); have q5976 := (fun (q5973 : Oom.Miss false q5168) =>
     q5962 q5973 q5965 q5966 q5967 q5974 q5969 q5975 :); have q5982 := (fun (q5977 : Oom.Holds false q5168) => have q5980 := (Oom.fuse_pos _ _ _ _ _ _ q5979 rfl rfl rfl true _ q5970 q5977 :);
     (q5964 q5980 q5965 q5966 q5971 q5967 q5968 q5969 q5972 :) :); (Oom.pivot _ _ q5976 q5982 :)
   let q5986 := Oom.dot (Int.negSucc 63) Oom.dotU q236
   let q5987 := Oom.dot (Int.negSucc 76) Oom.dotU q2331
   have q6002 := fun (q5984 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ)) → False)
     (q5985 : Oom.Miss false q5168 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q5986 → Oom.Miss true q5963 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5987 → Oom.Miss true q378 → Oom.Miss true q379 → False) (q5988 : Oom.Miss false q5168) (q5989 : Oom.Miss true q319) (q5990 : Oom.Miss true q134) (q5991 : Oom.Miss true q237)
     (q5992 : Oom.Miss true q5963) (q5993 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5994 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU q238)) => have q5996 := (fun
     (q5995 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ))) => q5984 q5995 :); have q5998 := (Oom.weaken true true (Int.negSucc 63) (Int.negSucc 59) q133 rfl q5990 :);
     have q5999 := (Oom.weaken true true (Int.negSucc 63) (Int.negSucc 59) q236 rfl q5991 :); have q6001 := (fun (q5997 : Oom.Holds false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ))) =>
     q5985 q5988 q5989 q5998 q5999 q5992 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q124 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5993 q5997) (@Oom.fuse_pos _ _ _ q5987 _ _ (@Oom.fuse_both _ _ _ q2331 _ q238 (@Oom.fuse_cancel _ _ _ q238 _ q238 q1228 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5994 q5997) (@Oom.fuse_pos _ _ _ q378 _ q134 q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5990 q5997) (@Oom.fuse_pos _ _ _ q379 _ q237 q403 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5991 q5997) :); (Oom.pivot _ _ q5996 q6001 :)
   have q6020 := fun (q6003 : Oom.Miss false q5168 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q5986 → Oom.Miss true q5963 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536))
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5987 → Oom.Miss true q410 → False) (q6004 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q409 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q409 q238)) → False) (q6005 : Oom.Miss false q5168) (q6006 : Oom.Miss true q319) (q6007 : Oom.Miss true q375) (q6008 : Oom.Miss true q5986)
     (q6009 : Oom.Miss true q5963) (q6010 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6011 : Oom.Miss true q5987)
     (q6012 : Oom.Miss true q378) (q6013 : Oom.Miss true q379) => have q6016 := (fun (q6014 : Oom.Miss true q410) => q6003 q6005 q6006 q6007 q6008 q6009 q6010 q6011 q6014 :); have q6019 := (fun (q6017 : Oom.Holds true q410) => q6004
     (@Oom.fuse_pos _ _ _ _ q410 q378 q428 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6012 q6017) (@Oom.fuse_pos _ _ _ _ q410 q379 q433 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q6013 q6017) :); (Oom.pivot _ _ q6016 q6019 :)
   have q6039 := fun (q6021 : Oom.Miss false q5168 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q5986 → Oom.Miss true q5963 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536))
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5987 → Oom.Miss true q439 → False) (q6022 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q438 (Oom.dot (Int.ofNat 1) q409 (Oom.dot (Int.ofNat 1)
     (Oom.L (shield 65536)) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q438 Oom.dotZ)) → False) (q6023 : Oom.Miss false q5168) (q6024 : Oom.Miss true q319) (q6025 : Oom.Miss true q375)
     (q6026 : Oom.Miss true q5986) (q6027 : Oom.Miss true q5963) (q6028 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))
     (q6029 : Oom.Miss true q5987) (q6030 : Oom.Miss true q410) => have q6033 := (fun (q6031 : Oom.Miss true q439) => q6021 q6023 q6024 q6025 q6026 q6027 q6028 q6029 q6031 :); have q6036 := (Oom.weaken true true (Int.negSucc 77)
     (Int.negSucc 64) q104 rfl q6024 :); have q6038 := (fun (q6034 : Oom.Holds true q439) => have q6035 := (Oom.fuse_pos _ _ _ _ _ _ q457 rfl rfl rfl false _ q6030 q6034 :);
     have q6037 := (Oom.fuse_pos _ _ _ _ _ _ q461 rfl rfl rfl false _ q6036 q6034 :); (q6022 q6035 q6037 :) :); (Oom.pivot _ _ q6033 q6038 :)
   have q6056 := fun (q6040 : Oom.Miss false q469 → False) (q6041 : Oom.Miss false q5168 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q5986 → Oom.Miss true q5963 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5987 → Oom.Miss true q472 → False) (q6042 : Oom.Miss false q5168) (q6043 : Oom.Miss true q319) (q6044 : Oom.Miss true q375)
     (q6045 : Oom.Miss true q5986) (q6046 : Oom.Miss true q5963) (q6047 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))
     (q6048 : Oom.Miss true q5987) (q6049 : Oom.Miss true q439) => have q6054 := (fun (q6051 : Oom.Holds false q469) => have q6052 := (Oom.fuse_pos _ _ _ _ _ _ q486 rfl rfl rfl true _ q6049 q6051 :);
     (q6041 q6042 q6043 q6044 q6045 q6046 q6047 q6048 q6052 :) :); (Oom.pivot _ _ (fun (q6050 : Oom.Miss false q469) => q6040 q6050) q6054 :)
   have q6074 := fun (q6057 : Oom.Miss false q5168 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q5986 → Oom.Miss true q5963 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536))
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5987 → Oom.Miss true q527 → False) (q6058 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q525 q471)) → Oom.Miss false q529 → False)
     (q6059 : Oom.Miss false q5168) (q6060 : Oom.Miss true q319) (q6061 : Oom.Miss true q375) (q6062 : Oom.Miss true q5986) (q6063 : Oom.Miss true q5963) (q6064 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6065 : Oom.Miss true q5987) (q6066 : Oom.Miss true q472) => have q6069 := (fun (q6067 : Oom.Miss true q527) =>
     q6057 q6059 q6060 q6061 q6062 q6063 q6064 q6065 q6067 :); have q6073 := (fun (q6070 : Oom.Holds true q527) => have q6071 := (Oom.fuse_pos _ _ _ _ _ _ q549 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6070 :); (q6058
     (@Oom.fuse_pos _ _ _ _ q527 q472 q545 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6066 q6070) q6071 :) :); (Oom.pivot _ _ q6069 q6073 :)
   have q6091 := fun (q6075 : Oom.Miss false q555 → False) (q6076 : Oom.Miss false q5168 → Oom.Miss true q319 → Oom.Miss true q375 → Oom.Miss true q5986 → Oom.Miss true q5963 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5987 → Oom.Miss true q558 → False) (q6077 : Oom.Miss false q5168) (q6078 : Oom.Miss true q319) (q6079 : Oom.Miss true q375)
     (q6080 : Oom.Miss true q5986) (q6081 : Oom.Miss true q5963) (q6082 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))
     (q6083 : Oom.Miss true q5987) (q6084 : Oom.Miss true q527) => have q6089 := (fun (q6086 : Oom.Holds false q555) => have q6087 := (Oom.fuse_pos _ _ _ _ _ _ q572 rfl rfl rfl true _ q6084 q6086 :);
     (q6076 q6077 q6078 q6079 q6080 q6081 q6082 q6083 q6087 :) :); (Oom.pivot _ _ (fun (q6085 : Oom.Miss false q555) => q6075 q6085) q6089 :)
   let q6094 := Oom.dot (Int.negSucc 71) Oom.dotU q589
   have q6107 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.negSucc 71) (Int.ofNat 0) (Int.negSucc 71) rfl
   have q6112 := fun (q6092 : Oom.Miss false q580 → False) (q6093 : Oom.Miss false q5168 → Oom.Miss true q583 → Oom.Miss true q585 → Oom.Miss true (Oom.dot (Int.negSucc 63) Oom.dotU q587) → Oom.Miss true q6094 → Oom.Miss true (Oom.dot
     (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5987 → Oom.Miss true q558 → False) (q6095 : Oom.Miss false q5168) (q6096 : Oom.Miss true q319)
     (q6097 : Oom.Miss true q375) (q6098 : Oom.Miss true q5986) (q6099 : Oom.Miss true q5963) (q6100 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)))) (q6101 : Oom.Miss true q5987) (q6102 : Oom.Miss true q558) => have q6110 := (fun (q6104 : Oom.Holds false q580) => have q6105 := (Oom.fuse_pos _ _ _ _ _ _ q603 rfl rfl rfl true _ q6096 q6104 :);
     have q6106 := (Oom.fuse_pos _ _ _ _ _ _ q606 rfl rfl rfl true _ q6097 q6104 :); have q6108 := (Oom.fuse_pos _ _ _ _ _ _ q6107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6099 q6104 :);
     (q6093 q6095 q6105 q6106 (@Oom.fuse_pos _ _ _ _ q580 q5986 (@Oom.fuse_both _ _ _ q587 _ q236 q612 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6098 q6104) q6108 q6100 q6101 q6102 :) :);
     (Oom.pivot _ _ (fun (q6103 : Oom.Miss false q580) => q6092 q6103) q6110 :)
   let q6115 := Oom.dot (Int.negSucc 69) Oom.dotU q584
   let q6116 := Oom.dot (Int.negSucc 69) Oom.dotU q587
   have q6133 := fun (q6113 : Oom.Miss false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ)) → False)
     (q6114 : Oom.Miss false q5168 → Oom.Miss true q636 → Oom.Miss true q6115 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5987 → Oom.Miss true q558 → Oom.Miss true q640 → Oom.Miss true q642 → Oom.Miss true (Oom.dot (Int.negSucc 73) Oom.dotU q2467) → False) (q6117 : Oom.Miss false q5168)
     (q6118 : Oom.Miss true q583) (q6119 : Oom.Miss true q585) (q6120 : Oom.Miss true (Oom.dot (Int.negSucc 63) Oom.dotU q587)) (q6121 : Oom.Miss true q6094) (q6122 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6123 : Oom.Miss true q5987) (q6124 : Oom.Miss true q558) => have q6126 := (fun (q6125 : Oom.Miss false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1024) Oom.dotZ))) => q6113 q6125 :); have q6128 := (Oom.weaken true true (Int.negSucc 71) (Int.negSucc 64) q582 rfl q6118 :); have q6129 := (Oom.weaken true true (Int.negSucc 69) (Int.negSucc 63) q584 rfl q6119 :);
     have q6130 := (Oom.weaken true true (Int.negSucc 69) (Int.negSucc 63) q587 rfl q6120 :); have q6132 := (fun (q6127 : Oom.Holds false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ))) =>
     q6114 q6117 q6128 q6129 q6130 q6121 q6122 q6123 q6124 (@Oom.fuse_pos _ _ _ q640 _ q585 q661 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6119 q6127) (@Oom.fuse_pos _ _ _ q642 _ q583 q665 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6118 q6127) (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q2467 _ q587 (@Oom.fuse_cancel _ _ _ q587 _ q587 q1229 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6120 q6127) :); (Oom.pivot _ _ q6126 q6132 :)
   have q6154 := fun (q6134 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) → False)
     (q6135 : Oom.Miss false q5168 → Oom.Miss true q636 → Oom.Miss true q6115 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5987 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q678 → Oom.Miss true q679 → Oom.Miss true (Oom.dot (Int.negSucc 74) Oom.dotU q2488) → Oom.Miss true q681 → False)
     (q6136 : Oom.Miss false q5168) (q6137 : Oom.Miss true q636) (q6138 : Oom.Miss true q6115) (q6139 : Oom.Miss true q6116) (q6140 : Oom.Miss true q6094) (q6141 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6142 : Oom.Miss true q5987) (q6143 : Oom.Miss true q558) (q6144 : Oom.Miss true q640) (q6145 : Oom.Miss true q642) (q6146 : Oom.Miss true (Oom.dot
     (Int.negSucc 73) Oom.dotU q2467)) => have q6148 := (fun (q6147 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) => q6134 q6147 :); have q6150 := (Oom.weaken true true (Int.negSucc 75)
     (Int.negSucc 73) q639 rfl q6144 :); have q6151 := (Oom.weaken true true (Int.negSucc 76) (Int.negSucc 74) q641 rfl q6145 :); have q6153 := (fun (q6149 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 2) Oom.dotZ))) => q6135 q6136 q6137 q6138 q6139 q6140 q6141 q6142 q6143 q6150 q6151 (@Oom.fuse_pos _ _ _ q679 _ q640 q701 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6144 q6149) (@Oom.fuse_pos _ _ _ _ _ _
     (@Oom.fuse_both _ _ _ q2488 _ q2467 q2507 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6146 q6149) (@Oom.fuse_pos _ _ _ q681 _ q642 q709 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q6145 q6149) :); (Oom.pivot _ _ q6148 q6153 :)
   have q6173 := Oom.fuse_both _ _ _ _ _ _ q2534 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) rfl
   have q6175 := Oom.fuse_both _ _ _ _ _ _ q2539 Oom.dotU (Int.negSucc 74) (Int.ofNat 0) (Int.negSucc 74) rfl
   have q6179 := fun (q6155 : Oom.Miss false q5241 → Oom.Miss false q5168 → False) (q6156 : Oom.Miss false q5168 → Oom.Miss true q636 → Oom.Miss true q6115 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true (Oom.dot
     (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true q722 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q678 → Oom.Miss true q679 → Oom.Miss true q723 → Oom.Miss true q681 → False) (q6157 : Oom.Miss false q5168)
     (q6158 : Oom.Miss true q636) (q6159 : Oom.Miss true q6115) (q6160 : Oom.Miss true q6116) (q6161 : Oom.Miss true q6094) (q6162 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6163 : Oom.Miss true q5987) (q6164 : Oom.Miss true q558) (q6165 : Oom.Miss true q677) (q6166 : Oom.Miss true q678) (q6167 : Oom.Miss true q679) (q6168 : Oom.Miss true (Oom.dot
     (Int.negSucc 74) Oom.dotU q2488)) (q6169 : Oom.Miss true q681) => have q6171 := (fun (q6170 : Oom.Miss false q5241) => q6155 q6170 q6157 :); have q6178 := (fun (q6172 : Oom.Holds false q5241) =>
     have q6174 := (Oom.fuse_pos _ _ _ _ _ _ q6173 rfl rfl rfl true _ q6163 q6172 :); have q6176 := (Oom.fuse_pos _ _ _ _ _ _ q6175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6168 q6172 :);
     (q6156 q6157 q6158 q6159 q6160 q6161 q6162 q6174 q6164 q6165 q6166 q6167 q6176 q6169 :) :); (Oom.pivot _ _ q6171 q6178 :)
   have q6201 := fun (q6180 : Oom.Miss false q763 → False) (q6181 : Oom.Miss false q5168 → Oom.Miss true q636 → Oom.Miss true q6115 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q678 → Oom.Miss true q679 → Oom.Miss true q723 → Oom.Miss true q681 → False) (q6182 : Oom.Miss false q5168)
     (q6183 : Oom.Miss true q636) (q6184 : Oom.Miss true q6115) (q6185 : Oom.Miss true q6116) (q6186 : Oom.Miss true q6094) (q6187 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6188 : Oom.Miss true q722) (q6189 : Oom.Miss true q558) (q6190 : Oom.Miss true q677) (q6191 : Oom.Miss true q678) (q6192 : Oom.Miss true q679) (q6193 : Oom.Miss true q723)
     (q6194 : Oom.Miss true q681) => have q6199 := (fun (q6196 : Oom.Holds false q763) => have q6197 := (Oom.fuse_pos _ _ _ _ _ _ q785 rfl rfl rfl true _ q6188 q6196 :);
     (q6181 q6182 q6183 q6184 q6185 q6186 q6187 q6197 q6189 q6190 q6191 q6192 q6193 q6194 :) :); (Oom.pivot _ _ (fun (q6195 : Oom.Miss false q763) => q6180 q6195) q6199 :)
   have q6223 := fun (q6202 : Oom.Miss false q795 → False) (q6203 : Oom.Miss false q5168 → Oom.Miss true q636 → Oom.Miss true q6115 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q678 → Oom.Miss true q679 → Oom.Miss true q797 → Oom.Miss true q681 → False) (q6204 : Oom.Miss false q5168)
     (q6205 : Oom.Miss true q636) (q6206 : Oom.Miss true q6115) (q6207 : Oom.Miss true q6116) (q6208 : Oom.Miss true q6094) (q6209 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6210 : Oom.Miss true q766) (q6211 : Oom.Miss true q558) (q6212 : Oom.Miss true q677) (q6213 : Oom.Miss true q678) (q6214 : Oom.Miss true q679) (q6215 : Oom.Miss true q723)
     (q6216 : Oom.Miss true q681) => have q6221 := (fun (q6218 : Oom.Holds false q795) => have q6219 := (Oom.fuse_pos _ _ _ _ _ _ q816 rfl rfl rfl true _ q6215 q6218 :);
     (q6203 q6204 q6205 q6206 q6207 q6208 q6209 q6210 q6211 q6212 q6213 q6214 q6219 q6216 :) :); (Oom.pivot _ _ (fun (q6217 : Oom.Miss false q795) => q6202 q6217) q6221 :)
   have q6245 := fun (q6224 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ)) → False)
     (q6225 : Oom.Miss false q5168 → Oom.Miss true q843 → Oom.Miss true q6115 → Oom.Miss true q845 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536))
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q678 → Oom.Miss true q679 → Oom.Miss true q797 → Oom.Miss true q846 → False) (q6226 : Oom.Miss false q5168)
     (q6227 : Oom.Miss true q636) (q6228 : Oom.Miss true q6115) (q6229 : Oom.Miss true q6116) (q6230 : Oom.Miss true q6094) (q6231 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6232 : Oom.Miss true q766) (q6233 : Oom.Miss true q558) (q6234 : Oom.Miss true q677) (q6235 : Oom.Miss true q678) (q6236 : Oom.Miss true q679) (q6237 : Oom.Miss true q797)
     (q6238 : Oom.Miss true q681) => have q6240 := (fun (q6239 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q6224 q6239 :); have q6242 := (Oom.weaken true true
     (Int.negSucc 76) (Int.negSucc 71) q582 rfl q6227 :); have q6244 := (fun (q6241 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q6225 q6226 q6242 q6228
     (@Oom.fuse_pos _ _ _ q845 _ q636 (@Oom.fuse_both _ _ _ q844 _ q582 (@Oom.fuse_cancel _ _ _ q582 _ q582 q663 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q6227 q6241) q6229 q6230 q6231 q6232 q6233 q6234 q6235 q6236 q6237 (@Oom.fuse_pos _ _ _ q846 _ q681 (@Oom.fuse_both _ _ _ _ _ q680 (@Oom.fuse_cancel _ _ _ q680 _ q680 q813 _ _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 75))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6238 q6241) :); (Oom.pivot _ _ q6240 q6244 :)
   have q6268 := fun (q6246 : Oom.Miss false q5168 → Oom.Miss true q843 → Oom.Miss true q6115 → Oom.Miss true q845 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q678 → Oom.Miss true q875 → Oom.Miss true q679 → False) (q6247 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q874 (Oom.dot (Int.ofNat 1) q794 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q874 (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ))) → False) (q6248 : Oom.Miss false q5168) (q6249 : Oom.Miss true q843) (q6250 : Oom.Miss true q6115) (q6251 : Oom.Miss true q845) (q6252 : Oom.Miss true q6116) (q6253 : Oom.Miss true q6094)
     (q6254 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6255 : Oom.Miss true q766) (q6256 : Oom.Miss true q558)
     (q6257 : Oom.Miss true q677) (q6258 : Oom.Miss true q678) (q6259 : Oom.Miss true q679) (q6260 : Oom.Miss true q797) (q6261 : Oom.Miss true q846) => have q6264 := (fun (q6262 : Oom.Miss true q875) =>
     q6246 q6248 q6249 q6250 q6251 q6252 q6253 q6254 q6255 q6256 q6257 q6258 q6262 q6259 :); have q6267 := (fun (q6265 : Oom.Holds true q875) => q6247 (@Oom.fuse_pos _ _ _ _ q875 q797 q900 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q6260 q6265) (@Oom.fuse_pos _ _ _ _ q875 q846 q904 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6261 q6265) :); (Oom.pivot _ _ q6264 q6267 :)
   have q6290 := fun (q6269 : Oom.Miss false q5168 → Oom.Miss true q843 → Oom.Miss true q6115 → Oom.Miss true q845 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q910 → Oom.Miss true q678 → False) (q6270 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q909 (Oom.dot (Int.ofNat 1) q874 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q909 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q6271 : Oom.Miss false q5168)
     (q6272 : Oom.Miss true q843) (q6273 : Oom.Miss true q6115) (q6274 : Oom.Miss true q845) (q6275 : Oom.Miss true q6116) (q6276 : Oom.Miss true q6094) (q6277 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6278 : Oom.Miss true q766) (q6279 : Oom.Miss true q558) (q6280 : Oom.Miss true q677) (q6281 : Oom.Miss true q678) (q6282 : Oom.Miss true q875)
     (q6283 : Oom.Miss true q679) => have q6286 := (fun (q6284 : Oom.Miss true q910) => q6269 q6271 q6272 q6273 q6274 q6275 q6276 q6277 q6278 q6279 q6280 q6284 q6281 :); have q6289 := (fun (q6287 : Oom.Holds true q910) => q6270
     (@Oom.fuse_pos _ _ _ _ q910 q875 q931 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6282 q6287) (@Oom.fuse_pos _ _ _ _ q910 q679 q937 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q6283 q6287) :); (Oom.pivot _ _ q6286 q6289 :)
   have q6311 := fun (q6291 : Oom.Miss false q943 → False) (q6292 : Oom.Miss false q5168 → Oom.Miss true q843 → Oom.Miss true q6115 → Oom.Miss true q845 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true (Oom.dot
     (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q945 → Oom.Miss true q678 → False)
     (q6293 : Oom.Miss false q5168) (q6294 : Oom.Miss true q843) (q6295 : Oom.Miss true q6115) (q6296 : Oom.Miss true q845) (q6297 : Oom.Miss true q6116) (q6298 : Oom.Miss true q6094) (q6299 : Oom.Miss true (Oom.dot
     (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6300 : Oom.Miss true q766) (q6301 : Oom.Miss true q558) (q6302 : Oom.Miss true q677) (q6303 : Oom.Miss true q910)
     (q6304 : Oom.Miss true q678) => have q6309 := (fun (q6306 : Oom.Holds false q943) => have q6307 := (Oom.fuse_pos _ _ _ _ _ _ q962 rfl rfl rfl true _ q6303 q6306 :);
     (q6292 q6293 q6294 q6295 q6296 q6297 q6298 q6299 q6300 q6301 q6302 q6307 q6304 :) :); (Oom.pivot _ _ (fun (q6305 : Oom.Miss false q943) => q6291 q6305) q6309 :)
   have q6332 := fun (q6312 : Oom.Miss false q5168 → Oom.Miss true q843 → Oom.Miss true q6115 → Oom.Miss true q845 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q677 → Oom.Miss true q981 → False) (q6313 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q980 (Oom.dot (Int.ofNat 1) q942 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q980 Oom.dotZ)) → False) (q6314 : Oom.Miss false q5168)
     (q6315 : Oom.Miss true q843) (q6316 : Oom.Miss true q6115) (q6317 : Oom.Miss true q845) (q6318 : Oom.Miss true q6116) (q6319 : Oom.Miss true q6094) (q6320 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6321 : Oom.Miss true q766) (q6322 : Oom.Miss true q558) (q6323 : Oom.Miss true q677) (q6324 : Oom.Miss true q945) (q6325 : Oom.Miss true q678) => have q6328 := (fun
     (q6326 : Oom.Miss true q981) => q6312 q6314 q6315 q6316 q6317 q6318 q6319 q6320 q6321 q6322 q6323 q6326 :); have q6331 := (fun (q6329 : Oom.Holds true q981) => q6313 (@Oom.fuse_pos _ _ _ _ q981 q945 q1002 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6324 q6329) (@Oom.fuse_pos _ _ _ _ q981 q678 (@Oom.fuse_both _ _ _ _ _ q641 (@Oom.fuse_cancel _ _ _ _ q641 q641 q896 q980 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.negSucc 76))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6325 q6329) :); (Oom.pivot _ _ q6328 q6331 :)
   have q6352 := fun (q6333 : Oom.Miss false q5168 → Oom.Miss true q843 → Oom.Miss true q6115 → Oom.Miss true q845 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q1009 → False) (q6334 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 (Oom.dot (Int.ofNat 1) q980 Oom.dotZ))) → False) (q6335 : Oom.Miss false q5168) (q6336 : Oom.Miss true q843)
     (q6337 : Oom.Miss true q6115) (q6338 : Oom.Miss true q845) (q6339 : Oom.Miss true q6116) (q6340 : Oom.Miss true q6094) (q6341 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6342 : Oom.Miss true q766) (q6343 : Oom.Miss true q558) (q6344 : Oom.Miss true q677) (q6345 : Oom.Miss true q981) => have q6348 := (fun (q6346 : Oom.Miss true q1009) =>
     q6333 q6335 q6336 q6337 q6338 q6339 q6340 q6341 q6342 q6343 q6346 :); have q6351 := (fun (q6349 : Oom.Holds true q1009) => q6334 (@Oom.fuse_pos _ _ _ _ q1009 q677 (@Oom.fuse_both _ _ _ _ _ q639
     (@Oom.fuse_cancel _ _ _ _ q641 q639 q934 q1008 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 75))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6344 q6349)
     (@Oom.fuse_pos _ _ _ _ q1009 q981 q1028 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6345 q6349) :); (Oom.pivot _ _ q6348 q6351 :)
   have q6373 := fun (q6353 : Oom.Miss false q5168 → Oom.Miss true q843 → Oom.Miss true q6115 → Oom.Miss true q845 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q1036 → False) (q6354 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1034 (Oom.dot
     (Int.ofNat 1) q1008 (Oom.dot (Int.ofNat 1) (Oom.L 1024) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1034 Oom.dotZ)) → False) (q6355 : Oom.Miss false q5168) (q6356 : Oom.Miss true q843)
     (q6357 : Oom.Miss true q6115) (q6358 : Oom.Miss true q845) (q6359 : Oom.Miss true q6116) (q6360 : Oom.Miss true q6094) (q6361 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6362 : Oom.Miss true q766) (q6363 : Oom.Miss true q558) (q6364 : Oom.Miss true q1009) => have q6367 := (fun (q6365 : Oom.Miss true q1036) =>
     q6353 q6355 q6356 q6357 q6358 q6359 q6360 q6361 q6362 q6363 q6365 :); have q6370 := (Oom.weaken true true (Int.negSucc 77) (Int.negSucc 76) q582 rfl q6356 :); have q6372 := (fun (q6368 : Oom.Holds true q1036) =>
     have q6369 := (Oom.fuse_pos _ _ _ _ _ _ q1055 rfl rfl rfl false _ q6364 q6368 :); have q6371 := (Oom.fuse_pos _ _ _ _ _ _ q1059 rfl rfl rfl false _ q6370 q6368 :); (q6354 q6369 q6371 :) :); (Oom.pivot _ _ q6367 q6372 :)
   have q6393 := fun (q6374 : Oom.Miss false q5168 → Oom.Miss true q843 → Oom.Miss true q6115 → Oom.Miss true q845 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → Oom.Miss true q558 → Oom.Miss true q1066 → False) (q6375 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1064 q1035)) → Oom.Miss false q1068 → False) (q6376 : Oom.Miss false q5168) (q6377 : Oom.Miss true q843) (q6378 : Oom.Miss true q6115) (q6379 : Oom.Miss true q845) (q6380 : Oom.Miss true q6116)
     (q6381 : Oom.Miss true q6094) (q6382 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6383 : Oom.Miss true q766)
     (q6384 : Oom.Miss true q558) (q6385 : Oom.Miss true q1036) => have q6388 := (fun (q6386 : Oom.Miss true q1066) => q6374 q6376 q6377 q6378 q6379 q6380 q6381 q6382 q6383 q6384 q6386 :); have q6392 := (fun
     (q6389 : Oom.Holds true q1066) => have q6390 := (Oom.fuse_pos _ _ _ _ _ _ q1088 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6389 :); (q6375 (@Oom.fuse_pos _ _ _ _ q1066 q1036 q1085 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6385 q6389) q6390 :) :); (Oom.pivot _ _ q6388 q6392 :)
   have q6412 := fun (q6394 : Oom.Miss false q5168 → Oom.Miss true q843 → Oom.Miss true q6115 → Oom.Miss true q845 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true q1095 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true q766 → False) (q6395 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1093 q557)) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1093 q1065)) → False) (q6396 : Oom.Miss false q5168) (q6397 : Oom.Miss true q843) (q6398 : Oom.Miss true q6115) (q6399 : Oom.Miss true q845) (q6400 : Oom.Miss true q6116)
     (q6401 : Oom.Miss true q6094) (q6402 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6403 : Oom.Miss true q766)
     (q6404 : Oom.Miss true q558) (q6405 : Oom.Miss true q1066) => have q6408 := (fun (q6406 : Oom.Miss true q1095) => q6394 q6396 q6397 q6398 q6399 q6400 q6401 q6406 q6402 q6403 :); have q6411 := (fun (q6409 : Oom.Holds true q1095) =>
     q6395 (@Oom.fuse_pos _ _ _ _ q1095 q558 q1113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6404 q6409) (@Oom.fuse_pos _ _ _ _ q1095 q1066 q1117 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q6405 q6409) :); (Oom.pivot _ _ q6408 q6411 :)
   have q6430 := fun (q6413 : Oom.Miss false q5168 → Oom.Miss true q843 → Oom.Miss true q6115 → Oom.Miss true q845 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true q1095 → Oom.Miss true q1124 → False) (q6414 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 (Oom.dot
     (Int.ofNat 1) q761 Oom.dotZ))) → False) (q6415 : Oom.Miss false q5168) (q6416 : Oom.Miss true q843) (q6417 : Oom.Miss true q6115) (q6418 : Oom.Miss true q845) (q6419 : Oom.Miss true q6116) (q6420 : Oom.Miss true q6094)
     (q6421 : Oom.Miss true q1095) (q6422 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q6423 : Oom.Miss true q766) => have q6426 := (fun
     (q6424 : Oom.Miss true q1124) => q6413 q6415 q6416 q6417 q6418 q6419 q6420 q6421 q6424 :); have q6429 := (fun (q6427 : Oom.Holds true q1124) => q6414 (@Oom.fuse_pos _ _ _ _ q1124 _ q1141 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q6422 q6427) (@Oom.fuse_pos _ _ _ _ q1124 q766 q1146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6423 q6427) :); (Oom.pivot _ _ q6426 q6429 :)
   have q6447 := fun (q6431 : Oom.Miss false q5168 → Oom.Miss true q843 → Oom.Miss true q6115 → Oom.Miss true q845 → Oom.Miss true q6116 → Oom.Miss true q6094 → Oom.Miss true q1095 → Oom.Miss true q1153 → False) (q6432 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 q1123)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 Oom.dotZ)) → False) (q6433 : Oom.Miss false q5168) (q6434 : Oom.Miss true q843)
     (q6435 : Oom.Miss true q6115) (q6436 : Oom.Miss true q845) (q6437 : Oom.Miss true q6116) (q6438 : Oom.Miss true q6094) (q6439 : Oom.Miss true q1095) (q6440 : Oom.Miss true q1124) => have q6443 := (fun (q6441 : Oom.Miss true q1153) =>
     q6431 q6433 q6434 q6435 q6436 q6437 q6438 q6439 q6441 :); have q6446 := (fun (q6444 : Oom.Holds true q1153) => q6432 (@Oom.fuse_pos _ _ _ _ q1153 q1124 q1169 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q6440 q6444) (@Oom.fuse_pos _ _ _ _ q1153 _ q1173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6444) :); (Oom.pivot _ _ q6443 q6446 :)
   have q6463 := fun (q6448 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q6115 → Oom.Miss true q845 → Oom.Miss true q6116 → Oom.Miss true q6094 → False) (q6449 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1178 q1094)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1178 q1152)) → False) (q6450 : Oom.Miss false q5168) (q6451 : Oom.Miss true q843)
     (q6452 : Oom.Miss true q6115) (q6453 : Oom.Miss true q845) (q6454 : Oom.Miss true q6116) (q6455 : Oom.Miss true q6094) (q6456 : Oom.Miss true q1095) (q6457 : Oom.Miss true q1153) => have q6459 := (fun (q6458 : Oom.Miss true q1180) =>
     q6448 q6450 q6458 q6451 q6452 q6453 q6454 q6455 :); have q6462 := (fun (q6460 : Oom.Holds true q1180) => q6449 (@Oom.fuse_pos _ _ _ _ q1180 q1095 q1195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6456 q6460)
     (@Oom.fuse_pos _ _ _ _ q1180 q1153 q1199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6457 q6460) :); (Oom.pivot _ _ q6459 q6462 :)
   let q6466 := Oom.dot (Int.negSucc 73) Oom.dotU q1205
   let q6467 := Oom.dot (Int.negSucc 73) Oom.dotU q1211
   have q6480 := fun (q6464 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q6465 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q6466 → Oom.Miss true q1208 → Oom.Miss true q6467 → Oom.Miss true (Oom.dot (Int.negSucc 75) Oom.dotU q1213) → False)
     (q6468 : Oom.Miss false q5168) (q6469 : Oom.Miss true q1180) (q6470 : Oom.Miss true q843) (q6471 : Oom.Miss true q6115) (q6472 : Oom.Miss true q845) (q6473 : Oom.Miss true q6116) (q6474 : Oom.Miss true q6094) => have q6476 := (fun
     (q6475 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q6464 q6475 :); have q6479 := (fun (q6477 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 16) Oom.dotZ))) => q6465 q6468 q6469 q6470 (@Oom.fuse_pos _ _ _ q6466 _ q6115 (@Oom.fuse_both _ _ _ q1205 _ q584 (@Oom.fuse_cancel _ _ _ q584 _ q584 q659 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 69)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6471 q6477) (@Oom.fuse_pos _ _ _ q1208 _ q845 q1226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6472 q6477) (@Oom.fuse_pos _ _ _ q6467 _ q6116
     (@Oom.fuse_both _ _ _ q1211 _ q587 q1230 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 69))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6473 q6477) (@Oom.fuse_pos _ _ _ _ _ q6094
     (@Oom.fuse_both _ _ _ q1213 _ q589 q1234 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6474 q6477) :); (Oom.pivot _ _ q6476 q6479 :)
   have q6495 := fun (q6481 : Oom.Miss false q1244 → False) (q6482 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q6466 → Oom.Miss true q1208 → Oom.Miss true q6467 → Oom.Miss true (Oom.dot
     (Int.negSucc 75) Oom.dotU q1247) → False) (q6483 : Oom.Miss false q5168) (q6484 : Oom.Miss true q1180) (q6485 : Oom.Miss true q843) (q6486 : Oom.Miss true q6466) (q6487 : Oom.Miss true q1208) (q6488 : Oom.Miss true q6467)
     (q6489 : Oom.Miss true (Oom.dot (Int.negSucc 75) Oom.dotU q1213)) => have q6491 := (fun (q6490 : Oom.Miss false q1244) => q6481 q6490 :); have q6494 := (fun (q6492 : Oom.Holds false q1244) => q6482 q6483 q6484 q6485 q6486 q6487 q6488
     (@Oom.fuse_pos _ _ _ _ q1244 _ (@Oom.fuse_both _ _ _ q1247 _ q1213 q1261 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 75))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6489 q6492) :); (Oom.pivot _ _ q6491 q6494 :)
   let q6497 := Oom.dot (Int.negSucc 76) Oom.dotU q1281
   have q6509 := Oom.fuse_both _ _ _ _ _ _ q1296 Oom.dotU (Int.ofNat 1) (Int.negSucc 76) (Int.negSucc 75) rfl
   have q6512 := Oom.fuse_both _ _ _ _ _ _ q1301 Oom.dotU (Int.ofNat 1) (Int.negSucc 76) (Int.negSucc 75) rfl
   have q6515 := fun (q6496 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q6466 → Oom.Miss true q1208 → Oom.Miss true q6467 → Oom.Miss true q6497 → False) (q6498 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1280 (Oom.dot (Int.ofNat 1) q1243 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1280 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
     (q6499 : Oom.Miss false q5168) (q6500 : Oom.Miss true q1180) (q6501 : Oom.Miss true q843) (q6502 : Oom.Miss true q6466) (q6503 : Oom.Miss true q1208) (q6504 : Oom.Miss true q6467) (q6505 : Oom.Miss true (Oom.dot
     (Int.negSucc 75) Oom.dotU q1247)) => have q6507 := (fun (q6506 : Oom.Miss true q6497) => q6496 q6499 q6500 q6501 q6502 q6503 q6504 q6506 :); have q6511 := (Oom.weaken true true (Int.negSucc 75) (Int.negSucc 73) q1205 rfl q6502 :);
     have q6514 := (fun (q6508 : Oom.Holds true q6497) => have q6510 := (Oom.fuse_pos _ _ _ _ _ _ q6509 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q6505 q6508 :); have q6513 := (Oom.fuse_pos _ _ _ _ _ _ q6512
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q6511 q6508 :); (q6498 q6510 q6513 :) :); (Oom.pivot _ _ q6507 q6514 :)
   have q6530 := fun (q6516 : Oom.Miss false q1308 → False) (q6517 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q6466 → Oom.Miss true q1208 → Oom.Miss true q6467 → Oom.Miss true (Oom.dot
     (Int.negSucc 76) Oom.dotU q1310) → False) (q6518 : Oom.Miss false q5168) (q6519 : Oom.Miss true q1180) (q6520 : Oom.Miss true q843) (q6521 : Oom.Miss true q6466) (q6522 : Oom.Miss true q1208) (q6523 : Oom.Miss true q6467)
     (q6524 : Oom.Miss true q6497) => have q6526 := (fun (q6525 : Oom.Miss false q1308) => q6516 q6525 :); have q6529 := (fun (q6527 : Oom.Holds false q1308) => q6517 q6518 q6519 q6520 q6521 q6522 q6523 (@Oom.fuse_pos _ _ _ _ q1308 q6497
     (@Oom.fuse_both _ _ _ q1310 _ q1281 q1323 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 76))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6524 q6527) :); (Oom.pivot _ _ q6526 q6529 :)
   let q6532 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1329 (Oom.dot (Int.ofNat 1) q1307 Oom.dotZ))
   have q6544 := Oom.fuse_right _ _ _ _ _ _ q1321 q1307 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q6545 := Oom.fuse_cancel _ _ _ _ _ _ q6544 q1329 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q6546 := Oom.fuse_both _ _ _ _ _ _ q6545 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q6549 := fun (q6531 : Oom.Miss false q6532 → Oom.Miss false q5168 → False)
     (q6533 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q6466 → Oom.Miss true q1208 → Oom.Miss true q6467 → Oom.Miss true q1330 → False) (q6534 : Oom.Miss false q5168) (q6535 : Oom.Miss true q1180)
     (q6536 : Oom.Miss true q843) (q6537 : Oom.Miss true q6466) (q6538 : Oom.Miss true q1208) (q6539 : Oom.Miss true q6467) (q6540 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU q1310)) => have q6542 := (fun
     (q6541 : Oom.Miss false q6532) => q6531 q6541 q6534 :); have q6548 := (fun (q6543 : Oom.Holds false q6532) => have q6547 := (Oom.fuse_pos _ _ _ _ _ _ q6546 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q6540 q6543 :); (q6533 q6534 q6535 q6536 q6537 q6538 q6539 q6547 :) :); (Oom.pivot _ _ q6542 q6548 :)
   have q6564 := fun (q6550 : Oom.Miss false q1358 → False) (q6551 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q6466 → Oom.Miss true q1208 → Oom.Miss true q6467 → Oom.Miss true q1360 → False)
     (q6552 : Oom.Miss false q5168) (q6553 : Oom.Miss true q1180) (q6554 : Oom.Miss true q843) (q6555 : Oom.Miss true q6466) (q6556 : Oom.Miss true q1208) (q6557 : Oom.Miss true q6467) (q6558 : Oom.Miss true q1330) => have q6560 := (fun
     (q6559 : Oom.Miss false q1358) => q6550 q6559 :); have q6563 := (fun (q6561 : Oom.Holds false q1358) => have q6562 := (Oom.fuse_pos _ _ _ _ _ _ q1373 rfl rfl rfl true _ q6558 q6561 :);
     (q6551 q6552 q6553 q6554 q6555 q6556 q6557 q6562 :) :); (Oom.pivot _ _ q6560 q6563 :)
   have q6581 := fun (q6565 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q6466 → Oom.Miss true q1208 → Oom.Miss true q6467 → Oom.Miss true q1399 → False) (q6566 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1398 (Oom.dot (Int.ofNat 1) q1357 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1398 (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ))) → False) (q6567 : Oom.Miss false q5168) (q6568 : Oom.Miss true q1180) (q6569 : Oom.Miss true q843) (q6570 : Oom.Miss true q6466) (q6571 : Oom.Miss true q1208) (q6572 : Oom.Miss true q6467)
     (q6573 : Oom.Miss true q1360) => have q6575 := (fun (q6574 : Oom.Miss true q1399) => q6565 q6567 q6568 q6569 q6570 q6571 q6572 q6574 :); have q6578 := (Oom.weaken true true (Int.negSucc 76) (Int.negSucc 74) q1207 rfl q6571 :);
     have q6580 := (fun (q6576 : Oom.Holds true q1399) => have q6577 := (Oom.fuse_pos _ _ _ _ _ _ q1413 rfl rfl rfl false _ q6573 q6576 :); have q6579 := (Oom.fuse_pos _ _ _ _ _ _ q1418 rfl rfl rfl false _ q6578 q6576 :);
     (q6566 q6577 q6579 :) :); (Oom.pivot _ _ q6575 q6580 :)
   have q6598 := fun (q6582 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q6466 → Oom.Miss true q1208 → Oom.Miss true q6467 → Oom.Miss true q1425 → False) (q6583 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1424 (Oom.dot (Int.ofNat 1) q1398 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1424 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
     (q6584 : Oom.Miss false q5168) (q6585 : Oom.Miss true q1180) (q6586 : Oom.Miss true q843) (q6587 : Oom.Miss true q6466) (q6588 : Oom.Miss true q1208) (q6589 : Oom.Miss true q6467) (q6590 : Oom.Miss true q1399) => have q6592 := (fun
     (q6591 : Oom.Miss true q1425) => q6582 q6584 q6585 q6586 q6587 q6588 q6589 q6591 :); have q6595 := (Oom.weaken true true (Int.negSucc 76) (Int.negSucc 73) q1205 rfl q6587 :); have q6597 := (fun (q6593 : Oom.Holds true q1425) =>
     have q6594 := (Oom.fuse_pos _ _ _ _ _ _ q1439 rfl rfl rfl false _ q6590 q6593 :); have q6596 := (Oom.fuse_pos _ _ _ _ _ _ q1443 rfl rfl rfl false _ q6595 q6593 :); (q6583 q6594 q6596 :) :); (Oom.pivot _ _ q6592 q6597 :)
   have q6613 := fun (q6599 : Oom.Miss false q1449 → False) (q6600 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q6466 → Oom.Miss true q1208 → Oom.Miss true q6467 → Oom.Miss true q1451 → False)
     (q6601 : Oom.Miss false q5168) (q6602 : Oom.Miss true q1180) (q6603 : Oom.Miss true q843) (q6604 : Oom.Miss true q6466) (q6605 : Oom.Miss true q1208) (q6606 : Oom.Miss true q6467) (q6607 : Oom.Miss true q1425) => have q6609 := (fun
     (q6608 : Oom.Miss false q1449) => q6599 q6608 :); have q6612 := (fun (q6610 : Oom.Holds false q1449) => have q6611 := (Oom.fuse_pos _ _ _ _ _ _ q1464 rfl rfl rfl true _ q6607 q6610 :);
     (q6600 q6601 q6602 q6603 q6604 q6605 q6606 q6611 :) :); (Oom.pivot _ _ q6609 q6612 :)
   have q6630 := fun (q6614 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q843 → Oom.Miss true q6466 → Oom.Miss true q1208 → Oom.Miss true q6467 → Oom.Miss true q1482 → False) (q6615 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1480 (Oom.dot (Int.ofNat 1) q1448 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1480 Oom.dotZ)) → False)
     (q6616 : Oom.Miss false q5168) (q6617 : Oom.Miss true q1180) (q6618 : Oom.Miss true q843) (q6619 : Oom.Miss true q6466) (q6620 : Oom.Miss true q1208) (q6621 : Oom.Miss true q6467) (q6622 : Oom.Miss true q1451) => have q6624 := (fun
     (q6623 : Oom.Miss true q1482) => q6614 q6616 q6617 q6618 q6619 q6620 q6621 q6623 :); have q6627 := (Oom.weaken true true (Int.negSucc 78) (Int.negSucc 76) q582 rfl q6618 :); have q6629 := (fun (q6625 : Oom.Holds true q1482) =>
     have q6626 := (Oom.fuse_pos _ _ _ _ _ _ q1497 rfl rfl rfl false _ q6622 q6625 :); have q6628 := (Oom.fuse_pos _ _ _ _ _ _ q1501 rfl rfl rfl false _ q6627 q6625 :); (q6615 q6626 q6628 :) :); (Oom.pivot _ _ q6624 q6629 :)
   have q6646 := fun (q6631 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q1508 → Oom.Miss true q843 → Oom.Miss true q6466 → Oom.Miss true q1208 → Oom.Miss true q6467 → False) (q6632 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1506 q1481)) → Oom.Miss false q1510 → False) (q6633 : Oom.Miss false q5168) (q6634 : Oom.Miss true q1180) (q6635 : Oom.Miss true q843) (q6636 : Oom.Miss true q6466)
     (q6637 : Oom.Miss true q1208) (q6638 : Oom.Miss true q6467) (q6639 : Oom.Miss true q1482) => have q6641 := (fun (q6640 : Oom.Miss true q1508) => q6631 q6633 q6634 q6640 q6635 q6636 q6637 q6638 :); have q6645 := (fun
     (q6642 : Oom.Holds true q1508) => have q6643 := (Oom.fuse_pos _ _ _ _ _ _ q1526 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6642 :); (q6632 (@Oom.fuse_pos _ _ _ _ q1508 q1482 q1523 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6639 q6642) q6643 :) :); (Oom.pivot _ _ q6641 q6645 :)
   have q6661 := fun (q6647 : Oom.Miss false q1532 → False) (q6648 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true q843 → Oom.Miss true q6466 → Oom.Miss true q1208 → Oom.Miss true q6467 → False)
     (q6649 : Oom.Miss false q5168) (q6650 : Oom.Miss true q1180) (q6651 : Oom.Miss true q1508) (q6652 : Oom.Miss true q843) (q6653 : Oom.Miss true q6466) (q6654 : Oom.Miss true q1208) (q6655 : Oom.Miss true q6467) => have q6657 := (fun
     (q6656 : Oom.Miss false q1532) => q6647 q6656 :); have q6660 := (fun (q6658 : Oom.Holds false q1532) => have q6659 := (Oom.fuse_pos _ _ _ _ _ _ q1548 rfl rfl rfl true _ q6651 q6658 :);
     (q6648 q6649 q6650 q6659 q6652 q6653 q6654 q6655 :) :); (Oom.pivot _ _ q6657 q6660 :)
   let q6664 := Oom.dot (Int.negSucc 75) Oom.dotU q1595
   have q6677 := fun (q6662 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ)) → False) (q6663 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true
     (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L
     (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true q1594 → Oom.Miss true q6664 → Oom.Miss true q1597 → Oom.Miss true (Oom.dot (Int.negSucc 75) Oom.dotU q1599) → False) (q6665 : Oom.Miss false q5168) (q6666 : Oom.Miss true q1180)
     (q6667 : Oom.Miss true q1535) (q6668 : Oom.Miss true q843) (q6669 : Oom.Miss true q6466) (q6670 : Oom.Miss true q1208) (q6671 : Oom.Miss true q6467) => have q6673 := (fun (q6672 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) => q6662 q6672 :); have q6676 := (fun (q6674 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) => q6663 q6665 q6666 q6667
     (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q547 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 77))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q6674) (@Oom.fuse_pos _ _ _ _ _ _ q1612 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6674) (@Oom.fuse_pos _ _ _ q1594 _ q843 q1616
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6668 q6674) (@Oom.fuse_pos _ _ _ q6664 _ q6466 (@Oom.fuse_both _ _ _ q1595 _ q1205 q1620 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q6669 q6674) (@Oom.fuse_pos _ _ _ q1597 _ q1208 q1626 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6670 q6674) (@Oom.fuse_pos _ _ _ _ _ q6467
     (@Oom.fuse_both _ _ _ q1599 _ q1211 q1637 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6671 q6674) :); (Oom.pivot _ _ q6673 q6676 :)
   have q6694 := fun (q6678 : Oom.Miss false q1655 → False) (q6679 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true q1594 → Oom.Miss true q6664 → Oom.Miss true q1597 → Oom.Miss true (Oom.dot
     (Int.negSucc 75) Oom.dotU q1658) → False) (q6680 : Oom.Miss false q5168) (q6681 : Oom.Miss true q1180) (q6682 : Oom.Miss true q1535) (q6683 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.card Bool)) Oom.dotZ))) (q6684 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q6685 : Oom.Miss true q1594) (q6686 : Oom.Miss true q6664) (q6687 : Oom.Miss true q1597)
     (q6688 : Oom.Miss true (Oom.dot (Int.negSucc 75) Oom.dotU q1599)) => have q6690 := (fun (q6689 : Oom.Miss false q1655) => q6678 q6689 :); have q6693 := (fun (q6691 : Oom.Holds false q1655) =>
     q6679 q6680 q6681 q6682 q6683 q6684 q6685 q6686 q6687 (@Oom.fuse_pos _ _ _ _ q1655 _ (@Oom.fuse_both _ _ _ q1658 _ q1599 q1675 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 75))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q6688 q6691) :); (Oom.pivot _ _ q6690 q6693 :)
   let q6696 := Oom.dot (Int.negSucc 76) Oom.dotU q1696
   have q6714 := fun (q6695 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true (Oom.dot
     (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true q1594 → Oom.Miss true q1694 → Oom.Miss true q6696 → Oom.Miss true q1597 → False) (q6697 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1695 (Oom.dot (Int.ofNat 1) q1654 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1695 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
     (q6698 : Oom.Miss false q5168) (q6699 : Oom.Miss true q1180) (q6700 : Oom.Miss true q1535) (q6701 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q6702 : Oom.Miss true
     (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q6703 : Oom.Miss true q1594) (q6704 : Oom.Miss true q6664) (q6705 : Oom.Miss true q1597) (q6706 : Oom.Miss true (Oom.dot
     (Int.negSucc 75) Oom.dotU q1658)) => have q6708 := (Oom.weaken true true (Int.negSucc 76) (Int.negSucc 75) q1595 rfl q6704 :); have q6710 := (fun (q6707 : Oom.Miss true q6696) =>
     q6695 q6698 q6699 q6700 q6701 q6702 q6703 q6708 q6707 q6705 :); have q6713 := (fun (q6711 : Oom.Holds true q6696) => q6697 (@Oom.fuse_pos _ _ _ _ q6696 _ (@Oom.fuse_both _ _ _ _ q1696 q1658 q1715 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 75)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6706 q6711) (@Oom.fuse_pos _ _ _ _ q6696 q6664 (@Oom.fuse_both _ _ _ _ q1696 q1595 q1719 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 75))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6704 q6711) :); (Oom.pivot _ _ q6710 q6713 :)
   have q6731 := fun (q6715 : Oom.Miss false q1726 → False) (q6716 : Oom.Miss false q5168 → Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true q1594 → Oom.Miss true q1694 → Oom.Miss true (Oom.dot
     (Int.negSucc 76) Oom.dotU q1728) → Oom.Miss true q1597 → False) (q6717 : Oom.Miss false q5168) (q6718 : Oom.Miss true q1180) (q6719 : Oom.Miss true q1535) (q6720 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L (Nat.card Bool)) Oom.dotZ))) (q6721 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q6722 : Oom.Miss true q1594) (q6723 : Oom.Miss true q1694)
     (q6724 : Oom.Miss true q6696) (q6725 : Oom.Miss true q1597) => have q6727 := (fun (q6726 : Oom.Miss false q1726) => q6715 q6726 :); have q6730 := (fun (q6728 : Oom.Holds false q1726) => q6716 q6717 q6718 q6719 q6720 q6721 q6722 q6723
     (@Oom.fuse_pos _ _ _ _ q1726 q6696 (@Oom.fuse_both _ _ _ q1728 _ q1696 q1743 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 76))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6724 q6728) q6725 :); (Oom.pivot _ _ q6727 q6730 :)
   let q6733 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1750 (Oom.dot (Int.ofNat 1) q1725 Oom.dotZ))
   have q6747 := Oom.fuse_right _ _ _ _ _ _ q1741 q1725 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q6748 := Oom.fuse_cancel _ _ _ _ _ _ q6747 q1750 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q6749 := Oom.fuse_both _ _ _ _ _ _ q6748 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q6753 := fun (q6732 : Oom.Miss false q6733 → Oom.Miss false q5168 → False) (q6734 : Oom.Miss true q1180 → Oom.Miss true q1535 → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ)) → Oom.Miss true q1594 → Oom.Miss true q1694 → Oom.Miss true q1751 → Oom.Miss true q1597 → False)
     (q6735 : Oom.Miss false q5168) (q6736 : Oom.Miss true q1180) (q6737 : Oom.Miss true q1535) (q6738 : Oom.Miss true (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q6739 : Oom.Miss true
     (Oom.dot (Int.negSucc 78) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q6740 : Oom.Miss true q1594) (q6741 : Oom.Miss true q1694) (q6742 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU q1728))
     (q6743 : Oom.Miss true q1597) => have q6745 := (fun (q6744 : Oom.Miss false q6733) => q6732 q6744 q6735 :); have q6752 := (fun (q6746 : Oom.Holds false q6733) => have q6750 := (Oom.fuse_pos _ _ _ _ _ _ q6749 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6742 q6746 :); (q6734 q6736 q6737 q6738 q6739 q6740 q6741 q6750 q6743 :) :); (Oom.pivot _ _ q6745 q6752 :)
   have q6793 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q6795 := Oom.fuse_cancel _ _ _ _ _ _ q212 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6796 := Oom.fuse_both _ _ _ _ _ _ q6795 Oom.dotU (Int.negSucc 70) (Int.ofNat 0) (Int.negSucc 70) rfl
   have q6798 := Oom.fuse_cancel _ _ _ _ _ _ q2592 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6799 := Oom.fuse_both _ _ _ _ _ _ q6798 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) rfl
   have q6802 := Oom.fuse_both _ _ _ _ _ _ q5161 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
   have q6805 := Oom.fuse_cancel _ _ _ _ _ _ q2605 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6806 := Oom.fuse_both _ _ _ _ _ _ q6805 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
   have q6810 := fun (q6783 : Oom.Miss false q142 → Oom.Miss true (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q105 → Oom.Miss true q49 → Oom.Miss true q110 → Oom.Miss true q5901 → False)
     (q6784 : Oom.Miss false q142 → Oom.Miss false q242 → Oom.Miss true q252 → Oom.Miss true q250 → Oom.Miss true q254 → Oom.Miss true q256 → False) (q6785 : Oom.Miss false q142) (q6786 : Oom.Miss true (Oom.dot (Int.negSucc 58) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q6787 : Oom.Miss true q105) (q6788 : Oom.Miss true q49) (q6789 : Oom.Miss true q110) => have q6791 := (fun (q6790 : Oom.Miss true q5901) => q6783 q6785 q6786 q6787 q6788 q6789 q6790 :);
     have q6800 := (Oom.weaken true false (Int.negSucc 76) (Int.negSucc 0) q107 rfl q6785 :); have q6803 := (Oom.weaken true true (Int.negSucc 59) (Int.negSucc 58) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q6786 :);
     have q6807 := (Oom.weaken true true (Int.negSucc 60) (Int.negSucc 59) q109 rfl q6789 :); have q6809 := (fun (q6792 : Oom.Holds true q5901) => have q6794 := (Oom.fuse_pos _ _ _ _ _ _ q6793 rfl rfl rfl false _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q6792 :); have q6797 := (Oom.fuse_pos _ _ _ _ _ _ q6796 rfl rfl rfl true _ q6788 q6792 :); have q6801 := (Oom.fuse_pos _ _ _ _ _ _ q6799 rfl rfl rfl true _ q6800 q6792 :);
     have q6804 := (Oom.fuse_pos _ _ _ _ _ _ q6802 rfl rfl rfl true _ q6803 q6792 :); have q6808 := (Oom.fuse_pos _ _ _ _ _ _ q6806 rfl rfl rfl true _ q6807 q6792 :); (q6784 q6785 q6794 q6801 q6804 q6797 q6808 :) :);
     (Oom.pivot _ _ q6791 q6809 :)
   let q6812 := Oom.dot (Int.ofNat 1) Oom.dotU q238
   let q6813 := Oom.dot (Int.negSucc 60) Oom.dotU q109
   let q6815 := Oom.dot (Int.negSucc 71) Oom.dotU q253
   have q6828 := Oom.fuse_both _ _ _ _ _ _ q6795 Oom.dotU (Int.negSucc 71) (Int.ofNat 1) (Int.negSucc 70) rfl
   have q6830 := Oom.fuse_both _ _ _ _ _ _ q6805 Oom.dotU (Int.negSucc 60) (Int.ofNat 1) (Int.negSucc 59) rfl
   have q6832 := Oom.fuse_both _ _ _ _ _ _ q6798 Oom.dotU (Int.negSucc 76) (Int.ofNat 1) (Int.negSucc 75) rfl
   have q6835 := Oom.fuse_both _ _ _ _ _ _ q5161 Oom.dotU (Int.negSucc 59) (Int.ofNat 1) (Int.negSucc 58) rfl
   have q6839 := fun (q6811 : Oom.Miss false q142 → Oom.Miss true q6812 → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q105 → Oom.Miss true q49 → Oom.Miss true q6813 → False)
     (q6814 : Oom.Miss false q142 → Oom.Miss false q242 → Oom.Miss true q252 → Oom.Miss true q250 → Oom.Miss true q6815 → Oom.Miss true q256 → Oom.Miss true q5901 → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q49 → Oom.Miss true q6813 → False) (q6816 : Oom.Miss false q142) (q6817 : Oom.Miss true (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q6818 : Oom.Miss true q105)
     (q6819 : Oom.Miss true q49) (q6820 : Oom.Miss true q110) (q6821 : Oom.Miss true q5901) => have q6823 := (Oom.weaken true true (Int.negSucc 59) (Int.negSucc 58) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q6817 :);
     have q6824 := (Oom.weaken true true (Int.negSucc 60) (Int.negSucc 59) q109 rfl q6820 :); have q6825 := (fun (q6822 : Oom.Miss true q6812) => q6811 q6816 q6822 q6823 q6818 q6819 q6824 :); have q6833 := (Oom.weaken true false
     (Int.negSucc 75) (Int.negSucc 0) q107 rfl q6816 :); have q6838 := (fun (q6826 : Oom.Holds true q6812) => have q6827 := (Oom.fuse_pos _ _ _ _ _ _ q1688 rfl rfl rfl false _ Oom.miss_zero q6826 :);
     have q6829 := (Oom.fuse_pos _ _ _ _ _ _ q6828 rfl rfl rfl true _ q6819 q6826 :); have q6831 := (Oom.fuse_pos _ _ _ _ _ _ q6830 rfl rfl rfl true _ q6820 q6826 :);
     have q6834 := (Oom.fuse_pos _ _ _ _ _ _ q6832 rfl rfl rfl true _ q6833 q6826 :); have q6836 := (Oom.fuse_pos _ _ _ _ _ _ q6835 rfl rfl rfl true _ q6817 q6826 :); (q6814 q6816 q6827 q6834 q6836 q6829 q6831 q6821 q6823 q6819 q6824 :) :);
     (Oom.pivot _ _ q6825 q6838 :)
   let q6842 := Oom.dot (Int.negSucc 62) Oom.dotU q322
   let q6843 := Oom.dot (Int.ofNat 1) q315 q107
   let q6844 := Oom.dot (Int.negSucc 59) Oom.dotU q6843
   have q6853 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.negSucc 62) (Int.ofNat 0) (Int.negSucc 62) rfl
   have q6855 := Oom.fuse_cancel _ _ _ _ _ _ q118 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q6856 := Oom.fuse_both _ _ _ _ _ _ q6855 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q6860 := fun (q6840 : Oom.Miss false q317 → False) (q6841 : Oom.Miss false q142 → Oom.Miss true q6812 → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q6842 → Oom.Miss true q49 → Oom.Miss true q6813 → Oom.Miss true q6844 → False) (q6845 : Oom.Miss false q142) (q6846 : Oom.Miss true q6812) (q6847 : Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q6848 : Oom.Miss true q105) (q6849 : Oom.Miss true q49) (q6850 : Oom.Miss true q6813) => have q6858 := (fun (q6852 : Oom.Holds false q317) =>
     have q6854 := (Oom.fuse_pos _ _ _ _ _ _ q6853 rfl rfl rfl true _ q6848 q6852 :); have q6857 := (Oom.fuse_pos _ _ _ _ _ _ q6856 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6852 :);
     (q6841 q6845 q6846 q6847 q6854 q6849 q6850 q6857 :) :); (Oom.pivot _ _ (fun (q6851 : Oom.Miss false q317) => q6840 q6851) q6858 :)
   let q6862 := Oom.dot (Int.ofNat 1) Oom.dotU q322
   have q6874 := Oom.fuse_both _ _ _ _ _ _ q5978 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q6879 := fun (q6861 : Oom.Miss false q6862 → False) (q6863 : Oom.Miss false q142 → Oom.Miss true q345 → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q6842 → Oom.Miss true q239 → Oom.Miss true q49 → Oom.Miss true q6813 → Oom.Miss true q6844 → False) (q6864 : Oom.Miss false q142) (q6865 : Oom.Miss true q6812) (q6866 : Oom.Miss true (Oom.dot
     (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q6867 : Oom.Miss true q6842) (q6868 : Oom.Miss true q49) (q6869 : Oom.Miss true q6813) (q6870 : Oom.Miss true q6844) => have q6872 := (fun
     (q6871 : Oom.Miss false q6862) => q6861 q6871 :); have q6876 := (Oom.weaken true true (Int.negSucc 59) (Int.ofNat 1) q238 rfl q6865 :); have q6878 := (fun (q6873 : Oom.Holds false q6862) =>
     have q6875 := (Oom.fuse_pos _ _ _ _ _ _ q6874 rfl rfl rfl true _ q6865 q6873 :); (q6863 q6864 q6875 q6866 q6867 q6876 q6868 q6869 q6870 :) :); (Oom.pivot _ _ q6872 q6878 :)
   let q6882 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q322
   have q6894 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 65)
   have q6895 := Oom.fuse_cancel _ _ _ _ _ _ q6894 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6896 := Oom.fuse_both _ _ _ _ _ _ q6895 Oom.dotU (Int.ofNat 15) (Int.negSucc 79) (Int.negSucc 0) rfl
   have q6898 := Oom.fuse_left _ _ _ _ _ _ q2592 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q6899 := Oom.fuse_cancel _ _ _ _ _ _ q6898 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6900 := Oom.fuse_both _ _ _ _ _ _ q6899 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q6903 := Oom.fuse_both _ _ _ _ _ _ q4474 Oom.dotU (Int.ofNat 3) (Int.negSucc 79) (Int.negSucc 76) rfl
   have q6905 := Oom.fuse_cancel _ _ _ _ _ _ q124 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6906 := Oom.fuse_both _ _ _ _ _ _ q6905 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q6908 := Oom.fuse_cancel _ _ _ _ _ _ q393 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6909 := Oom.fuse_both _ _ _ _ _ _ q6908 Oom.dotU (Int.ofNat 17) (Int.negSucc 79) (Int.negSucc 62) rfl
   have q6911 := Oom.fuse_cancel _ _ _ _ _ _ q1228 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6912 := Oom.fuse_both _ _ _ _ _ _ q6911 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q6914 := Oom.fuse_cancel _ _ _ _ _ _ q212 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6915 := Oom.fuse_both _ _ _ _ _ _ q6914 Oom.dotU (Int.ofNat 9) (Int.negSucc 79) (Int.negSucc 70) rfl
   have q6917 := Oom.fuse_cancel _ _ _ _ _ _ q2605 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6918 := Oom.fuse_both _ _ _ _ _ _ q6917 Oom.dotU (Int.ofNat 19) (Int.negSucc 79) (Int.negSucc 60) rfl
   have q6922 := fun (q6880 : (Oom.Miss false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → False :)) (q6881 : (Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q142 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q4429) → Oom.Miss true q345 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q6882) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q238)) → Oom.Miss true (Oom.dot
     (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q34)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q109)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q6843)) → False :)) (q6883 : Oom.Miss false q142) (q6884 : Oom.Miss true q345) (q6885 : Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q6886 : Oom.Miss true q6842) (q6887 : Oom.Miss true q239) (q6888 : Oom.Miss true q49) (q6889 : Oom.Miss true q6813) (q6890 : Oom.Miss true q6844) => have q6892 := (fun (q6891 : (Oom.Miss false (Oom.dot (Int.negSucc 79) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) => q6880 q6891 :); have q6902 := (Oom.weaken true false (Int.negSucc 76) (Int.negSucc 0) q107 rfl q6883 :); have q6921 := (fun (q6893 : (Oom.Holds false (Oom.dot
     (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) => have q6897 := (Oom.fuse_pos _ _ _ _ _ _ q6896 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q6893 :); have q6901 := (Oom.fuse_pos _ _ _ _ _ _ q6900 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6890 q6893 :); have q6904 := (Oom.fuse_pos _ _ _ _ _ _ q6903 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6902 q6893 :); have q6907 := (Oom.fuse_pos _ _ _ _ _ _ q6906 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6885 q6893 :);
     have q6910 := (Oom.fuse_pos _ _ _ _ _ _ q6909 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6886 q6893 :); have q6913 := (Oom.fuse_pos _ _ _ _ _ _ q6912 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q6887 q6893 :); have q6916 := (Oom.fuse_pos _ _ _ _ _ _ q6915 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6888 q6893 :); have q6919 := (Oom.fuse_pos _ _ _ _ _ _ q6918
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6889 q6893 :); (q6881 q6897 q6883 q6904 q6884 q6907 q6910 q6913 q6916 q6919 q6901 :) :); (Oom.pivot _ _ q6892 q6921 :)
   have q6939 := Oom.fuse_left _ _ _ _ _ _ q4521 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6940 := Oom.fuse_cancel _ _ _ _ _ _ q6939 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6941 := Oom.fuse_both _ _ _ _ _ _ q6940 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q6943 := Oom.fuse_left _ _ _ _ _ _ q4515 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q6944 := Oom.fuse_left _ _ _ _ _ _ q6943 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6945 := Oom.fuse_cancel _ _ _ _ _ _ q6944 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6946 := Oom.fuse_both _ _ _ _ _ _ q6945 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q6948 := Oom.fuse_left _ _ _ _ _ _ q4531 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6949 := Oom.fuse_cancel _ _ _ _ _ _ q6948 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6950 := Oom.fuse_both _ _ _ _ _ _ q6949 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q6952 := Oom.fuse_left _ _ _ _ _ _ q213 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6953 := Oom.fuse_cancel _ _ _ _ _ _ q6952 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6954 := Oom.fuse_both _ _ _ _ _ _ q6953 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q6956 := Oom.fuse_left _ _ _ _ _ _ q4542 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6957 := Oom.fuse_cancel _ _ _ _ _ _ q6956 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6958 := Oom.fuse_both _ _ _ _ _ _ q6957 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q6960 := Oom.fuse_left _ _ _ _ _ _ q4502 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q6961 := Oom.fuse_left _ _ _ _ _ _ q6960 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6962 := Oom.fuse_cancel _ _ _ _ _ _ q6961 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6963 := Oom.fuse_both _ _ _ _ _ _ q6962 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q6966 := Oom.fuse_both _ _ _ _ _ _ q4507 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q6968 := Oom.fuse_both _ _ _ _ _ _ q4528 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q6972 := fun (q6923 : Oom.Miss false q4481 → False) (q6924 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q2135 → Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU q2131) → Oom.Miss true q345 → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q4485) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) q133))) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q320))) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q236))) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q137))) → Oom.Miss true
     (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2130 q6882)) → False :)) (q6925 : (Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) (q6926 : Oom.Miss false q142) (q6927 : Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU q4429)) (q6928 : Oom.Miss true q345) (q6929 : (Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) :))
     (q6930 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q6882)) (q6931 : (Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q238)) :)) (q6932 : (Oom.Miss true (Oom.dot
     (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q34)) :)) (q6933 : (Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q109)) :)) (q6934 : (Oom.Miss true (Oom.dot
     (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q6843)) :)) => have q6936 := (fun (q6935 : Oom.Miss false q4481) => q6923 q6935 :); have q6965 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 15) (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ :) rfl q6925 :); have q6971 := (fun (q6937 : Oom.Holds false q4481) => have q6938 := (Oom.fuse_pos _ _ _ _ _ _ q4504 rfl rfl rfl false _ q6926 q6937 :);
     have q6942 := (Oom.fuse_pos _ _ _ _ _ _ q6941 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6929 q6937 :); have q6947 := (Oom.fuse_pos _ _ _ _ _ _ q6946 rfl rfl rfl true _ q6930 q6937 :);
     have q6951 := (Oom.fuse_pos _ _ _ _ _ _ q6950 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6931 q6937 :); have q6955 := (Oom.fuse_pos _ _ _ _ _ _ q6954 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q6932 q6937 :); have q6959 := (Oom.fuse_pos _ _ _ _ _ _ q6958 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6933 q6937 :);
     have q6964 := (Oom.fuse_pos _ _ _ _ _ _ q6963 rfl rfl rfl true _ q6934 q6937 :); have q6967 := (Oom.fuse_pos _ _ _ _ _ _ q6966 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6927 q6937 :);
     have q6969 := (Oom.fuse_pos _ _ _ _ _ _ q6968 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6925 q6937 :); (q6924 q6965 q6938 q6967 q6928 q6969 q6942 q6947 q6951 q6955 q6959 q6964 :) :);
     (Oom.pivot _ _ q6936 q6971 :)
   have q6989 := Oom.fuse_right _ _ _ _ _ _ q397 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6990 := Oom.fuse_right _ _ _ _ _ _ q6989 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6991 := Oom.fuse_cancel _ _ _ _ _ _ q6990 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q6992 := Oom.fuse_both _ _ _ _ _ _ q6991 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q6994 := Oom.fuse_right _ _ _ _ _ _ q2792 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6995 := Oom.fuse_right _ _ _ _ _ _ q6994 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6996 := Oom.fuse_cancel _ _ _ _ _ _ q6995 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q6997 := Oom.fuse_both _ _ _ _ _ _ q6996 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q6999 := Oom.fuse_right _ _ _ _ _ _ q401 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7000 := Oom.fuse_right _ _ _ _ _ _ q6999 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7001 := Oom.fuse_cancel _ _ _ _ _ _ q7000 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q7002 := Oom.fuse_both _ _ _ _ _ _ q7001 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q7004 := Oom.fuse_right _ _ _ _ _ _ q2653 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7005 := Oom.fuse_right _ _ _ _ _ _ q7004 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7006 := Oom.fuse_cancel _ _ _ _ _ _ q7005 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q7007 := Oom.fuse_both _ _ _ _ _ _ q7006 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q7009 := Oom.fuse_right _ _ _ _ _ _ q124 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7010 := Oom.fuse_right _ _ _ _ _ _ q7009 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7011 := Oom.fuse_cancel _ _ _ _ _ _ q7010 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q7012 := Oom.fuse_both _ _ _ _ _ _ q7011 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q7014 := Oom.fuse_right _ _ _ _ _ _ q393 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7015 := Oom.fuse_right _ _ _ _ _ _ q7014 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7016 := Oom.fuse_cancel _ _ _ _ _ _ q7015 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q7017 := Oom.fuse_both _ _ _ _ _ _ q7016 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q7021 := fun (q6973 : (Oom.Miss false q2132 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q2135 → False :)) (q6974 : Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU q2116) → Oom.Miss true q345 → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q2619) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU q2676) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2678) → Oom.Miss true
     (Oom.dot (Int.ofNat 20) Oom.dotU q2680) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU q2682) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU q2685) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU q4619) → False)
     (q6975 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) (q6976 : Oom.Miss false q2135) (q6977 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q2131))
     (q6978 : Oom.Miss true q345) (q6979 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q4485)) (q6980 : (Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) q133))) :)) (q6981 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q320))) :)) (q6982 : (Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q236))) :)) (q6983 : (Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) q137))) :)) (q6984 : (Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) :))
     (q6985 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 q6882))) => have q6987 := (fun (q6986 : Oom.Miss false q2132) => q6973 q6986 q6975 q6976 :); have q7020 := (fun (q6988 : Oom.Holds false q2132) =>
     have q6993 := (Oom.fuse_pos _ _ _ _ _ _ q6992 rfl rfl rfl true _ q6980 q6988 :); have q6998 := (Oom.fuse_pos _ _ _ _ _ _ q6997 rfl rfl rfl true _ q6981 q6988 :);
     have q7003 := (Oom.fuse_pos _ _ _ _ _ _ q7002 rfl rfl rfl true _ q6982 q6988 :); have q7008 := (Oom.fuse_pos _ _ _ _ _ _ q7007 rfl rfl rfl true _ q6983 q6988 :);
     have q7013 := (Oom.fuse_pos _ _ _ _ _ _ q7012 rfl rfl rfl true _ q6984 q6988 :); have q7018 := (Oom.fuse_pos _ _ _ _ _ _ q7017 rfl rfl rfl true _ q6985 q6988 :); (q6974 (@Oom.fuse_pos _ _ _ _ q2132 _
     (@Oom.fuse_both _ _ _ q2116 _ q2131 q4571 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6977 q6988) q6978 (@Oom.fuse_pos _ _ _ _ q2132 _
     (@Oom.fuse_both _ _ _ q2619 _ q4485 q4593 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 15))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6979 q6988) q6993 q6998 q7003 q7008 q7013 q7018 :) :); (Oom.pivot _ _ q6987 q7020 :)
   let q7023 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2186 Oom.dotZ)
   have q7040 := fun (q7022 : Oom.Miss false q7023 → False) (q7024 : Oom.Miss false q2120 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q2199) → Oom.Miss true q345 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2186 q2116)) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2619)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2676)) → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2678)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2680)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2186 q2682)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q2685)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2186 q4619)) → False)
     (q7025 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q2116)) (q7026 : Oom.Miss true q345) (q7027 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q2619)) (q7028 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU q2676))
     (q7029 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2678)) (q7030 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU q2680)) (q7031 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU q2682)) (q7032 : Oom.Miss true (Oom.dot
     (Int.ofNat 19) Oom.dotU q2685)) (q7033 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU q4619)) => have q7035 := (fun (q7034 : Oom.Miss false q7023) => q7022 q7034 :); have q7037 := (Oom.weaken false true (Int.negSucc 0)
     (Int.ofNat 3) q2116 rfl q7025 :); have q7039 := (fun (q7036 : Oom.Holds false q7023) => q7024 q7037 (@Oom.fuse_pos _ _ _ _ q7023 _ (@Oom.fuse_both _ _ _ q2199 _ _ q2191 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q7036) q7026 (@Oom.fuse_pos _ _ _ _ q7023 _ (@Oom.fuse_both _ _ _ _ _ q2116 (@Oom.fuse_cancel _ _ _ q2116 _ q2116 q2212 q2186 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7025 q7036) (@Oom.fuse_pos _ _ _ _ q7023 _ (@Oom.fuse_both _ _ _ _ _ q2619
     (@Oom.fuse_cancel _ _ _ q2619 _ q2619 q2782 q2186 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 15))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7027 q7036) (@Oom.fuse_pos _ _ _ _ q7023 _
     (@Oom.fuse_both _ _ _ _ _ q2676 (@Oom.fuse_cancel _ _ _ q2676 _ q2676 q2787 q2186 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 20))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7028 q7036)
     (@Oom.fuse_pos _ _ _ _ q7023 _ (@Oom.fuse_both _ _ _ _ _ q2678 (@Oom.fuse_cancel _ _ _ q2678 _ q2678 q2793 q2186 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q7029 q7036) (@Oom.fuse_pos _ _ _ _ q7023 _ (@Oom.fuse_both _ _ _ _ _ q2680 (@Oom.fuse_cancel _ _ _ q2680 _ q2680 q2798 q2186 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 20)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7030 q7036) (@Oom.fuse_pos _ _ _ _ q7023 _ (@Oom.fuse_both _ _ _ _ _ q2682 (@Oom.fuse_cancel _ _ _ q2682 _ q2682 q2803 q2186 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
     (@Eq.refl ℤ (Int.ofNat 9))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7031 q7036) (@Oom.fuse_pos _ _ _ _ q7023 _ (@Oom.fuse_both _ _ _ _ _ q2685 (@Oom.fuse_cancel _ _ _ q2685 _ q2685 q2808 q2186 _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 19))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7032 q7036) (@Oom.fuse_pos _ _ _ _ q7023 _ (@Oom.fuse_both _ _ _ _ _ q4619
     (@Oom.fuse_cancel _ _ _ q4619 _ q4619 q4729 q2186 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 20))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7033 q7036) :); (Oom.pivot _ _ q7035 q7039 :)
   have q7060 := Oom.fuse_cancel _ _ _ _ _ _ q123 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7061 := Oom.fuse_both _ _ _ _ _ _ q7060 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q7064 := Oom.fuse_cancel _ _ _ _ _ _ q2592 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7065 := Oom.fuse_both _ _ _ _ _ _ q7064 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) rfl
   have q7068 := Oom.fuse_cancel _ _ _ _ _ _ q124 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7069 := Oom.fuse_both _ _ _ _ _ _ q7068 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
   have q7071 := Oom.fuse_cancel _ _ _ _ _ _ q212 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7072 := Oom.fuse_both _ _ _ _ _ _ q7071 Oom.dotU (Int.negSucc 70) (Int.ofNat 0) (Int.negSucc 70) rfl
   have q7074 := Oom.fuse_cancel _ _ _ _ _ _ q2605 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7075 := Oom.fuse_both _ _ _ _ _ _ q7074 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
   have q7078 := fun (q7045 : Oom.Miss false q142 → Oom.Miss false q242 → Oom.Miss false q5168 → Oom.Miss true q252 → Oom.Miss true q250 → Oom.Miss true q6815 → Oom.Miss true q256 → False)
     (q7046 : Oom.Miss false q142 → Oom.Miss false q2557 → Oom.Miss true q345 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU q2558) → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU q2559) → Oom.Miss true (Oom.dot
     (Int.negSucc 70) Oom.dotU q2560) → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU q2561) → False) (q7047 : Oom.Miss false q142) (q7048 : Oom.Miss false q242) (q7049 : Oom.Miss true q252) (q7050 : Oom.Miss true q250)
     (q7051 : Oom.Miss true q6815) (q7052 : Oom.Miss true q256) (q7053 : Oom.Miss true q5901) (q7054 : Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7055 : Oom.Miss true q49)
     (q7056 : Oom.Miss true q6813) => have q7058 := (fun (q7057 : Oom.Miss false q5168) => q7045 q7047 q7048 q7057 q7049 q7050 q7051 q7052 :); have q7066 := (Oom.weaken true false (Int.negSucc 76) (Int.negSucc 0) q107 rfl q7047 :);
     have q7077 := (fun (q7059 : Oom.Holds false q5168) => have q7062 := (Oom.fuse_pos _ _ _ _ _ _ q7061 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q7059 :);
     have q7063 := (Oom.fuse_pos _ _ _ _ _ _ q5979 rfl rfl rfl true _ q7053 q7059 :); have q7067 := (Oom.fuse_pos _ _ _ _ _ _ q7065 rfl rfl rfl true _ q7066 q7059 :);
     have q7070 := (Oom.fuse_pos _ _ _ _ _ _ q7069 rfl rfl rfl true _ q7054 q7059 :); have q7073 := (Oom.fuse_pos _ _ _ _ _ _ q7072 rfl rfl rfl true _ q7055 q7059 :);
     have q7076 := (Oom.fuse_pos _ _ _ _ _ _ q7075 rfl rfl rfl true _ q7056 q7059 :); (q7046 q7047 q7062 q7063 q7067 q7070 q7073 q7076 :) :); (Oom.pivot _ _ q7058 q7077 :)
   let q7081 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q251)
   let q7082 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q241
   let q7083 := Oom.dot (Int.ofNat 15) Oom.dotU q7082
   let q7084 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q249
   let q7085 := Oom.dot (Int.ofNat 20) Oom.dotU q7084
   let q7086 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q253
   let q7087 := Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q255)
   have q7098 := Oom.fuse_left _ _ _ _ _ _ q2592 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7099 := Oom.fuse_cancel _ _ _ _ _ _ q7098 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7100 := Oom.fuse_both _ _ _ _ _ _ q7099 Oom.dotU (Int.ofNat 3) (Int.negSucc 79) (Int.negSucc 76) rfl
   have q7102 := Oom.fuse_left _ _ _ _ _ _ q212 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7103 := Oom.fuse_cancel _ _ _ _ _ _ q7102 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7104 := Oom.fuse_both _ _ _ _ _ _ q7103 Oom.dotU (Int.ofNat 8) (Int.negSucc 79) (Int.negSucc 71) rfl
   have q7106 := Oom.fuse_left _ _ _ _ _ _ q2605 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7107 := Oom.fuse_cancel _ _ _ _ _ _ q7106 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7108 := Oom.fuse_both _ _ _ _ _ _ q7107 Oom.dotU (Int.ofNat 19) (Int.negSucc 79) (Int.negSucc 60) rfl
   have q7110 := Oom.fuse_cancel _ _ _ _ _ _ q54 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7111 := Oom.fuse_both _ _ _ _ _ _ q7110 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 0) rfl
   have q7114 := Oom.fuse_both _ _ _ _ _ _ q4474 Oom.dotU (Int.ofNat 19) (Int.negSucc 79) (Int.negSucc 60) rfl
   have q7117 := Oom.fuse_cancel _ _ _ _ _ _ q1685 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7118 := Oom.fuse_both _ _ _ _ _ _ q7117 Oom.dotU (Int.ofNat 15) (Int.negSucc 79) (Int.negSucc 64) rfl
   have q7120 := Oom.fuse_cancel _ _ _ _ _ _ q2658 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7121 := Oom.fuse_both _ _ _ _ _ _ q7120 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q7125 := fun (q7079 : (Oom.Miss false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → False :)) (q7080 : (Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q142 → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU q4429) → Oom.Miss false q242 → Oom.Miss false q5168 → Oom.Miss true q7081 → Oom.Miss true q7083 → Oom.Miss true q7085 → Oom.Miss true
     (Oom.dot (Int.ofNat 8) Oom.dotU q7086) → Oom.Miss true q7087 → False :)) (q7088 : Oom.Miss false q142) (q7089 : Oom.Miss false q242) (q7090 : Oom.Miss false q5168) (q7091 : Oom.Miss true q252) (q7092 : Oom.Miss true q250)
     (q7093 : Oom.Miss true q6815) (q7094 : Oom.Miss true q256) => have q7096 := (fun (q7095 : (Oom.Miss false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) => q7079 q7095 :);
     have q7113 := (Oom.weaken true false (Int.negSucc 60) (Int.negSucc 0) q107 rfl q7088 :); have q7116 := (Oom.weaken true false (Int.negSucc 64) (Int.negSucc 0) q241 rfl q7089 :); have q7124 := (fun (q7097 : (Oom.Holds false (Oom.dot
     (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) => have q7101 := (Oom.fuse_pos _ _ _ _ _ _ q7100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7091 q7097 :);
     have q7105 := (Oom.fuse_pos _ _ _ _ _ _ q7104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7093 q7097 :); have q7109 := (Oom.fuse_pos _ _ _ _ _ _ q7108 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q7094 q7097 :); have q7112 := (Oom.fuse_pos _ _ _ _ _ _ q7111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7097 :);
     have q7115 := (Oom.fuse_pos _ _ _ _ _ _ q7114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7113 q7097 :); have q7119 := (Oom.fuse_pos _ _ _ _ _ _ q7118 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q7116 q7097 :); have q7122 := (Oom.fuse_pos _ _ _ _ _ _ q7121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7092 q7097 :);
     (q7080 q7112 q7088 q7115 q7089 q7090 q7101 q7119 q7122 q7105 q7109 :) :); (Oom.pivot _ _ q7096 q7124 :)
   let q7128 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 q7082)
   let q7129 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q243))
   let q7130 := Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q245))
   let q7131 := Oom.dot (Int.ofNat 20) Oom.dotU q4485
   let q7132 := Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q247)
   let q7133 := Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 q7084)
   have q7148 := Oom.fuse_left _ _ _ _ _ _ q4502 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7149 := Oom.fuse_left _ _ _ _ _ _ q7148 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7150 := Oom.fuse_cancel _ _ _ _ _ _ q7149 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7151 := Oom.fuse_both _ _ _ _ _ _ q7150 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q7153 := Oom.fuse_left _ _ _ _ _ _ q4515 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7154 := Oom.fuse_left _ _ _ _ _ _ q7153 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7155 := Oom.fuse_cancel _ _ _ _ _ _ q7154 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7156 := Oom.fuse_both _ _ _ _ _ _ q7155 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q7158 := Oom.fuse_left _ _ _ _ _ _ q4521 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7159 := Oom.fuse_left _ _ _ _ _ _ q7158 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7160 := Oom.fuse_cancel _ _ _ _ _ _ q7159 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7161 := Oom.fuse_both _ _ _ _ _ _ q7160 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q7163 := Oom.fuse_left _ _ _ _ _ _ q213 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7164 := Oom.fuse_left _ _ _ _ _ _ q7163 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7165 := Oom.fuse_cancel _ _ _ _ _ _ q7164 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7166 := Oom.fuse_both _ _ _ _ _ _ q7165 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
   have q7168 := Oom.fuse_left _ _ _ _ _ _ q4542 q235 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7169 := Oom.fuse_left _ _ _ _ _ _ q7168 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7170 := Oom.fuse_cancel _ _ _ _ _ _ q7169 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7171 := Oom.fuse_both _ _ _ _ _ _ q7170 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q7174 := Oom.fuse_both _ _ _ _ _ _ q4507 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) rfl
   have q7176 := Oom.fuse_both _ _ _ _ _ _ q4528 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q7180 := fun (q7126 : Oom.Miss false q4481 → False) (q7127 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q2135 → Oom.Miss true (Oom.dot
     (Int.ofNat 19) Oom.dotU q2131) → Oom.Miss false q242 → Oom.Miss false q5168 → Oom.Miss true q7128 → Oom.Miss true q7129 → Oom.Miss true q7130 → Oom.Miss true q7131 → Oom.Miss true (Oom.dot
     (Int.ofNat 8) Oom.dotU q7132) → Oom.Miss true q7133 → False :)) (q7134 : (Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) (q7135 : Oom.Miss false q142)
     (q7136 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU q4429)) (q7137 : Oom.Miss false q242) (q7138 : Oom.Miss false q5168) (q7139 : Oom.Miss true q7081) (q7140 : Oom.Miss true q7083) (q7141 : Oom.Miss true q7085)
     (q7142 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU q7086)) (q7143 : Oom.Miss true q7087) => have q7145 := (fun (q7144 : Oom.Miss false q4481) => q7126 q7144 :); have q7173 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 20)
     (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ :) rfl q7134 :); have q7179 := (fun (q7146 : Oom.Holds false q4481) => have q7147 := (Oom.fuse_pos _ _ _ _ _ _ q4504 rfl rfl rfl false _ q7135 q7146 :);
     have q7152 := (Oom.fuse_pos _ _ _ _ _ _ q7151 rfl rfl rfl true _ q7139 q7146 :); have q7157 := (Oom.fuse_pos _ _ _ _ _ _ q7156 rfl rfl rfl true _ q7140 q7146 :);
     have q7162 := (Oom.fuse_pos _ _ _ _ _ _ q7161 rfl rfl rfl true _ q7141 q7146 :); have q7167 := (Oom.fuse_pos _ _ _ _ _ _ q7166 rfl rfl rfl true _ q7142 q7146 :);
     have q7172 := (Oom.fuse_pos _ _ _ _ _ _ q7171 rfl rfl rfl true _ q7143 q7146 :); have q7175 := (Oom.fuse_pos _ _ _ _ _ _ q7174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7136 q7146 :);
     have q7177 := (Oom.fuse_pos _ _ _ _ _ _ q7176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7134 q7146 :); (q7127 q7173 q7147 q7175 q7137 q7138 q7152 q7157 q7162 q7177 q7167 q7172 :) :);
     (Oom.pivot _ _ q7145 q7179 :)
   have q7197 := Oom.fuse_right _ _ _ _ _ _ q1685 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7198 := Oom.fuse_right _ _ _ _ _ _ q7197 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7199 := Oom.fuse_cancel _ _ _ _ _ _ q7198 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q7200 := Oom.fuse_both _ _ _ _ _ _ q7199 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q7202 := Oom.fuse_right _ _ _ _ _ _ q2638 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7203 := Oom.fuse_right _ _ _ _ _ _ q7202 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7204 := Oom.fuse_cancel _ _ _ _ _ _ q7203 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q7205 := Oom.fuse_both _ _ _ _ _ _ q7204 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q7207 := Oom.fuse_right _ _ _ _ _ _ q2642 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7208 := Oom.fuse_right _ _ _ _ _ _ q7207 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7209 := Oom.fuse_cancel _ _ _ _ _ _ q7208 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q7210 := Oom.fuse_both _ _ _ _ _ _ q7209 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q7212 := Oom.fuse_both _ _ _ _ _ _ q4593 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q7214 := Oom.fuse_right _ _ _ _ _ _ q2654 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7215 := Oom.fuse_right _ _ _ _ _ _ q7214 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7216 := Oom.fuse_cancel _ _ _ _ _ _ q7215 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q7217 := Oom.fuse_both _ _ _ _ _ _ q7216 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) rfl
   have q7219 := Oom.fuse_right _ _ _ _ _ _ q2658 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7220 := Oom.fuse_right _ _ _ _ _ _ q7219 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7221 := Oom.fuse_cancel _ _ _ _ _ _ q7220 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q7222 := Oom.fuse_both _ _ _ _ _ _ q7221 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q7226 := fun (q7181 : (Oom.Miss false q2132 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q2135 → False :)) (q7182 : Oom.Miss true (Oom.dot
     (Int.ofNat 19) Oom.dotU q2116) → Oom.Miss false q242 → Oom.Miss false q5168 → Oom.Miss true q2616 → Oom.Miss true q2617 → Oom.Miss true q2618 → Oom.Miss true q2620 → Oom.Miss true (Oom.dot
     (Int.ofNat 8) Oom.dotU q2621) → Oom.Miss true q2623 → False) (q7183 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) (q7184 : Oom.Miss false q2135)
     (q7185 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU q2131)) (q7186 : Oom.Miss false q242) (q7187 : Oom.Miss false q5168) (q7188 : Oom.Miss true q7128) (q7189 : Oom.Miss true q7129) (q7190 : Oom.Miss true q7130)
     (q7191 : Oom.Miss true q7131) (q7192 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU q7132)) (q7193 : Oom.Miss true q7133) => have q7195 := (fun (q7194 : Oom.Miss false q2132) => q7181 q7194 q7183 q7184 :); have q7225 := (fun
     (q7196 : Oom.Holds false q2132) => have q7201 := (Oom.fuse_pos _ _ _ _ _ _ q7200 rfl rfl rfl true _ q7188 q7196 :); have q7206 := (Oom.fuse_pos _ _ _ _ _ _ q7205 rfl rfl rfl true _ q7189 q7196 :);
     have q7211 := (Oom.fuse_pos _ _ _ _ _ _ q7210 rfl rfl rfl true _ q7190 q7196 :); have q7213 := (Oom.fuse_pos _ _ _ _ _ _ q7212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7191 q7196 :);
     have q7218 := (Oom.fuse_pos _ _ _ _ _ _ q7217 rfl rfl rfl true _ q7192 q7196 :); have q7223 := (Oom.fuse_pos _ _ _ _ _ _ q7222 rfl rfl rfl true _ q7193 q7196 :); (q7182 (@Oom.fuse_pos _ _ _ _ q2132 _
     (@Oom.fuse_both _ _ _ q2116 _ q2131 q4571 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 19))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7185 q7196) q7186 q7187 q7201 q7206 q7211 q7213 q7218 q7223 :) :);
     (Oom.pivot _ _ q7195 q7225 :)
   have q7250 := fun (q7227 : Oom.Miss false q2670 → False) (q7228 : Oom.Miss false q2120 → Oom.Miss false q2672 → Oom.Miss false q5168 → Oom.Miss true q2674 → Oom.Miss true q2675 → Oom.Miss true q2677 → Oom.Miss true q2681 → Oom.Miss true
     (Oom.dot (Int.ofNat 8) Oom.dotU q2683) → Oom.Miss true q2687 → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU q2689) → False) (q7229 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU q2116)) (q7230 : Oom.Miss false q242)
     (q7231 : Oom.Miss false q5168) (q7232 : Oom.Miss true q2616) (q7233 : Oom.Miss true q2617) (q7234 : Oom.Miss true q2618) (q7235 : Oom.Miss true q2620) (q7236 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU q2621))
     (q7237 : Oom.Miss true q2623) => have q7239 := (fun (q7238 : Oom.Miss false q2670) => q7227 q7238 :); have q7241 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 19) q2116 rfl q7229 :); have q7249 := (fun
     (q7240 : Oom.Holds false q2670) => have q7242 := (Oom.fuse_pos _ _ _ _ _ _ q2705 rfl rfl rfl false _ q7230 q7240 :); have q7243 := (Oom.fuse_pos _ _ _ _ _ _ q2709 rfl rfl rfl true _ q7232 q7240 :);
     have q7244 := (Oom.fuse_pos _ _ _ _ _ _ q2714 rfl rfl rfl true _ q7233 q7240 :); have q7245 := (Oom.fuse_pos _ _ _ _ _ _ q2719 rfl rfl rfl true _ q7234 q7240 :);
     have q7246 := (Oom.fuse_pos _ _ _ _ _ _ q2729 rfl rfl rfl true _ q7235 q7240 :); have q7247 := (Oom.fuse_pos _ _ _ _ _ _ q2738 rfl rfl rfl true _ q7237 q7240 :); (q7228 q7241 q7242 q7231 q7243 q7244 q7245 q7246
     (@Oom.fuse_pos _ _ _ _ q2670 _ (@Oom.fuse_both _ _ _ q2683 _ q2621 q2733 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 8))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7236 q7240) q7247 (@Oom.fuse_pos _ _ _ _ q2670 _
     (@Oom.fuse_both _ _ _ q2689 _ q2116 q2741 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 19))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7229 q7240) :) :); (Oom.pivot _ _ q7239 q7249 :)
   have q7274 := fun (q7251 : Oom.Miss false q2210 → False) (q7252 : Oom.Miss false q2120 → Oom.Miss false q2122 → Oom.Miss false q5168 → Oom.Miss true q2750 → Oom.Miss true q2751 → Oom.Miss true q2752 → Oom.Miss true q2754 → Oom.Miss true
     (Oom.dot (Int.ofNat 8) Oom.dotU q2755) → Oom.Miss true q2758 → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU q2759) → False) (q7253 : Oom.Miss false q2120) (q7254 : Oom.Miss false q2672) (q7255 : Oom.Miss false q5168)
     (q7256 : Oom.Miss true q2674) (q7257 : Oom.Miss true q2675) (q7258 : Oom.Miss true q2677) (q7259 : Oom.Miss true q2681) (q7260 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU q2683)) (q7261 : Oom.Miss true q2687) (q7262 : Oom.Miss true
     (Oom.dot (Int.ofNat 19) Oom.dotU q2689)) => have q7264 := (fun (q7263 : Oom.Miss false q2210) => q7251 q7263 :); have q7273 := (fun (q7265 : Oom.Holds false q2210) =>
     have q7266 := (Oom.fuse_pos _ _ _ _ _ _ q2776 rfl rfl rfl false _ q7254 q7265 :); have q7267 := (Oom.fuse_pos _ _ _ _ _ _ q2780 rfl rfl rfl true _ q7256 q7265 :);
     have q7268 := (Oom.fuse_pos _ _ _ _ _ _ q2785 rfl rfl rfl true _ q7257 q7265 :); have q7269 := (Oom.fuse_pos _ _ _ _ _ _ q2790 rfl rfl rfl true _ q7258 q7265 :);
     have q7270 := (Oom.fuse_pos _ _ _ _ _ _ q2801 rfl rfl rfl true _ q7259 q7265 :); have q7271 := (Oom.fuse_pos _ _ _ _ _ _ q2811 rfl rfl rfl true _ q7261 q7265 :); (q7252 q7253 q7266 q7255 q7267 q7268 q7269 q7270
     (@Oom.fuse_pos _ _ _ _ q2210 _ (@Oom.fuse_both _ _ _ q2755 _ q2683 q2805 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 8))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7260 q7265) q7271 (@Oom.fuse_pos _ _ _ _ q2210 _
     (@Oom.fuse_both _ _ _ q2759 _ q2689 q2815 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 19))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7262 q7265) :) :); (Oom.pivot _ _ q7264 q7273 :)
   let q7277 := Oom.dot (Int.ofNat 8) Oom.dotU q2832
   have q7296 := Oom.fuse_both _ _ _ _ _ _ q2878 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) rfl
   have q7298 := Oom.fuse_both _ _ _ _ _ _ q2888 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) rfl
   have q7302 := fun (q7275 : Oom.Miss false q2118 → Oom.Miss false q2120 → Oom.Miss false q2122 → False)
     (q7276 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2827 → Oom.Miss true q2831 → Oom.Miss true q7277 → Oom.Miss true q2835 → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU q2836) → False)
     (q7278 : Oom.Miss false q2120) (q7279 : Oom.Miss false q2122) (q7280 : Oom.Miss false q5168) (q7281 : Oom.Miss true q2750) (q7282 : Oom.Miss true q2751) (q7283 : Oom.Miss true q2752) (q7284 : Oom.Miss true q2754) (q7285 : Oom.Miss true
     (Oom.dot (Int.ofNat 8) Oom.dotU q2755)) (q7286 : Oom.Miss true q2758) (q7287 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU q2759)) => have q7289 := (fun (q7288 : Oom.Miss false q2118) => q7275 q7288 q7278 q7279 :);
     have q7301 := (fun (q7290 : Oom.Holds false q2118) => have q7291 := (Oom.fuse_pos _ _ _ _ _ _ q2854 rfl rfl rfl true _ q7281 q7290 :); have q7292 := (Oom.fuse_pos _ _ _ _ _ _ q2859 rfl rfl rfl true _ q7282 q7290 :);
     have q7293 := (Oom.fuse_pos _ _ _ _ _ _ q2864 rfl rfl rfl true _ q7283 q7290 :); have q7294 := (Oom.fuse_pos _ _ _ _ _ _ q2874 rfl rfl rfl true _ q7284 q7290 :);
     have q7295 := (Oom.fuse_pos _ _ _ _ _ _ q2884 rfl rfl rfl true _ q7286 q7290 :); have q7297 := (Oom.fuse_pos _ _ _ _ _ _ q7296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7285 q7290 :);
     have q7299 := (Oom.fuse_pos _ _ _ _ _ _ q7298 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7287 q7290 :); (q7276 q7280 q7291 q7292 q7293 q7294 q7297 q7295 q7299 :) :); (Oom.pivot _ _ q7289 q7301 :)
   let q7305 := Oom.dot (Int.ofNat 16) Oom.dotU q2830
   let q7306 := Oom.dot (Int.ofNat 3) Oom.dotU q2900
   have q7322 := fun (q7303 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ)) → False)
     (q7304 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q7305 → Oom.Miss true q7277 → Oom.Miss true q2899 → Oom.Miss true q7306 → Oom.Miss true q2902 → Oom.Miss true q2903 → False)
     (q7307 : Oom.Miss false q5168) (q7308 : Oom.Miss true q2823) (q7309 : Oom.Miss true q2825) (q7310 : Oom.Miss true q2827) (q7311 : Oom.Miss true q2831) (q7312 : Oom.Miss true q7277) (q7313 : Oom.Miss true q2835) (q7314 : Oom.Miss true
     (Oom.dot (Int.ofNat 19) Oom.dotU q2836)) => have q7316 := (fun (q7315 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ))) => q7303 q7315 :); have q7318 := (Oom.weaken true true
     (Int.ofNat 16) (Int.ofNat 20) q2826 rfl q7310 :); have q7319 := (Oom.weaken true true (Int.ofNat 16) (Int.ofNat 20) q2830 rfl q7311 :); have q7321 := (fun (q7317 : Oom.Holds false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ))) => q7304 q7307 q7308 q7309 q7318 q7319 q7312 (@Oom.fuse_pos _ _ _ q2899 _ q2835 q2920 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7313 q7317)
     (@Oom.fuse_pos _ _ _ q7306 _ _ (@Oom.fuse_both _ _ _ q2900 _ q2836 q2923 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 19))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7314 q7317) (@Oom.fuse_pos _ _ _ q2902 _ q2827 q2928
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7310 q7317) (@Oom.fuse_pos _ _ _ q2903 _ q2831 q2932 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7311 q7317) :); (Oom.pivot _ _ q7316 q7321 :)
   have q7341 := fun (q7323 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q7305 → Oom.Miss true q7277 → Oom.Miss true q2899 → Oom.Miss true q7306 → Oom.Miss true q2938 → False)
     (q7324 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q409 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q409 q238)) → False)
     (q7325 : Oom.Miss false q5168) (q7326 : Oom.Miss true q2823) (q7327 : Oom.Miss true q2825) (q7328 : Oom.Miss true q2896) (q7329 : Oom.Miss true q7305) (q7330 : Oom.Miss true q7277) (q7331 : Oom.Miss true q2899)
     (q7332 : Oom.Miss true q7306) (q7333 : Oom.Miss true q2902) (q7334 : Oom.Miss true q2903) => have q7337 := (fun (q7335 : Oom.Miss true q2938) => q7323 q7325 q7326 q7327 q7328 q7329 q7330 q7331 q7332 q7335 :); have q7340 := (fun
     (q7338 : Oom.Holds true q2938) => q7324 (@Oom.fuse_pos _ _ _ _ q2938 q2902 q2958 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7333 q7338) (@Oom.fuse_pos _ _ _ _ q2938 q2903 q2963 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7334 q7338) :); (Oom.pivot _ _ q7337 q7340 :)
   have q7361 := fun (q7342 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q7305 → Oom.Miss true q7277 → Oom.Miss true q2899 → Oom.Miss true q7306 → Oom.Miss true q2968 → False)
     (q7343 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q438 (Oom.dot (Int.ofNat 1) q409 (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q438 Oom.dotZ)) → False) (q7344 : Oom.Miss false q5168) (q7345 : Oom.Miss true q2823) (q7346 : Oom.Miss true q2825) (q7347 : Oom.Miss true q2896) (q7348 : Oom.Miss true q7305) (q7349 : Oom.Miss true q7277)
     (q7350 : Oom.Miss true q2899) (q7351 : Oom.Miss true q7306) (q7352 : Oom.Miss true q2938) => have q7355 := (fun (q7353 : Oom.Miss true q2968) => q7342 q7344 q7345 q7346 q7347 q7348 q7349 q7350 q7351 q7353 :);
     have q7358 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 15) q2824 rfl q7346 :); have q7360 := (fun (q7356 : Oom.Holds true q2968) => have q7357 := (Oom.fuse_pos _ _ _ _ _ _ q2988 rfl rfl rfl false _ q7352 q7356 :);
     have q7359 := (Oom.fuse_pos _ _ _ _ _ _ q2992 rfl rfl rfl false _ q7358 q7356 :); (q7343 q7357 q7359 :) :); (Oom.pivot _ _ q7355 q7360 :)
   have q7379 := fun (q7362 : Oom.Miss false q469 → False)
     (q7363 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q7305 → Oom.Miss true q7277 → Oom.Miss true q2899 → Oom.Miss true q7306 → Oom.Miss true q2998 → False)
     (q7364 : Oom.Miss false q5168) (q7365 : Oom.Miss true q2823) (q7366 : Oom.Miss true q2825) (q7367 : Oom.Miss true q2896) (q7368 : Oom.Miss true q7305) (q7369 : Oom.Miss true q7277) (q7370 : Oom.Miss true q2899)
     (q7371 : Oom.Miss true q7306) (q7372 : Oom.Miss true q2968) => have q7377 := (fun (q7374 : Oom.Holds false q469) => have q7375 := (Oom.fuse_pos _ _ _ _ _ _ q3014 rfl rfl rfl true _ q7372 q7374 :);
     (q7363 q7364 q7365 q7366 q7367 q7368 q7369 q7370 q7371 q7375 :) :); (Oom.pivot _ _ (fun (q7373 : Oom.Miss false q469) => q7362 q7373) q7377 :)
   have q7399 := fun (q7380 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q7305 → Oom.Miss true q7277 → Oom.Miss true q2899 → Oom.Miss true q7306 → Oom.Miss true q3021 → False)
     (q7381 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q525 q471)) → Oom.Miss false q529 → False) (q7382 : Oom.Miss false q5168) (q7383 : Oom.Miss true q2823) (q7384 : Oom.Miss true q2825)
     (q7385 : Oom.Miss true q2896) (q7386 : Oom.Miss true q7305) (q7387 : Oom.Miss true q7277) (q7388 : Oom.Miss true q2899) (q7389 : Oom.Miss true q7306) (q7390 : Oom.Miss true q2998) => have q7393 := (fun (q7391 : Oom.Miss true q3021) =>
     q7380 q7382 q7383 q7384 q7385 q7386 q7387 q7388 q7389 q7391 :); have q7396 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 3) q2110 rfl q7383 :); have q7398 := (fun (q7394 : Oom.Holds true q3021) =>
     have q7395 := (Oom.fuse_pos _ _ _ _ _ _ q3040 rfl rfl rfl false _ q7390 q7394 :); have q7397 := (Oom.fuse_pos _ _ _ _ _ _ q3045 rfl rfl rfl false _ q7396 q7394 :); (q7381 q7395 q7397 :) :); (Oom.pivot _ _ q7393 q7398 :)
   have q7417 := fun (q7400 : Oom.Miss false q555 → False)
     (q7401 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q2825 → Oom.Miss true q2896 → Oom.Miss true q7305 → Oom.Miss true q7277 → Oom.Miss true q2899 → Oom.Miss true q7306 → Oom.Miss true q3051 → False)
     (q7402 : Oom.Miss false q5168) (q7403 : Oom.Miss true q2823) (q7404 : Oom.Miss true q2825) (q7405 : Oom.Miss true q2896) (q7406 : Oom.Miss true q7305) (q7407 : Oom.Miss true q7277) (q7408 : Oom.Miss true q2899)
     (q7409 : Oom.Miss true q7306) (q7410 : Oom.Miss true q3021) => have q7415 := (fun (q7412 : Oom.Holds false q555) => have q7413 := (Oom.fuse_pos _ _ _ _ _ _ q3067 rfl rfl rfl true _ q7410 q7412 :);
     (q7401 q7402 q7403 q7404 q7405 q7406 q7407 q7408 q7409 q7413 :) :); (Oom.pivot _ _ (fun (q7411 : Oom.Miss false q555) => q7400 q7411) q7415 :)
   let q7420 := Oom.dot (Int.ofNat 8) Oom.dotU q3083
   have q7434 := Oom.fuse_both _ _ _ _ _ _ q3114 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) rfl
   have q7439 := fun (q7418 : Oom.Miss false q580 → False) (q7419 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3076 → Oom.Miss true q3078 → Oom.Miss true (Oom.dot
     (Int.ofNat 16) Oom.dotU q3082) → Oom.Miss true q7420 → Oom.Miss true q2899 → Oom.Miss true q7306 → Oom.Miss true q3051 → False) (q7421 : Oom.Miss false q5168) (q7422 : Oom.Miss true q2823) (q7423 : Oom.Miss true q2825)
     (q7424 : Oom.Miss true q2896) (q7425 : Oom.Miss true q7305) (q7426 : Oom.Miss true q7277) (q7427 : Oom.Miss true q2899) (q7428 : Oom.Miss true q7306) (q7429 : Oom.Miss true q3051) => have q7437 := (fun (q7431 : Oom.Holds false q580) =>
     have q7432 := (Oom.fuse_pos _ _ _ _ _ _ q3099 rfl rfl rfl true _ q7423 q7431 :); have q7433 := (Oom.fuse_pos _ _ _ _ _ _ q3103 rfl rfl rfl true _ q7424 q7431 :); have q7435 := (Oom.fuse_pos _ _ _ _ _ _ q7434 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7426 q7431 :); (q7419 q7421 q7422 q7432 q7433 (@Oom.fuse_pos _ _ _ _ q580 q7305 (@Oom.fuse_both _ _ _ q3082 _ q2830 q3110 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q7425 q7431) q7435 q7427 q7428 q7429 :) :); (Oom.pivot _ _ (fun (q7430 : Oom.Miss false q580) => q7418 q7430) q7437 :)
   let q7442 := Oom.dot (Int.ofNat 10) Oom.dotU q3077
   let q7443 := Oom.dot (Int.ofNat 10) Oom.dotU q3082
   have q7461 := fun (q7440 : Oom.Miss false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ)) → False)
     (q7441 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3123 → Oom.Miss true q7442 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q2899 → Oom.Miss true q7306 → Oom.Miss true q3051 → Oom.Miss true q3127 → Oom.Miss true q3129 → Oom.Miss true
     (Oom.dot (Int.ofNat 6) Oom.dotU q3130) → False) (q7444 : Oom.Miss false q5168) (q7445 : Oom.Miss true q2823) (q7446 : Oom.Miss true q3076) (q7447 : Oom.Miss true q3078) (q7448 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q3082))
     (q7449 : Oom.Miss true q7420) (q7450 : Oom.Miss true q2899) (q7451 : Oom.Miss true q7306) (q7452 : Oom.Miss true q3051) => have q7454 := (fun (q7453 : Oom.Miss false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1024) Oom.dotZ))) => q7440 q7453 :); have q7456 := (Oom.weaken true true (Int.ofNat 8) (Int.ofNat 15) q3075 rfl q7446 :); have q7457 := (Oom.weaken true true (Int.ofNat 10) (Int.ofNat 16) q3077 rfl q7447 :);
     have q7458 := (Oom.weaken true true (Int.ofNat 10) (Int.ofNat 16) q3082 rfl q7448 :); have q7460 := (fun (q7455 : Oom.Holds false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ))) =>
     q7441 q7444 q7445 q7456 q7457 q7458 q7449 q7450 q7451 q7452 (@Oom.fuse_pos _ _ _ q3127 _ q3078 q3149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7447 q7455) (@Oom.fuse_pos _ _ _ q3129 _ q3076 q3153
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7446 q7455) (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q3130 _ q3082 q3156 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q7448 q7455) :); (Oom.pivot _ _ q7454 q7460 :)
   have q7483 := fun (q7462 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) → False)
     (q7463 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3123 → Oom.Miss true q7442 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q2899 → Oom.Miss true q7306 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3165 → Oom.Miss true q3166 → Oom.Miss true
     (Oom.dot (Int.ofNat 5) Oom.dotU q3167) → Oom.Miss true q3169 → False) (q7464 : Oom.Miss false q5168) (q7465 : Oom.Miss true q2823) (q7466 : Oom.Miss true q3123) (q7467 : Oom.Miss true q7442) (q7468 : Oom.Miss true q7443)
     (q7469 : Oom.Miss true q7420) (q7470 : Oom.Miss true q2899) (q7471 : Oom.Miss true q7306) (q7472 : Oom.Miss true q3051) (q7473 : Oom.Miss true q3127) (q7474 : Oom.Miss true q3129) (q7475 : Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU q3130)) => have q7477 := (fun (q7476 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) => q7462 q7476 :); have q7479 := (Oom.weaken true true (Int.ofNat 4)
     (Int.ofNat 6) q3126 rfl q7473 :); have q7480 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 5) q3128 rfl q7474 :); have q7482 := (fun (q7478 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 2) Oom.dotZ))) => q7463 q7464 q7465 q7466 q7467 q7468 q7469 q7470 q7471 q7472 q7479 q7480 (@Oom.fuse_pos _ _ _ q3166 _ q3127 q3190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7473 q7478)
     (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q3167 _ q3130 q3193 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7475 q7478) (@Oom.fuse_pos _ _ _ q3169 _ q3129 q3198 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7474 q7478) :); (Oom.pivot _ _ q7477 q7482 :)
   have q7503 := Oom.fuse_both _ _ _ _ _ _ q3230 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q7505 := Oom.fuse_both _ _ _ _ _ _ q3236 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
   have q7509 := fun (q7484 : Oom.Miss false q5241 → Oom.Miss false q5168 → False)
     (q7485 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3123 → Oom.Miss true q7442 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q2899 → Oom.Miss true q3207 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3165 → Oom.Miss true q3166 → Oom.Miss true q3208 → Oom.Miss true q3169 → False)
     (q7486 : Oom.Miss false q5168) (q7487 : Oom.Miss true q2823) (q7488 : Oom.Miss true q3123) (q7489 : Oom.Miss true q7442) (q7490 : Oom.Miss true q7443) (q7491 : Oom.Miss true q7420) (q7492 : Oom.Miss true q2899)
     (q7493 : Oom.Miss true q7306) (q7494 : Oom.Miss true q3051) (q7495 : Oom.Miss true q3164) (q7496 : Oom.Miss true q3165) (q7497 : Oom.Miss true q3166) (q7498 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q3167))
     (q7499 : Oom.Miss true q3169) => have q7501 := (fun (q7500 : Oom.Miss false q5241) => q7484 q7500 q7486 :); have q7508 := (fun (q7502 : Oom.Holds false q5241) =>
     have q7504 := (Oom.fuse_pos _ _ _ _ _ _ q7503 rfl rfl rfl true _ q7493 q7502 :); have q7506 := (Oom.fuse_pos _ _ _ _ _ _ q7505 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7498 q7502 :);
     (q7485 q7486 q7487 q7488 q7489 q7490 q7491 q7492 q7504 q7494 q7495 q7496 q7497 q7506 q7499 :) :); (Oom.pivot _ _ q7501 q7508 :)
   have q7532 := fun (q7510 : Oom.Miss false q763 → False)
     (q7511 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3123 → Oom.Miss true q7442 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3165 → Oom.Miss true q3166 → Oom.Miss true q3208 → Oom.Miss true q3169 → False)
     (q7512 : Oom.Miss false q5168) (q7513 : Oom.Miss true q2823) (q7514 : Oom.Miss true q3123) (q7515 : Oom.Miss true q7442) (q7516 : Oom.Miss true q7443) (q7517 : Oom.Miss true q7420) (q7518 : Oom.Miss true q2899)
     (q7519 : Oom.Miss true q3207) (q7520 : Oom.Miss true q3051) (q7521 : Oom.Miss true q3164) (q7522 : Oom.Miss true q3165) (q7523 : Oom.Miss true q3166) (q7524 : Oom.Miss true q3208) (q7525 : Oom.Miss true q3169) => have q7530 := (fun
     (q7527 : Oom.Holds false q763) => have q7528 := (Oom.fuse_pos _ _ _ _ _ _ q3265 rfl rfl rfl true _ q7519 q7527 :); (q7511 q7512 q7513 q7514 q7515 q7516 q7517 q7518 q7528 q7520 q7521 q7522 q7523 q7524 q7525 :) :);
     (Oom.pivot _ _ (fun (q7526 : Oom.Miss false q763) => q7510 q7526) q7530 :)
   have q7555 := fun (q7533 : Oom.Miss false q795 → False)
     (q7534 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3123 → Oom.Miss true q7442 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3165 → Oom.Miss true q3166 → Oom.Miss true q3273 → Oom.Miss true q3169 → False)
     (q7535 : Oom.Miss false q5168) (q7536 : Oom.Miss true q2823) (q7537 : Oom.Miss true q3123) (q7538 : Oom.Miss true q7442) (q7539 : Oom.Miss true q7443) (q7540 : Oom.Miss true q7420) (q7541 : Oom.Miss true q2899)
     (q7542 : Oom.Miss true q3245) (q7543 : Oom.Miss true q3051) (q7544 : Oom.Miss true q3164) (q7545 : Oom.Miss true q3165) (q7546 : Oom.Miss true q3166) (q7547 : Oom.Miss true q3208) (q7548 : Oom.Miss true q3169) => have q7553 := (fun
     (q7550 : Oom.Holds false q795) => have q7551 := (Oom.fuse_pos _ _ _ _ _ _ q3293 rfl rfl rfl true _ q7547 q7550 :); (q7534 q7535 q7536 q7537 q7538 q7539 q7540 q7541 q7542 q7543 q7544 q7545 q7546 q7551 q7548 :) :);
     (Oom.pivot _ _ (fun (q7549 : Oom.Miss false q795) => q7533 q7549) q7553 :)
   have q7578 := fun (q7556 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ)) → False)
     (q7557 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7442 → Oom.Miss true q3303 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3165 → Oom.Miss true q3166 → Oom.Miss true q3273 → Oom.Miss true q3304 → False)
     (q7558 : Oom.Miss false q5168) (q7559 : Oom.Miss true q2823) (q7560 : Oom.Miss true q3123) (q7561 : Oom.Miss true q7442) (q7562 : Oom.Miss true q7443) (q7563 : Oom.Miss true q7420) (q7564 : Oom.Miss true q2899)
     (q7565 : Oom.Miss true q3245) (q7566 : Oom.Miss true q3051) (q7567 : Oom.Miss true q3164) (q7568 : Oom.Miss true q3165) (q7569 : Oom.Miss true q3166) (q7570 : Oom.Miss true q3273) (q7571 : Oom.Miss true q3169) => have q7573 := (fun
     (q7572 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q7556 q7572 :); have q7575 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 8) q3075 rfl q7560 :);
     have q7577 := (fun (q7574 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q7557 q7558 q7559 q7575 q7561 (@Oom.fuse_pos _ _ _ q3303 _ q3123
     (@Oom.fuse_both _ _ _ q3302 _ q3075 (@Oom.fuse_cancel _ _ _ q3075 _ q3075 q3151 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 8))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q7560 q7574) q7562 q7563 q7564 q7565 q7566 q7567 q7568 q7569 q7570 (@Oom.fuse_pos _ _ _ q3304 _ q3169 (@Oom.fuse_both _ _ _ _ _ q3168 (@Oom.fuse_cancel _ _ _ q3168 _ q3168 q3290 _ _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7571 q7574) :); (Oom.pivot _ _ q7573 q7577 :)
   have q7602 := fun (q7579 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7442 → Oom.Miss true q3303 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3165 → Oom.Miss true q3327 → Oom.Miss true q3166 → False)
     (q7580 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q874 (Oom.dot (Int.ofNat 1) q794 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q874 (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ))) → False) (q7581 : Oom.Miss false q5168) (q7582 : Oom.Miss true q2823) (q7583 : Oom.Miss true q3301) (q7584 : Oom.Miss true q7442) (q7585 : Oom.Miss true q3303) (q7586 : Oom.Miss true q7443)
     (q7587 : Oom.Miss true q7420) (q7588 : Oom.Miss true q2899) (q7589 : Oom.Miss true q3245) (q7590 : Oom.Miss true q3051) (q7591 : Oom.Miss true q3164) (q7592 : Oom.Miss true q3165) (q7593 : Oom.Miss true q3166)
     (q7594 : Oom.Miss true q3273) (q7595 : Oom.Miss true q3304) => have q7598 := (fun (q7596 : Oom.Miss true q3327) => q7579 q7581 q7582 q7583 q7584 q7585 q7586 q7587 q7588 q7589 q7590 q7591 q7592 q7596 q7593 :); have q7601 := (fun
     (q7599 : Oom.Holds true q3327) => q7580 (@Oom.fuse_pos _ _ _ _ q3327 q3273 q3353 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7594 q7599) (@Oom.fuse_pos _ _ _ _ q3327 q3304 q3357 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7595 q7599) :); (Oom.pivot _ _ q7598 q7601 :)
   have q7625 := fun (q7603 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7442 → Oom.Miss true q3303 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3362 → Oom.Miss true q3165 → False)
     (q7604 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q909 (Oom.dot (Int.ofNat 1) q874 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q909 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q7605 : Oom.Miss false q5168) (q7606 : Oom.Miss true q2823) (q7607 : Oom.Miss true q3301) (q7608 : Oom.Miss true q7442) (q7609 : Oom.Miss true q3303) (q7610 : Oom.Miss true q7443)
     (q7611 : Oom.Miss true q7420) (q7612 : Oom.Miss true q2899) (q7613 : Oom.Miss true q3245) (q7614 : Oom.Miss true q3051) (q7615 : Oom.Miss true q3164) (q7616 : Oom.Miss true q3165) (q7617 : Oom.Miss true q3327)
     (q7618 : Oom.Miss true q3166) => have q7621 := (fun (q7619 : Oom.Miss true q3362) => q7603 q7605 q7606 q7607 q7608 q7609 q7610 q7611 q7612 q7613 q7614 q7615 q7619 q7616 :); have q7624 := (fun (q7622 : Oom.Holds true q3362) => q7604
     (@Oom.fuse_pos _ _ _ _ q3362 q3327 q3384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7617 q7622) (@Oom.fuse_pos _ _ _ _ q3362 q3166 q3391 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q7618 q7622) :); (Oom.pivot _ _ q7621 q7624 :)
   have q7647 := fun (q7626 : Oom.Miss false q943 → False)
     (q7627 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7442 → Oom.Miss true q3303 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3397 → Oom.Miss true q3165 → False)
     (q7628 : Oom.Miss false q5168) (q7629 : Oom.Miss true q2823) (q7630 : Oom.Miss true q3301) (q7631 : Oom.Miss true q7442) (q7632 : Oom.Miss true q3303) (q7633 : Oom.Miss true q7443) (q7634 : Oom.Miss true q7420)
     (q7635 : Oom.Miss true q2899) (q7636 : Oom.Miss true q3245) (q7637 : Oom.Miss true q3051) (q7638 : Oom.Miss true q3164) (q7639 : Oom.Miss true q3362) (q7640 : Oom.Miss true q3165) => have q7645 := (fun (q7642 : Oom.Holds false q943) =>
     have q7643 := (Oom.fuse_pos _ _ _ _ _ _ q3415 rfl rfl rfl true _ q7639 q7642 :); (q7627 q7628 q7629 q7630 q7631 q7632 q7633 q7634 q7635 q7636 q7637 q7638 q7643 q7640 :) :);
     (Oom.pivot _ _ (fun (q7641 : Oom.Miss false q943) => q7626 q7641) q7645 :)
   have q7669 := fun (q7648 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7442 → Oom.Miss true q3303 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3164 → Oom.Miss true q3422 → False)
     (q7649 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q980 (Oom.dot (Int.ofNat 1) q942 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q980 Oom.dotZ)) → False) (q7650 : Oom.Miss false q5168) (q7651 : Oom.Miss true q2823) (q7652 : Oom.Miss true q3301) (q7653 : Oom.Miss true q7442) (q7654 : Oom.Miss true q3303) (q7655 : Oom.Miss true q7443)
     (q7656 : Oom.Miss true q7420) (q7657 : Oom.Miss true q2899) (q7658 : Oom.Miss true q3245) (q7659 : Oom.Miss true q3051) (q7660 : Oom.Miss true q3164) (q7661 : Oom.Miss true q3397) (q7662 : Oom.Miss true q3165) => have q7665 := (fun
     (q7663 : Oom.Miss true q3422) => q7648 q7650 q7651 q7652 q7653 q7654 q7655 q7656 q7657 q7658 q7659 q7660 q7663 :); have q7668 := (fun (q7666 : Oom.Holds true q3422) => q7649 (@Oom.fuse_pos _ _ _ _ q3422 q3397 q3444 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7661 q7666) (@Oom.fuse_pos _ _ _ _ q3422 q3165 (@Oom.fuse_both _ _ _ _ _ q3128 (@Oom.fuse_cancel _ _ _ _ q3128 q3128 q3349 q980 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7662 q7666) :); (Oom.pivot _ _ q7665 q7668 :)
   have q7690 := fun (q7670 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7442 → Oom.Miss true q3303 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3450 → False)
     (q7671 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1008 (Oom.dot
     (Int.ofNat 1) q980 Oom.dotZ))) → False) (q7672 : Oom.Miss false q5168) (q7673 : Oom.Miss true q2823) (q7674 : Oom.Miss true q3301) (q7675 : Oom.Miss true q7442) (q7676 : Oom.Miss true q3303) (q7677 : Oom.Miss true q7443)
     (q7678 : Oom.Miss true q7420) (q7679 : Oom.Miss true q2899) (q7680 : Oom.Miss true q3245) (q7681 : Oom.Miss true q3051) (q7682 : Oom.Miss true q3164) (q7683 : Oom.Miss true q3422) => have q7686 := (fun (q7684 : Oom.Miss true q3450) =>
     q7670 q7672 q7673 q7674 q7675 q7676 q7677 q7678 q7679 q7680 q7681 q7684 :); have q7689 := (fun (q7687 : Oom.Holds true q3450) => q7671 (@Oom.fuse_pos _ _ _ _ q3450 q3164 (@Oom.fuse_both _ _ _ _ _ q3126
     (@Oom.fuse_cancel _ _ _ _ q3128 q3126 q3388 q1008 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7682 q7687)
     (@Oom.fuse_pos _ _ _ _ q3450 q3422 q3470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7683 q7687) :); (Oom.pivot _ _ q7686 q7689 :)
   have q7712 := fun (q7691 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7442 → Oom.Miss true q3303 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3476 → False)
     (q7692 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1034 (Oom.dot (Int.ofNat 1) q1008 (Oom.dot (Int.ofNat 1) (Oom.L 1024) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1034 Oom.dotZ)) → False) (q7693 : Oom.Miss false q5168) (q7694 : Oom.Miss true q2823) (q7695 : Oom.Miss true q3301) (q7696 : Oom.Miss true q7442) (q7697 : Oom.Miss true q3303) (q7698 : Oom.Miss true q7443)
     (q7699 : Oom.Miss true q7420) (q7700 : Oom.Miss true q2899) (q7701 : Oom.Miss true q3245) (q7702 : Oom.Miss true q3051) (q7703 : Oom.Miss true q3450) => have q7706 := (fun (q7704 : Oom.Miss true q3476) =>
     q7691 q7693 q7694 q7695 q7696 q7697 q7698 q7699 q7700 q7701 q7702 q7704 :); have q7709 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 3) q3075 rfl q7695 :); have q7711 := (fun (q7707 : Oom.Holds true q3476) =>
     have q7708 := (Oom.fuse_pos _ _ _ _ _ _ q3496 rfl rfl rfl false _ q7703 q7707 :); have q7710 := (Oom.fuse_pos _ _ _ _ _ _ q3500 rfl rfl rfl false _ q7709 q7707 :); (q7692 q7708 q7710 :) :); (Oom.pivot _ _ q7706 q7711 :)
   have q7734 := fun (q7713 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7442 → Oom.Miss true q3303 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q2899 → Oom.Miss true q3245 → Oom.Miss true q3051 → Oom.Miss true q3505 → False)
     (q7714 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1064 q1035)) → Oom.Miss false q1068 → False) (q7715 : Oom.Miss false q5168) (q7716 : Oom.Miss true q2823) (q7717 : Oom.Miss true q3301)
     (q7718 : Oom.Miss true q7442) (q7719 : Oom.Miss true q3303) (q7720 : Oom.Miss true q7443) (q7721 : Oom.Miss true q7420) (q7722 : Oom.Miss true q2899) (q7723 : Oom.Miss true q3245) (q7724 : Oom.Miss true q3051)
     (q7725 : Oom.Miss true q3476) => have q7728 := (fun (q7726 : Oom.Miss true q3505) => q7713 q7715 q7716 q7717 q7718 q7719 q7720 q7721 q7722 q7723 q7724 q7726 :); have q7731 := (Oom.weaken true true (Int.ofNat 2)
     (Int.ofNat 3) q2110 rfl q7716 :); have q7733 := (fun (q7729 : Oom.Holds true q3505) => have q7730 := (Oom.fuse_pos _ _ _ _ _ _ q3525 rfl rfl rfl false _ q7725 q7729 :);
     have q7732 := (Oom.fuse_pos _ _ _ _ _ _ q3529 rfl rfl rfl false _ q7731 q7729 :); (q7714 q7730 q7732 :) :); (Oom.pivot _ _ q7728 q7733 :)
   have q7754 := fun (q7735 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7442 → Oom.Miss true q3303 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q3534 → Oom.Miss true q2899 → Oom.Miss true q3245 → False)
     (q7736 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1093 q557)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1093 q1065)) → False) (q7737 : Oom.Miss false q5168)
     (q7738 : Oom.Miss true q2823) (q7739 : Oom.Miss true q3301) (q7740 : Oom.Miss true q7442) (q7741 : Oom.Miss true q3303) (q7742 : Oom.Miss true q7443) (q7743 : Oom.Miss true q7420) (q7744 : Oom.Miss true q2899)
     (q7745 : Oom.Miss true q3245) (q7746 : Oom.Miss true q3051) (q7747 : Oom.Miss true q3505) => have q7750 := (fun (q7748 : Oom.Miss true q3534) => q7735 q7737 q7738 q7739 q7740 q7741 q7742 q7743 q7748 q7744 q7745 :); have q7753 := (fun
     (q7751 : Oom.Holds true q3534) => q7736 (@Oom.fuse_pos _ _ _ _ q3534 q3051 q3553 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7746 q7751) (@Oom.fuse_pos _ _ _ _ q3534 q3505 q3557 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7747 q7751) :); (Oom.pivot _ _ q7750 q7753 :)
   have q7773 := fun (q7755 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7442 → Oom.Miss true q3303 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q3534 → Oom.Miss true q3563 → False)
     (q7756 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 (Oom.dot
     (Int.ofNat 1) q761 Oom.dotZ))) → False) (q7757 : Oom.Miss false q5168) (q7758 : Oom.Miss true q2823) (q7759 : Oom.Miss true q3301) (q7760 : Oom.Miss true q7442) (q7761 : Oom.Miss true q3303) (q7762 : Oom.Miss true q7443)
     (q7763 : Oom.Miss true q7420) (q7764 : Oom.Miss true q3534) (q7765 : Oom.Miss true q2899) (q7766 : Oom.Miss true q3245) => have q7769 := (fun (q7767 : Oom.Miss true q3563) =>
     q7755 q7757 q7758 q7759 q7760 q7761 q7762 q7763 q7764 q7767 :); have q7772 := (fun (q7770 : Oom.Holds true q3563) => q7756 (@Oom.fuse_pos _ _ _ _ q3563 q2899 q3581 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q7765 q7770) (@Oom.fuse_pos _ _ _ _ q3563 q3245 q3586 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7766 q7770) :); (Oom.pivot _ _ q7769 q7772 :)
   have q7793 := fun (q7774 : Oom.Miss false q5168 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7442 → Oom.Miss true q3303 → Oom.Miss true q7443 → Oom.Miss true q7420 → Oom.Miss true q3534 → Oom.Miss true q3592 → False)
     (q7775 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 q1123)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 Oom.dotZ)) → False) (q7776 : Oom.Miss false q5168)
     (q7777 : Oom.Miss true q2823) (q7778 : Oom.Miss true q3301) (q7779 : Oom.Miss true q7442) (q7780 : Oom.Miss true q3303) (q7781 : Oom.Miss true q7443) (q7782 : Oom.Miss true q7420) (q7783 : Oom.Miss true q3534)
     (q7784 : Oom.Miss true q3563) => have q7787 := (fun (q7785 : Oom.Miss true q3592) => q7774 q7776 q7777 q7778 q7779 q7780 q7781 q7782 q7783 q7785 :); have q7790 := (Oom.weaken true true (Int.ofNat 1) (Int.ofNat 3) q2110 rfl q7777 :);
     have q7792 := (fun (q7788 : Oom.Holds true q3592) => have q7789 := (Oom.fuse_pos _ _ _ _ _ _ q3610 rfl rfl rfl false _ q7784 q7788 :); have q7791 := (Oom.fuse_pos _ _ _ _ _ _ q3614 rfl rfl rfl false _ q7790 q7788 :);
     (q7775 q7789 q7791 :) :); (Oom.pivot _ _ q7787 q7792 :)
   have q7811 := fun (q7794 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7442 → Oom.Miss true q3303 → Oom.Miss true q7443 → Oom.Miss true q7420 → False) (q7795 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1178 q1094)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1178 q1152)) → False) (q7796 : Oom.Miss false q5168) (q7797 : Oom.Miss true q2823)
     (q7798 : Oom.Miss true q3301) (q7799 : Oom.Miss true q7442) (q7800 : Oom.Miss true q3303) (q7801 : Oom.Miss true q7443) (q7802 : Oom.Miss true q7420) (q7803 : Oom.Miss true q3534) (q7804 : Oom.Miss true q3592) => have q7807 := (fun
     (q7805 : Oom.Miss true q3620) => q7794 q7796 q7805 q7797 q7798 q7799 q7800 q7801 q7802 :); have q7810 := (fun (q7808 : Oom.Holds true q3620) => q7795 (@Oom.fuse_pos _ _ _ _ q3620 q3534 q3637 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q7803 q7808) (@Oom.fuse_pos _ _ _ _ q3620 q3592 q3641 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7804 q7808) :); (Oom.pivot _ _ q7807 q7810 :)
   let q7814 := Oom.dot (Int.ofNat 6) Oom.dotU q3647
   let q7815 := Oom.dot (Int.ofNat 6) Oom.dotU q3653
   have q7829 := fun (q7812 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q7813 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7814 → Oom.Miss true q3650 → Oom.Miss true q7815 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q3655) → False)
     (q7816 : Oom.Miss false q5168) (q7817 : Oom.Miss true q3620) (q7818 : Oom.Miss true q2823) (q7819 : Oom.Miss true q3301) (q7820 : Oom.Miss true q7442) (q7821 : Oom.Miss true q3303) (q7822 : Oom.Miss true q7443)
     (q7823 : Oom.Miss true q7420) => have q7825 := (fun (q7824 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q7812 q7824 :); have q7828 := (fun (q7826 : Oom.Holds false (Oom.dot
     (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q7813 q7816 q7817 q7818 q7819 (@Oom.fuse_pos _ _ _ q7814 _ q7442 (@Oom.fuse_both _ _ _ q3647 _ q3077 (@Oom.fuse_cancel _ _ _ q3077 _ q3077 q3147 _ _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 10))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7820 q7826) (@Oom.fuse_pos _ _ _ q3650 _ q3303 q3669 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q7821 q7826) (@Oom.fuse_pos _ _ _ q7815 _ q7443 (@Oom.fuse_both _ _ _ q3653 _ q3082 (@Oom.fuse_cancel _ _ _ q3082 _ q3082 q3155 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 10)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7822 q7826) (@Oom.fuse_pos _ _ _ _ _ q7420 (@Oom.fuse_both _ _ _ q3655 _ q3083 q3678 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 8))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q7823 q7826) :); (Oom.pivot _ _ q7825 q7828 :)
   have q7845 := fun (q7830 : Oom.Miss false q1244 → False) (q7831 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7814 → Oom.Miss true q3650 → Oom.Miss true q7815 → Oom.Miss true
     (Oom.dot (Int.ofNat 4) Oom.dotU q3687) → False) (q7832 : Oom.Miss false q5168) (q7833 : Oom.Miss true q3620) (q7834 : Oom.Miss true q2823) (q7835 : Oom.Miss true q3301) (q7836 : Oom.Miss true q7814) (q7837 : Oom.Miss true q3650)
     (q7838 : Oom.Miss true q7815) (q7839 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q3655)) => have q7841 := (fun (q7840 : Oom.Miss false q1244) => q7830 q7840 :); have q7844 := (fun (q7842 : Oom.Holds false q1244) =>
     q7831 q7832 q7833 q7834 q7835 q7836 q7837 q7838 (@Oom.fuse_pos _ _ _ _ q1244 _ (@Oom.fuse_both _ _ _ q3687 _ q3655 q3702 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q7839 q7842) :); (Oom.pivot _ _ q7841 q7844 :)
   let q7847 := Oom.dot (Int.ofNat 3) Oom.dotU q3709
   have q7861 := Oom.fuse_both _ _ _ _ _ _ q3726 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) rfl
   have q7864 := Oom.fuse_both _ _ _ _ _ _ q3731 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) rfl
   have q7867 := fun (q7846 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7814 → Oom.Miss true q3650 → Oom.Miss true q7815 → Oom.Miss true q7847 → False) (q7848 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1280 (Oom.dot (Int.ofNat 1) q1243 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1280 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q7849 : Oom.Miss false q5168) (q7850 : Oom.Miss true q3620) (q7851 : Oom.Miss true q2823) (q7852 : Oom.Miss true q3301) (q7853 : Oom.Miss true q7814) (q7854 : Oom.Miss true q3650)
     (q7855 : Oom.Miss true q7815) (q7856 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q3687)) => have q7859 := (fun (q7857 : Oom.Miss true q7847) => q7846 q7849 q7850 q7851 q7852 q7853 q7854 q7855 q7857 :);
     have q7863 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 6) q3647 rfl q7853 :); have q7866 := (fun (q7860 : Oom.Holds true q7847) => have q7862 := (Oom.fuse_pos _ _ _ _ _ _ q7861 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q7856 q7860 :); have q7865 := (Oom.fuse_pos _ _ _ _ _ _ q7864 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q7863 q7860 :); (q7848 q7862 q7865 :) :); (Oom.pivot _ _ q7859 q7866 :)
   have q7883 := fun (q7868 : Oom.Miss false q1308 → False) (q7869 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7814 → Oom.Miss true q3650 → Oom.Miss true q7815 → Oom.Miss true
     (Oom.dot (Int.ofNat 3) Oom.dotU q3738) → False) (q7870 : Oom.Miss false q5168) (q7871 : Oom.Miss true q3620) (q7872 : Oom.Miss true q2823) (q7873 : Oom.Miss true q3301) (q7874 : Oom.Miss true q7814) (q7875 : Oom.Miss true q3650)
     (q7876 : Oom.Miss true q7815) (q7877 : Oom.Miss true q7847) => have q7879 := (fun (q7878 : Oom.Miss false q1308) => q7868 q7878 :); have q7882 := (fun (q7880 : Oom.Holds false q1308) => q7869 q7870 q7871 q7872 q7873 q7874 q7875 q7876
     (@Oom.fuse_pos _ _ _ _ q1308 q7847 (@Oom.fuse_both _ _ _ q3738 _ q3709 q3752 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7877 q7880) :); (Oom.pivot _ _ q7879 q7882 :)
   have q7897 := Oom.fuse_right _ _ _ _ _ _ q3750 q1307 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q7898 := Oom.fuse_cancel _ _ _ _ _ _ q7897 q1329 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q7899 := Oom.fuse_both _ _ _ _ _ _ q7898 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q7903 := fun (q7884 : Oom.Miss false q6532 → Oom.Miss false q5168 → False)
     (q7885 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7814 → Oom.Miss true q3650 → Oom.Miss true q7815 → Oom.Miss true q3759 → False) (q7886 : Oom.Miss false q5168)
     (q7887 : Oom.Miss true q3620) (q7888 : Oom.Miss true q2823) (q7889 : Oom.Miss true q3301) (q7890 : Oom.Miss true q7814) (q7891 : Oom.Miss true q3650) (q7892 : Oom.Miss true q7815) (q7893 : Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU q3738)) => have q7895 := (fun (q7894 : Oom.Miss false q6532) => q7884 q7894 q7886 :); have q7902 := (fun (q7896 : Oom.Holds false q6532) => have q7900 := (Oom.fuse_pos _ _ _ _ _ _ q7899 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7893 q7896 :); (q7885 q7886 q7887 q7888 q7889 q7890 q7891 q7892 q7900 :) :); (Oom.pivot _ _ q7895 q7902 :)
   have q7920 := fun (q7904 : Oom.Miss false q1358 → False)
     (q7905 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7814 → Oom.Miss true q3650 → Oom.Miss true q7815 → Oom.Miss true q3788 → False) (q7906 : Oom.Miss false q5168)
     (q7907 : Oom.Miss true q3620) (q7908 : Oom.Miss true q2823) (q7909 : Oom.Miss true q3301) (q7910 : Oom.Miss true q7814) (q7911 : Oom.Miss true q3650) (q7912 : Oom.Miss true q7815) (q7913 : Oom.Miss true q3759) => have q7915 := (fun
     (q7914 : Oom.Miss false q1358) => q7904 q7914 :); have q7919 := (fun (q7916 : Oom.Holds false q1358) => have q7917 := (Oom.fuse_pos _ _ _ _ _ _ q3802 rfl rfl rfl true _ q7913 q7916 :);
     (q7905 q7906 q7907 q7908 q7909 q7910 q7911 q7912 q7917 :) :); (Oom.pivot _ _ q7915 q7919 :)
   have q7939 := fun (q7921 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7814 → Oom.Miss true q3650 → Oom.Miss true q7815 → Oom.Miss true q3808 → False) (q7922 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1398 (Oom.dot (Int.ofNat 1) q1357 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1398 (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ))) → False) (q7923 : Oom.Miss false q5168) (q7924 : Oom.Miss true q3620) (q7925 : Oom.Miss true q2823) (q7926 : Oom.Miss true q3301) (q7927 : Oom.Miss true q7814) (q7928 : Oom.Miss true q3650)
     (q7929 : Oom.Miss true q7815) (q7930 : Oom.Miss true q3788) => have q7933 := (fun (q7931 : Oom.Miss true q3808) => q7921 q7923 q7924 q7925 q7926 q7927 q7928 q7929 q7931 :); have q7936 := (Oom.weaken true true (Int.ofNat 3)
     (Int.ofNat 5) q3649 rfl q7928 :); have q7938 := (fun (q7934 : Oom.Holds true q3808) => have q7935 := (Oom.fuse_pos _ _ _ _ _ _ q3824 rfl rfl rfl false _ q7930 q7934 :);
     have q7937 := (Oom.fuse_pos _ _ _ _ _ _ q3829 rfl rfl rfl false _ q7936 q7934 :); (q7922 q7935 q7937 :) :); (Oom.pivot _ _ q7933 q7938 :)
   have q7958 := fun (q7940 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7814 → Oom.Miss true q3650 → Oom.Miss true q7815 → Oom.Miss true q3835 → False) (q7941 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1424 (Oom.dot (Int.ofNat 1) q1398 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1424 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q7942 : Oom.Miss false q5168) (q7943 : Oom.Miss true q3620) (q7944 : Oom.Miss true q2823) (q7945 : Oom.Miss true q3301) (q7946 : Oom.Miss true q7814) (q7947 : Oom.Miss true q3650)
     (q7948 : Oom.Miss true q7815) (q7949 : Oom.Miss true q3808) => have q7952 := (fun (q7950 : Oom.Miss true q3835) => q7940 q7942 q7943 q7944 q7945 q7946 q7947 q7948 q7950 :); have q7955 := (Oom.weaken true true (Int.ofNat 3)
     (Int.ofNat 6) q3647 rfl q7946 :); have q7957 := (fun (q7953 : Oom.Holds true q3835) => have q7954 := (Oom.fuse_pos _ _ _ _ _ _ q3851 rfl rfl rfl false _ q7949 q7953 :);
     have q7956 := (Oom.fuse_pos _ _ _ _ _ _ q3855 rfl rfl rfl false _ q7955 q7953 :); (q7941 q7954 q7956 :) :); (Oom.pivot _ _ q7952 q7957 :)
   have q7975 := fun (q7959 : Oom.Miss false q1449 → False)
     (q7960 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7814 → Oom.Miss true q3650 → Oom.Miss true q7815 → Oom.Miss true q3861 → False) (q7961 : Oom.Miss false q5168)
     (q7962 : Oom.Miss true q3620) (q7963 : Oom.Miss true q2823) (q7964 : Oom.Miss true q3301) (q7965 : Oom.Miss true q7814) (q7966 : Oom.Miss true q3650) (q7967 : Oom.Miss true q7815) (q7968 : Oom.Miss true q3835) => have q7970 := (fun
     (q7969 : Oom.Miss false q1449) => q7959 q7969 :); have q7974 := (fun (q7971 : Oom.Holds false q1449) => have q7972 := (Oom.fuse_pos _ _ _ _ _ _ q3875 rfl rfl rfl true _ q7968 q7971 :);
     (q7960 q7961 q7962 q7963 q7964 q7965 q7966 q7967 q7972 :) :); (Oom.pivot _ _ q7970 q7974 :)
   have q7994 := fun (q7976 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7814 → Oom.Miss true q3650 → Oom.Miss true q7815 → Oom.Miss true q3881 → False) (q7977 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1480 (Oom.dot (Int.ofNat 1) q1448 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1480 Oom.dotZ)) → False) (q7978 : Oom.Miss false q5168) (q7979 : Oom.Miss true q3620) (q7980 : Oom.Miss true q2823) (q7981 : Oom.Miss true q3301) (q7982 : Oom.Miss true q7814) (q7983 : Oom.Miss true q3650)
     (q7984 : Oom.Miss true q7815) (q7985 : Oom.Miss true q3861) => have q7988 := (fun (q7986 : Oom.Miss true q3881) => q7976 q7978 q7979 q7980 q7981 q7982 q7983 q7984 q7986 :); have q7991 := (Oom.weaken true true (Int.ofNat 1)
     (Int.ofNat 3) q3075 rfl q7981 :); have q7993 := (fun (q7989 : Oom.Holds true q3881) => have q7990 := (Oom.fuse_pos _ _ _ _ _ _ q3898 rfl rfl rfl false _ q7985 q7989 :);
     have q7992 := (Oom.fuse_pos _ _ _ _ _ _ q3902 rfl rfl rfl false _ q7991 q7989 :); (q7977 q7990 q7992 :) :); (Oom.pivot _ _ q7988 q7993 :)
   have q8013 := fun (q7995 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q3907 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7814 → Oom.Miss true q3650 → Oom.Miss true q7815 → False) (q7996 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1506 q1481)) → Oom.Miss false q1510 → False) (q7997 : Oom.Miss false q5168) (q7998 : Oom.Miss true q3620) (q7999 : Oom.Miss true q2823) (q8000 : Oom.Miss true q3301)
     (q8001 : Oom.Miss true q7814) (q8002 : Oom.Miss true q3650) (q8003 : Oom.Miss true q7815) (q8004 : Oom.Miss true q3881) => have q8007 := (fun (q8005 : Oom.Miss true q3907) => q7995 q7997 q7998 q8005 q7999 q8000 q8001 q8002 q8003 :);
     have q8009 := (Oom.weaken true true (Int.ofNat 1) (Int.ofNat 3) q2110 rfl q7999 :); have q8012 := (fun (q8008 : Oom.Holds true q3907) => have q8010 := (Oom.fuse_pos _ _ _ _ _ _ q3927 rfl rfl rfl false _ q8009 q8008 :); (q7996
     (@Oom.fuse_pos _ _ _ _ q3907 q3881 q3923 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q8004 q8008) q8010 :) :); (Oom.pivot _ _ q8007 q8012 :)
   have q8030 := fun (q8014 : Oom.Miss false q1532 → False)
     (q8015 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q2823 → Oom.Miss true q3301 → Oom.Miss true q7814 → Oom.Miss true q3650 → Oom.Miss true q7815 → False) (q8016 : Oom.Miss false q5168)
     (q8017 : Oom.Miss true q3620) (q8018 : Oom.Miss true q3907) (q8019 : Oom.Miss true q2823) (q8020 : Oom.Miss true q3301) (q8021 : Oom.Miss true q7814) (q8022 : Oom.Miss true q3650) (q8023 : Oom.Miss true q7815) => have q8025 := (fun
     (q8024 : Oom.Miss false q1532) => q8014 q8024 :); have q8029 := (fun (q8026 : Oom.Holds false q1532) => have q8027 := (Oom.fuse_pos _ _ _ _ _ _ q3947 rfl rfl rfl true _ q8018 q8026 :);
     (q8015 q8016 q8017 q8027 q8019 q8020 q8021 q8022 q8023 :) :); (Oom.pivot _ _ q8025 q8029 :)
   let q8033 := Oom.dot (Int.ofNat 4) Oom.dotU q3961
   have q8050 := Oom.fuse_both _ _ _ _ _ _ q3989 Oom.dotU (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 6) rfl
   have q8053 := Oom.fuse_both _ _ _ _ _ _ q4006 Oom.dotU (Int.ofNat 4) (Int.ofNat 1) (Int.ofNat 6) rfl
   have q8057 := fun (q8031 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ)) → False)
     (q8032 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q3956 → Oom.Miss true q3958 → Oom.Miss true q3960 → Oom.Miss true q8033 → Oom.Miss true q3963 → Oom.Miss true (Oom.dot
     (Int.ofNat 4) Oom.dotU q3965) → False) (q8034 : Oom.Miss false q5168) (q8035 : Oom.Miss true q3620) (q8036 : Oom.Miss true q3933) (q8037 : Oom.Miss true q2823) (q8038 : Oom.Miss true q3301) (q8039 : Oom.Miss true q7814)
     (q8040 : Oom.Miss true q3650) (q8041 : Oom.Miss true q7815) => have q8043 := (fun (q8042 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) => q8031 q8042 :);
     have q8045 := (Oom.weaken true true (Int.ofNat 1) (Int.ofNat 3) q2110 rfl q8037 :); have q8046 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 3) q2110 rfl q8037 :); have q8056 := (fun (q8044 : Oom.Holds false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) => have q8047 := (Oom.fuse_pos _ _ _ _ _ _ q4010 rfl rfl rfl true _ q8046 q8044 :);
     have q8048 := (Oom.fuse_pos _ _ _ _ _ _ q3980 rfl rfl rfl true _ q8037 q8044 :); have q8049 := (Oom.fuse_pos _ _ _ _ _ _ q3984 rfl rfl rfl true _ q8038 q8044 :);
     have q8051 := (Oom.fuse_pos _ _ _ _ _ _ q8050 rfl rfl rfl true _ q8039 q8044 :); have q8052 := (Oom.fuse_pos _ _ _ _ _ _ q3995 rfl rfl rfl true _ q8040 q8044 :);
     have q8054 := (Oom.fuse_pos _ _ _ _ _ _ q8053 rfl rfl rfl true _ q8041 q8044 :); (q8032 q8034 q8035 q8036 q8045 q8047 q8048 q8049 q8051 q8052 q8054 :) :); (Oom.pivot _ _ q8043 q8056 :)
   have q8075 := fun (q8058 : Oom.Miss false q1655 → False)
     (q8059 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q3956 → Oom.Miss true q3958 → Oom.Miss true q3960 → Oom.Miss true q8033 → Oom.Miss true q3963 → Oom.Miss true (Oom.dot
     (Int.ofNat 4) Oom.dotU q4019) → False) (q8060 : Oom.Miss false q5168) (q8061 : Oom.Miss true q3620) (q8062 : Oom.Miss true q3933) (q8063 : Oom.Miss true q3954) (q8064 : Oom.Miss true q3956) (q8065 : Oom.Miss true q3958)
     (q8066 : Oom.Miss true q3960) (q8067 : Oom.Miss true q8033) (q8068 : Oom.Miss true q3963) (q8069 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q3965)) => have q8071 := (fun (q8070 : Oom.Miss false q1655) => q8058 q8070 :);
     have q8074 := (fun (q8072 : Oom.Holds false q1655) => q8059 q8060 q8061 q8062 q8063 q8064 q8065 q8066 q8067 q8068 (@Oom.fuse_pos _ _ _ _ q1655 _ (@Oom.fuse_both _ _ _ q4019 _ q3965 q4035 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q8069 q8072) :); (Oom.pivot _ _ q8071 q8074 :)
   let q8077 := Oom.dot (Int.ofNat 3) Oom.dotU q4043
   have q8096 := fun (q8076 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q3956 → Oom.Miss true q3958 → Oom.Miss true q3960 → Oom.Miss true q4042 → Oom.Miss true q8077 → Oom.Miss true q3963 → False)
     (q8078 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1695 (Oom.dot (Int.ofNat 1) q1654 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1695 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q8079 : Oom.Miss false q5168) (q8080 : Oom.Miss true q3620) (q8081 : Oom.Miss true q3933) (q8082 : Oom.Miss true q3954) (q8083 : Oom.Miss true q3956) (q8084 : Oom.Miss true q3958)
     (q8085 : Oom.Miss true q3960) (q8086 : Oom.Miss true q8033) (q8087 : Oom.Miss true q3963) (q8088 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q4019)) => have q8090 := (Oom.weaken true true (Int.ofNat 3)
     (Int.ofNat 4) q3961 rfl q8086 :); have q8092 := (fun (q8089 : Oom.Miss true q8077) => q8076 q8079 q8080 q8081 q8082 q8083 q8084 q8085 q8090 q8089 q8087 :); have q8095 := (fun (q8093 : Oom.Holds true q8077) => q8078
     (@Oom.fuse_pos _ _ _ _ q8077 _ (@Oom.fuse_both _ _ _ _ q4043 q4019 q4063 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q8088 q8093) (@Oom.fuse_pos _ _ _ _ q8077 q8033
     (@Oom.fuse_both _ _ _ _ q4043 q3961 q4067 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q8086 q8093) :); (Oom.pivot _ _ q8092 q8095 :)
   have q8114 := fun (q8097 : Oom.Miss false q1726 → False)
     (q8098 : Oom.Miss false q5168 → Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q3956 → Oom.Miss true q3958 → Oom.Miss true q3960 → Oom.Miss true q4042 → Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU q4074) → Oom.Miss true q3963 → False) (q8099 : Oom.Miss false q5168) (q8100 : Oom.Miss true q3620) (q8101 : Oom.Miss true q3933) (q8102 : Oom.Miss true q3954) (q8103 : Oom.Miss true q3956)
     (q8104 : Oom.Miss true q3958) (q8105 : Oom.Miss true q3960) (q8106 : Oom.Miss true q4042) (q8107 : Oom.Miss true q8077) (q8108 : Oom.Miss true q3963) => have q8110 := (fun (q8109 : Oom.Miss false q1726) => q8097 q8109 :);
     have q8113 := (fun (q8111 : Oom.Holds false q1726) => q8098 q8099 q8100 q8101 q8102 q8103 q8104 q8105 q8106 (@Oom.fuse_pos _ _ _ _ q1726 q8077 (@Oom.fuse_both _ _ _ q4074 _ q4043 q4090 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q8107 q8111) q8108 :); (Oom.pivot _ _ q8110 q8113 :)
   have q8130 := Oom.fuse_right _ _ _ _ _ _ q4088 q1725 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8131 := Oom.fuse_cancel _ _ _ _ _ _ q8130 q1750 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8132 := Oom.fuse_both _ _ _ _ _ _ q8131 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q8136 := fun (q8115 : Oom.Miss false q6733 → Oom.Miss false q5168 → False)
     (q8116 : Oom.Miss true q3620 → Oom.Miss true q3933 → Oom.Miss true q3954 → Oom.Miss true q3956 → Oom.Miss true q3958 → Oom.Miss true q3960 → Oom.Miss true q4042 → Oom.Miss true q4097 → Oom.Miss true q3963 → False)
     (q8117 : Oom.Miss false q5168) (q8118 : Oom.Miss true q3620) (q8119 : Oom.Miss true q3933) (q8120 : Oom.Miss true q3954) (q8121 : Oom.Miss true q3956) (q8122 : Oom.Miss true q3958) (q8123 : Oom.Miss true q3960)
     (q8124 : Oom.Miss true q4042) (q8125 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q4074)) (q8126 : Oom.Miss true q3963) => have q8128 := (fun (q8127 : Oom.Miss false q6733) => q8115 q8127 q8117 :); have q8135 := (fun
     (q8129 : Oom.Holds false q6733) => have q8133 := (Oom.fuse_pos _ _ _ _ _ _ q8132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8125 q8129 :); (q8116 q8118 q8119 q8120 q8121 q8122 q8123 q8124 q8133 q8126 :) :);
     (Oom.pivot _ _ q8128 q8135 :)
   have q8181 := fun (q8165 : Oom.Miss false q142 → Oom.Miss false q242 → Oom.Miss true q348 → Oom.Miss true q252 → Oom.Miss true q250 → Oom.Miss true q254 → Oom.Miss true q256 → False)
     (q8166 : Oom.Miss false q142 → Oom.Miss false q2557 → Oom.Miss true q345 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU q2558) → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU q2559) → Oom.Miss true (Oom.dot
     (Int.negSucc 70) Oom.dotU q2560) → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU q2561) → False) (q8167 : Oom.Miss false q142) (q8168 : Oom.Miss false q242) (q8169 : Oom.Miss true q252) (q8170 : Oom.Miss true q250)
     (q8171 : Oom.Miss true q254) (q8172 : Oom.Miss true q256) => have q8174 := (fun (q8173 : Oom.Miss true q348) => q8165 q8167 q8168 q8173 q8169 q8170 q8171 q8172 :); have q8176 := (Oom.weaken true false (Int.negSucc 0)
     (Int.negSucc 0) q241 rfl q8168 :); have q8180 := (fun (q8175 : Oom.Holds true q348) => have q8177 := (Oom.fuse_pos _ _ _ _ _ _ q2585 rfl rfl rfl false _ q8176 q8175 :);
     have q8178 := (Oom.fuse_pos _ _ _ _ _ _ q2590 rfl rfl rfl true _ Oom.miss_zero q8175 :); (q8166 q8167 q8177 q8178 (@Oom.fuse_pos _ _ _ _ q348 q252 q2595 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q8169 q8175)
     (@Oom.fuse_pos _ _ _ _ q348 q250 q2599 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q8170 q8175) (@Oom.fuse_pos _ _ _ _ q348 q254 q2603 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q8171 q8175) (@Oom.fuse_pos _ _ _ _ q348 q256 q2608 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q8172 q8175) :) :); (Oom.pivot _ _ q8174 q8180 :)
   have q8195 := Oom.fuse_left _ _ _ _ _ _ q1685 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8196 := Oom.fuse_cancel _ _ _ _ _ _ q8195 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8197 := Oom.fuse_both _ _ _ _ _ _ q8196 Oom.dotU (Int.ofNat 10) (Int.negSucc 79) (Int.negSucc 69) rfl
   have q8206 := Oom.fuse_both _ _ _ _ _ _ q7103 Oom.dotU (Int.ofNat 9) (Int.negSucc 79) (Int.negSucc 70) rfl
   have q8211 := fun (q8182 : (Oom.Miss false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → False :)) (q8183 : (Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q142 → Oom.Miss true q4430 → Oom.Miss false q242 → Oom.Miss true q348 → Oom.Miss true q7081 → Oom.Miss true q7083 → Oom.Miss true q7085 → Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q347)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU q7086) → Oom.Miss true q7087 → False :)) (q8184 : Oom.Miss false q142) (q8185 : Oom.Miss false q242) (q8186 : Oom.Miss true q348)
     (q8187 : Oom.Miss true q252) (q8188 : Oom.Miss true q250) (q8189 : Oom.Miss true q254) (q8190 : Oom.Miss true q256) => have q8192 := (fun (q8191 : (Oom.Miss false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (2 ^ shield 80)) Oom.dotZ)) :)) => q8182 q8191 :); have q8194 := (Oom.weaken true true (Int.negSucc 69) (Int.ofNat 0) q347 rfl q8186 :); have q8200 := (Oom.weaken true false (Int.negSucc 59) (Int.negSucc 0) q107 rfl q8184 :);
     have q8203 := (Oom.weaken true false (Int.negSucc 64) (Int.negSucc 0) q241 rfl q8185 :); have q8210 := (fun (q8193 : (Oom.Holds false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) =>
     have q8198 := (Oom.fuse_pos _ _ _ _ _ _ q8197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8194 q8193 :); have q8199 := (Oom.fuse_pos _ _ _ _ _ _ q7111 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q8193 :); have q8201 := (Oom.fuse_pos _ _ _ _ _ _ q4475 rfl rfl rfl true _ q8200 q8193 :); have q8202 := (Oom.fuse_pos _ _ _ _ _ _ q7100 rfl rfl rfl true _ q8187 q8193 :);
     have q8204 := (Oom.fuse_pos _ _ _ _ _ _ q7118 rfl rfl rfl true _ q8203 q8193 :); have q8205 := (Oom.fuse_pos _ _ _ _ _ _ q7121 rfl rfl rfl true _ q8188 q8193 :); have q8207 := (Oom.fuse_pos _ _ _ _ _ _ q8206 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8189 q8193 :); have q8208 := (Oom.fuse_pos _ _ _ _ _ _ q7108 rfl rfl rfl true _ q8190 q8193 :); (q8183 q8199 q8184 q8201 q8185 q8186 q8202 q8204 q8205 q8198 q8207 q8208 :) :);
     (Oom.pivot _ _ q8192 q8210 :)
   have q8233 := Oom.fuse_left _ _ _ _ _ _ q7153 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8234 := Oom.fuse_left _ _ _ _ _ _ q8233 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8235 := Oom.fuse_cancel _ _ _ _ _ _ q8234 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8236 := Oom.fuse_both _ _ _ _ _ _ q8235 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
   have q8241 := Oom.fuse_both _ _ _ _ _ _ q7165 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
   have q8245 := fun (q8212 : Oom.Miss false q4481 → False) (q8213 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q2135 → Oom.Miss true q4483 → Oom.Miss false q242 → Oom.Miss true q348 → Oom.Miss true q7128 → Oom.Miss true q7129 → Oom.Miss true q7130 → Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q2553))) → Oom.Miss true q7131 → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU q7132) → Oom.Miss true q7133 → False :)) (q8214 : (Oom.Miss true (Oom.dot
     (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) (q8215 : Oom.Miss false q142) (q8216 : Oom.Miss true q4430) (q8217 : Oom.Miss false q242) (q8218 : Oom.Miss true q348)
     (q8219 : Oom.Miss true q7081) (q8220 : Oom.Miss true q7083) (q8221 : Oom.Miss true q7085) (q8222 : (Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q347)) :)) (q8223 : Oom.Miss true
     (Oom.dot (Int.ofNat 9) Oom.dotU q7086)) (q8224 : Oom.Miss true q7087) => have q8226 := (fun (q8225 : Oom.Miss false q4481) => q8212 q8225 :); have q8239 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 20) (Oom.dot (Int.negSucc 0)
     (Oom.L (2 ^ shield 80)) Oom.dotZ :) rfl q8214 :); have q8244 := (fun (q8227 : Oom.Holds false q4481) => have q8228 := (Oom.fuse_pos _ _ _ _ _ _ q4504 rfl rfl rfl false _ q8215 q8227 :);
     have q8229 := (Oom.fuse_pos _ _ _ _ _ _ q4508 rfl rfl rfl true _ q8216 q8227 :); have q8230 := (Oom.fuse_pos _ _ _ _ _ _ q7151 rfl rfl rfl true _ q8219 q8227 :);
     have q8231 := (Oom.fuse_pos _ _ _ _ _ _ q7156 rfl rfl rfl true _ q8220 q8227 :); have q8232 := (Oom.fuse_pos _ _ _ _ _ _ q7161 rfl rfl rfl true _ q8221 q8227 :);
     have q8237 := (Oom.fuse_pos _ _ _ _ _ _ q8236 rfl rfl rfl true _ q8222 q8227 :); have q8238 := (Oom.fuse_pos _ _ _ _ _ _ q7171 rfl rfl rfl true _ q8224 q8227 :);
     have q8240 := (Oom.fuse_pos _ _ _ _ _ _ q7176 rfl rfl rfl true _ q8214 q8227 :); have q8242 := (Oom.fuse_pos _ _ _ _ _ _ q8241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8223 q8227 :);
     (q8213 q8239 q8228 q8229 q8217 q8218 q8230 q8231 q8232 q8237 q8240 q8242 q8238 :) :); (Oom.pivot _ _ q8226 q8244 :)
   have q8267 := Oom.fuse_right _ _ _ _ _ _ q2646 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8268 := Oom.fuse_right _ _ _ _ _ _ q8267 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8269 := Oom.fuse_cancel _ _ _ _ _ _ q8268 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q8270 := Oom.fuse_both _ _ _ _ _ _ q8269 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
   have q8276 := fun (q8246 : (Oom.Miss false q2132 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q2135 → False :))
     (q8247 : Oom.Miss true q2614 → Oom.Miss false q242 → Oom.Miss true q348 → Oom.Miss true q2616 → Oom.Miss true q2617 → Oom.Miss true q2618 → Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2115 q2553)) → Oom.Miss true q2620 → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU q2621) → Oom.Miss true q2623 → False) (q8248 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) Oom.dotZ)) :)) (q8249 : Oom.Miss false q2135) (q8250 : Oom.Miss true q4483) (q8251 : Oom.Miss false q242) (q8252 : Oom.Miss true q348) (q8253 : Oom.Miss true q7128) (q8254 : Oom.Miss true q7129)
     (q8255 : Oom.Miss true q7130) (q8256 : (Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q2553))) :)) (q8257 : Oom.Miss true q7131) (q8258 : Oom.Miss true
     (Oom.dot (Int.ofNat 9) Oom.dotU q7132)) (q8259 : Oom.Miss true q7133) => have q8261 := (fun (q8260 : Oom.Miss false q2132) => q8246 q8260 q8248 q8249 :); have q8275 := (fun (q8262 : Oom.Holds false q2132) =>
     have q8263 := (Oom.fuse_pos _ _ _ _ _ _ q4572 rfl rfl rfl true _ q8250 q8262 :); have q8264 := (Oom.fuse_pos _ _ _ _ _ _ q7200 rfl rfl rfl true _ q8253 q8262 :);
     have q8265 := (Oom.fuse_pos _ _ _ _ _ _ q7205 rfl rfl rfl true _ q8254 q8262 :); have q8266 := (Oom.fuse_pos _ _ _ _ _ _ q7210 rfl rfl rfl true _ q8255 q8262 :);
     have q8271 := (Oom.fuse_pos _ _ _ _ _ _ q8270 rfl rfl rfl true _ q8256 q8262 :); have q8272 := (Oom.fuse_pos _ _ _ _ _ _ q7212 rfl rfl rfl true _ q8257 q8262 :);
     have q8273 := (Oom.fuse_pos _ _ _ _ _ _ q7222 rfl rfl rfl true _ q8259 q8262 :); (q8247 q8263 q8251 q8252 q8264 q8265 q8266 q8271 q8272 (@Oom.fuse_pos _ _ _ _ q2132 _ (@Oom.fuse_both _ _ _ q2621 _ q7132 q7216 _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 9))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q8258 q8262) q8273 :) :); (Oom.pivot _ _ q8261 q8275 :)
   have q8300 := fun (q8281 : Oom.Miss true q108 → Oom.Miss true (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q49 → Oom.Miss true q110 → Oom.Miss true q5901 → False)
     (q8282 : Oom.Miss false q142 → Oom.Miss false q242 → Oom.Miss true q252 → Oom.Miss true q250 → Oom.Miss true q254 → Oom.Miss true q256 → False) (q8283 : Oom.Miss true q108) (q8284 : Oom.Miss true (Oom.dot (Int.negSucc 58) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q8285 : Oom.Miss true q49) (q8286 : Oom.Miss true q110) => have q8288 := (fun (q8287 : Oom.Miss true q5901) => q8281 q8283 q8284 q8285 q8286 q8287 :); have q8290 := (Oom.weaken false true
     (Int.negSucc 0) (Int.ofNat 3) q107 rfl q8283 :); have q8293 := (Oom.weaken true true (Int.negSucc 60) (Int.negSucc 59) q109 rfl q8286 :); have q8295 := (Oom.weaken true true (Int.negSucc 76) (Int.ofNat 3) q107 rfl q8283 :);
     have q8297 := (Oom.weaken true true (Int.negSucc 59) (Int.negSucc 58) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q8284 :); have q8299 := (fun (q8289 : Oom.Holds true q5901) =>
     have q8291 := (Oom.fuse_pos _ _ _ _ _ _ q6793 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q8289 :); have q8292 := (Oom.fuse_pos _ _ _ _ _ _ q6796 rfl rfl rfl true _ q8285 q8289 :);
     have q8294 := (Oom.fuse_pos _ _ _ _ _ _ q6806 rfl rfl rfl true _ q8293 q8289 :); have q8296 := (Oom.fuse_pos _ _ _ _ _ _ q6799 rfl rfl rfl true _ q8295 q8289 :);
     have q8298 := (Oom.fuse_pos _ _ _ _ _ _ q6802 rfl rfl rfl true _ q8297 q8289 :); (q8282 q8290 q8291 q8296 q8298 q8292 q8294 :) :); (Oom.pivot _ _ q8288 q8299 :)
   have q8322 := fun (q8301 : Oom.Miss true q108 → Oom.Miss true q6812 → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q49 → Oom.Miss true q6813 → False)
     (q8302 : Oom.Miss false q142 → Oom.Miss false q242 → Oom.Miss true q252 → Oom.Miss true q250 → Oom.Miss true q6815 → Oom.Miss true q256 → Oom.Miss true q5901 → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q49 → Oom.Miss true q6813 → False) (q8303 : Oom.Miss true q108) (q8304 : Oom.Miss true (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q8305 : Oom.Miss true q49)
     (q8306 : Oom.Miss true q110) (q8307 : Oom.Miss true q5901) => have q8309 := (Oom.weaken true true (Int.negSucc 59) (Int.negSucc 58) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q8304 :); have q8310 := (Oom.weaken true true
     (Int.negSucc 60) (Int.negSucc 59) q109 rfl q8306 :); have q8311 := (fun (q8308 : Oom.Miss true q6812) => q8301 q8303 q8308 q8309 q8305 q8310 :); have q8313 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 3) q107 rfl q8303 :);
     have q8317 := (Oom.weaken true true (Int.negSucc 75) (Int.ofNat 3) q107 rfl q8303 :); have q8321 := (fun (q8312 : Oom.Holds true q6812) => have q8314 := (Oom.fuse_pos _ _ _ _ _ _ q1688 rfl rfl rfl false _ Oom.miss_zero q8312 :);
     have q8315 := (Oom.fuse_pos _ _ _ _ _ _ q6828 rfl rfl rfl true _ q8305 q8312 :); have q8316 := (Oom.fuse_pos _ _ _ _ _ _ q6830 rfl rfl rfl true _ q8306 q8312 :);
     have q8318 := (Oom.fuse_pos _ _ _ _ _ _ q6832 rfl rfl rfl true _ q8317 q8312 :); have q8319 := (Oom.fuse_pos _ _ _ _ _ _ q6835 rfl rfl rfl true _ q8304 q8312 :); (q8302 q8313 q8314 q8318 q8319 q8315 q8316 q8307 q8309 q8305 q8310 :) :);
     (Oom.pivot _ _ q8311 q8321 :)
   have q8332 := Oom.fuse_left _ _ _ _ _ _ q266 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8333 := Oom.fuse_cancel _ _ _ _ _ _ q8332 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8334 := Oom.fuse_both _ _ _ _ _ _ q8333 Oom.dotU (Int.negSucc 59) (Int.negSucc 62) (Int.ofNat 3) rfl
   have q8338 := Oom.fuse_cancel _ _ _ _ _ _ q5157 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8339 := Oom.fuse_both _ _ _ _ _ _ q8338 Oom.dotU (Int.negSucc 0) (Int.negSucc 62) (Int.negSucc 0) rfl
   have q8341 := Oom.fuse_both _ _ _ _ _ _ q5978 Oom.dotU (Int.ofNat 0) (Int.negSucc 62) (Int.negSucc 62) rfl
   have q8344 := Oom.fuse_both _ _ _ _ _ _ q7064 Oom.dotU (Int.negSucc 76) (Int.negSucc 62) (Int.negSucc 139) rfl
   have q8347 := Oom.fuse_both _ _ _ _ _ _ q7068 Oom.dotU (Int.negSucc 59) (Int.negSucc 62) (Int.negSucc 122) rfl
   have q8350 := Oom.fuse_both _ _ _ _ _ _ q7071 Oom.dotU (Int.negSucc 70) (Int.negSucc 62) (Int.negSucc 133) rfl
   have q8353 := Oom.fuse_both _ _ _ _ _ _ q7074 Oom.dotU (Int.negSucc 60) (Int.negSucc 62) (Int.negSucc 123) rfl
   have q8357 := fun (q8323 : Oom.Miss false q142 → Oom.Miss true q6812 → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q6842 → Oom.Miss true q49 → Oom.Miss true q6813 → Oom.Miss true q6844 → False) (q8324 : Oom.Miss false q142 → Oom.Miss false q2557 → Oom.Miss true q345 → Oom.Miss true (Oom.dot
     (Int.negSucc 76) Oom.dotU q2558) → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU q2559) → Oom.Miss true (Oom.dot (Int.negSucc 70) Oom.dotU q2560) → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU q2561) → False)
     (q8325 : Oom.Miss true q108) (q8326 : Oom.Miss true q6812) (q8327 : Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q8328 : Oom.Miss true q49) (q8329 : Oom.Miss true q6813) =>
     have q8331 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 3) q107 rfl q8325 :); have q8336 := (fun (q8330 : Oom.Miss true q6842) => have q8335 := (Oom.fuse_neg _ _ _ _ _ _ q8334 rfl rfl rfl true _ q8325 q8330 :);
     (q8323 q8331 q8326 q8327 q8330 q8328 q8329 q8335 :) :); have q8342 := (Oom.weaken true true (Int.negSucc 62) (Int.ofNat 1) q238 rfl q8326 :); have q8345 := (Oom.weaken true true (Int.negSucc 139) (Int.ofNat 3) q107 rfl q8325 :);
     have q8348 := (Oom.weaken true true (Int.negSucc 122) (Int.negSucc 59) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q8327 :); have q8351 := (Oom.weaken true true (Int.negSucc 133) (Int.negSucc 70) q34 rfl q8328 :);
     have q8354 := (Oom.weaken true true (Int.negSucc 123) (Int.negSucc 60) q109 rfl q8329 :); have q8356 := (fun (q8337 : Oom.Holds true q6842) => have q8340 := (Oom.fuse_pos _ _ _ _ _ _ q8339 rfl rfl rfl false _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q8337 :); have q8343 := (Oom.fuse_pos _ _ _ _ _ _ q8341 rfl rfl rfl true _ q8342 q8337 :); have q8346 := (Oom.fuse_pos _ _ _ _ _ _ q8344 rfl rfl rfl true _ q8345 q8337 :);
     have q8349 := (Oom.fuse_pos _ _ _ _ _ _ q8347 rfl rfl rfl true _ q8348 q8337 :); have q8352 := (Oom.fuse_pos _ _ _ _ _ _ q8350 rfl rfl rfl true _ q8351 q8337 :);
     have q8355 := (Oom.fuse_pos _ _ _ _ _ _ q8353 rfl rfl rfl true _ q8354 q8337 :); (q8324 q8331 q8340 q8343 q8346 q8349 q8352 q8355 :) :); (Oom.pivot _ _ q8336 q8356 :)
   let q8363 := Oom.dot (Int.ofNat 1) (Oom.L 1) q37
   let q8364 := Oom.dot (Int.ofNat 11) Oom.dotU q8363
   let q8365 := Oom.dot (Int.ofNat 1) (Oom.L 1) (Oom.dot (Int.negSucc 1) q33 Oom.dotZ)
   let q8366 := Oom.dot (Int.ofNat 22) Oom.dotU q8365
   let q8367 := Oom.dot (Int.negSucc 130) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) q34)
   have q8374 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 59)
   have q8375 := Oom.fuse_cancel _ _ _ _ _ _ q8374 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8376 := Oom.fuse_both _ _ _ _ _ _ q8375 Oom.dotU (Int.negSucc 58) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q8378 := Oom.fuse_left _ _ _ _ _ _ q5086 q33 (Int.negSucc 1) (Int.negSucc 0) rfl
   have q8379 := Oom.fuse_cancel _ _ _ _ _ _ q8378 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8380 := Oom.fuse_both _ _ _ _ _ _ q8379 Oom.dotU (Int.ofNat 22) (Int.ofNat 0) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 22))
   have q8382 := Oom.fuse_cancel _ _ _ _ _ _ q1270 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8383 := Oom.fuse_both _ _ _ _ _ _ q8382 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) rfl
   have q8386 := Oom.fuse_cancel _ _ _ _ _ _ q212 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8387 := Oom.fuse_both _ _ _ _ _ _ q8386 Oom.dotU (Int.negSucc 130) (Int.ofNat 0) (Int.negSucc 130) rfl
   have q8390 := fun (q8361 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q8362 : Oom.Miss true q38 → Oom.Miss true q8364 → Oom.Miss true q65 → Oom.Miss true (Oom.dot
     (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q8366 → Oom.Miss true q49 → Oom.Miss true q8367 → False) (q8368 : Oom.Miss true q38) (q8369 : Oom.Miss true q65) (q8370 : Oom.Miss true q49) =>
     have q8372 := (fun (q8371 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q8361 q8371 :); have q8385 := (Oom.weaken true true (Int.negSucc 130) (Int.negSucc 70) q34 rfl q8370 :);
     have q8389 := (fun (q8373 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q8377 := (Oom.fuse_pos _ _ _ _ _ _ q8376 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q8373 :); have q8381 := (Oom.fuse_pos _ _ _ _ _ _ q8380 rfl rfl rfl true _ q8368 q8373 :); have q8384 := (Oom.fuse_pos _ _ _ _ _ _ q8383 rfl rfl rfl true _ q8368 q8373 :);
     have q8388 := (Oom.fuse_pos _ _ _ _ _ _ q8387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8385 q8373 :); (q8362 q8368 q8384 q8369 q8377 q8381 q8370 q8388 :) :); (Oom.pivot _ _ q8372 q8389 :)
   have q8408 := fun (q8391 : Oom.Miss true q38 → Oom.Miss true q8364 → Oom.Miss true q65 → Oom.Miss true (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q8366 → Oom.Miss true q49 → Oom.Miss true q105 → Oom.Miss true q8367 → False) (q8392 : Oom.Miss true q108 → Oom.Miss true (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q49 → Oom.Miss true q110 → False) (q8393 : Oom.Miss true q38) (q8394 : Oom.Miss true q8364) (q8395 : Oom.Miss true q65) (q8396 : Oom.Miss true (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q8397 : Oom.Miss true q8366) (q8398 : Oom.Miss true q49) (q8399 : Oom.Miss true q8367) => have q8402 := (fun (q8400 : Oom.Miss true q105) => q8391 q8393 q8394 q8395 q8396 q8397 q8398 q8400 q8399 :);
     have q8405 := (Oom.weaken true true (Int.negSucc 122) (Int.negSucc 58) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q8396 :); have q8407 := (fun (q8403 : Oom.Holds true q105) =>
     have q8404 := (Oom.fuse_pos _ _ _ _ _ _ q119 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q8403 :); have q8406 := (Oom.fuse_pos _ _ _ _ _ _ q126 rfl rfl rfl true _ q8405 q8403 :); (q8392 q8404 q8396 q8398 q8406 :) :);
     (Oom.pivot _ _ q8402 q8407 :)
   have q8420 := Oom.fuse_cancel _ _ _ _ _ _ q1266 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8421 := Oom.fuse_both _ _ _ _ _ _ q8420 Oom.dotU (Int.negSucc 59) (Int.negSucc 70) (Int.ofNat 11) rfl
   have q8423 := Oom.fuse_left _ _ _ _ _ _ q1266 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8424 := Oom.fuse_cancel _ _ _ _ _ _ q8423 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8425 := Oom.fuse_both _ _ _ _ _ _ q8424 Oom.dotU (Int.negSucc 59) (Int.negSucc 70) (Int.ofNat 11) rfl
   have q8427 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1)
   have q8428 := Oom.fuse_right _ _ _ _ _ _ q8427 q33 (Int.ofNat 1) (Int.negSucc 1) rfl
   have q8429 := Oom.fuse_cancel _ _ _ _ _ _ q8428 q103 (Int.ofNat 2) (Int.ofNat 1) rfl
   have q8430 := Oom.fuse_both _ _ _ _ _ _ q8429 Oom.dotU (Int.negSucc 62) (Int.negSucc 70) (Int.ofNat 79) (@Eq.refl ℤ (Int.ofNat 79))
   have q8433 := Oom.fuse_left _ _ _ _ _ _ q8428 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8434 := Oom.fuse_cancel _ _ _ _ _ _ q8433 q103 (Int.ofNat 2) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q8435 := Oom.fuse_both _ _ _ _ _ _ q8434 Oom.dotU (Int.negSucc 119) (Int.negSucc 70) (Int.ofNat 22) rfl
   have q8437 := Oom.fuse_both _ _ _ _ _ _ q8427 q33 (Int.ofNat 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8438 := Oom.fuse_cancel _ _ _ _ _ _ q8437 q103 (Int.ofNat 2) (Int.ofNat 1) rfl
   have q8439 := Oom.fuse_both _ _ _ _ _ _ q8438 Oom.dotU (Int.negSucc 130) (Int.negSucc 70) (Int.ofNat 11) rfl
   have q8444 := Oom.fuse_cancel _ _ _ _ _ _ q1258 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8445 := Oom.fuse_both _ _ _ _ _ _ q8444 Oom.dotU (Int.negSucc 0) (Int.negSucc 70) (Int.negSucc 71) rfl
   have q8448 := Oom.fuse_left _ _ _ _ _ _ q1258 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8449 := Oom.fuse_cancel _ _ _ _ _ _ q8448 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8450 := Oom.fuse_both _ _ _ _ _ _ q8449 Oom.dotU (Int.negSucc 59) (Int.negSucc 70) (Int.negSucc 130) (@Eq.refl ℤ (Int.negSucc 130))
   have q8453 := fun (q8409 : Oom.Miss true q132 → Oom.Miss true q134 → Oom.Miss true q136 → Oom.Miss true q138 → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q139 → Oom.Miss true q140 → Oom.Miss true q49 → False) (q8410 : Oom.Miss false q142 → Oom.Miss true (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q105 → Oom.Miss true q49 → Oom.Miss true q110 → False) (q8411 : Oom.Miss true q38) (q8412 : Oom.Miss true q8364) (q8413 : Oom.Miss true q65) (q8414 : Oom.Miss true (Oom.dot (Int.negSucc 58) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q8415 : Oom.Miss true q8366) (q8416 : Oom.Miss true q49) (q8417 : Oom.Miss true q105) (q8418 : Oom.Miss true q8367) => have q8432 := (Oom.weaken true true (Int.negSucc 59) (Int.negSucc 58)
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q8414 :); have q8442 := (fun (q8419 : Oom.Miss true q138) => have q8422 := (Oom.fuse_neg _ _ _ _ _ _ q8421 rfl rfl rfl true _ q8411 q8419 :);
     have q8426 := (Oom.fuse_neg _ _ _ _ _ _ q8425 rfl rfl rfl true _ q8412 q8419 :); have q8431 := (Oom.fuse_neg _ _ _ _ _ _ q8430 rfl rfl rfl true _ q8413 q8419 :); have q8436 := (Oom.fuse_neg _ _ _ _ _ _ q8435 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8415 q8419 :); have q8440 := (Oom.fuse_neg _ _ _ _ _ _ q8439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8411 q8419 :);
     (q8409 q8422 q8426 q8431 q8419 q8432 q8436 q8440 q8416 :) :); have q8446 := (Oom.weaken true true (Int.negSucc 71) (Int.negSucc 70) q34 rfl q8416 :); have q8452 := (fun (q8443 : Oom.Holds true q138) =>
     have q8447 := (Oom.fuse_pos _ _ _ _ _ _ q8445 rfl rfl rfl false _ q8446 q8443 :); have q8451 := (Oom.fuse_pos _ _ _ _ _ _ q8450 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8418 q8443 :);
     (q8410 q8447 q8414 q8417 q8416 q8451 :) :); (Oom.pivot _ _ q8442 q8452 :)
   let q8458 := Oom.dot (Int.ofNat 10) Oom.dotU q37
   let q8459 := Oom.dot (Int.negSucc 123) Oom.dotU q8365
   have q8467 := Oom.fuse_cancel _ _ _ _ _ _ q54 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8468 := Oom.fuse_both _ _ _ _ _ _ q8467 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q8470 := Oom.fuse_both _ _ _ _ _ _ q8379 Oom.dotU (Int.negSucc 123) (Int.ofNat 0) (Int.negSucc 61) rfl
   have q8474 := fun (q8456 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q8457 : Oom.Miss true q8458 → Oom.Miss true q8364 → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q35 → Oom.Miss true q8459 → False) (q8460 : Oom.Miss true q38) (q8461 : Oom.Miss true q35) => have q8463 := (fun (q8462 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q8456 q8462 :); have q8465 := (Oom.weaken true true (Int.ofNat 10) (Int.ofNat 11) q37 rfl q8460 :); have q8471 := (Oom.weaken true true (Int.negSucc 61) (Int.ofNat 11) q37 rfl q8460 :);
     have q8473 := (fun (q8464 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q8466 := (Oom.fuse_pos _ _ _ _ _ _ q8383 rfl rfl rfl true _ q8460 q8464 :);
     have q8469 := (Oom.fuse_pos _ _ _ _ _ _ q8468 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q8464 :); have q8472 := (Oom.fuse_pos _ _ _ _ _ _ q8470 rfl rfl rfl true _ q8471 q8464 :);
     (q8457 q8465 q8466 q8469 q8461 q8472 :) :); (Oom.pivot _ _ q8463 q8473 :)
   let q8476 := Oom.dot (Int.ofNat 1) q103 q37
   let q8477 := Oom.dot (Int.negSucc 62) Oom.dotU q8476
   let q8479 := Oom.dot (Int.negSucc 0) Oom.dotU q37
   let q8480 := Oom.dot (Int.negSucc 0) q103 q37
   let q8481 := Oom.dot (Int.negSucc 76) Oom.dotU q8480
   let q8482 := Oom.dot (Int.negSucc 59) Oom.dotU q8363
   let q8483 := Oom.dot (Int.negSucc 0) q103 q8363
   let q8484 := Oom.dot (Int.negSucc 60) Oom.dotU q8483
   have q8493 := Oom.fuse_right _ _ _ _ _ _ q123 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8494 := Oom.fuse_cancel _ _ _ _ _ _ q8493 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8495 := Oom.fuse_both _ _ _ _ _ _ q8494 Oom.dotU (Int.ofNat 3) (Int.negSucc 62) (Int.negSucc 59) rfl
   have q8499 := Oom.fuse_both _ _ _ _ _ _ q5086 q33 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8500 := Oom.fuse_cancel _ _ _ _ _ _ q8499 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8501 := Oom.fuse_both _ _ _ _ _ _ q8500 Oom.dotU (Int.negSucc 76) (Int.negSucc 62) (Int.negSucc 69) rfl
   have q8505 := Oom.fuse_both _ _ _ _ _ _ q123 q33 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
   have q8506 := Oom.fuse_left _ _ _ _ _ _ q8505 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8507 := Oom.fuse_cancel _ _ _ _ _ _ q8506 q103 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q8508 := Oom.fuse_both _ _ _ _ _ _ q8507 Oom.dotU (Int.negSucc 60) (Int.negSucc 62) (Int.negSucc 123) rfl
   have q8511 := fun (q8475 : Oom.Miss true q8458 → Oom.Miss true q8364 → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q35 → Oom.Miss true q8477 → False)
     (q8478 : Oom.Miss true q108 → Oom.Miss false q8479 → Oom.Miss true q8481 → Oom.Miss true q8482 → Oom.Miss true q8484 → False) (q8485 : Oom.Miss true q8458) (q8486 : Oom.Miss true q8364) (q8487 : Oom.Miss true (Oom.dot
     (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q8488 : Oom.Miss true q35) (q8489 : Oom.Miss true q8459) => have q8491 := (fun (q8490 : Oom.Miss true q8477) => q8475 q8485 q8486 q8487 q8488 q8490 :);
     have q8496 := (Oom.weaken true true (Int.negSucc 59) (Int.ofNat 10) q37 rfl q8485 :); have q8498 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 10) q37 rfl q8485 :); have q8502 := (Oom.weaken true true (Int.negSucc 69)
     (Int.ofNat 10) q37 rfl q8485 :); have q8504 := (Oom.weaken true true (Int.negSucc 59) (Int.ofNat 11) q8363 rfl q8486 :); have q8510 := (fun (q8492 : Oom.Holds true q8477) =>
     have q8497 := (Oom.fuse_pos _ _ _ _ _ _ q8495 rfl rfl rfl true _ q8496 q8492 :); have q8503 := (Oom.fuse_pos _ _ _ _ _ _ q8501 rfl rfl rfl true _ q8502 q8492 :);
     have q8509 := (Oom.fuse_pos _ _ _ _ _ _ q8508 rfl rfl rfl true _ q8489 q8492 :); (q8478 q8497 q8498 q8503 q8504 q8509 :) :); (Oom.pivot _ _ q8491 q8510 :)
   let q8513 := Oom.dot (Int.negSucc 60) Oom.dotU q8476
   let q8514 := Oom.dot (Int.ofNat 1) q103 q8363
   let q8515 := Oom.dot (Int.negSucc 59) Oom.dotU q8514
   let q8516 := Oom.dot (Int.negSucc 70) Oom.dotU q104
   let q8517 := Oom.dot (Int.negSucc 56) Oom.dotU q8363
   have q8526 := Oom.fuse_left _ _ _ _ _ _ q266 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8527 := Oom.fuse_cancel _ _ _ _ _ _ q8526 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8528 := Oom.fuse_both _ _ _ _ _ _ q8527 Oom.dotU (Int.negSucc 60) (Int.negSucc 70) (Int.ofNat 10) rfl
   have q8530 := Oom.fuse_left _ _ _ _ _ _ q8526 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8531 := Oom.fuse_cancel _ _ _ _ _ _ q8530 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8532 := Oom.fuse_both _ _ _ _ _ _ q8531 Oom.dotU (Int.negSucc 59) (Int.negSucc 70) (Int.ofNat 11) rfl
   have q8537 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 71)
   have q8538 := Oom.fuse_cancel _ _ _ _ _ _ q8537 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8539 := Oom.fuse_both _ _ _ _ _ _ q8538 Oom.dotU (Int.ofNat 0) (Int.negSucc 70) (Int.negSucc 0) rfl
   have q8542 := Oom.fuse_left _ _ _ _ _ _ q1270 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8543 := Oom.fuse_cancel _ _ _ _ _ _ q8542 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8544 := Oom.fuse_both _ _ _ _ _ _ q8543 Oom.dotU (Int.negSucc 60) (Int.negSucc 70) (Int.negSucc 131) rfl
   have q8547 := Oom.fuse_cancel _ _ _ _ _ _ q1270 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8548 := Oom.fuse_both _ _ _ _ _ _ q8547 Oom.dotU (Int.negSucc 76) (Int.negSucc 70) (Int.negSucc 147) rfl
   have q8552 := fun (q8512 : Oom.Miss false q8479 → Oom.Miss true q8513 → Oom.Miss true q8515 → Oom.Miss true q8516 → Oom.Miss true q8517 → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q35 → False) (q8518 : Oom.Miss true q188 → Oom.Miss false q8479 → Oom.Miss true q8481 → Oom.Miss true q8482 → Oom.Miss true q8477 → Oom.Miss true q8484 → False) (q8519 : Oom.Miss true q8458)
     (q8520 : Oom.Miss true q8364) (q8521 : Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q8522 : Oom.Miss true q35) (q8523 : Oom.Miss true q8477) => have q8525 := (Oom.weaken false true
     (Int.negSucc 0) (Int.ofNat 10) q37 rfl q8519 :); have q8534 := (Oom.weaken true true (Int.negSucc 56) (Int.ofNat 11) q8363 rfl q8520 :); have q8535 := (fun (q8524 : Oom.Miss true q8516) =>
     have q8529 := (Oom.fuse_neg _ _ _ _ _ _ q8528 rfl rfl rfl true _ q8519 q8524 :); have q8533 := (Oom.fuse_neg _ _ _ _ _ _ q8532 rfl rfl rfl true _ q8520 q8524 :); (q8512 q8525 q8529 q8533 q8524 q8534 q8521 q8522 :) :);
     have q8541 := (Oom.weaken true true (Int.negSucc 59) (Int.ofNat 11) q8363 rfl q8520 :); have q8545 := (Oom.weaken true true (Int.negSucc 131) (Int.ofNat 11) q8363 rfl q8520 :); have q8549 := (Oom.weaken true true (Int.negSucc 147)
     (Int.ofNat 10) q37 rfl q8519 :); have q8551 := (fun (q8536 : Oom.Holds true q8516) => have q8540 := (Oom.fuse_pos _ _ _ _ _ _ q8539 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q8536 :);
     have q8546 := (Oom.fuse_pos _ _ _ _ _ _ q8544 rfl rfl rfl true _ q8545 q8536 :); have q8550 := (Oom.fuse_pos _ _ _ _ _ _ q8548 rfl rfl rfl true _ q8549 q8536 :); (q8518 q8540 q8525 q8550 q8541 q8523 q8546 :) :);
     (Oom.pivot _ _ q8535 q8551 :)
   let q8554 := Oom.dot (Int.negSucc 60) Oom.dotU q8363
   let q8556 := Oom.dot (Int.negSucc 59) Oom.dotU q8476
   let q8557 := Oom.dot (Int.ofNat 2) q103 q37
   let q8558 := Oom.dot (Int.negSucc 62) Oom.dotU q8557
   have q8570 := Oom.fuse_cancel _ _ _ _ _ _ q8542 q103 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8571 := Oom.fuse_both _ _ _ _ _ _ q8570 Oom.dotU (Int.negSucc 59) (Int.ofNat 3) (Int.negSucc 56) rfl
   have q8573 := Oom.fuse_left _ _ _ _ _ _ q216 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8574 := Oom.fuse_cancel _ _ _ _ _ _ q8573 q103 (Int.ofNat 2) (Int.negSucc 0) rfl
   have q8575 := Oom.fuse_both _ _ _ _ _ _ q8574 Oom.dotU (Int.negSucc 62) (Int.ofNat 3) (Int.negSucc 56) rfl
   have q8578 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 68)
   have q8579 := Oom.fuse_cancel _ _ _ _ _ _ q8578 q103 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8580 := Oom.fuse_both _ _ _ _ _ _ q8579 Oom.dotU (Int.negSucc 70) (Int.ofNat 3) (Int.negSucc 0) rfl
   have q8583 := Oom.fuse_cancel _ _ _ _ _ _ q1270 q103 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8584 := Oom.fuse_both _ _ _ _ _ _ q8583 Oom.dotU (Int.negSucc 59) (Int.ofNat 3) (Int.negSucc 56) rfl
   have q8588 := fun (q8553 : Oom.Miss false q8479 → Oom.Miss true q8513 → Oom.Miss true q8515 → Oom.Miss true q8516 → Oom.Miss true q8554 → Oom.Miss true q108 → False)
     (q8555 : Oom.Miss false q8479 → Oom.Miss true q8556 → Oom.Miss true q8515 → Oom.Miss true q8558 → Oom.Miss true q8516 → Oom.Miss true q8482 → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q35 → False) (q8559 : Oom.Miss false q8479) (q8560 : Oom.Miss true q8513) (q8561 : Oom.Miss true q8515) (q8562 : Oom.Miss true q8516) (q8563 : Oom.Miss true q8517) (q8564 : Oom.Miss true (Oom.dot
     (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q8565 : Oom.Miss true q35) => have q8567 := (Oom.weaken true true (Int.negSucc 60) (Int.negSucc 56) q8363 rfl q8563 :); have q8568 := (fun
     (q8566 : Oom.Miss true q108) => q8553 q8559 q8560 q8561 q8562 q8567 q8566 :); have q8576 := (Oom.weaken true false (Int.negSucc 56) (Int.negSucc 0) q37 rfl q8559 :); have q8582 := (Oom.weaken true true (Int.negSucc 59)
     (Int.negSucc 56) q8363 rfl q8563 :); have q8587 := (fun (q8569 : Oom.Holds true q108) => have q8572 := (Oom.fuse_pos _ _ _ _ _ _ q8571 rfl rfl rfl true _ q8563 q8569 :);
     have q8577 := (Oom.fuse_pos _ _ _ _ _ _ q8575 rfl rfl rfl true _ q8576 q8569 :); have q8581 := (Oom.fuse_pos _ _ _ _ _ _ q8580 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q8569 :);
     have q8585 := (Oom.fuse_pos _ _ _ _ _ _ q8584 rfl rfl rfl true _ q8576 q8569 :); (q8555 q8559 q8585 q8572 q8577 q8581 q8582 q8564 q8565 :) :); (Oom.pivot _ _ q8568 q8587 :)
   let q8590 := Oom.dot (Int.ofNat 1) q235 q8476
   let q8591 := Oom.dot (Int.negSucc 59) Oom.dotU q8590
   let q8592 := Oom.dot (Int.ofNat 1) q235 q37
   let q8593 := Oom.dot (Int.negSucc 59) Oom.dotU q8592
   have q8603 := Oom.fuse_cancel _ _ _ _ _ _ q266 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8604 := Oom.fuse_right _ _ _ _ _ _ q8603 q103 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8605 := Oom.fuse_cancel _ _ _ _ _ _ q8604 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8606 := Oom.fuse_both _ _ _ _ _ _ q8605 Oom.dotU (Int.negSucc 59) (Int.negSucc 59) (Int.ofNat 0) rfl
   have q8613 := Oom.fuse_right _ _ _ _ _ _ q8493 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8614 := Oom.fuse_cancel _ _ _ _ _ _ q8613 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8615 := Oom.fuse_both _ _ _ _ _ _ q8614 Oom.dotU (Int.negSucc 0) (Int.negSucc 59) (Int.negSucc 60) rfl
   have q8617 := Oom.fuse_left _ _ _ _ _ _ q8493 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8618 := Oom.fuse_right _ _ _ _ _ _ q8617 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8619 := Oom.fuse_cancel _ _ _ _ _ _ q8618 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8620 := Oom.fuse_both _ _ _ _ _ _ q8619 Oom.dotU (Int.negSucc 59) (Int.negSucc 59) (Int.negSucc 119) rfl
   have q8623 := Oom.fuse_cancel _ _ _ _ _ _ q123 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8624 := Oom.fuse_right _ _ _ _ _ _ q8623 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8625 := Oom.fuse_cancel _ _ _ _ _ _ q8624 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8626 := Oom.fuse_both _ _ _ _ _ _ q8625 Oom.dotU (Int.negSucc 70) (Int.negSucc 59) (Int.negSucc 130) rfl
   have q8629 := Oom.fuse_cancel _ _ _ _ _ _ q8617 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8630 := Oom.fuse_cancel _ _ _ _ _ _ q8629 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8631 := Oom.fuse_both _ _ _ _ _ _ q8630 Oom.dotU (Int.negSucc 60) (Int.negSucc 59) (Int.negSucc 120) rfl
   have q8634 := Oom.fuse_cancel _ _ _ _ _ _ q8494 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8635 := Oom.fuse_both _ _ _ _ _ _ q8634 Oom.dotU (Int.negSucc 76) (Int.negSucc 59) (Int.negSucc 136) rfl
   have q8639 := fun (q8589 : Oom.Miss false q8479 → Oom.Miss true (Oom.dot
     (Int.negSucc 63) Oom.dotU q8476) → Oom.Miss true q8515 → Oom.Miss true q8591 → Oom.Miss true q8516 → Oom.Miss true q8554 → Oom.Miss true q108 → Oom.Miss true q8593 → False)
     (q8594 : Oom.Miss false q142 → Oom.Miss false q242 → Oom.Miss true q252 → Oom.Miss true q250 → Oom.Miss true q254 → Oom.Miss true q256 → False) (q8595 : Oom.Miss false q8479) (q8596 : Oom.Miss true q8513) (q8597 : Oom.Miss true q8515)
     (q8598 : Oom.Miss true q8516) (q8599 : Oom.Miss true q8554) (q8600 : Oom.Miss true q108) => have q8602 := (Oom.weaken true true (Int.negSucc 63) (Int.negSucc 60) q8476 rfl q8596 :); have q8607 := (Oom.weaken true true (Int.ofNat 0)
     (Int.ofNat 3) q107 rfl q8600 :); have q8610 := (fun (q8601 : Oom.Miss true q8591) => have q8608 := (Oom.fuse_neg _ _ _ _ _ _ q8606 rfl rfl rfl true _ q8607 q8601 :); (q8589 q8595 q8602 q8597 q8601 q8598 q8599 q8600 q8608 :) :);
     have q8612 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 3) q107 rfl q8600 :); have q8621 := (Oom.weaken true true (Int.negSucc 119) (Int.negSucc 59) q8514 rfl q8597 :); have q8627 := (Oom.weaken true true (Int.negSucc 130)
     (Int.negSucc 70) q104 rfl q8598 :); have q8632 := (Oom.weaken true true (Int.negSucc 120) (Int.negSucc 60) q8363 rfl q8599 :); have q8636 := (Oom.weaken true false (Int.negSucc 136) (Int.negSucc 0) q37 rfl q8595 :); have q8638 := (fun
     (q8611 : Oom.Holds true q8591) => have q8616 := (Oom.fuse_pos _ _ _ _ _ _ q8615 rfl rfl rfl false _ q8596 q8611 :); have q8622 := (Oom.fuse_pos _ _ _ _ _ _ q8620 rfl rfl rfl true _ q8621 q8611 :);
     have q8628 := (Oom.fuse_pos _ _ _ _ _ _ q8626 rfl rfl rfl true _ q8627 q8611 :); have q8633 := (Oom.fuse_pos _ _ _ _ _ _ q8631 rfl rfl rfl true _ q8632 q8611 :);
     have q8637 := (Oom.fuse_pos _ _ _ _ _ _ q8635 rfl rfl rfl true _ q8636 q8611 :); (q8594 q8612 q8616 q8637 q8622 q8628 q8633 :) :); (Oom.pivot _ _ q8610 q8638 :)
   let q8641 := Oom.dot (Int.negSucc 64) Oom.dotU q8476
   let q8642 := Oom.dot (Int.ofNat 1) q315 q8476
   let q8643 := Oom.dot (Int.negSucc 62) Oom.dotU q8642
   let q8644 := Oom.dot (Int.ofNat 1) q315 q37
   let q8645 := Oom.dot (Int.negSucc 59) Oom.dotU q8644
   have q8657 := Oom.fuse_cancel _ _ _ _ _ _ q8604 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8658 := Oom.fuse_both _ _ _ _ _ _ q8657 Oom.dotU (Int.negSucc 59) (Int.negSucc 62) (Int.ofNat 3) rfl
   have q8664 := Oom.fuse_left _ _ _ _ _ _ q8613 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8665 := Oom.fuse_cancel _ _ _ _ _ _ q8664 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8666 := Oom.fuse_both _ _ _ _ _ _ q8665 Oom.dotU (Int.ofNat 0) (Int.negSucc 62) (Int.negSucc 62) rfl
   have q8669 := Oom.fuse_cancel _ _ _ _ _ _ q8613 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8670 := Oom.fuse_both _ _ _ _ _ _ q8669 Oom.dotU (Int.negSucc 0) (Int.negSucc 62) (Int.negSucc 63) rfl
   have q8672 := Oom.fuse_cancel _ _ _ _ _ _ q8494 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8673 := Oom.fuse_both _ _ _ _ _ _ q8672 Oom.dotU (Int.negSucc 76) (Int.negSucc 62) (Int.negSucc 139) rfl
   have q8676 := Oom.fuse_cancel _ _ _ _ _ _ q8618 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8677 := Oom.fuse_both _ _ _ _ _ _ q8676 Oom.dotU (Int.negSucc 59) (Int.negSucc 62) (Int.negSucc 122) rfl
   have q8680 := Oom.fuse_cancel _ _ _ _ _ _ q8624 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8681 := Oom.fuse_both _ _ _ _ _ _ q8680 Oom.dotU (Int.negSucc 70) (Int.negSucc 62) (Int.negSucc 133) rfl
   have q8684 := Oom.fuse_cancel _ _ _ _ _ _ q8629 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8685 := Oom.fuse_both _ _ _ _ _ _ q8684 Oom.dotU (Int.negSucc 60) (Int.negSucc 62) (Int.negSucc 123) rfl
   have q8689 := fun (q8640 : Oom.Miss false q8479 → Oom.Miss true q8641 → Oom.Miss true q8515 → Oom.Miss true q8643 → Oom.Miss true q8591 → Oom.Miss true q8516 → Oom.Miss true q8554 → Oom.Miss true q8645 → Oom.Miss true q8593 → False)
     (q8646 : Oom.Miss false q142 → Oom.Miss false q2557 → Oom.Miss true q345 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU q2558) → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU q2559) → Oom.Miss true (Oom.dot
     (Int.negSucc 70) Oom.dotU q2560) → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU q2561) → False) (q8647 : Oom.Miss false q8479) (q8648 : Oom.Miss true (Oom.dot (Int.negSucc 63) Oom.dotU q8476)) (q8649 : Oom.Miss true q8515)
     (q8650 : Oom.Miss true q8591) (q8651 : Oom.Miss true q8516) (q8652 : Oom.Miss true q8554) (q8653 : Oom.Miss true q108) (q8654 : Oom.Miss true q8593) => have q8656 := (Oom.weaken true true (Int.negSucc 64)
     (Int.negSucc 63) q8476 rfl q8648 :); have q8661 := (fun (q8655 : Oom.Miss true q8643) => have q8659 := (Oom.fuse_neg _ _ _ _ _ _ q8658 rfl rfl rfl true _ q8653 q8655 :);
     (q8640 q8647 q8656 q8649 q8655 q8650 q8651 q8652 q8659 q8654 :) :); have q8663 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 3) q107 rfl q8653 :); have q8667 := (Oom.weaken true true (Int.negSucc 62)
     (Int.negSucc 59) q8590 rfl q8650 :); have q8674 := (Oom.weaken true false (Int.negSucc 139) (Int.negSucc 0) q37 rfl q8647 :); have q8678 := (Oom.weaken true true (Int.negSucc 122) (Int.negSucc 59) q8514 rfl q8649 :);
     have q8682 := (Oom.weaken true true (Int.negSucc 133) (Int.negSucc 70) q104 rfl q8651 :); have q8686 := (Oom.weaken true true (Int.negSucc 123) (Int.negSucc 60) q8363 rfl q8652 :); have q8688 := (fun (q8662 : Oom.Holds true q8643) =>
     have q8668 := (Oom.fuse_pos _ _ _ _ _ _ q8666 rfl rfl rfl true _ q8667 q8662 :); have q8671 := (Oom.fuse_pos _ _ _ _ _ _ q8670 rfl rfl rfl false _ q8648 q8662 :);
     have q8675 := (Oom.fuse_pos _ _ _ _ _ _ q8673 rfl rfl rfl true _ q8674 q8662 :); have q8679 := (Oom.fuse_pos _ _ _ _ _ _ q8677 rfl rfl rfl true _ q8678 q8662 :);
     have q8683 := (Oom.fuse_pos _ _ _ _ _ _ q8681 rfl rfl rfl true _ q8682 q8662 :); have q8687 := (Oom.fuse_pos _ _ _ _ _ _ q8685 rfl rfl rfl true _ q8686 q8662 :); (q8646 q8663 q8671 q8668 q8675 q8679 q8683 q8687 :) :);
     (Oom.pivot _ _ q8661 q8688 :)
   have q8706 := Oom.fuse_left _ _ _ _ _ _ q1270 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8707 := Oom.fuse_right _ _ _ _ _ _ q8706 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8708 := Oom.fuse_cancel _ _ _ _ _ _ q8707 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8709 := Oom.fuse_both _ _ _ _ _ _ q8708 Oom.dotU (Int.negSucc 69) (Int.ofNat 0) (Int.negSucc 69) rfl
   have q8714 := fun (q8690 : Oom.Miss false q8479 → Oom.Miss true q345 → Oom.Miss true q8641 → Oom.Miss true q8515 → Oom.Miss true q8643 → Oom.Miss true q8591 → Oom.Miss true q8516 → Oom.Miss true q8554 → Oom.Miss true q8645 → False)
     (q8691 : Oom.Miss false q8479 → Oom.Miss true q348 → Oom.Miss true q8641 → Oom.Miss true q8515 → Oom.Miss true (Oom.dot
     (Int.negSucc 69) Oom.dotU q8642) → Oom.Miss true q8591 → Oom.Miss true q8516 → Oom.Miss true q8554 → Oom.Miss true q8593 → False) (q8692 : Oom.Miss false q8479) (q8693 : Oom.Miss true q8641) (q8694 : Oom.Miss true q8515)
     (q8695 : Oom.Miss true q8643) (q8696 : Oom.Miss true q8591) (q8697 : Oom.Miss true q8516) (q8698 : Oom.Miss true q8554) (q8699 : Oom.Miss true q8645) (q8700 : Oom.Miss true q8593) => have q8703 := (fun (q8701 : Oom.Miss true q345) =>
     q8690 q8692 q8701 q8693 q8694 q8695 q8696 q8697 q8698 q8699 :); have q8710 := (Oom.weaken true true (Int.negSucc 69) (Int.negSucc 59) q8590 rfl q8696 :); have q8713 := (fun (q8704 : Oom.Holds true q345) =>
     have q8705 := (Oom.fuse_pos _ _ _ _ _ _ q363 rfl rfl rfl true _ Oom.miss_zero q8704 :); have q8711 := (Oom.fuse_pos _ _ _ _ _ _ q8709 rfl rfl rfl true _ q8710 q8704 :);
     (q8691 q8692 q8705 q8693 q8694 q8711 q8696 q8697 q8698 q8700 :) :); (Oom.pivot _ _ q8703 q8713 :)
   let q8717 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q37)
   let q8718 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q8476)
   let q8719 := Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q8514)
   let q8720 := Oom.dot (Int.negSucc 0) q2115 q8642
   let q8721 := Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q8590)
   let q8722 := Oom.dot (Int.ofNat 9) Oom.dotU q2619
   let q8723 := Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q8363)
   have q8737 := Oom.fuse_cancel _ _ _ _ _ _ q8706 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8738 := Oom.fuse_both _ _ _ _ _ _ q8737 Oom.dotU (Int.ofNat 15) (Int.negSucc 79) (Int.negSucc 64) rfl
   have q8740 := Oom.fuse_left _ _ _ _ _ _ q8542 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8741 := Oom.fuse_cancel _ _ _ _ _ _ q8740 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8742 := Oom.fuse_both _ _ _ _ _ _ q8741 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q8744 := Oom.fuse_left _ _ _ _ _ _ q8706 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8745 := Oom.fuse_cancel _ _ _ _ _ _ q8744 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8746 := Oom.fuse_both _ _ _ _ _ _ q8745 Oom.dotU (Int.ofNat 17) (Int.negSucc 79) (Int.negSucc 62) rfl
   have q8748 := Oom.fuse_left _ _ _ _ _ _ q8706 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8749 := Oom.fuse_cancel _ _ _ _ _ _ q8748 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8750 := Oom.fuse_both _ _ _ _ _ _ q8749 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q8752 := Oom.fuse_both _ _ _ _ _ _ q2650 Oom.dotU (Int.ofNat 9) (Int.negSucc 79) (Int.negSucc 70) rfl
   have q8754 := Oom.fuse_cancel _ _ _ _ _ _ q8542 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8755 := Oom.fuse_both _ _ _ _ _ _ q8754 Oom.dotU (Int.ofNat 19) (Int.negSucc 79) (Int.negSucc 60) rfl
   have q8757 := Oom.fuse_left _ _ _ _ _ _ q1270 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8758 := Oom.fuse_cancel _ _ _ _ _ _ q8757 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8759 := Oom.fuse_both _ _ _ _ _ _ q8758 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q8762 := Oom.fuse_cancel _ _ _ _ _ _ q1270 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8763 := Oom.fuse_both _ _ _ _ _ _ q8762 Oom.dotU (Int.ofNat 3) (Int.negSucc 79) (Int.negSucc 76) rfl
   have q8767 := fun (q8715 : Oom.Miss false q2173 → False) (q8716 : Oom.Miss false q2120 → Oom.Miss false q8479 → Oom.Miss true q345 → Oom.Miss true q8717 → Oom.Miss true q8718 → Oom.Miss true q8719 → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q8720) → Oom.Miss true q8721 → Oom.Miss true q8722 → Oom.Miss true q8723 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q8644)) → False) (q8724 : Oom.Miss false q8479)
     (q8725 : Oom.Miss true q345) (q8726 : Oom.Miss true q8641) (q8727 : Oom.Miss true q8515) (q8728 : Oom.Miss true q8643) (q8729 : Oom.Miss true q8591) (q8730 : Oom.Miss true q8516) (q8731 : Oom.Miss true q8554)
     (q8732 : Oom.Miss true q8645) => have q8734 := (fun (q8733 : Oom.Miss false q2173) => q8715 q8733 :); have q8761 := (Oom.weaken true false (Int.negSucc 76) (Int.negSucc 0) q37 rfl q8724 :); have q8766 := (fun
     (q8735 : Oom.Holds false q2173) => have q8736 := (Oom.fuse_pos _ _ _ _ _ _ q2218 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q8735 :); have q8739 := (Oom.fuse_pos _ _ _ _ _ _ q8738 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8726 q8735 :); have q8743 := (Oom.fuse_pos _ _ _ _ _ _ q8742 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8727 q8735 :);
     have q8747 := (Oom.fuse_pos _ _ _ _ _ _ q8746 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8728 q8735 :); have q8751 := (Oom.fuse_pos _ _ _ _ _ _ q8750 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q8729 q8735 :); have q8753 := (Oom.fuse_pos _ _ _ _ _ _ q8752 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8730 q8735 :); have q8756 := (Oom.fuse_pos _ _ _ _ _ _ q8755
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8731 q8735 :); have q8760 := (Oom.fuse_pos _ _ _ _ _ _ q8759 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8732 q8735 :);
     have q8764 := (Oom.fuse_pos _ _ _ _ _ _ q8763 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8761 q8735 :); (q8716 q8736 q8724 q8725 q8764 q8739 q8743 q8747 q8751 q8753 q8756 q8760 :) :);
     (Oom.pivot _ _ q8734 q8766 :)
   let q8769 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2114 q37)
   have q8785 := Oom.fuse_cancel _ _ _ _ _ _ q8493 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8786 := Oom.fuse_both _ _ _ _ _ _ q8785 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q8788 := Oom.fuse_left _ _ _ _ _ _ q8493 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8789 := Oom.fuse_cancel _ _ _ _ _ _ q8788 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8790 := Oom.fuse_both _ _ _ _ _ _ q8789 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q8792 := Oom.fuse_left _ _ _ _ _ _ q8493 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8793 := Oom.fuse_left _ _ _ _ _ _ q8792 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8794 := Oom.fuse_cancel _ _ _ _ _ _ q8793 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8795 := Oom.fuse_both _ _ _ _ _ _ q8794 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q8797 := Oom.fuse_left _ _ _ _ _ _ q8617 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8798 := Oom.fuse_left _ _ _ _ _ _ q8797 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8799 := Oom.fuse_cancel _ _ _ _ _ _ q8798 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8800 := Oom.fuse_both _ _ _ _ _ _ q8799 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q8802 := Oom.fuse_left _ _ _ _ _ _ q8792 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8803 := Oom.fuse_left _ _ _ _ _ _ q8802 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8804 := Oom.fuse_cancel _ _ _ _ _ _ q8803 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8805 := Oom.fuse_both _ _ _ _ _ _ q8804 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q8807 := Oom.fuse_left _ _ _ _ _ _ q8792 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8808 := Oom.fuse_left _ _ _ _ _ _ q8807 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8809 := Oom.fuse_cancel _ _ _ _ _ _ q8808 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8810 := Oom.fuse_both _ _ _ _ _ _ q8809 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q8812 := Oom.fuse_left _ _ _ _ _ _ q8623 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8813 := Oom.fuse_left _ _ _ _ _ _ q8812 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8814 := Oom.fuse_cancel _ _ _ _ _ _ q8813 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8815 := Oom.fuse_both _ _ _ _ _ _ q8814 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
   have q8817 := Oom.fuse_left _ _ _ _ _ _ q8617 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8818 := Oom.fuse_cancel _ _ _ _ _ _ q8817 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8819 := Oom.fuse_both _ _ _ _ _ _ q8818 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q8821 := Oom.fuse_left _ _ _ _ _ _ q8493 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8822 := Oom.fuse_left _ _ _ _ _ _ q8821 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8823 := Oom.fuse_cancel _ _ _ _ _ _ q8822 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8824 := Oom.fuse_both _ _ _ _ _ _ q8823 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q8828 := fun (q8768 : Oom.Miss false q8769 → False) (q8770 : Oom.Miss false q2120 → Oom.Miss false q2122 → Oom.Miss true q345 → Oom.Miss true q2750 → Oom.Miss true q2751 → Oom.Miss true q2752 → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q2753) → Oom.Miss true q2754 → Oom.Miss true q2756 → Oom.Miss true q2758 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2114 q4619)) → False) (q8771 : Oom.Miss false q2120)
     (q8772 : Oom.Miss false q8479) (q8773 : Oom.Miss true q345) (q8774 : Oom.Miss true q8717) (q8775 : Oom.Miss true q8718) (q8776 : Oom.Miss true q8719) (q8777 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q8720))
     (q8778 : Oom.Miss true q8721) (q8779 : Oom.Miss true q8722) (q8780 : Oom.Miss true q8723) (q8781 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q8644))) => have q8783 := (fun
     (q8782 : Oom.Miss false q8769) => q8768 q8782 :); have q8827 := (fun (q8784 : Oom.Holds false q8769) => have q8787 := (Oom.fuse_pos _ _ _ _ _ _ q8786 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q8772 q8784 :); have q8791 := (Oom.fuse_pos _ _ _ _ _ _ q8790 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8774 q8784 :);
     have q8796 := (Oom.fuse_pos _ _ _ _ _ _ q8795 rfl rfl rfl true _ q8775 q8784 :); have q8801 := (Oom.fuse_pos _ _ _ _ _ _ q8800 rfl rfl rfl true _ q8776 q8784 :);
     have q8806 := (Oom.fuse_pos _ _ _ _ _ _ q8805 rfl rfl rfl true _ q8777 q8784 :); have q8811 := (Oom.fuse_pos _ _ _ _ _ _ q8810 rfl rfl rfl true _ q8778 q8784 :);
     have q8816 := (Oom.fuse_pos _ _ _ _ _ _ q8815 rfl rfl rfl true _ q8779 q8784 :); have q8820 := (Oom.fuse_pos _ _ _ _ _ _ q8819 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8780 q8784 :);
     have q8825 := (Oom.fuse_pos _ _ _ _ _ _ q8824 rfl rfl rfl true _ q8781 q8784 :); (q8770 q8771 q8787 q8773 q8791 q8796 q8801 q8806 q8811 q8816 q8820 q8825 :) :); (Oom.pivot _ _ q8783 q8827 :)
   have q8829 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q6))
   have q8851 := Oom.fuse_left _ _ _ _ _ _ q1270 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8852 := Oom.fuse_cancel _ _ _ _ _ _ q8851 q2115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8853 := Oom.fuse_both _ _ _ _ _ _ q8852 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q8857 := Oom.fuse_both _ _ _ _ _ _ q8745 Oom.dotU (Int.ofNat 10) (Int.negSucc 79) (Int.negSucc 69) rfl
   have q8861 := fun (q8831 : Oom.Miss false q2173 → False) (q8832 : Oom.Miss false q2120 → Oom.Miss false q8479 → Oom.Miss true q348 → Oom.Miss true q8717 → Oom.Miss true q8718 → Oom.Miss true q8719 → Oom.Miss true (Oom.dot
     (Int.ofNat 10) Oom.dotU q8720) → Oom.Miss true q8721 → Oom.Miss true q8722 → Oom.Miss true q8723 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q8592)) → False) (q8833 : Oom.Miss false q8479)
     (q8834 : Oom.Miss true q348) (q8835 : Oom.Miss true q8641) (q8836 : Oom.Miss true q8515) (q8837 : Oom.Miss true (Oom.dot (Int.negSucc 69) Oom.dotU q8642)) (q8838 : Oom.Miss true q8591) (q8839 : Oom.Miss true q8516)
     (q8840 : Oom.Miss true q8554) (q8841 : Oom.Miss true q8593) => have q8843 := (fun (q8842 : Oom.Miss false q2173) => q8831 q8842 :); have q8855 := (Oom.weaken true false (Int.negSucc 76) (Int.negSucc 0) q37 rfl q8833 :);
     have q8860 := (fun (q8844 : Oom.Holds false q2173) => have q8845 := (Oom.fuse_pos _ _ _ _ _ _ q2218 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q8844 :);
     have q8846 := (Oom.fuse_pos _ _ _ _ _ _ q8738 rfl rfl rfl true _ q8835 q8844 :); have q8847 := (Oom.fuse_pos _ _ _ _ _ _ q8742 rfl rfl rfl true _ q8836 q8844 :);
     have q8848 := (Oom.fuse_pos _ _ _ _ _ _ q8750 rfl rfl rfl true _ q8838 q8844 :); have q8849 := (Oom.fuse_pos _ _ _ _ _ _ q8752 rfl rfl rfl true _ q8839 q8844 :);
     have q8850 := (Oom.fuse_pos _ _ _ _ _ _ q8755 rfl rfl rfl true _ q8840 q8844 :); have q8854 := (Oom.fuse_pos _ _ _ _ _ _ q8853 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8841 q8844 :);
     have q8856 := (Oom.fuse_pos _ _ _ _ _ _ q8763 rfl rfl rfl true _ q8855 q8844 :); have q8858 := (Oom.fuse_pos _ _ _ _ _ _ q8857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8837 q8844 :);
     (q8832 q8845 q8833 q8834 q8856 q8846 q8847 q8858 q8848 q8849 q8850 q8854 :) :); (Oom.pivot _ _ q8843 q8860 :)
   have q8885 := Oom.fuse_left _ _ _ _ _ _ q8493 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8886 := Oom.fuse_left _ _ _ _ _ _ q8885 q2115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8887 := Oom.fuse_cancel _ _ _ _ _ _ q8886 q2114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q8888 := Oom.fuse_both _ _ _ _ _ _ q8887 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q8892 := fun (q8862 : Oom.Miss false q8769 → False) (q8863 : Oom.Miss false q2120 → Oom.Miss false q2122 → Oom.Miss true q348 → Oom.Miss true q2750 → Oom.Miss true q2751 → Oom.Miss true q2752 → Oom.Miss true (Oom.dot
     (Int.ofNat 10) Oom.dotU q2753) → Oom.Miss true q2754 → Oom.Miss true q2756 → Oom.Miss true q2758 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU q2759) → False) (q8864 : Oom.Miss false q2120) (q8865 : Oom.Miss false q8479)
     (q8866 : Oom.Miss true q348) (q8867 : Oom.Miss true q8717) (q8868 : Oom.Miss true q8718) (q8869 : Oom.Miss true q8719) (q8870 : Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU q8720)) (q8871 : Oom.Miss true q8721)
     (q8872 : Oom.Miss true q8722) (q8873 : Oom.Miss true q8723) (q8874 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q8592))) => have q8876 := (fun (q8875 : Oom.Miss false q8769) => q8862 q8875 :);
     have q8891 := (fun (q8877 : Oom.Holds false q8769) => have q8878 := (Oom.fuse_pos _ _ _ _ _ _ q8786 rfl rfl rfl false _ q8865 q8877 :); have q8879 := (Oom.fuse_pos _ _ _ _ _ _ q8790 rfl rfl rfl true _ q8867 q8877 :);
     have q8880 := (Oom.fuse_pos _ _ _ _ _ _ q8795 rfl rfl rfl true _ q8868 q8877 :); have q8881 := (Oom.fuse_pos _ _ _ _ _ _ q8800 rfl rfl rfl true _ q8869 q8877 :);
     have q8882 := (Oom.fuse_pos _ _ _ _ _ _ q8810 rfl rfl rfl true _ q8871 q8877 :); have q8883 := (Oom.fuse_pos _ _ _ _ _ _ q8815 rfl rfl rfl true _ q8872 q8877 :);
     have q8884 := (Oom.fuse_pos _ _ _ _ _ _ q8819 rfl rfl rfl true _ q8873 q8877 :); have q8889 := (Oom.fuse_pos _ _ _ _ _ _ q8888 rfl rfl rfl true _ q8874 q8877 :); (q8863 q8864 q8878 q8866 q8879 q8880 q8881 (@Oom.fuse_pos _ _ _ _ q8769 _
     (@Oom.fuse_both _ _ _ q2753 _ q8720 q8804 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 10))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q8870 q8877) q8882 q8883 q8884 q8889 :) :); (Oom.pivot _ _ q8876 q8891 :)
   let q8898 := Oom.dot (Int.negSucc 59) Oom.dotU q8557
   let q8899 := Oom.dot (Int.negSucc 119) Oom.dotU (Oom.dot (Int.ofNat 2) q103 q8363)
   let q8900 := Oom.dot (Int.negSucc 129) Oom.dotU (Oom.dot (Int.ofNat 3) q103 q37)
   let q8901 := Oom.dot (Int.negSucc 130) Oom.dotU q135
   have q8914 := Oom.fuse_both _ _ _ _ _ _ q8570 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
   have q8916 := Oom.fuse_cancel _ _ _ _ _ _ q54 q103 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8917 := Oom.fuse_both _ _ _ _ _ _ q8916 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q8920 := Oom.fuse_left _ _ _ _ _ _ q8573 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8921 := Oom.fuse_cancel _ _ _ _ _ _ q8920 q103 (Int.ofNat 2) (Int.negSucc 0) rfl
   have q8922 := Oom.fuse_both _ _ _ _ _ _ q8921 Oom.dotU (Int.negSucc 119) (Int.ofNat 0) (Int.negSucc 119) rfl
   have q8924 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1)
   have q8925 := Oom.fuse_left _ _ _ _ _ _ q8924 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q8926 := Oom.fuse_cancel _ _ _ _ _ _ q8925 q103 (Int.ofNat 3) (Int.negSucc 0) rfl
   have q8927 := Oom.fuse_both _ _ _ _ _ _ q8926 Oom.dotU (Int.negSucc 129) (Int.ofNat 0) (Int.negSucc 129) rfl
   have q8930 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 131)
   have q8931 := Oom.fuse_cancel _ _ _ _ _ _ q8930 q103 (Int.ofNat 2) (Int.negSucc 0) rfl
   have q8932 := Oom.fuse_both _ _ _ _ _ _ q8931 Oom.dotU (Int.negSucc 130) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q8934 := Oom.fuse_both _ _ _ _ _ _ q8583 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
   have q8937 := Oom.fuse_both _ _ _ _ _ _ q8574 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
   have q8941 := fun (q8896 : Oom.Miss false q8479 → Oom.Miss true q8556 → Oom.Miss true q8515 → Oom.Miss true q8558 → Oom.Miss true q8516 → Oom.Miss true q8554 → Oom.Miss true q188 → False)
     (q8897 : Oom.Miss false q8479 → Oom.Miss true q8556 → Oom.Miss true q8515 → Oom.Miss true q8898 → Oom.Miss true q132 → Oom.Miss true q8482 → Oom.Miss true q8899 → Oom.Miss true q8900 → Oom.Miss true q8901 → Oom.Miss true (Oom.dot
     (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q35 → False) (q8902 : Oom.Miss false q8479) (q8903 : Oom.Miss true q8556) (q8904 : Oom.Miss true q8515) (q8905 : Oom.Miss true q8558)
     (q8906 : Oom.Miss true q8516) (q8907 : Oom.Miss true q8482) (q8908 : Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q8909 : Oom.Miss true q35) => have q8911 := (Oom.weaken true true
     (Int.negSucc 60) (Int.negSucc 59) q8363 rfl q8907 :); have q8912 := (fun (q8910 : Oom.Miss true q188) => q8896 q8902 q8903 q8904 q8905 q8906 q8911 q8910 :); have q8919 := (Oom.weaken true true (Int.negSucc 119)
     (Int.negSucc 59) q8363 rfl q8907 :); have q8928 := (Oom.weaken true false (Int.negSucc 129) (Int.negSucc 0) q37 rfl q8902 :); have q8935 := (Oom.weaken true false (Int.negSucc 59) (Int.negSucc 0) q37 rfl q8902 :); have q8940 := (fun
     (q8913 : Oom.Holds true q188) => have q8915 := (Oom.fuse_pos _ _ _ _ _ _ q8914 rfl rfl rfl true _ q8907 q8913 :); have q8918 := (Oom.fuse_pos _ _ _ _ _ _ q8917 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q8913 :);
     have q8923 := (Oom.fuse_pos _ _ _ _ _ _ q8922 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q8919 q8913 :); have q8929 := (Oom.fuse_pos _ _ _ _ _ _ q8927 rfl rfl rfl true _ q8928 q8913 :);
     have q8933 := (Oom.fuse_pos _ _ _ _ _ _ q8932 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q8913 :); have q8936 := (Oom.fuse_pos _ _ _ _ _ _ q8934 rfl rfl rfl true _ q8935 q8913 :);
     have q8938 := (Oom.fuse_pos _ _ _ _ _ _ q8937 rfl rfl rfl true _ q8935 q8913 :); (q8897 q8902 q8936 q8915 q8938 q8918 q8907 q8923 q8929 q8933 q8908 q8909 :) :); (Oom.pivot _ _ q8912 q8940 :)
   have q8968 := fun (q8942 : Oom.Miss false q8479 → Oom.Miss true q8556 → Oom.Miss true q8515 → Oom.Miss true q8558 → Oom.Miss true q8591 → Oom.Miss true q8516 → Oom.Miss true q8554 → Oom.Miss true q8593 → False)
     (q8943 : Oom.Miss false q142 → Oom.Miss false q242 → Oom.Miss true q252 → Oom.Miss true q250 → Oom.Miss true q254 → Oom.Miss true q256 → False) (q8944 : Oom.Miss false q8479) (q8945 : Oom.Miss true q8556) (q8946 : Oom.Miss true q8515)
     (q8947 : Oom.Miss true q8558) (q8948 : Oom.Miss true q8516) (q8949 : Oom.Miss true q8554) (q8950 : Oom.Miss true q188) => have q8954 := (fun (q8951 : Oom.Miss true q8591) =>
     have q8952 := (Oom.fuse_neg _ _ _ _ _ _ q8606 rfl rfl rfl true _ q8950 q8951 :); (q8942 q8944 q8945 q8946 q8947 q8951 q8948 q8949 q8952 :) :); have q8956 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0) q107 rfl q8950 :);
     have q8957 := (Oom.weaken true true (Int.negSucc 60) (Int.negSucc 59) q8476 rfl q8945 :); have q8959 := (Oom.weaken true false (Int.negSucc 136) (Int.negSucc 0) q37 rfl q8944 :); have q8961 := (Oom.weaken true true (Int.negSucc 119)
     (Int.negSucc 59) q8514 rfl q8946 :); have q8963 := (Oom.weaken true true (Int.negSucc 130) (Int.negSucc 70) q104 rfl q8948 :); have q8965 := (Oom.weaken true true (Int.negSucc 120) (Int.negSucc 60) q8363 rfl q8949 :);
     have q8967 := (fun (q8955 : Oom.Holds true q8591) => have q8958 := (Oom.fuse_pos _ _ _ _ _ _ q8615 rfl rfl rfl false _ q8957 q8955 :); have q8960 := (Oom.fuse_pos _ _ _ _ _ _ q8635 rfl rfl rfl true _ q8959 q8955 :);
     have q8962 := (Oom.fuse_pos _ _ _ _ _ _ q8620 rfl rfl rfl true _ q8961 q8955 :); have q8964 := (Oom.fuse_pos _ _ _ _ _ _ q8626 rfl rfl rfl true _ q8963 q8955 :);
     have q8966 := (Oom.fuse_pos _ _ _ _ _ _ q8631 rfl rfl rfl true _ q8965 q8955 :); (q8943 q8956 q8958 q8960 q8962 q8964 q8966 :) :); (Oom.pivot _ _ q8954 q8967 :)
   have q8982 := Oom.fuse_both _ _ _ _ _ _ q1270 q103 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q8983 := Oom.fuse_cancel _ _ _ _ _ _ q8982 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8984 := Oom.fuse_both _ _ _ _ _ _ q8983 Oom.dotU (Int.negSucc 62) (Int.ofNat 0) (Int.negSucc 62) rfl
   have q8986 := Oom.fuse_right _ _ _ _ _ _ q1270 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8987 := Oom.fuse_cancel _ _ _ _ _ _ q8986 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q8988 := Oom.fuse_both _ _ _ _ _ _ q8987 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
   have q8993 := fun (q8969 : Oom.Miss false q317 → False)
     (q8970 : Oom.Miss false q8479 → Oom.Miss true q8641 → Oom.Miss true q8515 → Oom.Miss true q8643 → Oom.Miss true q8591 → Oom.Miss true q8516 → Oom.Miss true q8554 → Oom.Miss true q8645 → Oom.Miss true q8593 → False)
     (q8971 : Oom.Miss false q8479) (q8972 : Oom.Miss true q8556) (q8973 : Oom.Miss true q8515) (q8974 : Oom.Miss true q8558) (q8975 : Oom.Miss true q8591) (q8976 : Oom.Miss true q8516) (q8977 : Oom.Miss true q8554)
     (q8978 : Oom.Miss true q8593) => have q8981 := (Oom.weaken true true (Int.negSucc 64) (Int.negSucc 59) q8476 rfl q8972 :); have q8991 := (fun (q8980 : Oom.Holds false q317) =>
     have q8985 := (Oom.fuse_pos _ _ _ _ _ _ q8984 rfl rfl rfl true _ q8974 q8980 :); have q8989 := (Oom.fuse_pos _ _ _ _ _ _ q8988 rfl rfl rfl true _ q8972 q8980 :); (q8970 q8971 q8981 q8973 q8985 q8975 q8976 q8977 q8989 q8978 :) :);
     (Oom.pivot _ _ (fun (q8979 : Oom.Miss false q317) => q8969 q8979) q8991 :)
   have q9016 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.negSucc 71) (Int.ofNat 0) (Int.negSucc 71) rfl
   have q9029 := fun (q8995 : Oom.Miss false q8479 → Oom.Miss true q8556 → Oom.Miss true q8515 → Oom.Miss true q8898 → Oom.Miss true q132 → Oom.Miss true q8554 → Oom.Miss true q188 → Oom.Miss true q8899 → Oom.Miss true q8900 → Oom.Miss true q8901 → False)
     (q8996 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss false q8479 → Oom.Miss true q8556 → Oom.Miss true q8515 → Oom.Miss true q8898 → Oom.Miss true q5040 → Oom.Miss true q8554 → Oom.Miss true q134 → Oom.Miss true q5963 → Oom.Miss true q8899 → Oom.Miss true q8900 → Oom.Miss true q8901 → False)
     (q8997 : Oom.Miss false q8479) (q8998 : Oom.Miss true q8556) (q8999 : Oom.Miss true q8515) (q9000 : Oom.Miss true q8898) (q9001 : Oom.Miss true q132) (q9002 : Oom.Miss true q8482) (q9003 : Oom.Miss true q8899)
     (q9004 : Oom.Miss true q8900) (q9005 : Oom.Miss true q8901) (q9006 : Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q9007 : Oom.Miss true q35) => have q9009 := (Oom.weaken true true
     (Int.negSucc 60) (Int.negSucc 59) q8363 rfl q9002 :); have q9011 := (fun (q9008 : Oom.Miss true q188) => q8995 q8997 q8998 q8999 q9000 q9001 q9009 q9008 q9003 q9004 q9005 :); have q9013 := (Oom.weaken true true (Int.negSucc 60)
     (Int.negSucc 59) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q9006 :); have q9019 := (Oom.weaken true false (Int.negSucc 59) (Int.negSucc 0) q37 rfl q8997 :); have q9023 := (Oom.weaken true true (Int.negSucc 119)
     (Int.negSucc 59) q8363 rfl q9002 :); have q9025 := (Oom.weaken true false (Int.negSucc 129) (Int.negSucc 0) q37 rfl q8997 :); have q9028 := (fun (q9012 : Oom.Holds true q188) =>
     have q9014 := (Oom.fuse_pos _ _ _ _ _ _ q8914 rfl rfl rfl true _ q9002 q9012 :); have q9015 := (Oom.fuse_pos _ _ _ _ _ _ q5055 rfl rfl rfl true _ Oom.miss_zero q9012 :);
     have q9017 := (Oom.fuse_pos _ _ _ _ _ _ q9016 rfl rfl rfl true _ q9007 q9012 :); have q9018 := (Oom.fuse_pos _ _ _ _ _ _ q8932 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q9012 :);
     have q9020 := (Oom.fuse_pos _ _ _ _ _ _ q8934 rfl rfl rfl true _ q9019 q9012 :); have q9021 := (Oom.fuse_pos _ _ _ _ _ _ q8937 rfl rfl rfl true _ q9019 q9012 :);
     have q9022 := (Oom.fuse_pos _ _ _ _ _ _ q5060 rfl rfl rfl true _ q9006 q9012 :); have q9024 := (Oom.fuse_pos _ _ _ _ _ _ q8922 rfl rfl rfl true _ q9023 q9012 :);
     have q9026 := (Oom.fuse_pos _ _ _ _ _ _ q8927 rfl rfl rfl true _ q9025 q9012 :); (q8996 q9013 q8997 q9020 q9014 q9021 q9015 q9009 q9022 q9017 q9024 q9026 q9018 :) :); (Oom.pivot _ _ q9011 q9028 :)
   have q9051 := Oom.fuse_both _ _ _ _ _ _ q8493 q103 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q9052 := Oom.fuse_cancel _ _ _ _ _ _ q9051 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9053 := Oom.fuse_both _ _ _ _ _ _ q9052 Oom.dotU (Int.ofNat 0) (Int.negSucc 59) (Int.negSucc 59) rfl
   have q9055 := Oom.fuse_both _ _ _ _ _ _ q8617 q103 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q9056 := Oom.fuse_cancel _ _ _ _ _ _ q9055 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9057 := Oom.fuse_both _ _ _ _ _ _ q9056 Oom.dotU (Int.negSucc 59) (Int.negSucc 59) (Int.negSucc 119) (@Eq.refl ℤ (Int.negSucc 119))
   have q9059 := Oom.fuse_both _ _ _ _ _ _ q8493 q103 (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 3) rfl
   have q9060 := Oom.fuse_cancel _ _ _ _ _ _ q9059 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9061 := Oom.fuse_both _ _ _ _ _ _ q9060 Oom.dotU (Int.negSucc 69) (Int.negSucc 59) (Int.negSucc 129) (@Eq.refl ℤ (Int.negSucc 129))
   have q9063 := Oom.fuse_both _ _ _ _ _ _ q8623 q103 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q9064 := Oom.fuse_cancel _ _ _ _ _ _ q9063 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9065 := Oom.fuse_both _ _ _ _ _ _ q9064 Oom.dotU (Int.negSucc 70) (Int.negSucc 59) (Int.negSucc 130) rfl
   have q9067 := Oom.fuse_both _ _ _ _ _ _ q8619 Oom.dotU (Int.negSucc 60) (Int.negSucc 59) (Int.negSucc 120) rfl
   have q9071 := fun (q9030 : Oom.Miss false q8479 → Oom.Miss true q8556 → Oom.Miss true q8515 → Oom.Miss true q8558 → Oom.Miss true q8591 → Oom.Miss true q8516 → Oom.Miss true q8554 → Oom.Miss true q8593 → False)
     (q9031 : Oom.Miss false q242 → Oom.Miss true q5071 → Oom.Miss true q246 → Oom.Miss true (Oom.dot (Int.negSucc 69) Oom.dotU (Oom.dot (Int.negSucc 0) q235 q135)) → Oom.Miss true q132 → Oom.Miss true q248 → Oom.Miss true q2554 → False)
     (q9032 : Oom.Miss false q8479) (q9033 : Oom.Miss true q8556) (q9034 : Oom.Miss true q8515) (q9035 : Oom.Miss true q8898) (q9036 : Oom.Miss true q132) (q9037 : Oom.Miss true q8554) (q9038 : Oom.Miss true q188)
     (q9039 : Oom.Miss true q8899) (q9040 : Oom.Miss true q8900) (q9041 : Oom.Miss true q8901) => have q9043 := (Oom.weaken true true (Int.negSucc 62) (Int.negSucc 59) q8557 rfl q9035 :); have q9044 := (Oom.weaken true true (Int.negSucc 70)
     (Int.negSucc 59) q104 rfl q9036 :); have q9047 := (fun (q9042 : Oom.Miss true q8591) => have q9045 := (Oom.fuse_neg _ _ _ _ _ _ q8606 rfl rfl rfl true _ q9038 q9042 :); (q9030 q9032 q9033 q9034 q9043 q9042 q9044 q9037 q9045 :) :);
     have q9049 := (Oom.weaken true true (Int.negSucc 60) (Int.negSucc 59) q8476 rfl q9033 :); have q9068 := (Oom.weaken true true (Int.negSucc 120) (Int.negSucc 59) q8514 rfl q9034 :); have q9070 := (fun (q9048 : Oom.Holds true q8591) =>
     have q9050 := (Oom.fuse_pos _ _ _ _ _ _ q8615 rfl rfl rfl false _ q9049 q9048 :); have q9054 := (Oom.fuse_pos _ _ _ _ _ _ q9053 rfl rfl rfl true _ q9035 q9048 :); have q9058 := (Oom.fuse_pos _ _ _ _ _ _ q9057 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q9039 q9048 :); have q9062 := (Oom.fuse_pos _ _ _ _ _ _ q9061 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q9040 q9048 :);
     have q9066 := (Oom.fuse_pos _ _ _ _ _ _ q9065 rfl rfl rfl true _ q9041 q9048 :); have q9069 := (Oom.fuse_pos _ _ _ _ _ _ q9067 rfl rfl rfl true _ q9068 q9048 :); (q9031 q9050 q9054 q9058 q9062 q9036 q9066 q9069 :) :);
     (Oom.pivot _ _ q9047 q9070 :)
   have q9093 := fun (q9072 : Oom.Miss false q5040 → Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False)
     (q9073 : Oom.Miss false q8479 → Oom.Miss true q8556 → Oom.Miss true q8515 → Oom.Miss true q8898 → Oom.Miss true q5040 → Oom.Miss true q8554 → Oom.Miss true q188 → Oom.Miss true q134 → Oom.Miss true q5963 → Oom.Miss true (Oom.dot
     (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q8899 → Oom.Miss true q8900 → Oom.Miss true q8901 → False) (q9074 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) (q9075 : Oom.Miss false q8479) (q9076 : Oom.Miss true q8556) (q9077 : Oom.Miss true q8515) (q9078 : Oom.Miss true q8898) (q9079 : Oom.Miss true q5040) (q9080 : Oom.Miss true q8554) (q9081 : Oom.Miss true q134)
     (q9082 : Oom.Miss true q5963) (q9083 : Oom.Miss true q8899) (q9084 : Oom.Miss true q8900) (q9085 : Oom.Miss true q8901) => have q9087 := (Oom.weaken true true (Int.negSucc 62) (Int.negSucc 60) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ) rfl q9074 :); have q9088 := (fun (q9086 : Oom.Miss false q5040) => q9072 q9086 q9087 :); have q9092 := (fun (q9089 : Oom.Holds false q5040) =>
     have q9090 := (Oom.fuse_pos _ _ _ _ _ _ q5143 rfl rfl rfl true _ Oom.miss_zero q9089 :); (q9073 q9075 q9076 q9077 q9078 q9079 q9080 q9090 q9081 q9082 q9074 q9083 q9084 q9085 :) :); (Oom.pivot _ _ q9088 q9092 :)
   have q9124 := fun (q9094 : Oom.Miss false q8479 → Oom.Miss true q8556 → Oom.Miss true q8515 → Oom.Miss true q8898 → Oom.Miss true q8591 → Oom.Miss true q5040 → Oom.Miss true q8554 → Oom.Miss true q8593 → Oom.Miss true q134 → Oom.Miss true q5963 → Oom.Miss true
     (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q9095 : Oom.Miss false q242 → Oom.Miss true q5071 → Oom.Miss true q246 → Oom.Miss true (Oom.dot (Int.negSucc 69) Oom.dotU (Oom.dot
     (Int.negSucc 0) q235 q135)) → Oom.Miss true q132 → Oom.Miss true q248 → Oom.Miss true q2554 → False) (q9096 : Oom.Miss false q8479) (q9097 : Oom.Miss true q8556) (q9098 : Oom.Miss true q8515) (q9099 : Oom.Miss true q8898)
     (q9100 : Oom.Miss true q5040) (q9101 : Oom.Miss true q8554) (q9102 : Oom.Miss true q188) (q9103 : Oom.Miss true q134) (q9104 : Oom.Miss true q5963) (q9105 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) (q9106 : Oom.Miss true q8899) (q9107 : Oom.Miss true q8900) (q9108 : Oom.Miss true q8901) => have q9112 := (fun (q9109 : Oom.Miss true q8591) =>
     have q9110 := (Oom.fuse_neg _ _ _ _ _ _ q8606 rfl rfl rfl true _ q9102 q9109 :); (q9094 q9096 q9097 q9098 q9099 q9109 q9100 q9101 q9110 q9103 q9104 q9105 :) :); have q9114 := (Oom.weaken true true (Int.negSucc 60)
     (Int.negSucc 59) q8476 rfl q9097 :); have q9118 := (Oom.weaken true true (Int.negSucc 59) (Int.ofNat 0) q104 rfl q9100 :); have q9121 := (Oom.weaken true true (Int.negSucc 120) (Int.negSucc 59) q8514 rfl q9098 :); have q9123 := (fun
     (q9113 : Oom.Holds true q8591) => have q9115 := (Oom.fuse_pos _ _ _ _ _ _ q8615 rfl rfl rfl false _ q9114 q9113 :); have q9116 := (Oom.fuse_pos _ _ _ _ _ _ q9053 rfl rfl rfl true _ q9099 q9113 :);
     have q9117 := (Oom.fuse_pos _ _ _ _ _ _ q9057 rfl rfl rfl true _ q9106 q9113 :); have q9119 := (Oom.fuse_pos _ _ _ _ _ _ q9065 rfl rfl rfl true _ q9108 q9113 :);
     have q9120 := (Oom.fuse_pos _ _ _ _ _ _ q9061 rfl rfl rfl true _ q9107 q9113 :); have q9122 := (Oom.fuse_pos _ _ _ _ _ _ q9067 rfl rfl rfl true _ q9121 q9113 :); (q9095 q9115 q9116 q9117 q9120 q9118 q9119 q9122 :) :);
     (Oom.pivot _ _ q9112 q9123 :)
   have q9150 := Oom.fuse_cancel _ _ _ _ _ _ q8982 q235 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q9151 := Oom.fuse_both _ _ _ _ _ _ q9150 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
   have q9155 := fun (q9125 : Oom.Miss false q8479 → Oom.Miss true q5071 → Oom.Miss true q8641 → Oom.Miss true q8515 → Oom.Miss true (Oom.dot
     (Int.negSucc 69) Oom.dotU q8557) → Oom.Miss true q8591 → Oom.Miss true q8516 → Oom.Miss true q8554 → Oom.Miss true q8593 → False)
     (q9126 : Oom.Miss true q319 → Oom.Miss true q134 → Oom.Miss true q237 → Oom.Miss true q5963 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q5901 → Oom.Miss false q8479 → Oom.Miss true q8556 → Oom.Miss true q8515 → Oom.Miss true q8558 → Oom.Miss true q8591 → Oom.Miss true q8554 → False) (q9127 : Oom.Miss false q8479)
     (q9128 : Oom.Miss true q8556) (q9129 : Oom.Miss true q8515) (q9130 : Oom.Miss true q8898) (q9131 : Oom.Miss true q8591) (q9132 : Oom.Miss true q5040) (q9133 : Oom.Miss true q8554) (q9134 : Oom.Miss true q8593)
     (q9135 : Oom.Miss true q134) (q9136 : Oom.Miss true q5963) (q9137 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q9139 := (Oom.weaken true true (Int.negSucc 64)
     (Int.negSucc 59) q8476 rfl q9128 :); have q9140 := (Oom.weaken true true (Int.negSucc 69) (Int.negSucc 59) q8557 rfl q9130 :); have q9141 := (Oom.weaken true true (Int.negSucc 70) (Int.ofNat 0) q104 rfl q9132 :); have q9143 := (fun
     (q9138 : Oom.Miss true q5071) => q9125 q9127 q9138 q9139 q9129 q9140 q9131 q9141 q9133 q9134 :); have q9145 := (Oom.weaken true true (Int.negSucc 64) (Int.ofNat 0) q104 rfl q9132 :); have q9146 := (Oom.weaken true true (Int.negSucc 29)
     (Int.ofNat 0) q104 rfl q9132 :); have q9149 := (Oom.weaken true true (Int.negSucc 62) (Int.negSucc 59) q8557 rfl q9130 :); have q9154 := (fun (q9144 : Oom.Holds true q5071) =>
     have q9147 := (Oom.fuse_pos _ _ _ _ _ _ q5915 rfl rfl rfl true _ q9146 q9144 :); have q9148 := (Oom.fuse_pos _ _ _ _ _ _ q5919 rfl rfl rfl true _ q9132 q9144 :);
     have q9152 := (Oom.fuse_pos _ _ _ _ _ _ q9151 rfl rfl rfl true _ q9130 q9144 :); (q9126 q9145 q9135 q9147 q9136 q9137 q9148 q9127 q9128 q9129 q9149 q9152 q9133 :) :); (Oom.pivot _ _ q9143 q9154 :)
   have q9173 := fun (q9156 : Oom.Miss false q317 → False) (q9157 : Oom.Miss false q8479 → Oom.Miss true q348 → Oom.Miss true q8641 → Oom.Miss true q8515 → Oom.Miss true (Oom.dot
     (Int.negSucc 69) Oom.dotU q8642) → Oom.Miss true q8591 → Oom.Miss true q8516 → Oom.Miss true q8554 → Oom.Miss true q8593 → False) (q9158 : Oom.Miss false q8479) (q9159 : Oom.Miss true q5071) (q9160 : Oom.Miss true q8641)
     (q9161 : Oom.Miss true q8515) (q9162 : Oom.Miss true (Oom.dot (Int.negSucc 69) Oom.dotU q8557)) (q9163 : Oom.Miss true q8591) (q9164 : Oom.Miss true q8516) (q9165 : Oom.Miss true q8554) (q9166 : Oom.Miss true q8593) =>
     have q9171 := (fun (q9168 : Oom.Holds false q317) => have q9169 := (Oom.fuse_pos _ _ _ _ _ _ q5117 rfl rfl rfl true _ q9159 q9168 :); (q9157 q9158 q9169 q9160 q9161 (@Oom.fuse_pos _ _ _ _ q317 _
     (@Oom.fuse_both _ _ _ q8642 q316 q8557 q8983 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 69))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q9162 q9168) q9163 q9164 q9165 q9166 :) :);
     (Oom.pivot _ _ (fun (q9167 : Oom.Miss false q317) => q9156 q9167) q9171 :)
   have q9197 := fun (q9175 : Oom.Miss false q317 → False) (q9176 : Oom.Miss true q319 → Oom.Miss true q134 → Oom.Miss true q237 → Oom.Miss true q5963 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q5901 → Oom.Miss false q8479 → Oom.Miss true q8641 → Oom.Miss true q8515 → Oom.Miss true q8643 → Oom.Miss true q8591 → Oom.Miss true q8554 → Oom.Miss true q8645 → False) (q9177 : Oom.Miss true q319)
     (q9178 : Oom.Miss true q134) (q9179 : Oom.Miss true q237) (q9180 : Oom.Miss true q5963) (q9181 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q9182 : Oom.Miss true q5901)
     (q9183 : Oom.Miss false q8479) (q9184 : Oom.Miss true q8556) (q9185 : Oom.Miss true q8515) (q9186 : Oom.Miss true q8558) (q9187 : Oom.Miss true q8591) (q9188 : Oom.Miss true q8554) => have q9191 := (Oom.weaken true true
     (Int.negSucc 64) (Int.negSucc 59) q8476 rfl q9184 :); have q9195 := (fun (q9190 : Oom.Holds false q317) => have q9192 := (Oom.fuse_pos _ _ _ _ _ _ q8984 rfl rfl rfl true _ q9186 q9190 :);
     have q9193 := (Oom.fuse_pos _ _ _ _ _ _ q8988 rfl rfl rfl true _ q9184 q9190 :); (q9176 q9177 q9178 q9179 q9180 q9181 q9182 q9183 q9191 q9185 q9192 q9187 q9188 q9193 :) :);
     (Oom.pivot _ _ (fun (q9189 : Oom.Miss false q317) => q9175 q9189) q9195 :)
   have q9221 := fun (q9198 : Oom.Miss false q5168 → Oom.Miss true q319 → Oom.Miss true q134 → Oom.Miss true q237 → Oom.Miss true q5963 → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU q238) → False)
     (q9199 : Oom.Miss false q8479 → Oom.Miss true q345 → Oom.Miss true q8641 → Oom.Miss true q8515 → Oom.Miss true q8643 → Oom.Miss true q8591 → Oom.Miss true q8516 → Oom.Miss true q8554 → Oom.Miss true q8645 → False)
     (q9200 : Oom.Miss true q319) (q9201 : Oom.Miss true q134) (q9202 : Oom.Miss true q237) (q9203 : Oom.Miss true q5963) (q9204 : Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q9205 : Oom.Miss true q5901) (q9206 : Oom.Miss false q8479) (q9207 : Oom.Miss true q8641) (q9208 : Oom.Miss true q8515) (q9209 : Oom.Miss true q8643) (q9210 : Oom.Miss true q8591) (q9211 : Oom.Miss true q8554)
     (q9212 : Oom.Miss true q8645) => have q9214 := (Oom.weaken true true (Int.negSucc 60) (Int.ofNat 0) q238 rfl q9205 :); have q9215 := (fun (q9213 : Oom.Miss false q5168) => q9198 q9213 q9200 q9201 q9202 q9203 q9204 q9214 :);
     have q9218 := (Oom.weaken true true (Int.negSucc 70) (Int.negSucc 64) q104 rfl q9200 :); have q9220 := (fun (q9216 : Oom.Holds false q5168) => have q9217 := (Oom.fuse_pos _ _ _ _ _ _ q5979 rfl rfl rfl true _ q9205 q9216 :);
     (q9199 q9206 q9217 q9207 q9208 q9209 q9210 q9218 q9211 q9212 :) :); (Oom.pivot _ _ q9215 q9220 :)
   let q9230 := Oom.dot (Int.ofNat 1) q235 q8480
   let q9231 := Oom.dot (Int.negSucc 59) Oom.dotU q9230
   have q9241 := Oom.fuse_left _ _ _ _ _ _ q8603 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9242 := Oom.fuse_cancel _ _ _ _ _ _ q9241 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q9243 := Oom.fuse_both _ _ _ _ _ _ q9242 Oom.dotU (Int.negSucc 59) (Int.negSucc 59) (Int.ofNat 0) rfl
   have q9248 := Oom.fuse_left _ _ _ _ _ _ q8493 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9249 := Oom.fuse_cancel _ _ _ _ _ _ q9248 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9250 := Oom.fuse_both _ _ _ _ _ _ q9249 Oom.dotU (Int.negSucc 76) (Int.negSucc 59) (Int.negSucc 136) rfl
   have q9253 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 131)
   have q9254 := Oom.fuse_cancel _ _ _ _ _ _ q9253 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q9255 := Oom.fuse_cancel _ _ _ _ _ _ q9254 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9256 := Oom.fuse_both _ _ _ _ _ _ q9255 Oom.dotU (Int.negSucc 70) (Int.negSucc 59) (Int.negSucc 0) rfl
   have q9258 := Oom.fuse_left _ _ _ _ _ _ q8617 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9259 := Oom.fuse_cancel _ _ _ _ _ _ q9258 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9260 := Oom.fuse_both _ _ _ _ _ _ q9259 Oom.dotU (Int.negSucc 60) (Int.negSucc 59) (Int.negSucc 120) rfl
   have q9263 := Oom.fuse_cancel _ _ _ _ _ _ q8493 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9264 := Oom.fuse_both _ _ _ _ _ _ q9263 Oom.dotU (Int.negSucc 0) (Int.negSucc 59) (Int.negSucc 60) rfl
   have q9267 := Oom.fuse_cancel _ _ _ _ _ _ q8617 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9268 := Oom.fuse_both _ _ _ _ _ _ q9267 Oom.dotU (Int.negSucc 59) (Int.negSucc 59) (Int.negSucc 119) rfl
   have q9272 := fun (q9229 : Oom.Miss false q142 → Oom.Miss false q8479 → Oom.Miss true q8481 → Oom.Miss true q8482 → Oom.Miss true q8477 → Oom.Miss true q8593 → Oom.Miss true q8484 → Oom.Miss true q9231 → False)
     (q9232 : Oom.Miss false q142 → Oom.Miss false q242 → Oom.Miss true q252 → Oom.Miss true q250 → Oom.Miss true q254 → Oom.Miss true q256 → False) (q9233 : Oom.Miss true q188) (q9234 : Oom.Miss false q8479) (q9235 : Oom.Miss true q8481)
     (q9236 : Oom.Miss true q8482) (q9237 : Oom.Miss true q8477) (q9238 : Oom.Miss true q8484) => have q9240 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0) q107 rfl q9233 :); have q9246 := (fun (q9239 : Oom.Miss true q8593) =>
     have q9244 := (Oom.fuse_neg _ _ _ _ _ _ q9243 rfl rfl rfl true _ q9233 q9239 :); (q9229 q9240 q9234 q9235 q9236 q9237 q9239 q9238 q9244 :) :); have q9251 := (Oom.weaken true true (Int.negSucc 136) (Int.negSucc 76) q8480 rfl q9235 :);
     have q9261 := (Oom.weaken true true (Int.negSucc 120) (Int.negSucc 60) q8483 rfl q9238 :); have q9265 := (Oom.weaken true false (Int.negSucc 60) (Int.negSucc 0) q37 rfl q9234 :); have q9269 := (Oom.weaken true true (Int.negSucc 119)
     (Int.negSucc 59) q8363 rfl q9236 :); have q9271 := (fun (q9247 : Oom.Holds true q8593) => have q9252 := (Oom.fuse_pos _ _ _ _ _ _ q9250 rfl rfl rfl true _ q9251 q9247 :); have q9257 := (Oom.fuse_pos _ _ _ _ _ _ q9256 rfl rfl rfl true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q9247 :); have q9262 := (Oom.fuse_pos _ _ _ _ _ _ q9260 rfl rfl rfl true _ q9261 q9247 :); have q9266 := (Oom.fuse_pos _ _ _ _ _ _ q9264 rfl rfl rfl false _ q9265 q9247 :);
     have q9270 := (Oom.fuse_pos _ _ _ _ _ _ q9268 rfl rfl rfl true _ q9269 q9247 :); (q9232 q9240 q9266 q9252 q9270 q9257 q9262 :) :); (Oom.pivot _ _ q9246 q9271 :)
   let q9275 := Oom.dot (Int.negSucc 62) Oom.dotU q8644
   let q9276 := Oom.dot (Int.ofNat 1) q315 q8480
   let q9277 := Oom.dot (Int.negSucc 59) Oom.dotU q9276
   have q9288 := Oom.fuse_both _ _ _ _ _ _ q8987 Oom.dotU (Int.negSucc 62) (Int.ofNat 0) (Int.negSucc 62) rfl
   have q9290 := Oom.fuse_cancel _ _ _ _ _ _ q8547 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q9291 := Oom.fuse_both _ _ _ _ _ _ q9290 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
   have q9297 := fun (q9273 : Oom.Miss false q317 → False)
     (q9274 : Oom.Miss false q142 → Oom.Miss false q8479 → Oom.Miss true q8481 → Oom.Miss true q8482 → Oom.Miss true q9275 → Oom.Miss true q8593 → Oom.Miss true q8484 → Oom.Miss true q9277 → Oom.Miss true q9231 → False)
     (q9278 : Oom.Miss false q142) (q9279 : Oom.Miss false q8479) (q9280 : Oom.Miss true q8481) (q9281 : Oom.Miss true q8482) (q9282 : Oom.Miss true q8477) (q9283 : Oom.Miss true q8593) (q9284 : Oom.Miss true q8484)
     (q9285 : Oom.Miss true q9231) => have q9292 := (Oom.weaken true false (Int.negSucc 59) (Int.negSucc 0) q37 rfl q9279 :); have q9295 := (fun (q9287 : Oom.Holds false q317) =>
     have q9289 := (Oom.fuse_pos _ _ _ _ _ _ q9288 rfl rfl rfl true _ q9282 q9287 :); have q9293 := (Oom.fuse_pos _ _ _ _ _ _ q9291 rfl rfl rfl true _ q9292 q9287 :); (q9274 q9278 q9279 q9280 q9281 q9289 q9283 q9284 q9293 q9285 :) :);
     (Oom.pivot _ _ (fun (q9286 : Oom.Miss false q317) => q9273 q9286) q9295 :)
   have q9314 := Oom.fuse_right _ _ _ _ _ _ q1270 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q9315 := Oom.fuse_cancel _ _ _ _ _ _ q9314 q315 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q9316 := Oom.fuse_both _ _ _ _ _ _ q9315 Oom.dotU (Int.negSucc 69) (Int.ofNat 0) (Int.negSucc 69) rfl
   have q9321 := fun (q9298 : Oom.Miss false q142 → Oom.Miss false q8479 → Oom.Miss true q345 → Oom.Miss true q8481 → Oom.Miss true q8482 → Oom.Miss true q9275 → Oom.Miss true q8593 → Oom.Miss true q8484 → Oom.Miss true q9277 → False)
     (q9299 : Oom.Miss false q142 → Oom.Miss false q8479 → Oom.Miss true q348 → Oom.Miss true q8481 → Oom.Miss true q8482 → Oom.Miss true (Oom.dot
     (Int.negSucc 69) Oom.dotU q8644) → Oom.Miss true q8593 → Oom.Miss true q8484 → Oom.Miss true q9231 → False) (q9300 : Oom.Miss false q142) (q9301 : Oom.Miss false q8479) (q9302 : Oom.Miss true q8481) (q9303 : Oom.Miss true q8482)
     (q9304 : Oom.Miss true q9275) (q9305 : Oom.Miss true q8593) (q9306 : Oom.Miss true q8484) (q9307 : Oom.Miss true q9277) (q9308 : Oom.Miss true q9231) => have q9311 := (fun (q9309 : Oom.Miss true q345) =>
     q9298 q9300 q9301 q9309 q9302 q9303 q9304 q9305 q9306 q9307 :); have q9317 := (Oom.weaken true true (Int.negSucc 69) (Int.negSucc 59) q8592 rfl q9305 :); have q9320 := (fun (q9312 : Oom.Holds true q345) =>
     have q9313 := (Oom.fuse_pos _ _ _ _ _ _ q363 rfl rfl rfl true _ Oom.miss_zero q9312 :); have q9318 := (Oom.fuse_pos _ _ _ _ _ _ q9316 rfl rfl rfl true _ q9317 q9312 :);
     (q9299 q9300 q9301 q9313 q9302 q9303 q9318 q9305 q9306 q9308 :) :); (Oom.pivot _ _ q9311 q9320 :)
   let q9324 := Oom.dot (Int.negSucc 0) Oom.dotU q4429
   let q9325 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q8480)
   let q9326 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q37
   let q9327 := Oom.dot (Int.ofNat 15) Oom.dotU q9326
   let q9328 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q8363
   let q9329 := Oom.dot (Int.ofNat 20) Oom.dotU q9328
   let q9330 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q8644
   let q9331 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q8592
   let q9332 := Oom.dot (Int.ofNat 20) Oom.dotU q9331
   let q9333 := Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q8483)
   have q9346 := Oom.fuse_left _ _ _ _ _ _ q1270 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9347 := Oom.fuse_cancel _ _ _ _ _ _ q9346 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9348 := Oom.fuse_both _ _ _ _ _ _ q9347 Oom.dotU (Int.ofNat 3) (Int.negSucc 79) (Int.negSucc 76) rfl
   have q9350 := Oom.fuse_left _ _ _ _ _ _ q8542 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9351 := Oom.fuse_cancel _ _ _ _ _ _ q9350 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9352 := Oom.fuse_both _ _ _ _ _ _ q9351 Oom.dotU (Int.ofNat 19) (Int.negSucc 79) (Int.negSucc 60) rfl
   have q9354 := Oom.fuse_left _ _ _ _ _ _ q9346 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q9355 := Oom.fuse_cancel _ _ _ _ _ _ q9354 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9356 := Oom.fuse_both _ _ _ _ _ _ q9355 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q9358 := Oom.fuse_cancel _ _ _ _ _ _ q8537 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9359 := Oom.fuse_both _ _ _ _ _ _ q9358 Oom.dotU (Int.ofNat 9) (Int.negSucc 79) (Int.negSucc 0) rfl
   have q9362 := Oom.fuse_both _ _ _ _ _ _ q4474 Oom.dotU (Int.negSucc 0) (Int.negSucc 79) (Int.negSucc 80) rfl
   have q9365 := Oom.fuse_cancel _ _ _ _ _ _ q1270 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9366 := Oom.fuse_both _ _ _ _ _ _ q9365 Oom.dotU (Int.ofNat 15) (Int.negSucc 79) (Int.negSucc 64) rfl
   have q9368 := Oom.fuse_cancel _ _ _ _ _ _ q8542 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9369 := Oom.fuse_both _ _ _ _ _ _ q9368 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q9371 := Oom.fuse_cancel _ _ _ _ _ _ q8757 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9372 := Oom.fuse_both _ _ _ _ _ _ q9371 Oom.dotU (Int.ofNat 17) (Int.negSucc 79) (Int.negSucc 62) rfl
   have q9374 := Oom.fuse_cancel _ _ _ _ _ _ q8851 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9375 := Oom.fuse_both _ _ _ _ _ _ q9374 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q9379 := fun (q9322 : (Oom.Miss false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → False :)) (q9323 : (Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q142 → Oom.Miss false q9324 → Oom.Miss false q8479 → Oom.Miss true q345 → Oom.Miss true q9325 → Oom.Miss true q9327 → Oom.Miss true q9329 → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q9330) → Oom.Miss true q9332 → Oom.Miss true q9333 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q9276)) → False :)) (q9334 : Oom.Miss false q142)
     (q9335 : Oom.Miss false q8479) (q9336 : Oom.Miss true q345) (q9337 : Oom.Miss true q8481) (q9338 : Oom.Miss true q8482) (q9339 : Oom.Miss true q9275) (q9340 : Oom.Miss true q8593) (q9341 : Oom.Miss true q8484)
     (q9342 : Oom.Miss true q9277) => have q9344 := (fun (q9343 : (Oom.Miss false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) => q9322 q9343 :); have q9361 := (Oom.weaken false false
     (Int.negSucc 80) (Int.negSucc 0) q107 rfl q9334 :); have q9364 := (Oom.weaken true false (Int.negSucc 64) (Int.negSucc 0) q37 rfl q9335 :); have q9378 := (fun (q9345 : (Oom.Holds false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) => have q9349 := (Oom.fuse_pos _ _ _ _ _ _ q9348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q9337 q9345 :); have q9353 := (Oom.fuse_pos _ _ _ _ _ _ q9352
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q9341 q9345 :); have q9357 := (Oom.fuse_pos _ _ _ _ _ _ q9356 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q9342 q9345 :);
     have q9360 := (Oom.fuse_pos _ _ _ _ _ _ q9359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q9345 :); have q9363 := (Oom.fuse_pos _ _ _ _ _ _ q9362 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q9361 q9345 :); have q9367 := (Oom.fuse_pos _ _ _ _ _ _ q9366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q9364 q9345 :);
     have q9370 := (Oom.fuse_pos _ _ _ _ _ _ q9369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q9338 q9345 :); have q9373 := (Oom.fuse_pos _ _ _ _ _ _ q9372 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q9339 q9345 :); have q9376 := (Oom.fuse_pos _ _ _ _ _ _ q9375 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q9340 q9345 :);
     (q9323 q9360 q9334 q9363 q9335 q9336 q9349 q9367 q9370 q9373 q9376 q9353 q9357 :) :); (Oom.pivot _ _ q9344 q9378 :)
   let q9382 := Oom.dot (Int.negSucc 0) Oom.dotU q2131
   let q9383 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 q9326)
   let q9384 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q8476))
   let q9385 := Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q8514))
   let q9386 := Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q8642)
   let q9387 := Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q8590))
   let q9388 := Oom.dot (Int.ofNat 9) Oom.dotU q4485
   let q9389 := Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 q9328)
   have q9406 := Oom.fuse_both _ _ _ _ _ _ q4507 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q9408 := Oom.fuse_right _ _ _ _ _ _ q1270 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9409 := Oom.fuse_left _ _ _ _ _ _ q9408 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9410 := Oom.fuse_cancel _ _ _ _ _ _ q9409 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9411 := Oom.fuse_both _ _ _ _ _ _ q9410 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q9413 := Oom.fuse_left _ _ _ _ _ _ q8583 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9414 := Oom.fuse_cancel _ _ _ _ _ _ q9413 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9415 := Oom.fuse_both _ _ _ _ _ _ q9414 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q9417 := Oom.fuse_left _ _ _ _ _ _ q8570 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9418 := Oom.fuse_cancel _ _ _ _ _ _ q9417 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9419 := Oom.fuse_both _ _ _ _ _ _ q9418 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q9421 := Oom.fuse_left _ _ _ _ _ _ q8583 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q9422 := Oom.fuse_left _ _ _ _ _ _ q9421 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9423 := Oom.fuse_cancel _ _ _ _ _ _ q9422 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9424 := Oom.fuse_both _ _ _ _ _ _ q9423 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q9426 := Oom.fuse_left _ _ _ _ _ _ q8583 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q9427 := Oom.fuse_left _ _ _ _ _ _ q9426 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9428 := Oom.fuse_cancel _ _ _ _ _ _ q9427 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9429 := Oom.fuse_both _ _ _ _ _ _ q9428 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q9431 := Oom.fuse_right _ _ _ _ _ _ q8542 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9432 := Oom.fuse_left _ _ _ _ _ _ q9431 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9433 := Oom.fuse_cancel _ _ _ _ _ _ q9432 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9434 := Oom.fuse_both _ _ _ _ _ _ q9433 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q9436 := Oom.fuse_left _ _ _ _ _ _ q9408 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q9437 := Oom.fuse_left _ _ _ _ _ _ q9436 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9438 := Oom.fuse_cancel _ _ _ _ _ _ q9437 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9439 := Oom.fuse_both _ _ _ _ _ _ q9438 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q9442 := Oom.fuse_both _ _ _ _ _ _ q4528 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
   have q9446 := fun (q9380 : Oom.Miss false q4481 → False) (q9381 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q2135 → Oom.Miss false q9382 → Oom.Miss false q8479 → Oom.Miss true q345 → Oom.Miss true q9383 → Oom.Miss true q9384 → Oom.Miss true q9385 → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q9386) → Oom.Miss true q9387 → Oom.Miss true q9388 → Oom.Miss true q9389 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 q9330)) → False :)) (q9390 : (Oom.Miss true (Oom.dot
     (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) (q9391 : Oom.Miss false q142) (q9392 : Oom.Miss false q9324) (q9393 : Oom.Miss false q8479) (q9394 : Oom.Miss true q345)
     (q9395 : Oom.Miss true q9325) (q9396 : Oom.Miss true q9327) (q9397 : Oom.Miss true q9329) (q9398 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q9330)) (q9399 : Oom.Miss true q9332) (q9400 : Oom.Miss true q9333)
     (q9401 : (Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q9276)) :)) => have q9403 := (fun (q9402 : Oom.Miss false q4481) => q9380 q9402 :); have q9441 := (Oom.weaken false true
     (Int.negSucc 0) (Int.ofNat 9) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ :) rfl q9390 :); have q9445 := (fun (q9404 : Oom.Holds false q4481) =>
     have q9405 := (Oom.fuse_pos _ _ _ _ _ _ q4504 rfl rfl rfl false _ q9391 q9404 :); have q9407 := (Oom.fuse_pos _ _ _ _ _ _ q9406 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q9392 q9404 :);
     have q9412 := (Oom.fuse_pos _ _ _ _ _ _ q9411 rfl rfl rfl true _ q9395 q9404 :); have q9416 := (Oom.fuse_pos _ _ _ _ _ _ q9415 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q9396 q9404 :);
     have q9420 := (Oom.fuse_pos _ _ _ _ _ _ q9419 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q9397 q9404 :); have q9425 := (Oom.fuse_pos _ _ _ _ _ _ q9424 rfl rfl rfl true _ q9398 q9404 :);
     have q9430 := (Oom.fuse_pos _ _ _ _ _ _ q9429 rfl rfl rfl true _ q9399 q9404 :); have q9435 := (Oom.fuse_pos _ _ _ _ _ _ q9434 rfl rfl rfl true _ q9400 q9404 :);
     have q9440 := (Oom.fuse_pos _ _ _ _ _ _ q9439 rfl rfl rfl true _ q9401 q9404 :); have q9443 := (Oom.fuse_pos _ _ _ _ _ _ q9442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q9390 q9404 :);
     (q9381 q9441 q9405 q9407 q9393 q9394 q9412 q9416 q9420 q9425 q9430 q9443 q9435 q9440 :) :); (Oom.pivot _ _ q9403 q9445 :)
   have q9465 := Oom.fuse_both _ _ _ _ _ _ q4571 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q9467 := Oom.fuse_right _ _ _ _ _ _ q1270 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9468 := Oom.fuse_right _ _ _ _ _ _ q9467 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9469 := Oom.fuse_cancel _ _ _ _ _ _ q9468 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q9470 := Oom.fuse_both _ _ _ _ _ _ q9469 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q9472 := Oom.fuse_right _ _ _ _ _ _ q8706 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9473 := Oom.fuse_right _ _ _ _ _ _ q9472 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9474 := Oom.fuse_cancel _ _ _ _ _ _ q9473 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q9475 := Oom.fuse_both _ _ _ _ _ _ q9474 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q9477 := Oom.fuse_right _ _ _ _ _ _ q8740 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9478 := Oom.fuse_right _ _ _ _ _ _ q9477 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9479 := Oom.fuse_cancel _ _ _ _ _ _ q9478 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q9480 := Oom.fuse_both _ _ _ _ _ _ q9479 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q9482 := Oom.fuse_right _ _ _ _ _ _ q8744 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9483 := Oom.fuse_right _ _ _ _ _ _ q9482 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9484 := Oom.fuse_cancel _ _ _ _ _ _ q9483 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q9485 := Oom.fuse_both _ _ _ _ _ _ q9484 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q9487 := Oom.fuse_right _ _ _ _ _ _ q8748 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9488 := Oom.fuse_right _ _ _ _ _ _ q9487 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9489 := Oom.fuse_cancel _ _ _ _ _ _ q9488 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q9490 := Oom.fuse_both _ _ _ _ _ _ q9489 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q9492 := Oom.fuse_both _ _ _ _ _ _ q4593 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
   have q9494 := Oom.fuse_right _ _ _ _ _ _ q8542 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9495 := Oom.fuse_right _ _ _ _ _ _ q9494 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9496 := Oom.fuse_cancel _ _ _ _ _ _ q9495 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q9497 := Oom.fuse_both _ _ _ _ _ _ q9496 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q9499 := Oom.fuse_right _ _ _ _ _ _ q8757 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9500 := Oom.fuse_right _ _ _ _ _ _ q9499 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9501 := Oom.fuse_cancel _ _ _ _ _ _ q9500 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q9502 := Oom.fuse_both _ _ _ _ _ _ q9501 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q9506 := fun (q9447 : (Oom.Miss false q2132 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q2135 → False :))
     (q9448 : Oom.Miss false q2120 → Oom.Miss false q8479 → Oom.Miss true q345 → Oom.Miss true q8717 → Oom.Miss true q8718 → Oom.Miss true q8719 → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q8720) → Oom.Miss true q8721 → Oom.Miss true q8722 → Oom.Miss true q8723 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q8644)) → False) (q9449 : (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) (q9450 : Oom.Miss false q2135) (q9451 : Oom.Miss false q9382) (q9452 : Oom.Miss false q8479) (q9453 : Oom.Miss true q345)
     (q9454 : Oom.Miss true q9383) (q9455 : Oom.Miss true q9384) (q9456 : Oom.Miss true q9385) (q9457 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q9386)) (q9458 : Oom.Miss true q9387) (q9459 : Oom.Miss true q9388)
     (q9460 : Oom.Miss true q9389) (q9461 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 q9330))) => have q9463 := (fun (q9462 : Oom.Miss false q2132) => q9447 q9462 q9449 q9450 :); have q9505 := (fun
     (q9464 : Oom.Holds false q2132) => have q9466 := (Oom.fuse_pos _ _ _ _ _ _ q9465 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q9451 q9464 :);
     have q9471 := (Oom.fuse_pos _ _ _ _ _ _ q9470 rfl rfl rfl true _ q9454 q9464 :); have q9476 := (Oom.fuse_pos _ _ _ _ _ _ q9475 rfl rfl rfl true _ q9455 q9464 :);
     have q9481 := (Oom.fuse_pos _ _ _ _ _ _ q9480 rfl rfl rfl true _ q9456 q9464 :); have q9486 := (Oom.fuse_pos _ _ _ _ _ _ q9485 rfl rfl rfl true _ q9457 q9464 :);
     have q9491 := (Oom.fuse_pos _ _ _ _ _ _ q9490 rfl rfl rfl true _ q9458 q9464 :); have q9493 := (Oom.fuse_pos _ _ _ _ _ _ q9492 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q9459 q9464 :);
     have q9498 := (Oom.fuse_pos _ _ _ _ _ _ q9497 rfl rfl rfl true _ q9460 q9464 :); have q9503 := (Oom.fuse_pos _ _ _ _ _ _ q9502 rfl rfl rfl true _ q9461 q9464 :);
     (q9448 q9466 q9452 q9453 q9471 q9476 q9481 q9486 q9491 q9493 q9498 q9503 :) :); (Oom.pivot _ _ q9463 q9505 :)
   have q9522 := Oom.fuse_left _ _ _ _ _ _ q9346 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q9523 := Oom.fuse_cancel _ _ _ _ _ _ q9522 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9524 := Oom.fuse_both _ _ _ _ _ _ q9523 Oom.dotU (Int.ofNat 20) (Int.negSucc 79) (Int.negSucc 59) rfl
   have q9533 := Oom.fuse_both _ _ _ _ _ _ q9371 Oom.dotU (Int.ofNat 10) (Int.negSucc 79) (Int.negSucc 69) rfl
   have q9539 := fun (q9508 : (Oom.Miss false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → False :)) (q9509 : (Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q142 → Oom.Miss false q9324 → Oom.Miss false q8479 → Oom.Miss true q348 → Oom.Miss true q9325 → Oom.Miss true q9327 → Oom.Miss true q9329 → Oom.Miss true (Oom.dot
     (Int.ofNat 10) Oom.dotU q9330) → Oom.Miss true q9332 → Oom.Miss true q9333 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q9230)) → False :)) (q9510 : Oom.Miss false q142)
     (q9511 : Oom.Miss false q8479) (q9512 : Oom.Miss true q348) (q9513 : Oom.Miss true q8481) (q9514 : Oom.Miss true q8482) (q9515 : Oom.Miss true (Oom.dot (Int.negSucc 69) Oom.dotU q8644)) (q9516 : Oom.Miss true q8593)
     (q9517 : Oom.Miss true q8484) (q9518 : Oom.Miss true q9231) => have q9520 := (fun (q9519 : (Oom.Miss false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) => q9508 q9519 :);
     have q9527 := (Oom.weaken false false (Int.negSucc 80) (Int.negSucc 0) q107 rfl q9510 :); have q9530 := (Oom.weaken true false (Int.negSucc 64) (Int.negSucc 0) q37 rfl q9511 :); have q9538 := (fun (q9521 : (Oom.Holds false (Oom.dot
     (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) => have q9525 := (Oom.fuse_pos _ _ _ _ _ _ q9524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q9518 q9521 :);
     have q9526 := (Oom.fuse_pos _ _ _ _ _ _ q9359 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q9521 :); have q9528 := (Oom.fuse_pos _ _ _ _ _ _ q9362 rfl rfl rfl false _ q9527 q9521 :);
     have q9529 := (Oom.fuse_pos _ _ _ _ _ _ q9348 rfl rfl rfl true _ q9513 q9521 :); have q9531 := (Oom.fuse_pos _ _ _ _ _ _ q9366 rfl rfl rfl true _ q9530 q9521 :);
     have q9532 := (Oom.fuse_pos _ _ _ _ _ _ q9369 rfl rfl rfl true _ q9514 q9521 :); have q9534 := (Oom.fuse_pos _ _ _ _ _ _ q9533 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q9515 q9521 :);
     have q9535 := (Oom.fuse_pos _ _ _ _ _ _ q9375 rfl rfl rfl true _ q9516 q9521 :); have q9536 := (Oom.fuse_pos _ _ _ _ _ _ q9352 rfl rfl rfl true _ q9517 q9521 :);
     (q9509 q9526 q9510 q9528 q9511 q9512 q9529 q9531 q9532 q9534 q9535 q9536 q9525 :) :); (Oom.pivot _ _ q9520 q9538 :)
   have q9564 := Oom.fuse_left _ _ _ _ _ _ q9408 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q9565 := Oom.fuse_left _ _ _ _ _ _ q9564 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9566 := Oom.fuse_cancel _ _ _ _ _ _ q9565 q2130 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9567 := Oom.fuse_both _ _ _ _ _ _ q9566 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q9570 := Oom.fuse_both _ _ _ _ _ _ q9423 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 10) rfl
   have q9575 := fun (q9540 : Oom.Miss false q4481 → False) (q9541 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q2135 → Oom.Miss false q9382 → Oom.Miss false q8479 → Oom.Miss true q348 → Oom.Miss true q9383 → Oom.Miss true q9384 → Oom.Miss true q9385 → Oom.Miss true (Oom.dot
     (Int.ofNat 10) Oom.dotU q9386) → Oom.Miss true q9387 → Oom.Miss true q9388 → Oom.Miss true q9389 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 q9331)) → False :)) (q9542 : (Oom.Miss true (Oom.dot
     (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) (q9543 : Oom.Miss false q142) (q9544 : Oom.Miss false q9324) (q9545 : Oom.Miss false q8479) (q9546 : Oom.Miss true q348)
     (q9547 : Oom.Miss true q9325) (q9548 : Oom.Miss true q9327) (q9549 : Oom.Miss true q9329) (q9550 : Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU q9330)) (q9551 : Oom.Miss true q9332) (q9552 : Oom.Miss true q9333)
     (q9553 : (Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q9230)) :)) => have q9555 := (fun (q9554 : Oom.Miss false q4481) => q9540 q9554 :); have q9569 := (Oom.weaken false true
     (Int.negSucc 0) (Int.ofNat 9) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ :) rfl q9542 :); have q9574 := (fun (q9556 : Oom.Holds false q4481) =>
     have q9557 := (Oom.fuse_pos _ _ _ _ _ _ q4504 rfl rfl rfl false _ q9543 q9556 :); have q9558 := (Oom.fuse_pos _ _ _ _ _ _ q9406 rfl rfl rfl false _ q9544 q9556 :);
     have q9559 := (Oom.fuse_pos _ _ _ _ _ _ q9411 rfl rfl rfl true _ q9547 q9556 :); have q9560 := (Oom.fuse_pos _ _ _ _ _ _ q9415 rfl rfl rfl true _ q9548 q9556 :);
     have q9561 := (Oom.fuse_pos _ _ _ _ _ _ q9419 rfl rfl rfl true _ q9549 q9556 :); have q9562 := (Oom.fuse_pos _ _ _ _ _ _ q9429 rfl rfl rfl true _ q9551 q9556 :);
     have q9563 := (Oom.fuse_pos _ _ _ _ _ _ q9434 rfl rfl rfl true _ q9552 q9556 :); have q9568 := (Oom.fuse_pos _ _ _ _ _ _ q9567 rfl rfl rfl true _ q9553 q9556 :); have q9571 := (Oom.fuse_pos _ _ _ _ _ _ q9570 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q9550 q9556 :); have q9572 := (Oom.fuse_pos _ _ _ _ _ _ q9442 rfl rfl rfl true _ q9542 q9556 :);
     (q9541 q9569 q9557 q9558 q9545 q9546 q9559 q9560 q9561 q9571 q9562 q9572 q9563 q9568 :) :); (Oom.pivot _ _ q9555 q9574 :)
   have q9601 := Oom.fuse_right _ _ _ _ _ _ q8851 (Oom.L (2 ^ shield 80) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9602 := Oom.fuse_right _ _ _ _ _ _ q9601 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q9603 := Oom.fuse_cancel _ _ _ _ _ _ q9602 q2115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q9604 := Oom.fuse_both _ _ _ _ _ _ q9603 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q9608 := fun (q9576 : (Oom.Miss false q2132 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q2135 → False :))
     (q9577 : Oom.Miss false q2120 → Oom.Miss false q8479 → Oom.Miss true q348 → Oom.Miss true q8717 → Oom.Miss true q8718 → Oom.Miss true q8719 → Oom.Miss true (Oom.dot
     (Int.ofNat 10) Oom.dotU q8720) → Oom.Miss true q8721 → Oom.Miss true q8722 → Oom.Miss true q8723 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2115 q8592)) → False) (q9578 : (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) :)) (q9579 : Oom.Miss false q2135) (q9580 : Oom.Miss false q9382) (q9581 : Oom.Miss false q8479) (q9582 : Oom.Miss true q348)
     (q9583 : Oom.Miss true q9383) (q9584 : Oom.Miss true q9384) (q9585 : Oom.Miss true q9385) (q9586 : Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU q9386)) (q9587 : Oom.Miss true q9387) (q9588 : Oom.Miss true q9388)
     (q9589 : Oom.Miss true q9389) (q9590 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 q9331))) => have q9592 := (fun (q9591 : Oom.Miss false q2132) => q9576 q9591 q9578 q9579 :); have q9607 := (fun
     (q9593 : Oom.Holds false q2132) => have q9594 := (Oom.fuse_pos _ _ _ _ _ _ q9465 rfl rfl rfl false _ q9580 q9593 :); have q9595 := (Oom.fuse_pos _ _ _ _ _ _ q9470 rfl rfl rfl true _ q9583 q9593 :);
     have q9596 := (Oom.fuse_pos _ _ _ _ _ _ q9475 rfl rfl rfl true _ q9584 q9593 :); have q9597 := (Oom.fuse_pos _ _ _ _ _ _ q9480 rfl rfl rfl true _ q9585 q9593 :);
     have q9598 := (Oom.fuse_pos _ _ _ _ _ _ q9490 rfl rfl rfl true _ q9587 q9593 :); have q9599 := (Oom.fuse_pos _ _ _ _ _ _ q9492 rfl rfl rfl true _ q9588 q9593 :);
     have q9600 := (Oom.fuse_pos _ _ _ _ _ _ q9497 rfl rfl rfl true _ q9589 q9593 :); have q9605 := (Oom.fuse_pos _ _ _ _ _ _ q9604 rfl rfl rfl true _ q9590 q9593 :); (q9577 q9594 q9581 q9582 q9595 q9596 q9597 (@Oom.fuse_pos _ _ _ _ q2132 _
     (@Oom.fuse_both _ _ _ q8720 _ q9386 q9484 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 10))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q9586 q9593) q9598 q9599 q9600 q9605 :) :); (Oom.pivot _ _ q9592 q9607 :)
   have q9636 := fun (q9613 : Oom.Miss true q108 → Oom.Miss false q8479 → Oom.Miss true q8481 → Oom.Miss true q8482 → Oom.Miss true q8593 → Oom.Miss true q8484 → Oom.Miss true q9231 → False)
     (q9614 : Oom.Miss false q142 → Oom.Miss false q242 → Oom.Miss true q252 → Oom.Miss true q250 → Oom.Miss true q254 → Oom.Miss true q256 → False) (q9615 : Oom.Miss true q108) (q9616 : Oom.Miss false q8479) (q9617 : Oom.Miss true q8481)
     (q9618 : Oom.Miss true q8482) (q9619 : Oom.Miss true q8484) => have q9621 := (Oom.weaken true true (Int.ofNat 0) (Int.ofNat 3) q107 rfl q9615 :); have q9623 := (fun (q9620 : Oom.Miss true q8593) =>
     have q9622 := (Oom.fuse_neg _ _ _ _ _ _ q9243 rfl rfl rfl true _ q9621 q9620 :); (q9613 q9615 q9616 q9617 q9618 q9620 q9619 q9622 :) :); have q9625 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 3) q107 rfl q9615 :);
     have q9627 := (Oom.weaken true false (Int.negSucc 60) (Int.negSucc 0) q37 rfl q9616 :); have q9629 := (Oom.weaken true true (Int.negSucc 136) (Int.negSucc 76) q8480 rfl q9617 :); have q9631 := (Oom.weaken true true (Int.negSucc 119)
     (Int.negSucc 59) q8363 rfl q9618 :); have q9633 := (Oom.weaken true true (Int.negSucc 120) (Int.negSucc 60) q8483 rfl q9619 :); have q9635 := (fun (q9624 : Oom.Holds true q8593) =>
     have q9626 := (Oom.fuse_pos _ _ _ _ _ _ q9256 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q9624 :); have q9628 := (Oom.fuse_pos _ _ _ _ _ _ q9264 rfl rfl rfl false _ q9627 q9624 :);
     have q9630 := (Oom.fuse_pos _ _ _ _ _ _ q9250 rfl rfl rfl true _ q9629 q9624 :); have q9632 := (Oom.fuse_pos _ _ _ _ _ _ q9268 rfl rfl rfl true _ q9631 q9624 :);
     have q9634 := (Oom.fuse_pos _ _ _ _ _ _ q9260 rfl rfl rfl true _ q9633 q9624 :); (q9614 q9625 q9628 q9630 q9632 q9626 q9634 :) :); (Oom.pivot _ _ q9623 q9635 :)
   have q9648 := Oom.fuse_cancel _ _ _ _ _ _ q9241 q315 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q9649 := Oom.fuse_both _ _ _ _ _ _ q9648 Oom.dotU (Int.negSucc 59) (Int.negSucc 62) (Int.ofNat 3) rfl
   have q9654 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 134)
   have q9655 := Oom.fuse_cancel _ _ _ _ _ _ q9654 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q9656 := Oom.fuse_cancel _ _ _ _ _ _ q9655 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9657 := Oom.fuse_both _ _ _ _ _ _ q9656 Oom.dotU (Int.negSucc 70) (Int.negSucc 62) (Int.negSucc 0) rfl
   have q9659 := Oom.fuse_cancel _ _ _ _ _ _ q8493 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9660 := Oom.fuse_both _ _ _ _ _ _ q9659 Oom.dotU (Int.negSucc 0) (Int.negSucc 62) (Int.negSucc 63) rfl
   have q9663 := Oom.fuse_cancel _ _ _ _ _ _ q8885 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9664 := Oom.fuse_both _ _ _ _ _ _ q9663 Oom.dotU (Int.ofNat 0) (Int.negSucc 62) (Int.negSucc 62) rfl
   have q9667 := Oom.fuse_cancel _ _ _ _ _ _ q9248 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9668 := Oom.fuse_both _ _ _ _ _ _ q9667 Oom.dotU (Int.negSucc 76) (Int.negSucc 62) (Int.negSucc 139) rfl
   have q9671 := Oom.fuse_cancel _ _ _ _ _ _ q8617 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9672 := Oom.fuse_both _ _ _ _ _ _ q9671 Oom.dotU (Int.negSucc 59) (Int.negSucc 62) (Int.negSucc 122) rfl
   have q9675 := Oom.fuse_cancel _ _ _ _ _ _ q9258 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q9676 := Oom.fuse_both _ _ _ _ _ _ q9675 Oom.dotU (Int.negSucc 60) (Int.negSucc 62) (Int.negSucc 123) rfl
   have q9680 := fun (q9637 : Oom.Miss false q142 → Oom.Miss false q8479 → Oom.Miss true q8481 → Oom.Miss true q8482 → Oom.Miss true q9275 → Oom.Miss true q8593 → Oom.Miss true q8484 → Oom.Miss true q9277 → Oom.Miss true q9231 → False)
     (q9638 : Oom.Miss false q142 → Oom.Miss false q2557 → Oom.Miss true q345 → Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU q2558) → Oom.Miss true (Oom.dot (Int.negSucc 59) Oom.dotU q2559) → Oom.Miss true (Oom.dot
     (Int.negSucc 70) Oom.dotU q2560) → Oom.Miss true (Oom.dot (Int.negSucc 60) Oom.dotU q2561) → False) (q9639 : Oom.Miss true q108) (q9640 : Oom.Miss false q8479) (q9641 : Oom.Miss true q8481) (q9642 : Oom.Miss true q8482)
     (q9643 : Oom.Miss true q8593) (q9644 : Oom.Miss true q8484) (q9645 : Oom.Miss true q9231) => have q9647 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 3) q107 rfl q9639 :); have q9652 := (fun (q9646 : Oom.Miss true q9275) =>
     have q9650 := (Oom.fuse_neg _ _ _ _ _ _ q9649 rfl rfl rfl true _ q9639 q9646 :); (q9637 q9647 q9640 q9641 q9642 q9646 q9643 q9644 q9650 q9645 :) :); have q9661 := (Oom.weaken true false (Int.negSucc 63)
     (Int.negSucc 0) q37 rfl q9640 :); have q9665 := (Oom.weaken true true (Int.negSucc 62) (Int.negSucc 59) q8592 rfl q9643 :); have q9669 := (Oom.weaken true true (Int.negSucc 139) (Int.negSucc 76) q8480 rfl q9641 :);
     have q9673 := (Oom.weaken true true (Int.negSucc 122) (Int.negSucc 59) q8363 rfl q9642 :); have q9677 := (Oom.weaken true true (Int.negSucc 123) (Int.negSucc 60) q8483 rfl q9644 :); have q9679 := (fun (q9653 : Oom.Holds true q9275) =>
     have q9658 := (Oom.fuse_pos _ _ _ _ _ _ q9657 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q9653 :); have q9662 := (Oom.fuse_pos _ _ _ _ _ _ q9660 rfl rfl rfl false _ q9661 q9653 :);
     have q9666 := (Oom.fuse_pos _ _ _ _ _ _ q9664 rfl rfl rfl true _ q9665 q9653 :); have q9670 := (Oom.fuse_pos _ _ _ _ _ _ q9668 rfl rfl rfl true _ q9669 q9653 :);
     have q9674 := (Oom.fuse_pos _ _ _ _ _ _ q9672 rfl rfl rfl true _ q9673 q9653 :); have q9678 := (Oom.fuse_pos _ _ _ _ _ _ q9676 rfl rfl rfl true _ q9677 q9653 :); (q9638 q9647 q9662 q9666 q9670 q9674 q9658 q9678 :) :);
     (Oom.pivot _ _ q9652 q9679 :)
   have q9692 := Oom.fuse_cancel _ _ _ _ _ _ q4443 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q9693 := Oom.fuse_both _ _ _ _ _ _ q9692 Oom.dotU (Int.negSucc 62) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q9698 := fun (q9684 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q9685 : Oom.Miss true q8458 → Oom.Miss true q8364 → Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q8459 → False) (q9686 : Oom.Miss true q38) => have q9688 := (fun (q9687 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) =>
     q9684 q9687 :); have q9690 := (Oom.weaken true true (Int.ofNat 10) (Int.ofNat 11) q37 rfl q9686 :); have q9695 := (Oom.weaken true true (Int.negSucc 61) (Int.ofNat 11) q37 rfl q9686 :); have q9697 := (fun (q9689 : Oom.Holds false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q9691 := (Oom.fuse_pos _ _ _ _ _ _ q8383 rfl rfl rfl true _ q9686 q9689 :); have q9694 := (Oom.fuse_pos _ _ _ _ _ _ q9693 rfl rfl rfl true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q9689 :); have q9696 := (Oom.fuse_pos _ _ _ _ _ _ q8470 rfl rfl rfl true _ q9695 q9689 :); (q9685 q9690 q9691 q9694 q9696 :) :); (Oom.pivot _ _ q9688 q9697 :)
   have q9716 := fun (q9699 : Oom.Miss true q8458 → Oom.Miss true q8364 → Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q8477 → False)
     (q9700 : Oom.Miss true q108 → Oom.Miss false q8479 → Oom.Miss true q8481 → Oom.Miss true q8482 → Oom.Miss true q8484 → False) (q9701 : Oom.Miss true q8458) (q9702 : Oom.Miss true q8364) (q9703 : Oom.Miss true (Oom.dot
     (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q9704 : Oom.Miss true q8459) => have q9706 := (fun (q9705 : Oom.Miss true q8477) => q9699 q9701 q9702 q9703 q9705 :); have q9708 := (Oom.weaken false true
     (Int.negSucc 0) (Int.ofNat 10) q37 rfl q9701 :); have q9709 := (Oom.weaken true true (Int.negSucc 59) (Int.ofNat 11) q8363 rfl q9702 :); have q9711 := (Oom.weaken true true (Int.negSucc 59) (Int.ofNat 10) q37 rfl q9701 :);
     have q9713 := (Oom.weaken true true (Int.negSucc 69) (Int.ofNat 10) q37 rfl q9701 :); have q9715 := (fun (q9707 : Oom.Holds true q8477) => have q9710 := (Oom.fuse_pos _ _ _ _ _ _ q8508 rfl rfl rfl true _ q9704 q9707 :);
     have q9712 := (Oom.fuse_pos _ _ _ _ _ _ q8495 rfl rfl rfl true _ q9711 q9707 :); have q9714 := (Oom.fuse_pos _ _ _ _ _ _ q8501 rfl rfl rfl true _ q9713 q9707 :); (q9700 q9712 q9708 q9714 q9709 q9710 :) :); (Oom.pivot _ _ q9706 q9715 :)
   have q9737 := fun (q9717 : Oom.Miss false q8479 → Oom.Miss true q8513 → Oom.Miss true q8515 → Oom.Miss true q8516 → Oom.Miss true q8517 → Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → False) (q9718 : Oom.Miss true q188 → Oom.Miss false q8479 → Oom.Miss true q8481 → Oom.Miss true q8482 → Oom.Miss true q8477 → Oom.Miss true q8484 → False) (q9719 : Oom.Miss true q8458)
     (q9720 : Oom.Miss true q8364) (q9721 : Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q9722 : Oom.Miss true q8477) => have q9724 := (Oom.weaken false true (Int.negSucc 0)
     (Int.ofNat 10) q37 rfl q9719 :); have q9727 := (Oom.weaken true true (Int.negSucc 56) (Int.ofNat 11) q8363 rfl q9720 :); have q9728 := (fun (q9723 : Oom.Miss true q8516) =>
     have q9725 := (Oom.fuse_neg _ _ _ _ _ _ q8528 rfl rfl rfl true _ q9719 q9723 :); have q9726 := (Oom.fuse_neg _ _ _ _ _ _ q8532 rfl rfl rfl true _ q9720 q9723 :); (q9717 q9724 q9725 q9726 q9723 q9727 q9721 :) :);
     have q9731 := (Oom.weaken true true (Int.negSucc 59) (Int.ofNat 11) q8363 rfl q9720 :); have q9732 := (Oom.weaken true true (Int.negSucc 147) (Int.ofNat 10) q37 rfl q9719 :); have q9734 := (Oom.weaken true true (Int.negSucc 131)
     (Int.ofNat 11) q8363 rfl q9720 :); have q9736 := (fun (q9729 : Oom.Holds true q8516) => have q9730 := (Oom.fuse_pos _ _ _ _ _ _ q8539 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q9729 :);
     have q9733 := (Oom.fuse_pos _ _ _ _ _ _ q8548 rfl rfl rfl true _ q9732 q9729 :); have q9735 := (Oom.fuse_pos _ _ _ _ _ _ q8544 rfl rfl rfl true _ q9734 q9729 :); (q9718 q9730 q9724 q9733 q9731 q9722 q9735 :) :);
     (Oom.pivot _ _ q9728 q9736 :)
   have q9757 := fun (q9738 : Oom.Miss false q8479 → Oom.Miss true q8513 → Oom.Miss true q8515 → Oom.Miss true q8516 → Oom.Miss true q8554 → Oom.Miss true q108 → False)
     (q9739 : Oom.Miss false q8479 → Oom.Miss true q8556 → Oom.Miss true q8515 → Oom.Miss true q8558 → Oom.Miss true q8516 → Oom.Miss true q8482 → Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → False) (q9740 : Oom.Miss false q8479) (q9741 : Oom.Miss true q8513) (q9742 : Oom.Miss true q8515) (q9743 : Oom.Miss true q8516) (q9744 : Oom.Miss true q8517) (q9745 : Oom.Miss true (Oom.dot
     (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q9747 := (Oom.weaken true true (Int.negSucc 60) (Int.negSucc 56) q8363 rfl q9744 :); have q9748 := (fun (q9746 : Oom.Miss true q108) =>
     q9738 q9740 q9741 q9742 q9743 q9747 q9746 :); have q9752 := (Oom.weaken true true (Int.negSucc 59) (Int.negSucc 56) q8363 rfl q9744 :); have q9753 := (Oom.weaken true false (Int.negSucc 56) (Int.negSucc 0) q37 rfl q9740 :);
     have q9756 := (fun (q9749 : Oom.Holds true q108) => have q9750 := (Oom.fuse_pos _ _ _ _ _ _ q8571 rfl rfl rfl true _ q9744 q9749 :); have q9751 := (Oom.fuse_pos _ _ _ _ _ _ q8580 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q9749 :); have q9754 := (Oom.fuse_pos _ _ _ _ _ _ q8584 rfl rfl rfl true _ q9753 q9749 :); have q9755 := (Oom.fuse_pos _ _ _ _ _ _ q8575 rfl rfl rfl true _ q9753 q9749 :);
     (q9739 q9740 q9754 q9750 q9755 q9751 q9752 q9745 :) :); (Oom.pivot _ _ q9748 q9756 :)
   have q9783 := fun (q9758 : Oom.Miss false q8479 → Oom.Miss true q8556 → Oom.Miss true q8515 → Oom.Miss true q8558 → Oom.Miss true q8516 → Oom.Miss true q8554 → Oom.Miss true q188 → False) (q9759 : Oom.Miss true (Oom.dot
     (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss false q8479 → Oom.Miss true q8556 → Oom.Miss true q8515 → Oom.Miss true q8898 → Oom.Miss true q132 → Oom.Miss true q8554 → Oom.Miss true q8899 → Oom.Miss true q8900 → Oom.Miss true q8901 → False)
     (q9760 : Oom.Miss false q8479) (q9761 : Oom.Miss true q8556) (q9762 : Oom.Miss true q8515) (q9763 : Oom.Miss true q8558) (q9764 : Oom.Miss true q8516) (q9765 : Oom.Miss true q8482) (q9766 : Oom.Miss true (Oom.dot
     (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q9768 := (Oom.weaken true true (Int.negSucc 60) (Int.negSucc 59) q8363 rfl q9765 :); have q9769 := (fun (q9767 : Oom.Miss true q188) =>
     q9758 q9760 q9761 q9762 q9763 q9764 q9768 q9767 :); have q9774 := (Oom.weaken true false (Int.negSucc 59) (Int.negSucc 0) q37 rfl q9760 :); have q9777 := (Oom.weaken true true (Int.negSucc 119) (Int.negSucc 59) q8363 rfl q9765 :);
     have q9779 := (Oom.weaken true false (Int.negSucc 129) (Int.negSucc 0) q37 rfl q9760 :); have q9782 := (fun (q9770 : Oom.Holds true q188) => have q9771 := (Oom.fuse_pos _ _ _ _ _ _ q8914 rfl rfl rfl true _ q9765 q9770 :);
     have q9772 := (Oom.fuse_pos _ _ _ _ _ _ q8917 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q9770 :); have q9773 := (Oom.fuse_pos _ _ _ _ _ _ q8932 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q9770 :);
     have q9775 := (Oom.fuse_pos _ _ _ _ _ _ q8934 rfl rfl rfl true _ q9774 q9770 :); have q9776 := (Oom.fuse_pos _ _ _ _ _ _ q8937 rfl rfl rfl true _ q9774 q9770 :);
     have q9778 := (Oom.fuse_pos _ _ _ _ _ _ q8922 rfl rfl rfl true _ q9777 q9770 :); have q9780 := (Oom.fuse_pos _ _ _ _ _ _ q8927 rfl rfl rfl true _ q9779 q9770 :); (q9759 q9766 q9760 q9775 q9771 q9776 q9772 q9768 q9778 q9780 q9773 :) :);
     (Oom.pivot _ _ q9769 q9782 :)
   have q9802 := fun (q9784 : Oom.Miss false q5040 → Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False)
     (q9785 : Oom.Miss false q8479 → Oom.Miss true q8556 → Oom.Miss true q8515 → Oom.Miss true q8898 → Oom.Miss true q132 → Oom.Miss true q8554 → Oom.Miss true q188 → Oom.Miss true q8899 → Oom.Miss true q8900 → Oom.Miss true q8901 → False)
     (q9786 : Oom.Miss true (Oom.dot (Int.negSucc 62) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q9787 : Oom.Miss false q8479) (q9788 : Oom.Miss true q8556) (q9789 : Oom.Miss true q8515) (q9790 : Oom.Miss true q8898)
     (q9791 : Oom.Miss true q132) (q9792 : Oom.Miss true q8554) (q9793 : Oom.Miss true q8899) (q9794 : Oom.Miss true q8900) (q9795 : Oom.Miss true q8901) => have q9797 := (fun (q9796 : Oom.Miss false q5040) => q9784 q9796 q9786 :);
     have q9801 := (fun (q9798 : Oom.Holds false q5040) => have q9799 := (Oom.fuse_pos _ _ _ _ _ _ q5143 rfl rfl rfl true _ Oom.miss_zero q9798 :); (q9785 q9787 q9788 q9789 q9790 q9791 q9792 q9799 q9793 q9794 q9795 :) :);
     (Oom.pivot _ _ q9797 q9801 :)
   have q9809 := fun (q1 : Nat.lt q7 q31) => have q2112 := (fun (q2108 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2093 q2110))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q2109 q2093 _ q2110 rfl) q2108) :); have q2234 := (Oom.combine _ _ _ q2105 q2107 (Oom.FM.Forward.lift1 _ _ q2112 q2233) :); have q2237 := (Oom.combine _ _ _ q2071 (Oom.combine _ _ _ q2091 q2234 q2235) q2236 :);
     have q2242 := (Oom.combine _ _ _ q2021 (Oom.combine _ _ _ q2038 q2050 q2237) q2241 :); have q2243 := (Oom.combine _ _ _ q1980 (Oom.Laws.L_leRow _ _ (peak_le q2000)) q2242 :); have q2248 := (Oom.combine _ _ _ q1935 q1937
     (Oom.combine _ _ _ q1960 q2243 q2247) :); have q2257 := (Oom.combine _ _ _ q1890 (Oom.combine _ _ _ q1915 q2248 q2252) q2256 :); have q2258 := (Oom.combine _ _ _ q1865 (@Oom.Laws.L_leRow q1847 _ (@Oom.C.add _ _)) q2257 :);
     have q2260 := (Oom.combine _ _ _ q1824 (Oom.combine _ _ _ q1845 q2258 q2259) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1800)) :); have q2261 := (Oom.combine _ _ _ q1798 (@Oom.Laws.L_leRow q1777 _ (@Oom.C.mul _ q27)) q2260 :);
     have q2263 := (Oom.combine _ _ _ q1748 (@Oom.Laws.L_leRow _ _ (@Oom.C.add m _)) (Oom.combine _ _ _ q1775 q2261 (And.left q2262)) :); have q2265 := (Oom.combine _ _ _ q1680 q1692 (Oom.combine _ _ _ q1723 q2263 q2264) :);
     have q2266 := (Oom.combine _ _ _ q1551 q1590 (Oom.combine _ _ _ q1642 q1651 q2265) :); have q2275 := (Oom.combine _ _ _ q1504 (Oom.combine _ _ _ q1529 q2266 q2270) q2274 :); have q2277 := (Oom.combine _ _ _ q1446
     (Oom.combine _ _ _ q1467 q1478 q2275) q2276 :); have q2278 := (Oom.combine _ _ _ q1422 q2277 (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1397)) :); have q2280 := (Oom.combine _ _ _ q1353 (Oom.combine _ _ _ q1376 q1395 q2278)
     (And.left q2279) :); have q2281 := (Oom.combine _ _ _ q1327 (@Oom.Laws.L_leRow _ _ (@Oom.C.add p _)) q2280 :); have q2283 := (Oom.combine _ _ _ q1265 q1278 (Oom.combine _ _ _ q1305 q2281 q2282) :);
     have q2285 := (Oom.combine _ _ _ q1202 (Oom.combine _ _ _ q1239 q1240 q2283) q2284 :); have q2291 := (Oom.combine _ _ _ q1149 (Oom.combine _ _ _ q1176 q2285 q2289) q2290 :); have q2297 := (Oom.combine _ _ _ q1091
     (Oom.combine _ _ _ q1120 q2291 q2292) q2296 :); have q2303 := (Oom.combine _ _ _ q1032 (Oom.combine _ _ _ q1062 q2297 q2301) q2302 :); have q2308 := (Oom.combine _ _ _ q967 q978 (Oom.combine _ _ _ q1006 q2303 q2307) :);
     have q2310 := (Oom.combine _ _ _ q907 (Oom.combine _ _ _ q940 q2308 q2309) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q873)) :); have q2311 := (Oom.combine _ _ _ q821 q840 (Oom.combine _ _ _ q866 q871 q2310) :);
     have q2312 := (Oom.combine _ _ _ q790 (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ m)) q2311 :); have q2313 := (Oom.combine _ _ _ q759 (And.left (@Oom.Laws.L_add_up q3 q4 _ rfl)) q2312 :); have q2314 := (Oom.combine _ _ _ q673 q674
     (Oom.combine _ _ _ q713 q714 q2313) :); have q2315 := (Oom.combine _ _ _ q577 (@Oom.Laws.L_leRow q10 _ (@Oom.sum_bound I _ _)) (Oom.combine _ _ _ q621 q633 q2314) :); have q2320 := (Oom.combine _ _ _ q491 q523
     (Oom.combine _ _ _ q552 q2315 q2319) :); have q2326 := (Oom.combine _ _ _ q436 (Oom.combine _ _ _ q464 q2320 q2324) q2325 :); have q2327 := (Oom.combine _ _ _ q407 (Oom.Laws.L_num_up _ _ (shield_eq 65536) 16 rfl) q2326 :);
     have q2545 := (Oom.combine _ _ _ q2544 (And.left (@Oom.Laws.L_add_up q3 q4 _ rfl)) q2312 :); have q2546 := (Oom.combine _ _ _ q2485 q674 (Oom.combine _ _ _ q2512 q714 q2545) :); have q2547 := (Oom.combine _ _ _ q2442
     (@Oom.Laws.L_leRow q10 _ (@Oom.sum_bound I _ _)) (Oom.combine _ _ _ q2464 q633 q2546) :); have q2548 := (Oom.combine _ _ _ q2405 q523 (Oom.combine _ _ _ q2424 q2547 q2319) :); have q2549 := (Oom.combine _ _ _ q2367
     (Oom.combine _ _ _ q2387 q2548 q2324) q2325 :); have q2550 := (Oom.combine _ _ _ q2348 (Oom.Laws.L_num_up _ _ (shield_eq 65536) 16 rfl) q2549 :); have q2551 := (Oom.combine _ _ _ q342 (Oom.Laws.L_leRow _ _ (Oom.C.self (Nat.card I)))
     (Oom.combine _ _ _ q372 q2327 q2550) :); have q4394 := (Oom.combine _ _ _ q4381 (Oom.combine _ _ _ q4393 q2107 q2112) q2235 :); have q4395 := (Oom.combine _ _ _ q4344 q2050 (Oom.combine _ _ _ q4363 q4394 q2236) :);
     have q4396 := (Oom.combine _ _ _ q4310 (Oom.Laws.L_leRow _ _ (peak_le q2000)) (Oom.combine _ _ _ q4330 q4395 q2241) :); have q4397 := (Oom.combine _ _ _ q4272 q1937 (Oom.combine _ _ _ q4294 q4396 q2247) :);
     have q4398 := (Oom.combine _ _ _ q4232 (Oom.combine _ _ _ q4255 q4397 q2252) q2256 :); have q4399 := (Oom.combine _ _ _ q4208 (@Oom.Laws.L_leRow q1847 _ (@Oom.C.add _ _)) q4398 :); have q4400 := (Oom.combine _ _ _ q4169
     (Oom.combine _ _ _ q4190 q4399 q2259) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1800)) :); have q4401 := (Oom.combine _ _ _ q4143 (@Oom.Laws.L_leRow q1777 _ (@Oom.C.mul _ q27)) q4400 :); have q4402 := (Oom.combine _ _ _ q4095
     (@Oom.Laws.L_leRow _ _ (@Oom.C.add m _)) (Oom.combine _ _ _ q4122 q4401 (And.left q2262)) :); have q4403 := (Oom.combine _ _ _ q4040 q1692 (Oom.combine _ _ _ q4071 q4402 q2264) :); have q4404 := (Oom.combine _ _ _ q3951 q1590
     (Oom.combine _ _ _ q4015 q1651 q4403) :); have q4405 := (Oom.combine _ _ _ q3905 (Oom.combine _ _ _ q3930 q4404 q2270) q2274 :); have q4406 := (Oom.combine _ _ _ q3858 (Oom.combine _ _ _ q3879 q1478 q4405) q2276 :);
     have q4407 := (Oom.combine _ _ _ q3833 q4406 (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1397)) :); have q4408 := (Oom.combine _ _ _ q3785 (Oom.combine _ _ _ q3806 q1395 q4407) (And.left q2279) :); have q4409 := (Oom.combine _ _ _ q3757
     (@Oom.Laws.L_leRow _ _ (@Oom.C.add p _)) q4408 :); have q4410 := (Oom.combine _ _ _ q3707 q1278 (Oom.combine _ _ _ q3735 q4409 q2282) :); have q4411 := (Oom.combine _ _ _ q3644 (Oom.combine _ _ _ q3683 q1240 q4410) q2284 :);
     have q4412 := (Oom.combine _ _ _ q3589 (Oom.combine _ _ _ q3617 q4411 q2289) q2290 :); have q4413 := (Oom.combine _ _ _ q3532 (Oom.combine _ _ _ q3560 q4412 q2292) q2296 :); have q4414 := (Oom.combine _ _ _ q3474
     (Oom.combine _ _ _ q3503 q4413 q2301) q2302 :); have q4415 := (Oom.combine _ _ _ q3420 q978 (Oom.combine _ _ _ q3448 q4414 q2307) :); have q4416 := (Oom.combine _ _ _ q3360 (Oom.combine _ _ _ q3394 q4415 q2309) (Oom.Laws.L_max_up _ _ _
     (@Eq.refl ℕ q873)) :); have q4417 := (Oom.combine _ _ _ q3298 q840 (Oom.combine _ _ _ q3325 q871 q4416) :); have q4418 := (Oom.combine _ _ _ q3270 (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ m)) q4417 :);
     have q4419 := (Oom.combine _ _ _ q3241 (And.left (@Oom.Laws.L_add_up q3 q4 _ rfl)) q4418 :); have q4420 := (Oom.combine _ _ _ q3161 q674 (Oom.combine _ _ _ q3202 q714 q4419) :); have q4421 := (Oom.combine _ _ _ q3072
     (@Oom.Laws.L_leRow q10 _ (@Oom.sum_bound I _ _)) (Oom.combine _ _ _ q3120 q633 q4420) :); have q4422 := (Oom.combine _ _ _ q3019 q523 (Oom.combine _ _ _ q3048 q4421 q2319) :); have q4423 := (Oom.combine _ _ _ q2966
     (Oom.combine _ _ _ q2995 q4422 q2324) q2325 :); have q4424 := (Oom.combine _ _ _ q2936 (Oom.Laws.L_num_up _ _ (shield_eq 65536) 16 rfl) q4423 :); have q4425 := (Oom.combine _ _ _ q2820 q2183 (Oom.combine _ _ _ q2893 q2124 q4424) :);
     have q4426 := (Oom.combine _ _ _ q2668 q2179 (Oom.combine _ _ _ q2746 q2747 q4425) :); have q5028 := (Oom.combine _ _ _ q5027 (And.left (@Oom.Laws.L_add_up q3 q4 _ rfl)) q4418 :); have q5029 := (Oom.combine _ _ _ q4965 q674
     (Oom.combine _ _ _ q4992 q714 q5028) :); have q5030 := (Oom.combine _ _ _ q4920 (@Oom.Laws.L_leRow q10 _ (@Oom.sum_bound I _ _)) (Oom.combine _ _ _ q4943 q633 q5029) :); have q5031 := (Oom.combine _ _ _ q4880 q523
     (Oom.combine _ _ _ q4901 q5030 q2319) :); have q5032 := (Oom.combine _ _ _ q4840 (Oom.combine _ _ _ q4861 q5031 q2324) q2325 :); have q5033 := (Oom.combine _ _ _ q4820 (Oom.Laws.L_num_up _ _ (shield_eq 65536) 16 rfl) q5032 :);
     have q5034 := (Oom.combine _ _ _ q4766 q2183 (Oom.combine _ _ _ q4799 q2124 q5033) :); have q5035 := (Oom.combine _ _ _ q4679 q4680 (Oom.combine _ _ _ q4736 q2184 q5034) :); have q5036 := (Oom.combine _ _ _ q4551 (And.right q2155)
     (Oom.combine _ _ _ q4615 q2137 q5035) :); have q5037 := (Oom.combine _ _ _ q2611 q4426 (Oom.combine _ _ _ q4479 q2151 q5036) :); have q5128 := (Oom.combine _ _ _ q5127 (Oom.Laws.L_leRow _ _ (Oom.C.self (Nat.card I))) q4426 :);
     have q5493 := (Oom.combine _ _ _ q5476 (And.left q5477) (Oom.combine _ _ _ q5491 (And.left q5492) q2234) :); have q5494 := (Oom.combine _ _ _ q5446 (And.right (And.right q5447)) (Oom.combine _ _ _ q5460 q2050 q5493) :);
     have q5495 := (Oom.combine _ _ _ q5432 (Oom.Laws.L_leRow _ _ (peak_le q2000)) q5494 :); have q5496 := (Oom.combine _ _ _ q5416 (And.right (And.right q5417)) q5495 :); have q5497 := (Oom.combine _ _ _ q5386 (And.left q5387)
     (Oom.combine _ _ _ q5402 q1937 q5496) :); have q5498 := (Oom.combine _ _ _ q5358 (And.left q5359) (Oom.combine _ _ _ q5372 q1590 q5497) :); have q5499 := (Oom.combine _ _ _ q5328 (Oom.combine _ _ _ q5344
     (And.right q5345) q5498) q2289 :); have q5500 := (Oom.combine _ _ _ q5302 (And.left q5303) (Oom.combine _ _ _ q5316 q5499 q2290) :); have q5501 := (Oom.combine _ _ _ q5268 (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ m))
     (Oom.combine _ _ _ q5283 (And.left q5284) q5500) :); have q5502 := (Oom.combine _ _ _ q5239 q633 (Oom.combine _ _ _ q5253 q5254 q5501) :); have q5503 := (Oom.combine _ _ _ q5224 (@Oom.Laws.L_leRow q10 _
     (@Oom.sum_bound I _ _)) q5502 :); have q5504 := (Oom.combine _ _ _ q5208 (And.left (And.right q5209)) q5503 :); have q5505 := (Oom.combine _ _ _ q5193 (Oom.Laws.L_num_up _ _ (shield_eq 65536) 16 rfl) q5504 :);
     have q5506 := (Oom.combine _ _ _ q5180 q5505 (Oom.Laws.L_leRow _ _ (Oom.C.self (Nat.card I))) :); have q5855 := (Oom.combine _ _ _ q5854 (And.left q5492) (Oom.combine _ _ _ q4393 q2107 q2112) :);
     have q5856 := (Oom.combine _ _ _ q5830 q2050 (Oom.combine _ _ _ q5841 (And.left q5477) q5855) :); have q5857 := (Oom.combine _ _ _ q5819 (And.right (And.right q5447)) q5856 :); have q5858 := (Oom.combine _ _ _ q5808
     (Oom.Laws.L_leRow _ _ (peak_le q2000)) q5857 :); have q5859 := (Oom.combine _ _ _ q5797 (And.right (And.right q5417)) q5858 :); have q5860 := (Oom.combine _ _ _ q5775 (And.left q5387) (Oom.combine _ _ _ q5786 q1937 q5859) :);
     have q5861 := (Oom.combine _ _ _ q5753 (And.left q5359) (Oom.combine _ _ _ q5764 q1590 q5860) :); have q5862 := (Oom.combine _ _ _ q5728 (Oom.combine _ _ _ q5743 (And.right q5345) q5861) q2289 :); have q5863 := (Oom.combine _ _ _ q5701
     (And.left q5303) (Oom.combine _ _ _ q5715 q5862 q2290) :); have q5864 := (Oom.combine _ _ _ q5674 (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ m)) (Oom.combine _ _ _ q5687 (And.left q5284) q5863) :); have q5865 := (Oom.combine _ _ _ q5645 q633
     (Oom.combine _ _ _ q5659 q5254 q5864) :); have q5866 := (Oom.combine _ _ _ q5631 (@Oom.Laws.L_leRow q10 _ (@Oom.sum_bound I _ _)) q5865 :); have q5867 := (Oom.combine _ _ _ q5617 (And.left (And.right q5209)) q5866 :);
     have q5868 := (Oom.combine _ _ _ q5604 (Oom.Laws.L_num_up _ _ (shield_eq 65536) 16 rfl) q5867 :); have q5869 := (Oom.combine _ _ _ q5568 q2183 (Oom.combine _ _ _ q5589 q2124 q5868) :); have q5870 := (Oom.combine _ _ _ q5536 q2179
     (Oom.combine _ _ _ q5552 q2747 q5869) :); have q5871 := (Oom.combine _ _ _ q5517 q5870 (Oom.Laws.L_leRow _ _ (Oom.C.self (Nat.card I))) :); have q5943 := (Oom.combine _ _ _ q5942 (Oom.Laws.L_leRow _ _ (Oom.C.self
     (Nat.card I))) q2550 :); have q6754 := (Oom.combine _ _ _ q6753 (And.right (And.right q2262)) q2261 :); have q6755 := (Oom.combine _ _ _ q6731 (@Oom.Laws.L_leRow _ _ (@Oom.C.add m _)) q6754 :);
     have q6756 := (Oom.combine _ _ _ q6694 q1692 (Oom.combine _ _ _ q6714 q6755 q2264) :); have q6757 := (Oom.combine _ _ _ q6661 q1590 (Oom.combine _ _ _ q6677 q1651 q6756) :); have q6758 := (Oom.combine _ _ _ q6630
     (Oom.combine _ _ _ q6646 q6757 q2270) q2274 :); have q6759 := (Oom.combine _ _ _ q6598 (Oom.combine _ _ _ q6613 q1478 q6758) q2276 :); have q6760 := (Oom.combine _ _ _ q6581 q6759 (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1397)) :);
     have q6761 := (Oom.combine _ _ _ q6549 (And.right (And.right q2279)) (Oom.combine _ _ _ q6564 q1395 q6760) :); have q6762 := (Oom.combine _ _ _ q6530 (@Oom.Laws.L_leRow _ _ (@Oom.C.add p _)) q6761 :);
     have q6763 := (Oom.combine _ _ _ q6495 q1278 (Oom.combine _ _ _ q6515 q6762 q2282) :); have q6764 := (Oom.combine _ _ _ q6463 (Oom.combine _ _ _ q6480 q1240 q6763) q2284 :); have q6765 := (Oom.combine _ _ _ q6430
     (Oom.combine _ _ _ q6447 q6764 q2289) q2290 :); have q6766 := (Oom.combine _ _ _ q6393 (Oom.combine _ _ _ q6412 q6765 q2292) q2296 :); have q6767 := (Oom.combine _ _ _ q6352 (Oom.combine _ _ _ q6373 q6766 q2301) q2302 :);
     have q6768 := (Oom.combine _ _ _ q6311 q978 (Oom.combine _ _ _ q6332 q6767 q2307) :); have q6769 := (Oom.combine _ _ _ q6268 (Oom.combine _ _ _ q6290 q6768 q2309) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q873)) :);
     have q6770 := (Oom.combine _ _ _ q6223 q840 (Oom.combine _ _ _ q6245 q871 q6769) :); have q6771 := (Oom.combine _ _ _ q6201 (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ m)) q6770 :); have q6772 := (Oom.combine _ _ _ q6154 q714
     (Oom.combine _ _ _ q6179 q5254 q6771) :); have q6773 := (Oom.combine _ _ _ q6112 q633 (Oom.combine _ _ _ q6133 q674 q6772) :); have q6774 := (Oom.combine _ _ _ q6091 (@Oom.Laws.L_leRow q10 _ (@Oom.sum_bound I _ _)) q6773 :);
     have q6775 := (Oom.combine _ _ _ q6056 q523 (Oom.combine _ _ _ q6074 q6774 q2319) :); have q6776 := (Oom.combine _ _ _ q6020 (Oom.combine _ _ _ q6039 q6775 q2324) q2325 :); have q6777 := (Oom.combine _ _ _ q6002 (Oom.Laws.L_num_up _ _
     (shield_eq 65536) 16 rfl) q6776 :); have q6778 := (Oom.combine _ _ _ q5961 (Oom.Laws.L_leRow _ _ (Oom.C.self (Nat.card I))) (Oom.combine _ _ _ q5983 q6777 q2327) :); have q6779 := (Oom.combine _ _ _ q5898
     (Oom.combine _ _ _ q5922 q5943 q6778) q5128 :); have q6780 := (Oom.combine _ _ _ q5147 (Oom.combine _ _ _ q5166 q5506 q5871) q6779 :); have q6781 := (Oom.combine _ _ _ q5068 (Oom.combine _ _ _ q5103 q2551 q5128) q6780 :);
     have q6782 := (Oom.combine _ _ _ q233 (Oom.combine _ _ _ q313 q2551 q5037) q6781 :); have q7041 := (Oom.combine _ _ _ q7040 q2190 (Oom.combine _ _ _ q4736 q2184 q5034) :); have q7042 := (Oom.combine _ _ _ q6972 (And.right q2155)
     (Oom.combine _ _ _ q7021 q2137 q7041) :); have q7043 := (Oom.combine _ _ _ q6879 (Oom.Laws.L_base q3) (Oom.combine _ _ _ q6922 q2151 q7042) :); have q7044 := (Oom.combine _ _ _ q6860 (Oom.Laws.L_leRow _ _ (Oom.C.self
     (Nat.card I))) q7043 :); have q8137 := (Oom.combine _ _ _ q8136 (And.right (And.right q2262)) q4401 :); have q8138 := (Oom.combine _ _ _ q8114 (@Oom.Laws.L_leRow _ _ (@Oom.C.add m _)) q8137 :);
     have q8139 := (Oom.combine _ _ _ q8075 q1692 (Oom.combine _ _ _ q8096 q8138 q2264) :); have q8140 := (Oom.combine _ _ _ q8030 q1590 (Oom.combine _ _ _ q8057 q1651 q8139) :); have q8141 := (Oom.combine _ _ _ q7994
     (Oom.combine _ _ _ q8013 q8140 q2270) q2274 :); have q8142 := (Oom.combine _ _ _ q7958 (Oom.combine _ _ _ q7975 q1478 q8141) q2276 :); have q8143 := (Oom.combine _ _ _ q7939 q8142 (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1397)) :);
     have q8144 := (Oom.combine _ _ _ q7903 (And.right (And.right q2279)) (Oom.combine _ _ _ q7920 q1395 q8143) :); have q8145 := (Oom.combine _ _ _ q7883 (@Oom.Laws.L_leRow _ _ (@Oom.C.add p _)) q8144 :);
     have q8146 := (Oom.combine _ _ _ q7845 q1278 (Oom.combine _ _ _ q7867 q8145 q2282) :); have q8147 := (Oom.combine _ _ _ q7811 (Oom.combine _ _ _ q7829 q1240 q8146) q2284 :); have q8148 := (Oom.combine _ _ _ q7773
     (Oom.combine _ _ _ q7793 q8147 q2289) q2290 :); have q8149 := (Oom.combine _ _ _ q7734 (Oom.combine _ _ _ q7754 q8148 q2292) q2296 :); have q8150 := (Oom.combine _ _ _ q7690 (Oom.combine _ _ _ q7712 q8149 q2301) q2302 :);
     have q8151 := (Oom.combine _ _ _ q7647 q978 (Oom.combine _ _ _ q7669 q8150 q2307) :); have q8152 := (Oom.combine _ _ _ q7602 (Oom.combine _ _ _ q7625 q8151 q2309) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q873)) :);
     have q8153 := (Oom.combine _ _ _ q7555 q840 (Oom.combine _ _ _ q7578 q871 q8152) :); have q8154 := (Oom.combine _ _ _ q7532 (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ m)) q8153 :); have q8155 := (Oom.combine _ _ _ q7483 q714
     (Oom.combine _ _ _ q7509 q5254 q8154) :); have q8156 := (Oom.combine _ _ _ q7439 q633 (Oom.combine _ _ _ q7461 q674 q8155) :); have q8157 := (Oom.combine _ _ _ q7417 (@Oom.Laws.L_leRow q10 _ (@Oom.sum_bound I _ _)) q8156 :);
     have q8158 := (Oom.combine _ _ _ q7379 q523 (Oom.combine _ _ _ q7399 q8157 q2319) :); have q8159 := (Oom.combine _ _ _ q7341 (Oom.combine _ _ _ q7361 q8158 q2324) q2325 :); have q8160 := (Oom.combine _ _ _ q7322 (Oom.Laws.L_num_up _ _
     (shield_eq 65536) 16 rfl) q8159 :); have q8161 := (Oom.combine _ _ _ q7274 q2183 (Oom.combine _ _ _ q7302 q2124 q8160) :); have q8162 := (Oom.combine _ _ _ q7226 q2137 (Oom.combine _ _ _ q7250 q2747 q8161) :);
     have q8163 := (Oom.combine _ _ _ q7125 q2151 (Oom.combine _ _ _ q7180 (And.right q2155) q8162) :); have q8164 := (Oom.combine _ _ _ q7078 q8163 (Oom.combine _ _ _ q4479 q2151 q5036) :); have q8277 := (Oom.combine _ _ _ q8276 q2137
     (Oom.combine _ _ _ q2746 q2747 q4425) :); have q8278 := (Oom.combine _ _ _ q8211 q2151 (Oom.combine _ _ _ q8245 (And.right q2155) q8277) :); have q8279 := (Oom.combine _ _ _ q8181 q8278 (Oom.combine _ _ _ q4479 q2151 q5036) :);
     have q8280 := (Oom.combine _ _ _ q6810 (Oom.combine _ _ _ q6839 q7044 q8164) q8279 :); have q8358 := (Oom.combine _ _ _ q8357 q7043 (Oom.combine _ _ _ q4479 q2151 q5036) :); have q8359 := (Oom.combine _ _ _ q8300
     (Oom.combine _ _ _ q8322 q8358 q8164) q8279 :); have q8360 := (Oom.combine _ _ _ q130 (Oom.combine _ _ _ q186 q6782 q8280) q8359 :); have q8454 := (Oom.combine _ _ _ q8408 (Oom.combine _ _ _ q8453 q6782 q8280) q8359 :);
     have q8455 := (Oom.combine _ _ _ q83 (Oom.combine _ _ _ q100 q101 q8360) (Oom.combine _ _ _ q8390 q101 q8454) :); have q8830 := (Oom.combine _ _ _ q8828 q8829 (Oom.combine _ _ _ q4799 q2124 q5033) :);
     have q8893 := (Oom.combine _ _ _ q8892 q8829 (Oom.combine _ _ _ q2893 q2124 q4424) :); have q8894 := (Oom.combine _ _ _ q8714 (Oom.combine _ _ _ q8767 q2179 q8830) (Oom.combine _ _ _ q8861 q2179 q8893) :);
     have q8895 := (Oom.combine _ _ _ q8689 q8894 (Oom.combine _ _ _ q4479 q2151 q5036) :); have q8994 := (Oom.combine _ _ _ q8993 (Oom.Laws.L_leRow _ _ (Oom.C.self (Nat.card I))) q8894 :); have q9174 := (Oom.combine _ _ _ q9173
     (Oom.Laws.L_leRow _ _ (Oom.C.self (Nat.card I))) (Oom.combine _ _ _ q8861 q2179 q8893) :); have q9222 := (Oom.combine _ _ _ q9221 q6777 (Oom.combine _ _ _ q8767 q2179 q8830) :); have q9223 := (Oom.combine _ _ _ q9197
     (Oom.Laws.L_leRow _ _ (Oom.C.self (Nat.card I))) q9222 :); have q9224 := (Oom.combine _ _ _ q9124 (Oom.combine _ _ _ q9155 q9174 q9223) q5128 :); have q9225 := (Oom.combine _ _ _ q9093 (Oom.combine _ _ _ q5166 q5506 q5871) q9224 :);
     have q9226 := (Oom.combine _ _ _ q9029 (Oom.combine _ _ _ q9071 q8994 q5128) q9225 :); have q9227 := (Oom.combine _ _ _ q8941 (Oom.combine _ _ _ q8968 q8994 q8279) q9226 :); have q9228 := (Oom.combine _ _ _ q8588
     (Oom.combine _ _ _ q8639 q8895 q8279) q9227 :); have q9507 := (Oom.combine _ _ _ q9446 (And.right q2155) (Oom.combine _ _ _ q9506 q2137 q8830) :); have q9609 := (Oom.combine _ _ _ q9575 (And.right q2155)
     (Oom.combine _ _ _ q9608 q2137 q8893) :); have q9610 := (Oom.combine _ _ _ q9321 (Oom.combine _ _ _ q9379 q2151 q9507) (Oom.combine _ _ _ q9539 q2151 q9609) :); have q9611 := (Oom.combine _ _ _ q9297 (Oom.Laws.L_leRow _ _ (Oom.C.self
     (Nat.card I))) q9610 :); have q9612 := (Oom.combine _ _ _ q8552 q9228 (Oom.combine _ _ _ q9272 q9611 q8279) :); have q9681 := (Oom.combine _ _ _ q9680 q9610 (Oom.combine _ _ _ q4479 q2151 q5036) :);
     have q9682 := (Oom.combine _ _ _ q8511 q9612 (Oom.combine _ _ _ q9636 q9681 q8279) :); have q9683 := (Oom.combine _ _ _ q60 q8455 (Oom.combine _ _ _ q8474 q101 q9682) :); have q9803 := (Oom.combine _ _ _ q9802
     (Oom.combine _ _ _ q5166 q5506 q5871) (Oom.combine _ _ _ q9071 q8994 q5128) :); have q9804 := (Oom.combine _ _ _ q9783 (Oom.combine _ _ _ q8968 q8994 q8279) q9803 :); have q9805 := (Oom.combine _ _ _ q9757
     (Oom.combine _ _ _ q8639 q8895 q8279) q9804 :); have q9806 := (Oom.combine _ _ _ q9737 q9805 (Oom.combine _ _ _ q9272 q9611 q8279) :); have q9807 := (Oom.combine _ _ _ q9716 q9806 (Oom.combine _ _ _ q9636 q9681 q8279) :);
     (Oom.combine _ _ _ q47 q9683 (Oom.combine _ _ _ q9698 q101 q9807) :)
   exact Nat.le_of_not_gt q9809)

lemma aggregate_power (s : I → Score m p) :
    (2 : ℚ) ^ (aggregate s).exp.val = ∏ i, (2 : ℚ) ^ (s i).exp.val := by
  change (2 : ℚ) ^ (∑ i, (s i).exp.val) = _
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.prod_insert h, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ih]

lemma aggregate_room (s : I → Score m p) :
    (aggregate s).room.val = ∑ i, (s i).room.val := rfl

lemma aggregate_meter (s : I → Score m p) :
    (aggregate s).meter = ∑ i, (s i).meter := by
  funext a b
  rw [Finset.sum_apply, Finset.sum_apply]
  rfl

lemma aggregate_ticks (s : I → Score m p) :
    ticks (aggregate s).meter = ∑ i, ticks (s i).meter := by
  simp only [aggregate_meter, ticks, Finset.sum_apply]
  rw [Finset.sum_comm (γ := I)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Score-dependent part of the quotation -/
def fee (c : Scale) (hop : ℕ) (s : Score m p) : ℝ :=
  (toll c : ℝ) * ticks s.meter - s.room.val * (hop : ℝ)

lemma aggregate_fee (c : Scale) (hop : ℕ) (s : I → Score m p) :
    fee c hop (aggregate s) = ∑ i, fee c hop (s i) := by
  simp only [fee, aggregate_ticks, aggregate_room, Nat.cast_sum,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

lemma sum_quote (c : Scale) (hop : ℕ) (base : ℕ) (s : I → Score m p) :
    ∑ i, ((base : ℝ) + fee c hop (s i)) =
      ↑(Nat.card I * base) + fee c hop (aggregate s) := by
  rw [aggregate_fee, Finset.sum_add_distrib]
  simp [Nat.card_eq_fintype_card]

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
