-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Local
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Repair
import OAI.Logic.Equiv.ApplyEq

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

abbrev Slots (B b : ℕ) := Fin B × Fin b

/-- Slot layout and mixer. -/
structure Frame (t b B m n : ℕ) where
  /-- Address interpreted as digit (bucket) plus sub-address. -/
  split : Fin n ≃ Slots t m
  high : Monotone fun i => (split i).1
  /-- Reading the split: free for binary arities. -/
  split_cost : Gates (fun i => split i) 0
  /-- Interpret row slots as bucket slots. -/
  place : Slots B b ≃ Slots t m
  /-- Which bucket for each index in row. -/
  color : Fin b → Fin t
  sorted : Monotone color
  place_color (p) : (place p).1 = color p.2
  /-- Fixed mixing permutation between sorts (pullback). -/
  weave : Equiv.Perm (Slots B b)
  mixing : Mixer t weave

variable {t b B m n w : ℕ}

private lemma high_split (t m : ℕ) :
    Monotone (fun i : Fin (t * m) => (finProdFinEquiv.symm i).1) := by
  intro i j h
  exact Nat.div_le_div_right h

private lemma split_cost (t m : ℕ) (pm : 0 < m) (hm : Binary m) :
    Gates (fun i : Fin (t * m) => finProdFinEquiv.symm i) 0 := by
  obtain ⟨k, rfl⟩ := hm.resolve_left pm.ne'
  change Gates (fun i : Fin (t * 2 ^ k) =>
    ((⟨i.val / 2 ^ k, i.divNat.isLt⟩ : Fin t), (⟨i.val % 2 ^ k, i.modNat.isLt⟩ : Fin (2 ^ k)))) _
  (suffices q0 : 0 + 0 + 0 + (0 + 0 + 0) ≤ 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q2 := t * 2 ^ k
      have q3 := @Cost.map _ _ _ _ _ _ _ _ (fun s => s) _ (@Cost.own (Fin q2) instBusFin) (@Gates.fin_val q2)
      have q4 := @Cost.fin _ _ _ _ (fun s => s.val / 2 ^ k) (fun (q1 : Fin q2) => @Fin.isLt t (Fin.divNat q1)) (Cost.map q3 (Gates.divTwo k))
      have q6 := fun (q5 : Fin q2) => @Fin.isLt (2 ^ k) (Fin.modNat q5)
      have q7 := @Cost.fin (Fin q2) (Deck.own (Fin q2)) (2 ^ k) (0 + 0 + 0) (fun s => s.val % 2 ^ k) q6 (Cost.map q3 (Gates.modTwo k))
      exact Cost.le (Cost.pair q4 q7) q0)); (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0 + (0 + 0 + 0)))
                                             have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                             have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L (0 + 0 + 0 + (0 + 0 + 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                             have q7 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
                                             have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                             have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                             have q11 := Oom.fuse_pos _ _ _ _ _ _ q10 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                             have q12 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                             have q15 := Oom.fuse_neg _ _ _ _ _ _ q14 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q11
                                             have q16 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                             have q17 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q18 := Oom.fuse_pos _ _ _ _ _ _ q17 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                             have q19 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q18
                                             have q20 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q22 := Oom.fuse_neg _ _ _ _ _ _ q21 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q11
                                             have q23 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q16) q22 q19
                                             have q24 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q26 := Oom.fuse_pos _ _ _ _ _ _ q25 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q23)
                                             have q27 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q26
                                             have q28 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                               (And.right q7) q15 q27
                                             have q29 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q31 := Oom.fuse_pos _ _ _ _ _ _ q30 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q28)
                                             have q32 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl false false q31
                                             have q34 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (0 + 0 + 0 + (0 + 0 + 0))) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                             have q38 := fun (q1 : Nat.lt 0 (0 + 0 + 0 + (0 + 0 + 0))) => have q33 := (Oom.FM.Forward.toHolds _ _ (And.right (@Oom.Laws.L_ltRow _ _ q1)) :); have q36 := (Oom.fuse_pos _ _ _ _ _ _ q35
                                               (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q33 :);
                                               (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0 + (0 + 0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 0)) Oom.dotZ)))) _ _
                                                  (And.right (And.right q2)) q32 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q29 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q28))) q36 :)
                                             exact Nat.le_of_not_gt q38)

/-- Row layout: `s` consecutive slots per bucket. -/
lemma frame {s : ℕ} (ht : 256 ≤ t) (hb : b = t ^ 128) (pb : b = t * s)
    (hB : 0 < B) (hm : m = B * s) (bm : Binary m) (hn : n = t * m) :
    Nonempty (Frame t b B m n) := by
  subst n; subst m
  rw [pb] at hb ⊢
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  obtain ⟨σ, hσ⟩ := mixer (I := Fin B) ht hb
  let swap : (Fin B × Slots t s) ≃ (Fin t × Slots B s) :=
    ⟨(fun x => (x.2.1, x.1, x.2.2)), (fun x => (x.2.1, x.1, x.2.2)), fun _ => rfl, fun _ => rfl⟩
  exact ⟨{
    split := finProdFinEquiv.symm
    high := high_split _ _
    split_cost := split_cost _ _ (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := B * s
                                      let q4 := Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L t) Oom.dotZ)
                                      let q6 := Oom.dot (Int.negSucc 127) (Oom.L t) Oom.dotZ
                                      let q7 := Oom.dot (Int.negSucc 0) Oom.dotU q6
                                      have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 1025)
                                      have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L t) (Int.negSucc 127) (Int.ofNat 1) rfl
                                      have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 0) rfl
                                      have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 127) (Int.ofNat 1017)
                                      have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L t) (Int.negSucc 126) (Int.ofNat 1) rfl
                                      have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 0) rfl
                                      have q20 := fun (q3 : Oom.Miss false q4 → False) (q5 : Oom.Miss false q7 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 126) (Oom.L t) Oom.dotZ)) → False) => have q18 := (fun
                                        (q9 : Oom.Holds false q4) => have q13 := (Oom.fuse_pos _ _ _ _ _ _ q12 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q9 :); have q17 := (Oom.fuse_pos _ _ _ _ _ _ q16 rfl rfl rfl false _
                                        (Oom.miss_neg false (Int.negSucc 0) rfl) q9 :); (q5 q13 q17 :) :); (Oom.pivot _ _ (fun (q8 : Oom.Miss false q4) => q3 q8) q18 :)
                                      have q23 := fun (q21 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L t) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ ht
                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q21)
                                      have q24 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                      have q25 := Oom.fuse_left _ _ _ _ _ _ q24 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.L t) (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 8) rfl
                                      have q28 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                      have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 8) (Int.negSucc 7) (Int.ofNat 0) rfl
                                      have q31 := Oom.fuse_pos _ _ _ _ _ _ q30 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 256 rfl 8 rfl))
                                      have q32 := Oom.fuse_neg _ _ _ _ _ _ q27 rfl rfl rfl false false q31
                                      let q34 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L s) (Oom.dot (Int.negSucc 126) (Oom.L t) Oom.dotZ))
                                      let q36 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L s) Oom.dotZ)
                                      have q41 := Oom.fuse_right _ _ _ _ _ _ q28 (Oom.L t) (Int.negSucc 126) (Int.negSucc 126) rfl
                                      have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.L s) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                      have q47 := fun (q33 : Oom.Miss false q34 → Oom.Miss false q7 → False) (q35 : Oom.Miss false q36 → False) (q37 : Oom.Miss false q7) (q38 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                        (Int.negSucc 126) (Oom.L t) Oom.dotZ))) => have q45 := (fun (q40 : Oom.Holds false q34) => have q44 := (Oom.fuse_pos _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                        (@Eq.refl Bool true) false _ q38 q40 :); (q35 q44 :) :); (Oom.pivot _ _ (fun (q39 : Oom.Miss false q34) => q33 q39 q37) q45 :)
                                      let q49 := Oom.L (t * s)
                                      let q50 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q49 q6)
                                      have q56 := Oom.fuse_both _ _ _ _ _ _ q28 (Oom.L t) (Int.ofNat 1) (Int.negSucc 127) (Int.negSucc 126) rfl
                                      have q57 := Oom.fuse_left _ _ _ _ _ _ q56 (Oom.L s) (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                      have q61 := Oom.fuse_right _ _ _ _ _ _ q28 (Oom.L t) (Int.negSucc 127) (Int.negSucc 127) rfl
                                      have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                      have q67 := fun (q48 : Oom.Miss false q50 → False) (q51 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q49 (Oom.dot (Int.ofNat 1) (Oom.L s) (Oom.dot (Int.ofNat 1)
                                        (Oom.L t) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q49 Oom.dotZ)) → False) (q52 : Oom.Miss false q34) (q53 : Oom.Miss false q7) => have q65 := (fun
                                        (q55 : Oom.Holds false q50) => have q60 := (Oom.fuse_pos _ _ _ _ _ _ q59 rfl rfl rfl false _ q52 q55 :); have q64 := (Oom.fuse_pos _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                        (@Eq.refl Bool true) false _ q53 q55 :); (q51 q60 q64 :) :); (Oom.pivot _ _ (fun (q54 : Oom.Miss false q50) => q48 q54) q65 :)
                                      let q69 := Oom.L (t ^ 128)
                                      have q71 := fun (q68 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q49 (Oom.dot (Int.negSucc 0) q69 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ hb))
                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q69 q49 _ _ rfl) q68)
                                      have q72 := Oom.fuse_right _ _ _ _ _ _ q24 (Oom.L t) (Int.negSucc 127) (Int.ofNat 128) rfl
                                      have q73 := Oom.fuse_left _ _ _ _ _ _ q72 q69 (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 q49 (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                      have q76 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L t) (Int.ofNat 128) (Int.negSucc 127) rfl
                                      have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q69 (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                      have q79 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (t ^ 128)) _ (@Eq.refl ℕ 128) (@Eq.refl Bool true)
                                      have q80 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q69 q6)) q79
                                      have q81 := Oom.fuse_pos _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q80
                                      have q82 := Oom.fuse_neg _ _ _ _ _ _ q75 rfl rfl rfl false false q81
                                      have q86 := fun (q83 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q49 (Oom.dot (Int.ofNat 1) (Oom.L s) (Oom.dot (Int.ofNat 1) (Oom.L t) Oom.dotZ))))) (q84 : Oom.Miss false
                                        (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q49 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (t * s))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q49 _ _ _
                                        (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q83) q84
                                      have q87 := Oom.combine _ _ _ q67 (Oom.FM.Forward.lift1 _ _ q71 q82) q86
                                      let q90 := Oom.dot (Int.negSucc 0) (Oom.L B) (Oom.dot (Int.negSucc 0) (Oom.L s) Oom.dotZ)
                                      have q95 := Oom.fuse_left _ _ _ _ _ _ q28 (Oom.L s) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                      have q101 := fun (q88 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L B) Oom.dotZ)) → False) (q89 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                        (Int.negSucc 0) (Oom.L B) Oom.dotZ)) → Oom.Miss false q36 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q90) → False) (q91 : Oom.Miss false q36) => have q93 := (fun (q92 : Oom.Miss false (Oom.dot
                                        (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L B) Oom.dotZ))) => q88 q92 :); have q100 := (fun (q94 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
                                        (Oom.L B) Oom.dotZ))) => have q98 := (Oom.fuse_pos _ _ _ _ _ _ q97 rfl rfl rfl false _ q91 q94 :); (q89 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q28 _ _ _
                                        (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q94) q91 q98 :) :); (Oom.pivot _ _ q93 q100 :)
                                      let q103 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) q90)
                                      have q111 := Oom.fuse_right _ _ _ _ _ _ q28 (Oom.L s) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q112 := Oom.fuse_right _ _ _ _ _ _ q111 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                      have q117 := fun (q102 : Oom.Miss false q103 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L B) Oom.dotZ)) → Oom.Miss false q36 → False) (q104 : Oom.Miss false
                                        (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ)) → False) (q105 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L B) Oom.dotZ)))
                                        (q106 : Oom.Miss false q36) (q107 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q90)) => have q109 := (fun (q108 : Oom.Miss false q103) => q102 q108 q105 q106 :); have q116 := (fun
                                        (q110 : Oom.Holds false q103) => have q115 := (Oom.fuse_pos _ _ _ _ _ _ q114 rfl rfl rfl false _ q107 q110 :); (q104 q115 :) :); (Oom.pivot _ _ q109 q116 :)
                                      have q118 := Oom.fuse_left _ _ _ _ _ _ q24 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q121 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                      have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                      have q123 := Oom.fuse_pos _ _ _ _ _ _ q122 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                      have q124 := Oom.fuse_neg _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q123
                                      have q129 := fun (q1 : Nat.le q2 0) => have q125 := (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.ofNat 1)
                                        (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1) q124 :); have q126 := (Oom.combine _ _ _ q117 (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q2)) q125 :); have q127 := (Oom.combine _ _ _ q101 (And.right
                                        (Oom.Laws.L_ltRow _ _ hB)) q126 :); (Oom.combine _ _ _ q20 (Oom.FM.Forward.lift1 _ _ q23 q32) (Oom.combine _ _ _ q47 q87 q127) :)
                                      exact Nat.lt_of_not_ge q129)) bm
    place := (Equiv.prodCongr (.refl _) finProdFinEquiv.symm).trans
      (swap.trans (Equiv.prodCongr (.refl _) finProdFinEquiv))
    color := fun i => (finProdFinEquiv.symm i).1
    sorted := high_split _ _
    place_color := fun _ => rfl
    weave := σ
    mixing := hσ }⟩

namespace Frame
variable (f : Frame t b B m n)

def readKey (x : Fin n) := f.split x

lemma read_gates : Gates f.readKey 0 := f.split_cost

/-- Bucket from a record's address field. -/
def key (x : Rec n w) := (f.readKey x.1).1

/-- Source records in row layout. -/
def input (c : Call n w) : Rows B b n w :=
  fun p =>
    let i := f.split.symm (f.place p)
    (c.dst i, c.src i)

/-- Required records in bucket layout. -/
def target (c : Call n w) : Slots t m → Rec n w :=
  fun p => (f.split.symm p, c.tgt (f.split.symm p))

/-- Validity as equality of record bags. -/
lemma valid_iff (c : Call n w) : c.Valid ↔ Same (f.input c) (f.target c) := by
  suffices h : c.Valid ↔ Same (fun i => (c.dst i, c.src i)) (fun i => (i, c.tgt i)) by
    have inEq : Same (f.input c) _ := Same.pull (fun i => (c.dst i, c.src i))
      (f.place.trans f.split.symm)
    have targEq : Same (f.target c) _ := Same.pull (fun i => (i, c.tgt i)) f.split.symm
    exact h.trans ⟨fun s => inEq.trans (s.trans targEq.symm), fun s =>
      inEq.symm.trans (s.trans targEq)⟩
  constructor
  · exact fun v => ⟨Equiv.ofBijective _ v.1, fun i => Prod.ext rfl (v.2 i).symm⟩
  · rintro ⟨e, g⟩
    have d : c.dst = ⇑e := funext fun i => congrArg Prod.fst (g i)
    unfold Call.Valid; rw [d]
    exact ⟨e.bijective, fun i => congrArg Prod.snd (g i).symm⟩

lemma key_target (c : Call n w) (p) : f.key (f.target c p) = p.1 :=
  congrArg Prod.fst (f.split.apply_symm_apply p)

lemma want_same (c : Call n w) :
    Same (fun p => f.key (f.target c p)) (fun p : Slots B b => f.color p.2) :=
  Same.symm ⟨f.place, fun p => (f.place_color p).symm.trans (f.key_target c _).symm⟩

section Child
variable (c : Call n w) (z : Slots t m → Rec n w)

/-- One child call for each leading digit. -/
def child (i : Fin t) : Call m w :=
  ⟨(fun j => (f.readKey (z (i, j)).1).2),
    (fun j => (z (i, j)).2),
    (fun j => c.tgt (f.split.symm (i, j)))⟩

/-- Bucket check. -/
def buck := ∀ p, f.key (z p) = p.1

/-- If buckets check out, child validity means the right records are present. -/
lemma child_iff (ok : f.buck z) :
    (∀ i, (f.child c z i).Valid) ↔ Same z (f.target c) := by
  let d i := (f.child c z i).dst
  constructor
  · intro good
    refine Same.row (fun i => ⟨Equiv.ofBijective (d i) (good i).1, fun j => Prod.ext ?_ ?_⟩)
    · change (z (i, j)).1 = f.split.symm (i, d i j)
      exact f.split.apply_eq_iff_eq_symm.mp (Prod.ext (ok _) rfl)
    · exact ((good i).2 j).symm
  · rintro ⟨e, r⟩
    intro i
    have eij j : e (i, j) = (i, d i j) := by
      suffices e (i, j) = f.split (z (i, j)).1 from this.trans (Prod.ext (ok _) rfl)
      rw [r]; exact (f.split.apply_symm_apply _).symm
    constructor
    · refine Finite.injective_iff_bijective.mp (fun j k eq => ?_)
      change d i j = d i k at eq
      have g : e (i, j) = e (i, k) := by rw [eij, eij, eq]
      exact congrArg Prod.snd (e.injective g)
    · intro j
      have h := r (i, j)
      rw [eij] at h
      exact congrArg Prod.snd h.symm

end Child

/-- Two tables for the two row sorts. -/
abbrev Witness (B b n w : ℕ) :=
  Table B b n w × Table B b n w

/-- Apply mixing permutation. -/
def woven (s : Table B b n w) (p : Slots B b) :=
  s.1 (f.weave p)

def first (c : Call n w) := Local.sort (f.input c)

def second (c : Call n w) := Local.sort (f.woven (f.first c))

/-- True tables. -/
def witness (c : Call n w) : Witness B b n w := (f.first c, f.second c)

lemma second_same (c : Call n w) : Same (f.second c).1 (f.input c) :=
  (Local.same _).trans
    ((Same.pull (f.first c).1 f.weave).trans (Local.same _))

lemma sorted_key (x : Rows B b n w) :
    Sorted (fun p => f.key ((Local.sort x).1 p)) :=
  fun i => f.high.comp (Local.sorted x i)

/-- Repair sparse bucket mistakes and read out buckets. -/
def correct (y : Rows B b n w) : Slots t m → Rec n w :=
  let z := repair (Nat.card (Slots B b) / t ^ 8)
    (fun p => f.color p.2) (fun p => f.key (y p)) y
  fun p => z (f.place.symm p)

lemma correct_same (y : Rows B b n w) : Same (f.correct y) y :=
  (Same.pull _ f.place.symm).trans
    (repair_same (Nat.card (Slots B b) / t ^ 8)
      (fun p : Slots B b => f.color p.2) (fun p => f.key (y p)) y)

/-- For valid call, bucket populations are correct and the mixer
gives sparse mistakes, so repair works. -/
lemma buck_correct (c : Call n w) (h : c.Valid) :
    f.buck (f.correct (f.second c).1) := by
  have s := (((f.second_same c).trans ((f.valid_iff _).mp h)).map f.key).trans (f.want_same c)
  have err : pop (fun p => f.key ((f.second c).1 p) ≠ f.color p.2) ≤
      Nat.card (Slots B b) / t ^ 8 :=
    f.mixing (f.sorted_key (f.input c)) (f.sorted_key _) f.sorted
      (fun i => (Local.row (f.woven (f.first c)) i).map f.key) s
  intro p
  exact (repair_ok _ _ _ _ s err (f.place.symm p)).trans
    ((f.place_color _).symm.trans (congrArg Prod.fst (f.place.apply_symm_apply p)))

/-- Having used correct tables, it remains to check buckets and child calls. -/
lemma buckets_iff (c : Call n w) :
    let z := f.correct (f.second c).1
    f.buck z ∧ (∀ i, (f.child c z i).Valid) ↔ c.Valid := by
  have s := (f.correct_same _).trans (f.second_same c)
  constructor
  · rintro ⟨b, v⟩
    exact (f.valid_iff c).mpr (s.symm.trans ((f.child_iff _ _ b).mp v))
  · intro v
    have b := f.buck_correct c v
    exact ⟨b, (f.child_iff _ _ b).mpr (s.trans ((f.valid_iff c).mp v))⟩

end Frame

section Join
variable {α : Type}

def concat (x : Fin n → α) (y : Fin m → α) : Fin (n + m) → α :=
  fun i => if h : i.val < n then x ⟨_, h⟩ else y ⟨i.val - n, by omega⟩

lemma concat_gates [Bus α] :
    Gates (fun p : (Fin n → α) × (Fin m → α) => concat p.1 p.2) 0 := by
  (suffices q0 : (tally fun (i : Fin (n + m)) => if h : i.val < n then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat (nat_lit 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @Finite.of_fintype (Fin (n + m)) (Fin.fintype (n + m))
      have q4 := @Cost.own ((Fin n → α) × (Fin m → α)) instBusProd
      have q13 := fun (q2 : Fin (n + m)) => have q6 := (fun (q3 : q2.val < n) => Cost.eval (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q4) (⟨q2.val, q3⟩) :); let q8 := (q2.val - n :); have q12 := (fun (q7 : ¬q2.val < n) =>
        have q10 := (Decidable.byContradiction (fun (q9 : ¬q8 < m) => (by omega : False)) :); (Cost.eval (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q4) (⟨q8, q10⟩) :) :); (Cost.staticD _ _ _ _ _ q6 q12 :)
      exact @Cost.le ((Fin n → α) × (Fin m → α)) (tally fun (i : Fin (n + m)) => if h : i.val < n then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) 0 (Fin (n + m) → α) _ (Deck.own ((Fin n → α) × (Fin m → α))) (fun p =>
        concat p.1 p.2) (@Cost.lam _ _ _ q1 _ _ _ _ q13) q0)); 
                 (set_option backward.isDefEq.respectTransparency false in
                  let q2 := n + m
                  have q3 := @Finite.of_fintype (Fin q2) (Fin.fintype q2)
                  let q4 := tally fun (i : Fin q2) => if h : i.val < n then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
                  have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                  let q6 := @Oom.L (@Finset.sum (Fin q2) ℕ _ (@Finset.univ (Fin q2) (Fintype.ofFinite (Fin q2))) (fun i => if h : i.val < n then 0 else 0))
                  have q7 := Oom.fuse_left _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                  let q8 := Oom.L q4
                  have q9 := Oom.fuse_cancel _ _ _ _ _ _ q7 q8 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                  let q11 := peak fun (i : Fin q2) => if h : i.val < n then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
                  let q12 := Nat.card (Fin q2) * q11
                  have q13 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q12))
                  have q20 := fun (q14 : Fin q2) => have q15 := (@dite_up (q14.val < n) (Nat.decLt q14.val n) (fun h => 0) (fun h => 0) :); have q17 := (peak_le (fun (q16 : PLift (q14.val < n)) => Nat.le_refl 0) :); have q19 := (peak_le
                    (fun (q18 : PLift ¬q14.val < n) => Nat.le_refl 0) :); (Nat.le_trans q15 (Oom.Push.maxi _ _ _ _ q17 q19) :)
                  have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                  have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                  have q24 := Oom.fuse_pos _ _ _ _ _ _ q23 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                  have q25 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.L (max 0 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q28 := Oom.fuse_neg _ _ _ _ _ _ q27 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q24
                  have q29 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                    (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max 0 0))) q28 q28
                  have q30 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                  have q32 := Oom.fuse_pos _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q29)
                  have q33 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                  let q34 := Oom.L q11
                  have q35 := Oom.fuse_cancel _ _ _ _ _ _ q33 q34 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                  have q37 := Oom.fuse_neg _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q32
                  have q38 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q34 (Oom.dot (Int.ofNat 1) (Oom.L (max 0 0)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q20)) q37
                  have q39 := Oom.fuse_cancel _ _ _ _ _ _ q21 q34 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q41 := Oom.fuse_pos _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q38)
                  let q42 := Oom.L q12
                  let q43 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 Oom.dotZ)
                  have q44 := Oom.FM.Forward.constImp (Oom.Miss false q43) _ q41
                  have q45 := Oom.FM.Forward.lift2 (Oom.Miss false q43) _ _ (And.right q13) (@Oom.FM.Forward.trivialImp _) q44
                  have q46 := Oom.fuse_cancel _ _ _ _ _ _ q21 q42 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                  have q48 := Oom.fuse_pos _ _ _ _ _ _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q45)
                  have q49 := Oom.fuse_left _ _ _ _ _ _ q5 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                  have q52 := Oom.fuse_neg _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q48
                  have q53 := @Oom.sum_bound (Fin q2) (Fintype.ofFinite (Fin q2)) (fun i => if h : i.val < n then 0 else 0)
                  have q54 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) q42 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q53) q52
                  have q55 := Oom.fuse_cancel _ _ _ _ _ _ q21 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                  have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q54)
                  have q58 := Oom.fuse_neg _ _ _ _ _ _ q10 rfl rfl rfl false false q57
                  have q60 := Oom.fuse_cancel _ _ _ _ _ _ q21 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q64 := fun (q1 : Nat.lt 0 q4) => have q59 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q62 := (Oom.fuse_pos _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true)
                    (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q59 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ)))) _
                                                                                                     (@Oom.Laws.L_leRow q4 _ (@Oom.eq_le q4 _ rfl)) q58 q62 :)
                  exact Nat.le_of_not_gt q64)

lemma concat_all {P : α → Prop} (x : Fin n → α) (y : Fin m → α) :
    (∀ i, P (concat x y i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (y i) := by
  unfold concat
  constructor
  · intro h
    constructor
    · intro i; simpa using h ⟨i, by omega⟩
    · intro i; simpa using h ⟨n + i, by omega⟩
  · rintro ⟨hx, hy⟩ i
    split
    · exact hx _
    · exact hy _

end Join

namespace Frame
variable (f : Frame t b B m n)

/-- Output ordinary check, sort calls, recursive calls. -/
def run (c : Call n w) (u : Witness B b n w) :
    Prop × (Fin (B + B) → Call b (4 * w)) × (Fin t → Call m w) :=
  let z := f.correct u.2.1
  (Local.check u.1 ∧ Local.check u.2 ∧ f.buck z,
    concat (Local.socket (f.input c) u.1) (Local.socket (f.woven u.1) u.2),
    f.child c z)

lemma run_verify (h : Nat.clog 2 n ≤ w) (c : Call n w) (u : Witness B b n w) :
    ((f.run c u).1 ∧ (∀ i, ((f.run c u).2.1 i).Valid) ∧ (∀ i, ((f.run c u).2.2 i).Valid))
      ↔ u = f.witness c ∧ c.Valid := by
  simp only [run, concat_all]
  constructor
  · obtain ⟨a, b⟩ := u
    rintro ⟨⟨h1, h2, ok⟩, ⟨v1, v2⟩, v⟩
    have ea : a = f.first c := (Local.verify _ _ h).mp ⟨h1, v1⟩
    subst a
    have eb : b = f.second c := (Local.verify _ _ h).mp ⟨h2, v2⟩
    subst b
    exact ⟨rfl, (f.buckets_iff c).mp ⟨ok, v⟩⟩
  · rintro ⟨rfl, v⟩
    obtain ⟨h1, v1⟩ := (Local.verify (f.input c) _ h).mpr rfl
    obtain ⟨h2, v2⟩ := (Local.verify (f.woven (f.first c)) _ h).mpr rfl
    obtain ⟨ok, g⟩ := (f.buckets_iff c).mpr v
    exact ⟨⟨h1, h2, ok⟩, ⟨v1, v2⟩, g⟩

set_option maxHeartbeats 4000000 in
private lemma correct_gates (ht : 256 ≤ t) (hb : b = t ^ 128)
    (hB : 0 < B) (hn : n = B * b)
    (hw : Nat.clog 2 n ≤ w) :
    Gates (fun y : Rows B b n w => f.correct y) (2 ^ shield 1001000 * n * w) := by
  (suffices q0 : ((tally fun (i : Fin B × Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width (Fin t) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + compactCost (Fin B × Fin b) (Fin t) + ((OfNat.ofNat (nat_lit 0) + tally fun (i : Fin B × Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + compactCost (Fin B × Fin b)
     (Fin t) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + compactCost (Fin B × Fin b) (Rec n w))) + pairCost { j : Fin (Nat.card (Fin B × Fin b)) // j.val < Nat.card (Slots B b) / t ^ OfNat.ofNat (nat_lit 8) } (Fin t)
     (Rec n w)) + compactCost (Fin B × Fin b) (Rec n w)) + tally fun (i : Slots t m) => OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat (nat_lit 2) ^ shield (OfNat.ofNat (nat_lit 1001000)) * n * w from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Finite.instProd _ _ (@Finite.of_fintype (Fin B) (Fin.fintype B)) (@Finite.of_fintype (Fin b) (Fin.fintype b))
      have q8 := fun (q2 : Fin B × Fin b) => have q3 := (@Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (Rows B b n w) instBusForall) q2 :); have q4 := (Cost.fst (Cost.map (Cost.fst q3) (@read_gates t b B m n f)) :); have q5 := (@Cost.const
        (Rows B b n w) (Fin t) instBusFin (Deck.own (Rows B b n w)) (f.color q2.2) :); have q6 := (@Cost.pair _ _ _ _ _ _ _ _ (fun s => key f (s q2)) _ q4 q5 :); have q7 := (Cost.map q6 (@Gates.eq_pin _ _ (@instFinitePinFin t)) :);
        (Cost.map q7 Gates.notProp :)
      have q10 := @Cost.weaken _ _ _ (Fin B × Fin b → Prop) _ instBusForall _ (fun s => s) (@Cost.own (Rows B b n w) instBusForall) (fun s i => key f (s i) ≠ f.color i.2)
      have q12 := fun (q9 : Fin B × Fin b) => have q11 := (Cost.map (Cost.fst (Cost.eval q10 q9)) (@read_gates t b B m n f) :); (Cost.fst q11 :)
      have q13 := @Cost.lam (Rows B b n w) (Fin B × Fin b) (Deck.add (Deck.own (Rows B b n w)) fun s i => key f (s i) ≠ f.color i.2) q1 (fun i => Fin t) _ (fun s i => key f (s i)) (fun i => 0 + 0) q12
      have q14 := @pack_gates _ _ q1 pairAPI _ (@instFinitePinFin t)
      have q15 := Cost.map (Cost.pair (@Cost.last _ _ _ _ _) q13) q14
      have q17 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin w) (Fin.fintype w)) (fun (q16 : Fin w) => instFinitePinBool)
      have q18 := @instFinitePinProd _ _ _ _ (@instFinitePinFin n) q17
      have q19 := Cost.map (@Cost.pair _ _ _ _ _ _ _ _ _ _ (@Cost.last _ _ _ _ _) q10) (@pack_gates _ _ q1 pairAPI _ q18)
      have q20 := @Cost.last (Rows B b n w) (Fin B × Fin b → Prop) instBusForall (Deck.own (Rows B b n w)) (fun s i => key f (s i) ≠ f.color i.2)
      have q21 := @Cost.const (Rows B b n w) (Fin B × Fin b → Fin t) instBusForall (Deck.add (Deck.own (Rows B b n w)) fun s i => key f (s i) ≠ f.color i.2) (fun p => f.color p.2)
      have q22 := Cost.pair (Cost.map (Cost.pair q20 q21) q14) (Cost.pair q15 q19)
      have q23 := @zone_gates _ _ _ _ (@instFinitePinFin t) ((fun j => j.val < Nat.card (Slots B b) / t ^ 8 : (Fin (Nat.card (Fin B × Fin b)) → Prop)) :) (@repair._proof_1 (Fin B × Fin b)) _ q18
      have q24 := Cost.pair (@Cost.last _ _ _ _ _) (Cost.map q22 q23)
      have q25 := Cost.map q24 (@unpack_gates _ _ q1 pairAPI _ q18)
      have q26 := @Finite.instProd _ _ (@Finite.of_fintype (Fin t) (Fin.fintype t)) (@Finite.of_fintype (Fin m) (Fin.fintype m))
      have q28 := @instFinitePinFin t
      have q29 := @Cost.last (Rows B b n w) (Fin B × Fin b → Rec n w) instBusForall (Deck.own (Rows B b n w)) ((fun s => repair (Nat.card (Slots B b) / t ^ 8) (fun p => f.color p.2) (fun p => key f
        (s p)) s : (Rows B b n w → Fin B × Fin b → Rec n w)) :)
      have q31 := fun (q27 : Slots t m) => Cost.eval q29 (DFunLike.coe (Equiv.symm f.place) q27)
      have q32 := @Cost.bind _ _ _ _ _ _ _ _ ((fun s => repair (Nat.card (Slots B b) / t ^ 8) (fun p => f.color p.2) (fun p => key f (s p)) s : (Rows B b n w → Fin B × Fin b → Rec n w)) :) _ (Cost.bind (@Cost.lam _ _ _ q1 _ _ _ _ q8) q25)
        (@Cost.lam _ _ _ q26 _ _ _ _ q31)
      exact @Cost.le _ _ _ _ _ _ (fun y => correct f y) q32 q0))
  have hc : Nat.card (Fin B × Fin b) = n := by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod (Fin B) (Fin b)))
                                                have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                have q4 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q5 := Oom.fuse_right _ _ _ _ _ _ q4 (Oom.L t) (Int.ofNat 128) (Int.negSucc 127) rfl
                                                let q6 := Oom.L (Nat.card (Fin B) * Nat.card (Fin b))
                                                have q7 := Oom.fuse_left _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                let q8 := Oom.L (Nat.card (Fin B × Fin b))
                                                have q9 := Oom.fuse_cancel _ _ _ _ _ _ q7 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L t) (Int.negSucc 127) (Int.ofNat 128) rfl
                                                have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                let q17 := Oom.L (Nat.card (Fin b))
                                                let q18 := Oom.L (Nat.card (Fin B))
                                                let q20 := Oom.dot (Int.negSucc 0) q6 Oom.dotZ
                                                have q21 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin B) * Nat.card (Fin b)))
                                                have q23 := fun (q16 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.ofNat 1) q18 Oom.dotZ))))) (q19 : Oom.Miss false
                                                  (Oom.dot (Int.negSucc 0) Oom.dotU q20)) => And.left q21 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q6 _ _ _ (@Oom.Order.step _ _ q18 q17 _ _ rfl) rfl) q16) q19
                                                have q24 := Oom.fuse_left _ _ _ _ _ _ q5 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q25 := Oom.fuse_left _ _ _ _ _ _ q24 q17 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q6 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q28 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L t) (Int.negSucc 127) (Int.ofNat 128) rfl
                                                have q30 := Oom.fuse_left _ _ _ _ _ _ q29 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q17 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q33 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin B))
                                                have q34 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q18 (Oom.dot (Int.ofNat 1) (Oom.L B) Oom.dotZ))) q33
                                                have q35 := Oom.fuse_cancel _ _ _ _ _ _ q12 q18 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q37 := Oom.fuse_pos _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q34
                                                have q38 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin b))
                                                have q39 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.L t) (Int.ofNat 128) (Int.negSucc 127) rfl
                                                have q40 := Oom.fuse_left _ _ _ _ _ _ q39 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q43 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (t ^ 128)) _ (@Eq.refl ℕ 128) (@Eq.refl Bool true)
                                                have q44 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 1025)
                                                have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L t) (Int.negSucc 127) (Int.ofNat 1) rfl
                                                have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 0) rfl
                                                have q49 := fun (q47 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L t) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ ht
                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q47)
                                                have q50 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L t) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 8) rfl
                                                have q53 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 8) (Int.negSucc 7) (Int.ofNat 0) rfl
                                                have q55 := Oom.fuse_pos _ _ _ _ _ _ q54 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 256 rfl 8 (@Eq.refl Bool true)))
                                                have q56 := Oom.fuse_neg _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q55
                                                have q57 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q49 q56)
                                                have q58 := Oom.fuse_pos _ _ _ _ _ _ q46 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q57
                                                let q59 := Oom.L (t ^ 128)
                                                have q60 := Oom.fuse_cancel _ _ _ _ _ _ q39 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q62 := Oom.fuse_neg _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q58
                                                have q63 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q59 (Oom.dot (Int.ofNat 128) (Oom.L t) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q59 Oom.dotZ))) _ q43 (@Oom.FM.Forward.trivialImp _) q62
                                                have q64 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L t) (Int.negSucc 127) (Int.ofNat 128) rfl
                                                have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q59 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q67 := Oom.fuse_pos _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q63)
                                                have q68 := Oom.fuse_left _ _ _ _ _ _ q39 q59 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q69 := Oom.fuse_cancel _ _ _ _ _ _ q68 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q71 := Oom.fuse_neg _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q67
                                                have q72 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L b) (Oom.dot (Int.ofNat 1) q59 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                  (Oom.eq_le _ _ hb)) q71
                                                have q73 := Oom.fuse_cancel _ _ _ _ _ _ q64 (Oom.L b) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q75 := Oom.fuse_pos _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q72)
                                                have q76 := Oom.fuse_neg _ _ _ _ _ _ q42 rfl rfl rfl false false q75
                                                have q77 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q17 (Oom.dot (Int.ofNat 1) (Oom.L b) Oom.dotZ)))) _ q38 q76
                                                have q78 := Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ q37 (Oom.FM.Forward.toHolds _ _ q77)
                                                have q79 := Oom.fuse_neg _ _ _ _ _ _ q27 rfl rfl rfl false false q78
                                                have q80 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 1)
                                                have q81 := Oom.fuse_left _ _ _ _ _ _ q80 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 (Oom.L t) (Int.negSucc 127) (Int.ofNat 1) rfl
                                                have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 1024) rfl
                                                have q84 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1025)
                                                have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.negSucc 1024) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q87 := Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ hB))
                                                have q88 := Oom.fuse_pos _ _ _ _ _ _ q86 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q87
                                                have q89 := Oom.fuse_pos _ _ _ _ _ _ q83 rfl rfl rfl true _ q88 q57
                                                have q90 := Oom.fuse_cancel _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q92 := Oom.fuse_neg _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q89
                                                have q93 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q23 q79 q92)
                                                have q94 := Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl true _ Oom.miss_zero q93
                                                have q95 := Oom.fuse_neg _ _ _ _ _ _ q10 rfl rfl rfl false false q94
                                                have q96 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 (Oom.L t) (Int.ofNat 128) (Int.negSucc 127) rfl
                                                have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q103 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q104 := Oom.fuse_right _ _ _ _ _ _ q103 (Oom.L t) (Int.negSucc 127) (Int.ofNat 128) rfl
                                                have q105 := Oom.fuse_left _ _ _ _ _ _ q104 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 q8 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                let q109 := Oom.L (B * b)
                                                have q111 := fun (q108 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) (Oom.dot (Int.negSucc 0) q109 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                  (Oom.eq_bwd _ _ hn)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q109 _ _ _ rfl) q108)
                                                let q113 := Oom.dot (Int.negSucc 0) (Oom.L B) Oom.dotZ
                                                have q117 := fun (q112 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q109 (Oom.dot (Int.negSucc 0) (Oom.L b) q113)))) (q114 : Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU q113)) (q115 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q109 _ _ _ (@Oom.Order.step _ _ _ _ _ q113 rfl) rfl) q112) q114 q115
                                                have q118 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q119 := Oom.fuse_right _ _ _ _ _ _ q118 (Oom.L t) (Int.negSucc 127) (Int.ofNat 128) rfl
                                                have q120 := Oom.fuse_left _ _ _ _ _ _ q119 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q109 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q125 := fun (q123 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L b) (Oom.dot (Int.negSucc 0) q59 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                  (Oom.eq_bwd _ _ hb)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q59 _ _ _ rfl) q123)
                                                have q126 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.L t) (Int.negSucc 127) (Int.ofNat 128) rfl
                                                have q127 := Oom.fuse_left _ _ _ _ _ _ q126 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q130 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L t) (Int.ofNat 128) (Int.negSucc 127) rfl
                                                have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q133 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (t ^ 128)) _ (@Eq.refl ℕ 128) (@Eq.refl Bool true)
                                                have q134 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q59 (Oom.dot (Int.negSucc 127) (Oom.L t) Oom.dotZ))) q133
                                                have q135 := Oom.fuse_pos _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q134
                                                have q136 := Oom.fuse_neg _ _ _ _ _ _ q129 rfl rfl rfl false false q135
                                                have q137 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q125 q136)
                                                have q138 := Oom.fuse_cancel _ _ _ _ _ _ q130 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q140 := Oom.fuse_pos _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q137
                                                have q141 := Oom.fuse_neg _ _ _ _ _ _ q122 rfl rfl rfl false false q140
                                                have q142 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.L t) (Int.negSucc 127) (Int.negSucc 127) rfl
                                                have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q145 := Oom.fuse_pos _ _ _ _ _ _ q46 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q57
                                                have q146 := Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q145 q137
                                                let q147 := Oom.dot (Int.negSucc 127) (Oom.L t) q113
                                                let q148 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q109 q147)
                                                have q149 := Oom.FM.Forward.constImp (Oom.Miss false q148) _ q146
                                                have q150 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q151 := Oom.fuse_pos _ _ _ _ _ _ q150 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q87
                                                have q152 := Oom.FM.Forward.constImp (Oom.Miss false q148) _ q151
                                                have q153 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q117 q141 q152 q149)
                                                have q154 := Oom.fuse_cancel _ _ _ _ _ _ q97 q109 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q156 := Oom.fuse_pos _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q153
                                                have q157 := Oom.fuse_left _ _ _ _ _ _ q104 q109 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q160 := Oom.fuse_neg _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q156
                                                have q161 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q111 q160)
                                                have q162 := Oom.fuse_cancel _ _ _ _ _ _ q97 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q164 := Oom.fuse_pos _ _ _ _ _ _ q163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q161
                                                have q165 := Oom.fuse_neg _ _ _ _ _ _ q107 rfl rfl rfl true true q164
                                                have q169 := fun (q1 : Nat.lt n (Nat.card (Fin B × Fin b))) => have q102 := (fun (q100 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0)
                                                  (Oom.L n) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q8 _ _ rfl) q100) :); have q166 := (Oom.FM.Forward.toHolds _ _
                                                  (Oom.FM.Forward.lift1 _ _ q102 q165) :); have q167 := (Oom.fuse_pos _ _ _ _ _ _ q99 rfl rfl rfl false _ Oom.miss_zero q166 :);
                                                  (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ)))) _ q2 q95 q167 :)
                                                have q174 := fun (q171 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q109 (Oom.dot (Int.ofNat 1) (Oom.L b) (Oom.dot (Int.ofNat 1) (Oom.L B) Oom.dotZ)))))
                                                  (q172 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q109 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (B * b))) (@Oom.Order.restore _ _ _ _
                                                  (@Oom.Order.ins _ q109 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q171) q172
                                                have q175 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q176 := Oom.fuse_right _ _ _ _ _ _ q175 (Oom.L t) (Int.ofNat 128) (Int.negSucc 127) rfl
                                                have q177 := Oom.fuse_left _ _ _ _ _ _ q176 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 q109 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q180 := Oom.fuse_neg _ _ _ _ _ _ q179 rfl rfl rfl false false q75
                                                have q181 := Oom.FM.Forward.lift2 _ _ _ q174 q180 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ q147 (@Oom.fuse_cancel _ _ _ _ _ q147 q5 q109 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                                  (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q89)
                                                have q182 := Oom.fuse_cancel _ _ _ _ _ _ q13 q109 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q184 := Oom.fuse_pos _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q181)
                                                have q185 := Oom.fuse_left _ _ _ _ _ _ q5 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q188 := Oom.fuse_neg _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q184
                                                have q193 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_prod (Fin B) (Fin b)))
                                                have q195 := fun (q192 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 q20))) => Oom.Laws.L_leRow _ _ q193 (@Oom.Order.restore _ _ _ _
                                                  (@Oom.Order.step _ _ q6 q8 _ q20 rfl) q192)
                                                have q200 := fun (q196 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q17 (Oom.dot (Int.negSucc 0) q18 Oom.dotZ))))) (q197 : Oom.Miss false
                                                  (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q18 Oom.dotZ))) (q198 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q17 Oom.dotZ))) =>
                                                  Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q6 _ _ _ (@Oom.Order.step _ _ q18 q17 _ _ rfl) rfl) q196) q197 q198
                                                have q201 := Oom.fuse_left _ _ _ _ _ _ q104 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q202 := Oom.fuse_left _ _ _ _ _ _ q201 q17 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q205 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 (Oom.L t) (Int.ofNat 128) (Int.negSucc 127) rfl
                                                have q207 := Oom.fuse_left _ _ _ _ _ _ q206 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q208 := Oom.fuse_cancel _ _ _ _ _ _ q207 q17 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q209 := Oom.fuse_both _ _ _ _ _ _ q208 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q212 := fun (q210 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q18 q113))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_fin B)))
                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q18 _ q113 rfl) q210)
                                                have q213 := Oom.fuse_cancel _ _ _ _ _ _ q96 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q215 := Oom.fuse_pos _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q212)
                                                have q218 := fun (q216 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                  (Oom.eq_bwd _ _ (Nat.card_fin b))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q17 _ _ rfl) q216)
                                                have q219 := Oom.fuse_left _ _ _ _ _ _ q126 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q220 := Oom.fuse_cancel _ _ _ _ _ _ q219 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q222 := Oom.fuse_neg _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q140
                                                have q223 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q218 q222)
                                                have q224 := Oom.fuse_pos _ _ _ _ _ _ q209 rfl rfl rfl true _ q215 q223
                                                have q225 := Oom.fuse_neg _ _ _ _ _ _ q204 rfl rfl rfl false false q224
                                                have q226 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q229 := Oom.fuse_pos _ _ _ _ _ _ q228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q151 (Oom.FM.Forward.toHolds _ _ q212)
                                                let q230 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 q147)
                                                have q231 := Oom.FM.Forward.constImp (Oom.Miss false q230) _ q229
                                                have q232 := Oom.fuse_cancel _ _ _ _ _ _ q142 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q234 := Oom.fuse_pos _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q145 q223
                                                have q235 := Oom.FM.Forward.constImp (Oom.Miss false q230) _ q234
                                                have q236 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q200 q225 q231 q235)
                                                have q237 := Oom.fuse_cancel _ _ _ _ _ _ q97 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q239 := Oom.fuse_pos _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q236
                                                have q240 := Oom.fuse_left _ _ _ _ _ _ q104 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q241 := Oom.fuse_cancel _ _ _ _ _ _ q240 q8 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q243 := Oom.fuse_neg _ _ _ _ _ _ q242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q239
                                                have q244 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q195 q243)
                                                have q245 := Oom.fuse_pos _ _ _ _ _ _ q99 rfl rfl rfl true _ Oom.miss_zero q244
                                                have q246 := Oom.fuse_left _ _ _ _ _ _ q104 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q249 := Oom.fuse_neg _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q245
                                                have q253 := fun (q170 : Nat.lt (Nat.card (Fin B × Fin b)) n) => have q191 := (fun (q189 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) (Oom.dot
                                                  (Int.negSucc 0) q8 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q170) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q8 _ _ _ rfl) q189) :); have q250 := (Oom.FM.Forward.toHolds _ _
                                                  (Oom.FM.Forward.lift1 _ _ q191 q249) :); have q251 := (Oom.fuse_pos _ _ _ _ _ _ q163 rfl rfl rfl false _ Oom.miss_zero q250 :);
                                                  (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) (Oom.dot (Int.ofNat 1) q109 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                     (Oom.eq_le _ _ hn)) q188 q251 :)
                                                exact Nat.le_antisymm (Nat.le_of_not_gt q169) (Nat.le_of_not_gt q253))
  have tn : t ≤ n := by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 127)
                         have q3 := Oom.fuse_both _ _ _ _ _ _ q2 (Oom.L t) (Int.ofNat 1) (Int.negSucc 127) (Int.negSucc 0) rfl
                         have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q5 := Oom.fuse_both _ _ _ _ _ _ q4 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                         have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
                         have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L t) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 0) rfl
                         have q11 := fun (q9 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L t) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ ht (@Oom.Order.restore _ _ _ _
                           (@Oom.Order.step _ _ _ _ _ _ rfl) q9)
                         have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                         have q13 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L t) (Int.ofNat 1) (Int.ofNat 1) rfl
                         have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 8) rfl
                         have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                         have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 8) (Int.negSucc 7) (Int.ofNat 0) rfl
                         have q19 := Oom.fuse_pos _ _ _ _ _ _ q18 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 256 rfl 8 rfl))
                         have q20 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q19
                         have q21 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q11 q20)
                         have q22 := Oom.fuse_pos _ _ _ _ _ _ q8 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q21
                         let q24 := Oom.L (B * b)
                         have q26 := fun (q23 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) (Oom.dot (Int.negSucc 0) q24 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ hn))
                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q24 _ _ _ rfl) q23)
                         have q27 := Oom.fuse_right _ _ _ _ _ _ q12 (Oom.L t) (Int.negSucc 127) (Int.ofNat 128) rfl
                         have q28 := Oom.fuse_left _ _ _ _ _ _ q27 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                         have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                         have q35 := fun (q31 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q24 (Oom.dot (Int.negSucc 0) (Oom.L b) (Oom.dot (Int.negSucc 0) (Oom.L B) Oom.dotZ))))) (q32 : Oom.Miss false (Oom.dot
                           (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L B) Oom.dotZ))) (q33 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q24 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q31) q32 q33
                         have q36 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q37 := Oom.fuse_left _ _ _ _ _ _ q36 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q24 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                         have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                         have q40 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L t) (Int.ofNat 128) (Int.negSucc 127) rfl
                         have q41 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                         have q44 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                         have q46 := Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ hB))
                         have q47 := Oom.fuse_pos _ _ _ _ _ _ q45 rfl rfl rfl true _ Oom.miss_zero q46
                         let q49 := Oom.L (t ^ 128)
                         have q51 := fun (q48 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L b) (Oom.dot (Int.negSucc 0) q49 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ hb))
                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q49 _ _ _ rfl) q48)
                         have q52 := Oom.fuse_left _ _ _ _ _ _ q27 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                         have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                         have q55 := Oom.fuse_cancel _ _ _ _ _ _ q40 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                         have q57 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (t ^ 128)) _ (@Eq.refl ℕ 128) (@Eq.refl Bool true)
                         have q58 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q49 (Oom.dot (Int.negSucc 127) (Oom.L t) Oom.dotZ))) q57
                         have q59 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q58
                         have q60 := Oom.fuse_neg _ _ _ _ _ _ q54 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q59
                         have q61 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q51 q60)
                         have q62 := Oom.fuse_pos _ _ _ _ _ _ q43 rfl rfl rfl true _ q47 q61
                         have q63 := Oom.fuse_neg _ _ _ _ _ _ q39 rfl rfl rfl false false q62
                         have q64 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 1025)
                         have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 (Oom.L t) (Int.negSucc 127) (Int.ofNat 1) rfl
                         have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 0) rfl
                         have q67 := Oom.fuse_pos _ _ _ _ _ _ q66 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q21
                         have q68 := Oom.fuse_right _ _ _ _ _ _ q16 (Oom.L t) (Int.negSucc 127) (Int.negSucc 127) rfl
                         have q69 := Oom.fuse_cancel _ _ _ _ _ _ q68 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                         have q71 := Oom.fuse_pos _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q67 q61
                         let q72 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q24 (Oom.dot (Int.negSucc 127) (Oom.L t) Oom.dotZ))
                         have q73 := Oom.FM.Forward.constImp (Oom.Miss false q72) _ q71
                         have q74 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                         have q75 := Oom.fuse_pos _ _ _ _ _ _ q74 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q46
                         have q76 := Oom.FM.Forward.constImp (Oom.Miss false q72) _ q75
                         have q77 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q35 q63 q76 q73)
                         have q78 := Oom.fuse_cancel _ _ _ _ _ _ q40 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                         have q80 := Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q77
                         have q81 := Oom.fuse_neg _ _ _ _ _ _ q30 rfl rfl rfl false false q80
                         have q82 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q26 q81)
                         have q83 := Oom.fuse_pos _ _ _ _ _ _ q5 rfl rfl rfl true _ q22 q82
                         have q84 := fun (q1 : Nat.lt n t) => And.left (Oom.Laws.L_ltRow _ _ q1) q83
                         exact Nat.le_of_not_gt q84)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := 2 ^ shield 1001000 * n
   let q3 := q2 * w
   have q4 := @Finite.instProd _ _ (@Finite.of_fintype (Fin B) (Fin.fintype B)) (@Finite.of_fintype (Fin b) (Fin.fintype b))
   let q5 := width (Fin t)
   let q6 := 2 * q5
   let q7 := 0 + 0 + 0 + q6
   let q8 := q7 + 1
   let q9 := tally fun (i : Fin B × Fin b) => q8
   let q10 := compactCost (Fin B × Fin b) (Fin t)
   let q11 := 0 + 0 + q10
   let q12 := tally fun (i : Fin B × Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
   let q13 := 0 + q12
   let q14 := q13 + q10
   let q15 := compactCost (Fin B × Fin b) (Fin n × (Fin w → Bool))
   let q16 := 0 + 0 + q15
   let q17 := q14 + q16
   let q18 := q11 + q17
   let q19 := Nat.card (Fin B × Fin b)
   let q20 := t ^ 8
   let q21 := pairCost { j : Fin q19 // j.val < q19 / q20 } (Fin t) (Fin n × (Fin w → Bool))
   let q22 := q18 + q21
   let q23 := 0 + q22
   let q24 := q23 + q15
   let q25 := q9 + q24
   have q26 := @Finite.instProd _ _ (@Finite.of_fintype (Fin t) (Fin.fintype t)) (@Finite.of_fintype (Fin m) (Fin.fintype m))
   let q27 := q25 + tally fun (i : Fin t × Fin m) => OfNat.ofNat (nat_lit 0)
   let q29 := Oom.dot (Int.ofNat 1) (Oom.L B) Oom.dotZ
   let q30 := Oom.dot (Int.negSucc 894) Oom.dotU q29
   let q32 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L B) Oom.dotZ)
   have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 896)
   have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.negSucc 0) (Int.negSucc 894) (Int.negSucc 0) rfl
   have q41 := fun (q28 : Oom.Miss true q30 → False) (q31 : Oom.Miss false q32 → False) => have q39 := (fun (q34 : Oom.Holds true q30) => have q38 := (Oom.fuse_pos _ _ _ _ _ _ q37 rfl rfl rfl false _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q34 :); (q31 q38 :) :); (Oom.pivot _ _ (fun (q33 : Oom.Miss true q30) => q28 q33) q39 :)
   have q48 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q53 := fun (q42 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q29) → False) (q43 : Oom.Miss false q32 → Oom.Miss true q30 → False) (q44 : Oom.Miss true q30) => have q46 := (fun (q45 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU q29)) => q42 q45 :); have q52 := (fun (q47 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU q29)) => have q51 := (Oom.fuse_pos _ _ _ _ _ _ q50 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q47 :);
     (q43 q51 q44 :) :); (Oom.pivot _ _ q46 q52 :)
   let q55 := Oom.L (Nat.card (Fin B))
   let q56 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q55 (Oom.dot (Int.negSucc 0) (Oom.L B) Oom.dotZ))
   let q58 := Oom.dot (Int.negSucc 0) q55 Oom.dotZ
   let q59 := Oom.dot (Int.negSucc 0) Oom.dotU q58
   have q64 := Oom.fuse_right _ _ _ _ _ _ q48 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q55 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q70 := fun (q54 : Oom.Miss false q56 → False) (q57 : Oom.Miss false q59 → Oom.Miss true q30 → False) (q60 : Oom.Miss false q32) (q61 : Oom.Miss true q30) => have q68 := (fun (q63 : Oom.Holds false q56) =>
     have q67 := (Oom.fuse_pos _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q60 q63 :); (q57 q67 q61 :) :); (Oom.pivot _ _ (fun (q62 : Oom.Miss false q56) => q54 q62) q68 :)
   have q73 := fun (q71 : Oom.Miss false q56) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_fin B))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q55 _ _ rfl) q71)
   let q75 := Oom.L (t ^ 128)
   let q76 := Oom.dot (Int.ofNat 1) q75 Oom.dotZ
   let q77 := Oom.dot (Int.negSucc 1023) Oom.dotU q76
   let q79 := Oom.dot (Int.negSucc 0) q75 Oom.dotZ
   let q80 := Oom.dot (Int.negSucc 0) Oom.dotU q79
   let q81 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q75 q58)
   let q82 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 14) q75 (Oom.dot (Int.negSucc 15) q55 Oom.dotZ))
   have q87 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1025)
   have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q75 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.negSucc 0) (Int.negSucc 1023) (Int.negSucc 0) rfl
   have q92 := Oom.fuse_left _ _ _ _ _ _ q48 q55 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 q75 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.negSucc 1023) (Int.negSucc 1023) rfl
   have q96 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 15) (Int.ofNat 16)
   have q97 := Oom.fuse_left _ _ _ _ _ _ q96 q55 (Int.negSucc 15) (Int.negSucc 0) rfl
   have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q75 (Int.negSucc 14) (Int.ofNat 1) rfl
   have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 0) (Int.negSucc 1023) (Int.negSucc 959) rfl
   have q104 := fun (q74 : Oom.Miss false q77 → False) (q78 : Oom.Miss false q59 → Oom.Miss false q80 → Oom.Miss true q81 → Oom.Miss true q30 → Oom.Miss true q82 → False) (q83 : Oom.Miss false q59) (q84 : Oom.Miss true q30) =>
     have q91 := (Oom.weaken true false (Int.negSucc 1023) (Int.negSucc 0) q58 rfl q83 :); have q100 := (Oom.weaken true false (Int.negSucc 959) (Int.negSucc 0) q58 rfl q83 :); have q102 := (fun (q86 : Oom.Holds false q77) =>
     have q90 := (Oom.fuse_pos _ _ _ _ _ _ q89 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q86 :); have q95 := (Oom.fuse_pos _ _ _ _ _ _ q94 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q91 q86 :);
     have q101 := (Oom.fuse_pos _ _ _ _ _ _ q99 rfl rfl rfl true _ q100 q86 :); (q78 q83 q90 q95 q84 q101 :) :); (Oom.pivot _ _ (fun (q85 : Oom.Miss false q77) => q74 q85) q102 :)
   let q106 := Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L t) Oom.dotZ)
   have q111 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 1)
   have q112 := Oom.fuse_left _ _ _ _ _ _ q111 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 (Oom.L t) (Int.negSucc 127) (Int.ofNat 1) rfl
   have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 1023) rfl
   have q118 := fun (q105 : Oom.Miss false q106 → False) (q107 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 127) (Oom.L t) q76)) → False) (q108 : Oom.Miss false q77) => have q116 := (fun
     (q110 : Oom.Holds false q106) => have q115 := (Oom.fuse_pos _ _ _ _ _ _ q114 rfl rfl rfl false _ q108 q110 :); (q107 q115 :) :); (Oom.pivot _ _ (fun (q109 : Oom.Miss false q106) => q105 q109) q116 :)
   have q121 := fun (q119 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L t) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ ht (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ _ _ _ rfl) q119)
   have q122 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q123 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.L t) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 8) rfl
   have q126 := Oom.fuse_neg _ _ _ _ _ _ q125 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q48 _ _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 256 rfl 8 (@Eq.refl Bool true))))
   have q129 := fun (q127 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 127) (Oom.L t) q76))) => Oom.Laws.L_powRow_lo _ _ _ rfl _ rfl rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q75 _ _ q76 rfl) q127)
   have q130 := Oom.combine _ _ _ q118 (Oom.FM.Forward.lift1 _ _ q121 q126) q129
   let q132 := Oom.L (Nat.card (Fin b))
   let q133 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q132 q79)
   let q135 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q132 Oom.dotZ)
   let q136 := Oom.dot (Int.negSucc 0) q132 q58
   let q137 := Oom.dot (Int.ofNat 0) Oom.dotU q136
   let q138 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 15) q132 (Oom.dot (Int.ofNat 1) q75 (Oom.dot (Int.negSucc 15) q55 Oom.dotZ)))
   have q146 := Oom.fuse_right _ _ _ _ _ _ q48 q75 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q132 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q150 := Oom.fuse_right _ _ _ _ _ _ q92 q75 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 q132 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q154 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 16) (Int.ofNat 1)
   have q155 := Oom.fuse_left _ _ _ _ _ _ q154 q55 (Int.negSucc 15) (Int.negSucc 15) rfl
   have q156 := Oom.fuse_both _ _ _ _ _ _ q155 q75 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 14) rfl
   have q157 := Oom.fuse_cancel _ _ _ _ _ _ q156 q132 (Int.negSucc 15) (Int.ofNat 1) rfl
   have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q162 := fun (q131 : Oom.Miss false q133 → False) (q134 : Oom.Miss false q59 → Oom.Miss false q135 → Oom.Miss true q137 → Oom.Miss true q30 → Oom.Miss true q138 → False) (q139 : Oom.Miss false q59) (q140 : Oom.Miss false q80)
     (q141 : Oom.Miss true q81) (q142 : Oom.Miss true q30) (q143 : Oom.Miss true q82) => have q160 := (fun (q145 : Oom.Holds false q133) => have q149 := (Oom.fuse_pos _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q140 q145 :); have q153 := (Oom.fuse_pos _ _ _ _ _ _ q152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q141 q145 :);
     have q159 := (Oom.fuse_pos _ _ _ _ _ _ q158 rfl rfl rfl true _ q143 q145 :); (q134 q139 q149 q153 q142 q159 :) :); (Oom.pivot _ _ (fun (q144 : Oom.Miss false q133) => q131 q144) q160 :)
   have q165 := fun (q163 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q132 (Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_fin b)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q132 _ _ rfl) q163)
   have q166 := Oom.fuse_right _ _ _ _ _ _ q122 q75 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q167 := Oom.fuse_left _ _ _ _ _ _ q166 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q132 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q172 := fun (q170 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L b) q79))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ hb)) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q75 _ _ q79 rfl) q170)
   have q173 := Oom.fuse_cancel _ _ _ _ _ _ q48 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q176 := Oom.fuse_pos _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q172)
   have q177 := Oom.fuse_neg _ _ _ _ _ _ q169 rfl rfl rfl false false q176
   let q179 := Oom.L (Nat.card (Fin B) * Nat.card (Fin b))
   let q180 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q179 q136)
   let q182 := Oom.dot (Int.negSucc 0) q179 Oom.dotZ
   let q183 := Oom.dot (Int.ofNat 0) Oom.dotU q182
   let q184 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 15) q179 q76)
   have q193 := Oom.fuse_right _ _ _ _ _ _ q48 q55 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q194 := Oom.fuse_right _ _ _ _ _ _ q193 q132 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 q179 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q198 := Oom.fuse_right _ _ _ _ _ _ q154 q55 (Int.negSucc 0) (Int.negSucc 15) rfl
   have q199 := Oom.fuse_left _ _ _ _ _ _ q198 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q200 := Oom.fuse_right _ _ _ _ _ _ q199 q132 (Int.negSucc 0) (Int.negSucc 15) rfl
   have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q179 (Int.negSucc 15) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q205 := fun (q178 : Oom.Miss false q180 → Oom.Miss false q59 → Oom.Miss false q135 → False) (q181 : Oom.Miss true q183 → Oom.Miss true q30 → Oom.Miss true q184 → False) (q185 : Oom.Miss false q59) (q186 : Oom.Miss false q135)
     (q187 : Oom.Miss true q137) (q188 : Oom.Miss true q30) (q189 : Oom.Miss true q138) => have q191 := (fun (q190 : Oom.Miss false q180) => q178 q190 q185 q186 :); have q204 := (fun (q192 : Oom.Holds false q180) =>
     have q197 := (Oom.fuse_pos _ _ _ _ _ _ q196 rfl rfl rfl true _ q187 q192 :); have q203 := (Oom.fuse_pos _ _ _ _ _ _ q202 rfl rfl rfl true _ q189 q192 :); (q181 q197 q188 q203 :) :); (Oom.pivot _ _ q191 q204 :)
   have q210 := fun (q206 : Oom.Miss false q180) (q207 : Oom.Miss false q59) (q208 : Oom.Miss false q135) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q179 _ q136 _
     (@Oom.Order.step _ _ q55 q132 _ q58 rfl) rfl) q206) q207 q208
   let q212 := Oom.L q19
   let q213 := Oom.dot (Int.ofNat 1) q179 Oom.dotZ
   let q214 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q212 q213)
   let q216 := Oom.dot (Int.ofNat 1) q212 q182
   let q217 := Oom.dot (Int.negSucc 884) Oom.dotU q216
   let q218 := Oom.dot (Int.negSucc 894) Oom.dotU (Oom.dot (Int.ofNat 1) q212 (Oom.dot (Int.negSucc 0) q179 q29))
   have q224 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 885)
   have q225 := Oom.fuse_cancel _ _ _ _ _ _ q224 q179 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q212 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.negSucc 884) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q229 := Oom.fuse_left _ _ _ _ _ _ q48 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q179 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q231 := Oom.fuse_cancel _ _ _ _ _ _ q230 q212 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.negSucc 894) (Int.ofNat 0) (Int.negSucc 894) (@Eq.refl ℤ (Int.negSucc 894))
   have q236 := fun (q211 : Oom.Miss false q214 → False) (q215 : Oom.Miss true q183 → Oom.Miss true q217 → Oom.Miss true q218 → Oom.Miss true q184 → False) (q219 : Oom.Miss true q183) (q220 : Oom.Miss true q30)
     (q221 : Oom.Miss true q184) => have q234 := (fun (q223 : Oom.Holds false q214) => have q228 := (Oom.fuse_pos _ _ _ _ _ _ q227 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q223 :);
     have q233 := (Oom.fuse_pos _ _ _ _ _ _ q232 rfl rfl rfl true _ q220 q223 :); (q215 q219 q228 q233 q221 :) :); (Oom.pivot _ _ (fun (q222 : Oom.Miss false q214) => q211 q222) q234 :)
   have q237 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod (Fin B) (Fin b)))
   let q239 := Oom.dot (Int.ofNat 0) Oom.dotU q216
   let q241 := Oom.dot (Int.negSucc 0) Oom.dotU q182
   let q242 := Oom.dot (Int.negSucc 0) q212 Oom.dotZ
   let q243 := Oom.dot (Int.ofNat 0) Oom.dotU q242
   let q244 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 15) q212 q76)
   have q252 := Oom.fuse_right _ _ _ _ _ _ q48 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q253 := Oom.fuse_cancel _ _ _ _ _ _ q252 q212 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q256 := Oom.fuse_left _ _ _ _ _ _ q154 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q257 := Oom.fuse_right _ _ _ _ _ _ q256 q179 (Int.negSucc 0) (Int.negSucc 15) rfl
   have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 q212 (Int.negSucc 15) (Int.ofNat 1) rfl
   have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q263 := fun (q238 : Oom.Miss false q239 → False) (q240 : Oom.Miss false q241 → Oom.Miss true q243 → Oom.Miss true q217 → Oom.Miss true q218 → Oom.Miss true q244 → False) (q245 : Oom.Miss true q183) (q246 : Oom.Miss true q217)
     (q247 : Oom.Miss true q218) (q248 : Oom.Miss true q184) => have q251 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0) q182 rfl q245 :); have q261 := (fun (q250 : Oom.Holds false q239) =>
     have q255 := (Oom.fuse_pos _ _ _ _ _ _ q254 rfl rfl rfl true _ q245 q250 :); have q260 := (Oom.fuse_pos _ _ _ _ _ _ q259 rfl rfl rfl true _ q248 q250 :); (q240 q251 q255 q246 q247 q260 :) :);
     (Oom.pivot _ _ (fun (q249 : Oom.Miss false q239) => q238 q249) q261 :)
   have q265 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_prod (Fin B) (Fin b)))
   have q267 := fun (q264 : Oom.Miss false q239) => Oom.Laws.L_leRow _ _ q265 (@Oom.Order.restore _ _ _ q216 (@Oom.Order.step _ _ q179 q212 _ q182 rfl) q264)
   let q269 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) q182)
   let q271 := Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ
   let q272 := Oom.dot (Int.negSucc 0) Oom.dotU q271
   let q273 := Oom.dot (Int.negSucc 0) (Oom.L n) q213
   let q274 := Oom.dot (Int.negSucc 1000996) Oom.dotU q273
   let q275 := Oom.dot (Int.ofNat 1) q212 Oom.dotZ
   let q276 := Oom.dot (Int.negSucc 0) (Oom.L n) q275
   let q277 := Oom.dot (Int.negSucc 884) Oom.dotU q276
   let q278 := Oom.dot (Int.negSucc 0) (Oom.L n) (Oom.dot (Int.ofNat 1) q212 q29)
   let q279 := Oom.dot (Int.negSucc 894) Oom.dotU q278
   have q287 := Oom.fuse_cancel _ _ _ _ _ _ q252 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q290 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000997)
   have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 q179 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.negSucc 1000996) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q295 := Oom.fuse_left _ _ _ _ _ _ q252 q212 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q296 := Oom.fuse_cancel _ _ _ _ _ _ q295 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.negSucc 884) (Int.ofNat 0) (Int.negSucc 884) rfl
   have q299 := Oom.fuse_right _ _ _ _ _ _ q229 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q300 := Oom.fuse_left _ _ _ _ _ _ q299 q212 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.negSucc 894) (Int.ofNat 0) (Int.negSucc 894) (@Eq.refl ℤ (Int.negSucc 894))
   have q306 := fun (q268 : Oom.Miss false q269 → False) (q270 : Oom.Miss false q272 → Oom.Miss true q243 → Oom.Miss true q274 → Oom.Miss true q277 → Oom.Miss true q279 → Oom.Miss true q244 → False) (q280 : Oom.Miss false q241)
     (q281 : Oom.Miss true q243) (q282 : Oom.Miss true q217) (q283 : Oom.Miss true q218) (q284 : Oom.Miss true q244) => have q304 := (fun (q286 : Oom.Holds false q269) => have q289 := (Oom.fuse_pos _ _ _ _ _ _ q288 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q280 q286 :); have q294 := (Oom.fuse_pos _ _ _ _ _ _ q293 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q286 :); have q298 := (Oom.fuse_pos _ _ _ _ _ _ q297
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q282 q286 :); have q303 := (Oom.fuse_pos _ _ _ _ _ _ q302 rfl rfl rfl true _ q283 q286 :); (q270 q289 q281 q294 q298 q303 q284 :) :);
     (Oom.pivot _ _ (fun (q285 : Oom.Miss false q269) => q268 q285) q304 :)
   have q309 := fun (q307 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) q242))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ hc) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q212 _ _ q242 rfl) q307)
   have q310 := Oom.fuse_right _ _ _ _ _ _ q122 q179 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q311 := Oom.fuse_left _ _ _ _ _ _ q310 q212 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q312 := Oom.fuse_cancel _ _ _ _ _ _ q311 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q314 := Oom.fuse_cancel _ _ _ _ _ _ q48 q179 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 q212 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q317 := Oom.fuse_pos _ _ _ _ _ _ q316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q267)
   have q318 := Oom.fuse_neg _ _ _ _ _ _ q313 rfl rfl rfl false false q317
   let q320 := Oom.dot (Int.ofNat 8) (Oom.L t) q242
   let q321 := Oom.dot (Int.ofNat 0) Oom.dotU q320
   have q332 := Oom.fuse_nil (Int.ofNat 8) (Int.ofNat 128) (Int.ofNat 8)
   have q333 := Oom.fuse_left _ _ _ _ _ _ q332 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q334 := Oom.fuse_right _ _ _ _ _ _ q333 q212 (Int.negSucc 0) (Int.negSucc 15) rfl
   have q335 := Oom.fuse_cancel _ _ _ _ _ _ q334 (Oom.L t) (Int.negSucc 127) (Int.ofNat 8) rfl
   have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q339 := fun (q319 : Oom.Miss false q272 → Oom.Miss true q243 → Oom.Miss true q274 → Oom.Miss true q277 → Oom.Miss true q321 → Oom.Miss true q279 → False) (q322 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 127) (Oom.L t) q76)) → False) (q323 : Oom.Miss false q272) (q324 : Oom.Miss true q243) (q325 : Oom.Miss true q274) (q326 : Oom.Miss true q277) (q327 : Oom.Miss true q279) (q328 : Oom.Miss true q244) => have q330 := (fun
     (q329 : Oom.Miss true q321) => q319 q323 q324 q325 q326 q329 q327 :); have q338 := (fun (q331 : Oom.Holds true q321) => have q337 := (Oom.fuse_pos _ _ _ _ _ _ q336 rfl rfl rfl false _ q328 q331 :); (q322 q337 :) :);
     (Oom.pivot _ _ q330 q338 :)
   let q341 := Oom.L (Nat.clog 2 t)
   let q342 := Oom.dot (Int.ofNat 1) q341 Oom.dotZ
   let q343 := Oom.dot (Int.negSucc 2) Oom.dotU q342
   let q345 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q341 Oom.dotZ)
   let q346 := Oom.dot (Int.negSucc 1000995) Oom.dotU (Oom.dot (Int.negSucc 0) q341 q271)
   have q355 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
   have q356 := Oom.fuse_cancel _ _ _ _ _ _ q355 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q360 := Oom.fuse_left _ _ _ _ _ _ q48 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q361 := Oom.fuse_cancel _ _ _ _ _ _ q360 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.negSucc 1000995) (Int.negSucc 2) (Int.negSucc 1000998) rfl
   have q364 := Oom.fuse_left _ _ _ _ _ _ q229 q212 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q365 := Oom.fuse_left _ _ _ _ _ _ q364 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 q341 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.negSucc 891) (Int.negSucc 2) (Int.negSucc 894) rfl
   have q371 := fun (q340 : Oom.Miss false q343 → False) (q344 : Oom.Miss false q272 → Oom.Miss false q345 → Oom.Miss true q243 → Oom.Miss true q274 → Oom.Miss true q346 → Oom.Miss true q277 → Oom.Miss true q321 → Oom.Miss true (Oom.dot
     (Int.negSucc 891) Oom.dotU (Oom.dot (Int.negSucc 0) q341 q278)) → False) (q347 : Oom.Miss false q272) (q348 : Oom.Miss true q243) (q349 : Oom.Miss true q274) (q350 : Oom.Miss true q277) (q351 : Oom.Miss true q321)
     (q352 : Oom.Miss true q279) => have q359 := (Oom.weaken true false (Int.negSucc 1000998) (Int.negSucc 0) q271 rfl q347 :); have q369 := (fun (q354 : Oom.Holds false q343) => have q358 := (Oom.fuse_pos _ _ _ _ _ _ q357
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q354 :); have q363 := (Oom.fuse_pos _ _ _ _ _ _ q362 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q359 q354 :); have q368 := (Oom.fuse_pos _ _ _ _ _ _ q367 rfl rfl rfl true _ q352 q354 :); (q344 q347 q358 q348 q349 q363 q350 q351 q368 :) :);
     (Oom.pivot _ _ (fun (q353 : Oom.Miss false q343) => q340 q353) q369 :)
   have q374 := fun (q372 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q341 (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 256)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ ht) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q341 _ _ rfl) q372)
   have q376 := Oom.C.num _ _ (@Eq.refl ℕ 256) 8 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q378 := fun (q375 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 256)) (Oom.dot (Int.negSucc 0) (Oom.L 8) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ q376))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q375)
   have q379 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.L 8) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 (Oom.L (Nat.clog 2 256)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 3) rfl
   have q382 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L 8) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q383 := Oom.fuse_both _ _ _ _ _ _ q382 Oom.dotU (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 0) rfl
   have q384 := Oom.fuse_pos _ _ _ _ _ _ q383 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 8 rfl 3 (@Eq.refl Bool true)))
   have q385 := Oom.fuse_neg _ _ _ _ _ _ q381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q384
   have q386 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q378 q385)
   have q387 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L (Nat.clog 2 256)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q388 := Oom.fuse_both _ _ _ _ _ _ q387 Oom.dotU (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 0) rfl
   have q389 := Oom.fuse_pos _ _ _ _ _ _ q388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q386
   have q390 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.L (Nat.clog 2 256)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q393 := Oom.fuse_neg _ _ _ _ _ _ q392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q389
   let q395 := Oom.L (Nat.clog 2 (Nat.card (Fin B)))
   let q396 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q395 q29)
   let q398 := Oom.dot (Int.negSucc 0) q341 q276
   let q399 := Oom.dot (Int.negSucc 891) Oom.dotU (Oom.dot (Int.ofNat 1) q395 q398)
   have q410 := Oom.fuse_right _ _ _ _ _ _ q48 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q411 := Oom.fuse_left _ _ _ _ _ _ q410 q212 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q412 := Oom.fuse_left _ _ _ _ _ _ q411 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q413 := Oom.fuse_left _ _ _ _ _ _ q412 q341 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q414 := Oom.fuse_cancel _ _ _ _ _ _ q413 q395 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q415 := Oom.fuse_both _ _ _ _ _ _ q414 Oom.dotU (Int.negSucc 891) (Int.ofNat 0) (Int.negSucc 891) rfl
   have q419 := fun (q394 : Oom.Miss false q396 → False)
     (q397 : Oom.Miss false q272 → Oom.Miss false q345 → Oom.Miss true q243 → Oom.Miss true q274 → Oom.Miss true q346 → Oom.Miss true q277 → Oom.Miss true q321 → Oom.Miss true q399 → False) (q400 : Oom.Miss false q272)
     (q401 : Oom.Miss false q345) (q402 : Oom.Miss true q243) (q403 : Oom.Miss true q274) (q404 : Oom.Miss true q346) (q405 : Oom.Miss true q277) (q406 : Oom.Miss true q321) (q407 : Oom.Miss true (Oom.dot (Int.negSucc 891) Oom.dotU (Oom.dot
     (Int.negSucc 0) q341 q278))) => have q417 := (fun (q409 : Oom.Holds false q396) => have q416 := (Oom.fuse_pos _ _ _ _ _ _ q415 rfl rfl rfl true _ q407 q409 :); (q397 q400 q401 q402 q403 q404 q405 q406 q416 :) :);
     (Oom.pivot _ _ (fun (q408 : Oom.Miss false q396) => q394 q408) q417 :)
   have q420 := Oom.Laws.L_leRow _ _ (Oom.C.self (Nat.card (Fin B)))
   have q421 := Oom.fuse_right _ _ _ _ _ _ q122 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q422 := Oom.fuse_left _ _ _ _ _ _ q421 q55 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q395 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q425 := Oom.fuse_cancel _ _ _ _ _ _ q49 q55 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q427 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin B))
   have q428 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q55 q29)) q427
   have q429 := Oom.fuse_pos _ _ _ _ _ _ q426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q428
   have q430 := Oom.fuse_neg _ _ _ _ _ _ q424 rfl rfl rfl false false q429
   have q431 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q395 (Oom.dot (Int.ofNat 1) q55 Oom.dotZ)))) _ q420 q430
   let q433 := Oom.L (Nat.clog 2 (Nat.card (Fin b)))
   let q434 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q433 q342)
   let q436 := Oom.dot (Int.negSucc 890) Oom.dotU q276
   have q448 := Oom.fuse_left _ _ _ _ _ _ q48 q212 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q449 := Oom.fuse_left _ _ _ _ _ _ q448 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q450 := Oom.fuse_cancel _ _ _ _ _ _ q449 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q451 := Oom.fuse_cancel _ _ _ _ _ _ q450 q433 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q452 := Oom.fuse_both _ _ _ _ _ _ q451 Oom.dotU (Int.negSucc 891) (Int.ofNat 7) (Int.negSucc 884) rfl
   have q457 := fun (q432 : Oom.Miss false q434 → False)
     (q435 : Oom.Miss false q272 → Oom.Miss false q345 → Oom.Miss true q243 → Oom.Miss true q274 → Oom.Miss true q346 → Oom.Miss true q436 → Oom.Miss true q321 → Oom.Miss true q399 → Oom.Miss true (Oom.dot (Int.negSucc 891) Oom.dotU
     (Oom.dot (Int.ofNat 1) q433 q398)) → False) (q437 : Oom.Miss false q272) (q438 : Oom.Miss false q345) (q439 : Oom.Miss true q243) (q440 : Oom.Miss true q274) (q441 : Oom.Miss true q346) (q442 : Oom.Miss true q277)
     (q443 : Oom.Miss true q321) (q444 : Oom.Miss true q399) => have q447 := (Oom.weaken true true (Int.negSucc 890) (Int.negSucc 884) q276 rfl q442 :); have q455 := (fun (q446 : Oom.Holds false q434) =>
     have q453 := (Oom.fuse_pos _ _ _ _ _ _ q452 rfl rfl rfl true _ q442 q446 :); (q435 q437 q438 q439 q440 q441 q447 q443 q444 q453 :) :); (Oom.pivot _ _ (fun (q445 : Oom.Miss false q434) => q432 q445) q455 :)
   have q458 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Nat.card_fin b))
   have q459 := Oom.fuse_right _ _ _ _ _ _ q122 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q460 := Oom.L (Nat.clog 2 b)
   have q461 := Oom.fuse_left _ _ _ _ _ _ q459 q460 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q462 := Oom.fuse_cancel _ _ _ _ _ _ q461 q433 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q464 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ hb))
   let q466 := Oom.L (Nat.clog 2 t * 128)
   have q468 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 t * 128))
   have q470 := fun (q465 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q466 (Oom.dot (Int.ofNat 1) (Oom.L 128) q342)))) (q467 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q466 Oom.dotZ))) => And.left q468 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q466 _ _ _ (@Oom.Order.step _ _ q341 _ _ q342 rfl) rfl) q465) q467
   have q471 := Oom.fuse_cancel _ _ _ _ _ _ q122 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q472 := Oom.fuse_left _ _ _ _ _ _ q471 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q473 := Oom.fuse_cancel _ _ _ _ _ _ q472 q466 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q474 := Oom.fuse_both _ _ _ _ _ _ q473 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q475 := Oom.fuse_neg _ _ _ _ _ _ q474 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q48 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 128 rfl 7 (@Eq.refl Bool true))))
   have q476 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q374 q393)
   have q477 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 11)
   have q478 := Oom.fuse_cancel _ _ _ _ _ _ q477 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q479 := Oom.fuse_both _ _ _ _ _ _ q478 Oom.dotU (Int.negSucc 7) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q480 := Oom.fuse_pos _ _ _ _ _ _ q479 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q476
   have q481 := Oom.fuse_cancel _ _ _ _ _ _ q459 q466 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
   have q483 := Oom.fuse_neg _ _ _ _ _ _ q482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q480
   have q484 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q470 q475 q483)
   have q485 := Oom.fuse_cancel _ _ _ _ _ _ q48 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 q466 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q488 := Oom.fuse_pos _ _ _ _ _ _ q487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q484
   have q489 := Oom.fuse_left _ _ _ _ _ _ q459 q466 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q490 := Oom.L (Nat.clog 2 (t ^ 128))
   have q491 := Oom.fuse_cancel _ _ _ _ _ _ q489 q490 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q492 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q493 := Oom.fuse_neg _ _ _ _ _ _ q492 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q488
   have q494 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q490 (Oom.dot (Int.ofNat 1) q466 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.C.pow t 128)) q493
   have q495 := Oom.fuse_cancel _ _ _ _ _ _ q485 q490 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q496 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q497 := Oom.fuse_pos _ _ _ _ _ _ q496 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q494)
   have q498 := Oom.fuse_left _ _ _ _ _ _ q459 q490 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q499 := Oom.fuse_cancel _ _ _ _ _ _ q498 q460 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q500 := Oom.fuse_both _ _ _ _ _ _ q499 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q501 := Oom.fuse_neg _ _ _ _ _ _ q500 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q497
   have q502 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q460 (Oom.dot (Int.ofNat 1) q490 Oom.dotZ)))) _ q464 q501
   have q503 := Oom.fuse_cancel _ _ _ _ _ _ q485 q460 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q504 := Oom.fuse_both _ _ _ _ _ _ q503 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q505 := Oom.fuse_pos _ _ _ _ _ _ q504 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q502)
   have q506 := Oom.fuse_neg _ _ _ _ _ _ q463 rfl rfl rfl false false q505
   have q507 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q433 (Oom.dot (Int.ofNat 1) q460 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q458) q506
   let q509 := Nat.clog 2 (Nat.card (Fin B)) + Nat.clog 2 (Nat.card (Fin b))
   let q510 := Oom.L q509
   let q511 := Oom.dot (Int.negSucc 892) Oom.dotU (Oom.dot (Int.ofNat 1) q510 q398)
   have q525 := Oom.fuse_right _ _ _ _ _ _ q48 q212 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q526 := Oom.fuse_right _ _ _ _ _ _ q525 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q527 := Oom.fuse_right _ _ _ _ _ _ q526 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q528 := Oom.fuse_left _ _ _ _ _ _ q527 q395 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q529 := Oom.fuse_cancel _ _ _ _ _ _ q528 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.ofNat 1) (Int.negSucc 892) (Int.negSucc 891) rfl
   have q532 := Oom.fuse_left _ _ _ _ _ _ q527 q433 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.ofNat 1) (Int.negSucc 892) (Int.negSucc 891) (@Eq.refl ℤ (Int.negSucc 891))
   have q537 := fun (q508 : Oom.Miss false q272 → Oom.Miss false q345 → Oom.Miss true q243 → Oom.Miss true q274 → Oom.Miss true q346 → Oom.Miss true q436 → Oom.Miss true q321 → Oom.Miss true q511 → False) (q512 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.ofNat 1) q395 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.ofNat 1) q433 Oom.dotZ))) → False)
     (q513 : Oom.Miss false q272) (q514 : Oom.Miss false q345) (q515 : Oom.Miss true q243) (q516 : Oom.Miss true q274) (q517 : Oom.Miss true q346) (q518 : Oom.Miss true q436) (q519 : Oom.Miss true q321) (q520 : Oom.Miss true q399)
     (q521 : Oom.Miss true (Oom.dot (Int.negSucc 891) Oom.dotU (Oom.dot (Int.ofNat 1) q433 q398))) => have q523 := (fun (q522 : Oom.Miss true q511) => q508 q513 q514 q515 q516 q517 q518 q519 q522 :); have q536 := (fun
     (q524 : Oom.Holds true q511) => have q531 := (Oom.fuse_pos _ _ _ _ _ _ q530 rfl rfl rfl false _ q520 q524 :); have q535 := (Oom.fuse_pos _ _ _ _ _ _ q534 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q521 q524 :); (q512 q531 q535 :) :); (Oom.pivot _ _ q523 q536 :)
   let q539 := Oom.L (Nat.clog 2 (Nat.card (Fin B) * Nat.card (Fin b)))
   let q540 := Oom.dot (Int.ofNat 1) q539 q398
   let q541 := Oom.dot (Int.negSucc 892) Oom.dotU q540
   have q554 := Oom.fuse_left _ _ _ _ _ _ q527 q510 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q555 := Oom.fuse_cancel _ _ _ _ _ _ q554 q539 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q556 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.ofNat 0) (Int.negSucc 892) (Int.negSucc 892) (@Eq.refl ℤ (Int.negSucc 892))
   have q559 := fun (q538 : Oom.Miss false q272 → Oom.Miss false q345 → Oom.Miss true q243 → Oom.Miss true q274 → Oom.Miss true q346 → Oom.Miss true q436 → Oom.Miss true q541 → Oom.Miss true q321 → False) (q542 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q539 (Oom.dot (Int.ofNat 1) q510 Oom.dotZ))) → False) (q543 : Oom.Miss false q272) (q544 : Oom.Miss false q345) (q545 : Oom.Miss true q243) (q546 : Oom.Miss true q274)
     (q547 : Oom.Miss true q346) (q548 : Oom.Miss true q436) (q549 : Oom.Miss true q321) (q550 : Oom.Miss true q511) => have q552 := (fun (q551 : Oom.Miss true q541) => q538 q543 q544 q545 q546 q547 q548 q551 q549 :); have q558 := (fun
     (q553 : Oom.Holds true q541) => have q557 := (Oom.fuse_pos _ _ _ _ _ _ q556 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q550 q553 :); (q542 q557 :) :); (Oom.pivot _ _ q552 q558 :)
   let q561 := Nat.clog 2 q19
   let q562 := Oom.L q561
   let q563 := Oom.dot (Int.negSucc 892) Oom.dotU (Oom.dot (Int.ofNat 1) q562 q398)
   let q565 := Oom.dot (Int.ofNat 1) q539 Oom.dotZ
   have q579 := Oom.fuse_left _ _ _ _ _ _ q527 q539 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q580 := Oom.fuse_cancel _ _ _ _ _ _ q579 q562 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q581 := Oom.fuse_both _ _ _ _ _ _ q580 Oom.dotU (Int.ofNat 0) (Int.negSucc 892) (Int.negSucc 892) rfl
   have q584 := fun (q560 : Oom.Miss false q272 → Oom.Miss false q345 → Oom.Miss true q243 → Oom.Miss true q274 → Oom.Miss true q346 → Oom.Miss true q436 → Oom.Miss true (Oom.dot
     (Int.negSucc 986) Oom.dotU q540) → Oom.Miss true q321 → Oom.Miss true q563 → False) (q564 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q562 q565)) → False) (q566 : Oom.Miss false q272)
     (q567 : Oom.Miss false q345) (q568 : Oom.Miss true q243) (q569 : Oom.Miss true q274) (q570 : Oom.Miss true q346) (q571 : Oom.Miss true q436) (q572 : Oom.Miss true q541) (q573 : Oom.Miss true q321) => have q575 := (Oom.weaken true true
     (Int.negSucc 986) (Int.negSucc 892) q540 rfl q572 :); have q577 := (fun (q574 : Oom.Miss true q563) => q560 q566 q567 q568 q569 q570 q571 q575 q573 q574 :); have q583 := (fun (q578 : Oom.Holds true q563) =>
     have q582 := (Oom.fuse_pos _ _ _ _ _ _ q581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q572 q578 :); (q564 q582 :) :); (Oom.pivot _ _ q577 q583 :)
   let q586 := Oom.L (Nat.clog 2 n)
   let q587 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q586 (Oom.dot (Int.negSucc 0) q341 Oom.dotZ))
   let q589 := Oom.dot (Int.ofNat 1) q341 q273
   let q590 := Oom.dot (Int.ofNat 1) q539 q276
   let q591 := Oom.dot (Int.ofNat 1) q562 q276
   let q592 := Oom.dot (Int.ofNat 1) q341 q276
   have q604 := Oom.fuse_right _ _ _ _ _ _ q48 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q605 := Oom.fuse_cancel _ _ _ _ _ _ q604 q586 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q606 := Oom.fuse_both _ _ _ _ _ _ q605 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q608 := Oom.fuse_left _ _ _ _ _ _ q48 q179 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q609 := Oom.fuse_left _ _ _ _ _ _ q608 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q610 := Oom.fuse_cancel _ _ _ _ _ _ q609 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q611 := Oom.fuse_cancel _ _ _ _ _ _ q610 q586 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q612 := Oom.fuse_both _ _ _ _ _ _ q611 Oom.dotU (Int.negSucc 1000996) (Int.ofNat 0) (Int.negSucc 1000996) rfl
   have q614 := Oom.fuse_right _ _ _ _ _ _ q360 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q615 := Oom.fuse_cancel _ _ _ _ _ _ q614 q586 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q616 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.negSucc 1000995) (Int.ofNat 0) (Int.negSucc 1000995) (@Eq.refl ℤ (Int.negSucc 1000995))
   have q618 := Oom.fuse_right _ _ _ _ _ _ q449 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q619 := Oom.fuse_left _ _ _ _ _ _ q618 q539 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q620 := Oom.fuse_cancel _ _ _ _ _ _ q619 q586 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q621 := Oom.fuse_both _ _ _ _ _ _ q620 Oom.dotU (Int.negSucc 986) (Int.ofNat 0) (Int.negSucc 986) (@Eq.refl ℤ (Int.negSucc 986))
   have q623 := Oom.fuse_left _ _ _ _ _ _ q618 q562 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q624 := Oom.fuse_cancel _ _ _ _ _ _ q623 q586 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q625 := Oom.fuse_both _ _ _ _ _ _ q624 Oom.dotU (Int.negSucc 892) (Int.ofNat 0) (Int.negSucc 892) (@Eq.refl ℤ (Int.negSucc 892))
   have q628 := Oom.fuse_cancel _ _ _ _ _ _ q449 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q629 := Oom.fuse_cancel _ _ _ _ _ _ q628 q586 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q630 := Oom.fuse_both _ _ _ _ _ _ q629 Oom.dotU (Int.negSucc 891) (Int.ofNat 0) (Int.negSucc 891) (@Eq.refl ℤ (Int.negSucc 891))
   have q635 := fun (q585 : Oom.Miss false q587 → False) (q588 : Oom.Miss false q272 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q586 Oom.dotZ)) → Oom.Miss true q243 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000996) Oom.dotU (Oom.dot (Int.negSucc 0) q586 q589)) → Oom.Miss true (Oom.dot (Int.negSucc 1000995) Oom.dotU (Oom.dot (Int.negSucc 0) q586 q271)) → Oom.Miss true q436 → Oom.Miss true (Oom.dot (Int.negSucc 986) Oom.dotU
     (Oom.dot (Int.negSucc 0) q586 q590)) → Oom.Miss true q321 → Oom.Miss true (Oom.dot (Int.negSucc 892) Oom.dotU (Oom.dot (Int.negSucc 0) q586 q591)) → Oom.Miss true (Oom.dot (Int.negSucc 891) Oom.dotU (Oom.dot
     (Int.negSucc 0) q586 q592)) → False) (q593 : Oom.Miss false q272) (q594 : Oom.Miss false q345) (q595 : Oom.Miss true q243) (q596 : Oom.Miss true q274) (q597 : Oom.Miss true q346) (q598 : Oom.Miss true q436) (q599 : Oom.Miss true
     (Oom.dot (Int.negSucc 986) Oom.dotU q540)) (q600 : Oom.Miss true q321) (q601 : Oom.Miss true q563) => have q627 := (Oom.weaken true true (Int.negSucc 891) (Int.negSucc 890) q276 rfl q598 :); have q633 := (fun
     (q603 : Oom.Holds false q587) => have q607 := (Oom.fuse_pos _ _ _ _ _ _ q606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q594 q603 :);
     have q613 := (Oom.fuse_pos _ _ _ _ _ _ q612 rfl rfl rfl true _ q596 q603 :); have q617 := (Oom.fuse_pos _ _ _ _ _ _ q616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q597 q603 :);
     have q622 := (Oom.fuse_pos _ _ _ _ _ _ q621 rfl rfl rfl true _ q599 q603 :); have q626 := (Oom.fuse_pos _ _ _ _ _ _ q625 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q601 q603 :);
     have q631 := (Oom.fuse_pos _ _ _ _ _ _ q630 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q627 q603 :); (q588 q593 q607 q595 q613 q617 q598 q622 q600 q626 q631 :) :);
     (Oom.pivot _ _ (fun (q602 : Oom.Miss false q587) => q585 q602) q633 :)
   have q638 := fun (q636 : Oom.Miss false q587) => Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ tn) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q341 q586 _ _ rfl) q636)
   let q640 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L w) (Oom.dot (Int.negSucc 0) q586 Oom.dotZ))
   let q642 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L w) Oom.dotZ)
   let q643 := Oom.dot (Int.negSucc 0) (Oom.L w) q589
   let q644 := Oom.dot (Int.negSucc 0) (Oom.L w) q271
   let q645 := Oom.dot (Int.negSucc 0) (Oom.L w) q590
   let q646 := Oom.dot (Int.negSucc 0) (Oom.L w) q591
   let q647 := Oom.dot (Int.negSucc 0) (Oom.L w) q592
   have q660 := Oom.fuse_right _ _ _ _ _ _ q48 q586 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q661 := Oom.fuse_cancel _ _ _ _ _ _ q660 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q662 := Oom.fuse_both _ _ _ _ _ _ q661 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q664 := Oom.fuse_left _ _ _ _ _ _ q609 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q665 := Oom.fuse_right _ _ _ _ _ _ q664 q586 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q666 := Oom.fuse_cancel _ _ _ _ _ _ q665 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q667 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.negSucc 1000996) (Int.ofNat 0) (Int.negSucc 1000996) (@Eq.refl ℤ (Int.negSucc 1000996))
   have q669 := Oom.fuse_right _ _ _ _ _ _ q360 q586 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q670 := Oom.fuse_cancel _ _ _ _ _ _ q669 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q671 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.negSucc 1000995) (Int.ofNat 0) (Int.negSucc 1000995) (@Eq.refl ℤ (Int.negSucc 1000995))
   have q673 := Oom.fuse_left _ _ _ _ _ _ q449 q539 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q674 := Oom.fuse_right _ _ _ _ _ _ q673 q586 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q675 := Oom.fuse_cancel _ _ _ _ _ _ q674 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.negSucc 986) (Int.ofNat 0) (Int.negSucc 986) (@Eq.refl ℤ (Int.negSucc 986))
   have q678 := Oom.fuse_left _ _ _ _ _ _ q449 q562 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q679 := Oom.fuse_right _ _ _ _ _ _ q678 q586 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q680 := Oom.fuse_cancel _ _ _ _ _ _ q679 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q681 := Oom.fuse_both _ _ _ _ _ _ q680 Oom.dotU (Int.negSucc 892) (Int.ofNat 0) (Int.negSucc 892) (@Eq.refl ℤ (Int.negSucc 892))
   have q683 := Oom.fuse_left _ _ _ _ _ _ q449 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q684 := Oom.fuse_right _ _ _ _ _ _ q683 q586 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q685 := Oom.fuse_cancel _ _ _ _ _ _ q684 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.negSucc 891) (Int.ofNat 0) (Int.negSucc 891) (@Eq.refl ℤ (Int.negSucc 891))
   have q691 := fun (q639 : Oom.Miss false q640 → False) (q641 : Oom.Miss false q272 → Oom.Miss false q642 → Oom.Miss true q243 → Oom.Miss true (Oom.dot (Int.negSucc 1000996) Oom.dotU q643) → Oom.Miss true (Oom.dot
     (Int.negSucc 1000995) Oom.dotU q644) → Oom.Miss true q436 → Oom.Miss true (Oom.dot (Int.negSucc 986) Oom.dotU q645) → Oom.Miss true q321 → Oom.Miss true (Oom.dot (Int.negSucc 892) Oom.dotU q646) → Oom.Miss true (Oom.dot
     (Int.negSucc 891) Oom.dotU q647) → False) (q648 : Oom.Miss false q272) (q649 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q586 Oom.dotZ))) (q650 : Oom.Miss true q243) (q651 : Oom.Miss true (Oom.dot
     (Int.negSucc 1000996) Oom.dotU (Oom.dot (Int.negSucc 0) q586 q589))) (q652 : Oom.Miss true (Oom.dot (Int.negSucc 1000995) Oom.dotU (Oom.dot (Int.negSucc 0) q586 q271))) (q653 : Oom.Miss true q436) (q654 : Oom.Miss true (Oom.dot
     (Int.negSucc 986) Oom.dotU (Oom.dot (Int.negSucc 0) q586 q590))) (q655 : Oom.Miss true q321) (q656 : Oom.Miss true (Oom.dot (Int.negSucc 892) Oom.dotU (Oom.dot (Int.negSucc 0) q586 q591))) (q657 : Oom.Miss true (Oom.dot
     (Int.negSucc 891) Oom.dotU (Oom.dot (Int.negSucc 0) q586 q592))) => have q689 := (fun (q659 : Oom.Holds false q640) => have q663 := (Oom.fuse_pos _ _ _ _ _ _ q662 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q649 q659 :); have q668 := (Oom.fuse_pos _ _ _ _ _ _ q667 rfl rfl rfl true _ q651 q659 :); have q672 := (Oom.fuse_pos _ _ _ _ _ _ q671 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q652 q659 :); have q677 := (Oom.fuse_pos _ _ _ _ _ _ q676 rfl rfl rfl true _ q654 q659 :); have q682 := (Oom.fuse_pos _ _ _ _ _ _ q681 rfl rfl rfl true _ q656 q659 :);
     have q687 := (Oom.fuse_pos _ _ _ _ _ _ q686 rfl rfl rfl true _ q657 q659 :); (q641 q648 q663 q650 q668 q672 q653 q677 q655 q682 q687 :) :); (Oom.pivot _ _ (fun (q658 : Oom.Miss false q640) => q639 q658) q689 :)
   have q694 := fun (q692 : Oom.Miss false q640) => Oom.Laws.L_leRow _ _ hw (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q586 _ _ _ rfl) q692)
   let q697 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1001000)) q271
   have q711 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1001001)
   have q712 := Oom.fuse_cancel _ _ _ _ _ _ q711 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q713 := Oom.fuse_both _ _ _ _ _ _ q712 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1001000))
   have q715 := Oom.fuse_left _ _ _ _ _ _ q664 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q716 := Oom.fuse_cancel _ _ _ _ _ _ q715 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q717 := Oom.fuse_both _ _ _ _ _ _ q716 Oom.dotU (Int.ofNat 3) (Int.negSucc 1000999) (Int.negSucc 1000996) (@Eq.refl ℤ (Int.negSucc 1000996))
   have q719 := Oom.fuse_left _ _ _ _ _ _ q360 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q720 := Oom.fuse_cancel _ _ _ _ _ _ q719 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q721 := Oom.fuse_both _ _ _ _ _ _ q720 Oom.dotU (Int.ofNat 4) (Int.negSucc 1000999) (Int.negSucc 1000995) (@Eq.refl ℤ (Int.negSucc 1000995))
   have q723 := Oom.fuse_left _ _ _ _ _ _ q673 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q724 := Oom.fuse_cancel _ _ _ _ _ _ q723 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q725 := Oom.fuse_both _ _ _ _ _ _ q724 Oom.dotU (Int.ofNat 1000013) (Int.negSucc 1000999) (Int.negSucc 986) (@Eq.refl ℤ (Int.negSucc 986))
   have q727 := Oom.fuse_left _ _ _ _ _ _ q678 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q728 := Oom.fuse_cancel _ _ _ _ _ _ q727 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q729 := Oom.fuse_both _ _ _ _ _ _ q728 Oom.dotU (Int.ofNat 1000107) (Int.negSucc 1000999) (Int.negSucc 892) (@Eq.refl ℤ (Int.negSucc 892))
   have q731 := Oom.fuse_left _ _ _ _ _ _ q683 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q732 := Oom.fuse_cancel _ _ _ _ _ _ q731 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q733 := Oom.fuse_both _ _ _ _ _ _ q732 Oom.dotU (Int.ofNat 1000108) (Int.negSucc 1000999) (Int.negSucc 891) (@Eq.refl ℤ (Int.negSucc 891))
   have q736 := Oom.fuse_cancel _ _ _ _ _ _ q360 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q737 := Oom.fuse_both _ _ _ _ _ _ q736 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000999) (Int.negSucc 1001000) (@Eq.refl ℤ (Int.negSucc 1001000))
   have q739 := Oom.fuse_cancel _ _ _ _ _ _ q449 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q740 := Oom.fuse_both _ _ _ _ _ _ q739 Oom.dotU (Int.ofNat 1000109) (Int.negSucc 1000999) (Int.negSucc 890) (@Eq.refl ℤ (Int.negSucc 890))
   have q744 := fun (q695 : Oom.Miss false (Oom.dot (Int.negSucc 1000999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1001000)) Oom.dotZ)) → False) (q696 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L (2 ^ shield 1001000)) Oom.dotZ)) → Oom.Miss false q272 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q697) → Oom.Miss false q642 → Oom.Miss true q243 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L (2 ^ shield 1001000)) q643)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1001000)) q644)) → Oom.Miss true (Oom.dot (Int.ofNat 1000109) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 1001000)) q276)) → Oom.Miss true (Oom.dot (Int.ofNat 1000013) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1001000)) q645)) → Oom.Miss true q321 → Oom.Miss true (Oom.dot (Int.ofNat 1000107) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ shield 1001000)) q646)) → Oom.Miss true (Oom.dot (Int.ofNat 1000108) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1001000)) q647)) → False) (q698 : Oom.Miss false q272) (q699 : Oom.Miss false q642)
     (q700 : Oom.Miss true q243) (q701 : Oom.Miss true (Oom.dot (Int.negSucc 1000996) Oom.dotU q643)) (q702 : Oom.Miss true (Oom.dot (Int.negSucc 1000995) Oom.dotU q644)) (q703 : Oom.Miss true q436) (q704 : Oom.Miss true (Oom.dot
     (Int.negSucc 986) Oom.dotU q645)) (q705 : Oom.Miss true q321) (q706 : Oom.Miss true (Oom.dot (Int.negSucc 892) Oom.dotU q646)) (q707 : Oom.Miss true (Oom.dot (Int.negSucc 891) Oom.dotU q647)) => have q709 := (fun (q708 : Oom.Miss false
     (Oom.dot (Int.negSucc 1000999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1001000)) Oom.dotZ))) => q695 q708 :); have q735 := (Oom.weaken false false (Int.negSucc 1001000) (Int.negSucc 0) q271 rfl q698 :); have q743 := (fun
     (q710 : Oom.Holds false (Oom.dot (Int.negSucc 1000999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1001000)) Oom.dotZ))) => have q714 := (Oom.fuse_pos _ _ _ _ _ _ q713 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q710 :); have q718 := (Oom.fuse_pos _ _ _ _ _ _ q717 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q701 q710 :);
     have q722 := (Oom.fuse_pos _ _ _ _ _ _ q721 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q702 q710 :); have q726 := (Oom.fuse_pos _ _ _ _ _ _ q725 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q704 q710 :); have q730 := (Oom.fuse_pos _ _ _ _ _ _ q729 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q706 q710 :); have q734 := (Oom.fuse_pos _ _ _ _ _ _ q733 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q707 q710 :); have q738 := (Oom.fuse_pos _ _ _ _ _ _ q737 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q735 q710 :); have q741 := (Oom.fuse_pos _ _ _ _ _ _ q740
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q703 q710 :); (q696 q714 q698 q738 q699 q700 q718 q722 q741 q726 q705 q730 q734 :) :); (Oom.pivot _ _ q709 q743 :)
   have q745 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 1001000))
   have q746 := And.right (Oom.Laws.V_num _ _ (shield_eq 1001000))
   have q747 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 1000999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1001000)) Oom.dotZ)) q746
   have q748 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.V (shield 1001000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q749 := Oom.fuse_both _ _ _ _ _ _ q748 Oom.dotU (Int.ofNat 1001000) (Int.negSucc 1000999) (Int.ofNat 0) rfl
   have q750 := Oom.fuse_pos _ _ _ _ _ _ q749 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q747
   have q751 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.V (shield 1001000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q752 := Oom.fuse_cancel _ _ _ _ _ _ q751 (Oom.L (2 ^ shield 1001000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q753 := Oom.fuse_both _ _ _ _ _ _ q752 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000999) (Int.ofNat 1001000) (@Eq.refl ℤ (Int.ofNat 1001000))
   have q754 := Oom.fuse_neg _ _ _ _ _ _ q753 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q750
   have q755 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1001000)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1001000)) Oom.dotZ)))) _ q745 q754
   let q757 := Oom.L q2
   let q758 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q757 q697)
   let q760 := Oom.dot (Int.ofNat 1) q341 q213
   let q761 := Oom.dot (Int.negSucc 0) q757 (Oom.dot (Int.negSucc 0) (Oom.L w) Oom.dotZ)
   let q762 := Oom.dot (Int.ofNat 1) q539 q275
   let q763 := Oom.dot (Int.ofNat 1) q562 q275
   let q764 := Oom.dot (Int.ofNat 1) q341 q275
   have q780 := Oom.fuse_right _ _ _ _ _ _ q48 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q781 := Oom.fuse_right _ _ _ _ _ _ q780 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q782 := Oom.fuse_cancel _ _ _ _ _ _ q781 q757 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q783 := Oom.fuse_both _ _ _ _ _ _ q782 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q785 := Oom.fuse_right _ _ _ _ _ _ q608 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q786 := Oom.fuse_left _ _ _ _ _ _ q785 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q787 := Oom.fuse_left _ _ _ _ _ _ q786 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q788 := Oom.fuse_right _ _ _ _ _ _ q787 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q789 := Oom.fuse_cancel _ _ _ _ _ _ q788 q757 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q790 := Oom.fuse_both _ _ _ _ _ _ q789 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q792 := Oom.fuse_left _ _ _ _ _ _ q780 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q793 := Oom.fuse_right _ _ _ _ _ _ q792 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q794 := Oom.fuse_cancel _ _ _ _ _ _ q793 q757 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q795 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q797 := Oom.fuse_right _ _ _ _ _ _ q448 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q798 := Oom.fuse_right _ _ _ _ _ _ q797 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q799 := Oom.fuse_cancel _ _ _ _ _ _ q798 q757 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q800 := Oom.fuse_both _ _ _ _ _ _ q799 Oom.dotU (Int.ofNat 1000109) (Int.ofNat 0) (Int.ofNat 1000109) (@Eq.refl ℤ (Int.ofNat 1000109))
   have q802 := Oom.fuse_left _ _ _ _ _ _ q797 q539 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q803 := Oom.fuse_left _ _ _ _ _ _ q802 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q804 := Oom.fuse_right _ _ _ _ _ _ q803 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q805 := Oom.fuse_cancel _ _ _ _ _ _ q804 q757 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q806 := Oom.fuse_both _ _ _ _ _ _ q805 Oom.dotU (Int.ofNat 1000013) (Int.ofNat 0) (Int.ofNat 1000013) rfl
   have q808 := Oom.fuse_left _ _ _ _ _ _ q797 q562 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q809 := Oom.fuse_left _ _ _ _ _ _ q808 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q810 := Oom.fuse_right _ _ _ _ _ _ q809 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q811 := Oom.fuse_cancel _ _ _ _ _ _ q810 q757 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q812 := Oom.fuse_both _ _ _ _ _ _ q811 Oom.dotU (Int.ofNat 1000107) (Int.ofNat 0) (Int.ofNat 1000107) rfl
   have q814 := Oom.fuse_left _ _ _ _ _ _ q797 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q815 := Oom.fuse_left _ _ _ _ _ _ q814 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q816 := Oom.fuse_right _ _ _ _ _ _ q815 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q817 := Oom.fuse_cancel _ _ _ _ _ _ q816 q757 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q818 := Oom.fuse_both _ _ _ _ _ _ q817 Oom.dotU (Int.ofNat 1000108) (Int.ofNat 0) (Int.ofNat 1000108) rfl
   have q822 := fun (q756 : Oom.Miss false q758 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1001000)) Oom.dotZ)) → Oom.Miss false q272 → False) (q759 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q757 Oom.dotZ)) → Oom.Miss false q642 → Oom.Miss true q243 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q757 (Oom.dot (Int.negSucc 0)
     (Oom.L w) q760))) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q761) → Oom.Miss true (Oom.dot (Int.ofNat 1000109) Oom.dotU (Oom.dot (Int.negSucc 0) q757 q275)) → Oom.Miss true (Oom.dot (Int.ofNat 1000013) Oom.dotU (Oom.dot
     (Int.negSucc 0) q757 (Oom.dot (Int.negSucc 0) (Oom.L w) q762))) → Oom.Miss true q321 → Oom.Miss true (Oom.dot (Int.ofNat 1000107) Oom.dotU (Oom.dot (Int.negSucc 0) q757 (Oom.dot (Int.negSucc 0) (Oom.L w) q763))) → Oom.Miss true
     (Oom.dot (Int.ofNat 1000108) Oom.dotU (Oom.dot (Int.negSucc 0) q757 (Oom.dot (Int.negSucc 0) (Oom.L w) q764))) → False) (q765 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 1001000)) Oom.dotZ))) (q766 : Oom.Miss false q272) (q767 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q697)) (q768 : Oom.Miss false q642) (q769 : Oom.Miss true q243) (q770 : Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1001000)) q643))) (q771 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1001000)) q644))) (q772 : Oom.Miss true (Oom.dot
     (Int.ofNat 1000109) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1001000)) q276))) (q773 : Oom.Miss true (Oom.dot (Int.ofNat 1000013) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1001000)) q645)))
     (q774 : Oom.Miss true q321) (q775 : Oom.Miss true (Oom.dot (Int.ofNat 1000107) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1001000)) q646))) (q776 : Oom.Miss true (Oom.dot (Int.ofNat 1000108) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L (2 ^ shield 1001000)) q647))) => have q778 := (fun (q777 : Oom.Miss false q758) => q756 q777 q765 q766 :); have q821 := (fun (q779 : Oom.Holds false q758) =>
     have q784 := (Oom.fuse_pos _ _ _ _ _ _ q783 rfl rfl rfl false _ q767 q779 :); have q791 := (Oom.fuse_pos _ _ _ _ _ _ q790 rfl rfl rfl true _ q770 q779 :); have q796 := (Oom.fuse_pos _ _ _ _ _ _ q795 rfl rfl rfl true _ q771 q779 :);
     have q801 := (Oom.fuse_pos _ _ _ _ _ _ q800 rfl rfl rfl true _ q772 q779 :); have q807 := (Oom.fuse_pos _ _ _ _ _ _ q806 rfl rfl rfl true _ q773 q779 :); have q813 := (Oom.fuse_pos _ _ _ _ _ _ q812 rfl rfl rfl true _ q775 q779 :);
     have q819 := (Oom.fuse_pos _ _ _ _ _ _ q818 rfl rfl rfl true _ q776 q779 :); (q759 q784 q768 q769 q791 q796 q801 q807 q774 q813 q819 :) :); (Oom.pivot _ _ q778 q821 :)
   let q824 := Oom.L q3
   let q825 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q824 q761)
   let q827 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q824 q760)
   let q828 := Oom.dot (Int.negSucc 0) q824 Oom.dotZ
   let q829 := Oom.dot (Int.ofNat 4) Oom.dotU q828
   let q830 := Oom.dot (Int.negSucc 0) q824 (Oom.dot (Int.ofNat 1) (Oom.L w) q275)
   let q831 := Oom.dot (Int.ofNat 1000109) Oom.dotU q830
   let q832 := Oom.dot (Int.ofNat 1000013) Oom.dotU (Oom.dot (Int.negSucc 0) q824 q762)
   let q833 := Oom.dot (Int.ofNat 1000107) Oom.dotU (Oom.dot (Int.negSucc 0) q824 q763)
   let q834 := Oom.dot (Int.ofNat 1000108) Oom.dotU (Oom.dot (Int.negSucc 0) q824 q764)
   have q848 := Oom.fuse_left _ _ _ _ _ _ q608 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q849 := Oom.fuse_right _ _ _ _ _ _ q848 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q850 := Oom.fuse_right _ _ _ _ _ _ q849 q757 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q851 := Oom.fuse_cancel _ _ _ _ _ _ q850 q824 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q852 := Oom.fuse_both _ _ _ _ _ _ q851 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q854 := Oom.fuse_right _ _ _ _ _ _ q48 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q855 := Oom.fuse_right _ _ _ _ _ _ q854 q757 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q856 := Oom.fuse_cancel _ _ _ _ _ _ q855 q824 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q859 := Oom.fuse_cancel _ _ _ _ _ _ q448 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q860 := Oom.fuse_right _ _ _ _ _ _ q859 q757 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q861 := Oom.fuse_cancel _ _ _ _ _ _ q860 q824 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q862 := Oom.fuse_both _ _ _ _ _ _ q861 Oom.dotU (Int.ofNat 1000109) (Int.ofNat 0) (Int.ofNat 1000109) (@Eq.refl ℤ (Int.ofNat 1000109))
   have q864 := Oom.fuse_left _ _ _ _ _ _ q448 q539 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q865 := Oom.fuse_right _ _ _ _ _ _ q864 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q866 := Oom.fuse_right _ _ _ _ _ _ q865 q757 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q867 := Oom.fuse_cancel _ _ _ _ _ _ q866 q824 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q868 := Oom.fuse_both _ _ _ _ _ _ q867 Oom.dotU (Int.ofNat 1000013) (Int.ofNat 0) (Int.ofNat 1000013) rfl
   have q870 := Oom.fuse_left _ _ _ _ _ _ q448 q562 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q871 := Oom.fuse_right _ _ _ _ _ _ q870 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q872 := Oom.fuse_right _ _ _ _ _ _ q871 q757 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q873 := Oom.fuse_cancel _ _ _ _ _ _ q872 q824 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q874 := Oom.fuse_both _ _ _ _ _ _ q873 Oom.dotU (Int.ofNat 1000107) (Int.ofNat 0) (Int.ofNat 1000107) rfl
   have q876 := Oom.fuse_left _ _ _ _ _ _ q448 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q877 := Oom.fuse_right _ _ _ _ _ _ q876 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q878 := Oom.fuse_right _ _ _ _ _ _ q877 q757 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q879 := Oom.fuse_cancel _ _ _ _ _ _ q878 q824 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q880 := Oom.fuse_both _ _ _ _ _ _ q879 Oom.dotU (Int.ofNat 1000108) (Int.ofNat 0) (Int.ofNat 1000108) rfl
   have q883 := fun (q823 : Oom.Miss false q825 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q757 Oom.dotZ)) → Oom.Miss false q642 → False)
     (q826 : Oom.Miss true q243 → Oom.Miss true q827 → Oom.Miss true q829 → Oom.Miss true q831 → Oom.Miss true q832 → Oom.Miss true q321 → Oom.Miss true q833 → Oom.Miss true q834 → False) (q835 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q757 Oom.dotZ))) (q836 : Oom.Miss false q642) (q837 : Oom.Miss true q243) (q838 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q757 (Oom.dot (Int.negSucc 0)
     (Oom.L w) q760)))) (q839 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q761)) (q840 : Oom.Miss true (Oom.dot (Int.ofNat 1000109) Oom.dotU (Oom.dot (Int.negSucc 0) q757 q275))) (q841 : Oom.Miss true (Oom.dot
     (Int.ofNat 1000013) Oom.dotU (Oom.dot (Int.negSucc 0) q757 (Oom.dot (Int.negSucc 0) (Oom.L w) q762)))) (q842 : Oom.Miss true q321) (q843 : Oom.Miss true (Oom.dot (Int.ofNat 1000107) Oom.dotU (Oom.dot (Int.negSucc 0) q757 (Oom.dot
     (Int.negSucc 0) (Oom.L w) q763)))) (q844 : Oom.Miss true (Oom.dot (Int.ofNat 1000108) Oom.dotU (Oom.dot (Int.negSucc 0) q757 (Oom.dot (Int.negSucc 0) (Oom.L w) q764)))) => have q846 := (fun (q845 : Oom.Miss false q825) =>
     q823 q845 q835 q836 :); have q882 := (fun (q847 : Oom.Holds false q825) => have q853 := (Oom.fuse_pos _ _ _ _ _ _ q852 rfl rfl rfl true _ q838 q847 :); have q858 := (Oom.fuse_pos _ _ _ _ _ _ q857 rfl rfl rfl true _ q839 q847 :);
     have q863 := (Oom.fuse_pos _ _ _ _ _ _ q862 rfl rfl rfl true _ q840 q847 :); have q869 := (Oom.fuse_pos _ _ _ _ _ _ q868 rfl rfl rfl true _ q841 q847 :); have q875 := (Oom.fuse_pos _ _ _ _ _ _ q874 rfl rfl rfl true _ q843 q847 :);
     have q881 := (Oom.fuse_pos _ _ _ _ _ _ q880 rfl rfl rfl true _ q844 q847 :); (q826 q837 q853 q858 q863 q869 q842 q875 q881 :) :); (Oom.pivot _ _ q846 q882 :)
   let q886 := Oom.dot (Int.negSucc 1000009) Oom.dotU q242
   let q887 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) q320)
   let q888 := Oom.dot (Int.negSucc 0) Oom.dotU q320
   let q889 := Oom.dot (Int.ofNat 1) (Oom.L 1) q242
   let q890 := Oom.dot (Int.ofNat 0) Oom.dotU q889
   have q903 := Oom.fuse_left _ _ _ _ _ _ q48 q212 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q904 := Oom.fuse_left _ _ _ _ _ _ q903 (Oom.L t) (Int.ofNat 8) (Int.ofNat 8) rfl
   have q905 := Oom.fuse_cancel _ _ _ _ _ _ q904 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q911 := fun (q884 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False)
     (q885 : Oom.Miss true q886 → Oom.Miss true q827 → Oom.Miss true q829 → Oom.Miss true q831 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q833 → Oom.Miss true q834 → Oom.Miss true q890 → False)
     (q891 : Oom.Miss true q243) (q892 : Oom.Miss true q827) (q893 : Oom.Miss true q829) (q894 : Oom.Miss true q831) (q895 : Oom.Miss true q832) (q896 : Oom.Miss true q321) (q897 : Oom.Miss true q833) (q898 : Oom.Miss true q834) =>
     have q900 := (fun (q899 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q884 q899 :); have q902 := (Oom.weaken true true (Int.negSucc 1000009) (Int.ofNat 0) q242 rfl q891 :);
     have q908 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 0) q320 rfl q896 :); have q910 := (fun (q901 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) =>
     have q907 := (Oom.fuse_pos _ _ _ _ _ _ q906 rfl rfl rfl true _ q896 q901 :); (q885 q902 q892 q893 q894 q895 q907 q908 q897 q898 (@Oom.fuse_pos _ _ _ q890 _ q243 (@Oom.fuse_both _ _ _ q889 _ q242
     (@Oom.fuse_cancel _ _ _ q242 _ q242 q903 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q891 q901) :) :); (Oom.pivot _ _ q900 q910 :)
   have q912 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   let q914 := Oom.L q9
   let q915 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q914 q760)
   let q917 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q914 q828)
   have q930 := Oom.fuse_right _ _ _ _ _ _ q48 q179 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q931 := Oom.fuse_right _ _ _ _ _ _ q930 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q932 := Oom.fuse_left _ _ _ _ _ _ q931 q824 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q933 := Oom.fuse_cancel _ _ _ _ _ _ q932 q914 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q934 := Oom.fuse_both _ _ _ _ _ _ q933 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
   have q939 := fun (q913 : Oom.Miss false q915 → False)
     (q916 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q829 → Oom.Miss true q831 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q833 → Oom.Miss true q834 → Oom.Miss true q890 → False)
     (q918 : Oom.Miss true q886) (q919 : Oom.Miss true q827) (q920 : Oom.Miss true q829) (q921 : Oom.Miss true q831) (q922 : Oom.Miss true q832) (q923 : Oom.Miss true q887) (q924 : Oom.Miss true q888) (q925 : Oom.Miss true q833)
     (q926 : Oom.Miss true q834) (q927 : Oom.Miss true q890) => have q937 := (fun (q929 : Oom.Holds false q915) => have q935 := (Oom.fuse_pos _ _ _ _ _ _ q934 rfl rfl rfl true _ q919 q929 :);
     (q916 q918 q935 q920 q921 q922 q923 q924 q925 q926 q927 :) :); (Oom.pivot _ _ (fun (q928 : Oom.Miss false q915) => q913 q928) q937 :)
   have q940 := Oom.fuse_right _ _ _ _ _ _ q122 q179 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q941 := Oom.fuse_right _ _ _ _ _ _ q940 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q942 := @Oom.L (@Finset.sum (Fin B × Fin b) ℕ _ (@Finset.univ (Fin B × Fin b) (Fintype.ofFinite (Fin B × Fin b))) (fun i => q8))
   have q943 := Oom.fuse_left _ _ _ _ _ _ q941 q942 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q944 := Oom.fuse_cancel _ _ _ _ _ _ q943 q914 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q945 := Oom.fuse_both _ _ _ _ _ _ q944 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) rfl
   have q946 := Oom.fuse_cancel _ _ _ _ _ _ q48 q179 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q947 := Oom.fuse_cancel _ _ _ _ _ _ q946 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q948 := Oom.fuse_cancel _ _ _ _ _ _ q947 q942 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q949 := Oom.fuse_both _ _ _ _ _ _ q948 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q951 := peak fun (i : Fin B × Fin b) => q8
   let q952 := Oom.L (q19 * q951)
   let q953 := Oom.L q951
   have q956 := fun (q950 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q952 (Oom.dot (Int.ofNat 1) q953 q275)))) (q954 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q952 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q19 q951 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q952 _ _ _ (@Oom.Order.step _ _ q212 q953 _ q275 rfl) rfl) q950) q954
   have q957 := Oom.fuse_left _ _ _ _ _ _ q940 q212 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q958 := Oom.fuse_right _ _ _ _ _ _ q957 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q959 := Oom.fuse_left _ _ _ _ _ _ q958 q953 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q960 := Oom.fuse_cancel _ _ _ _ _ _ q959 q952 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q961 := Oom.fuse_both _ _ _ _ _ _ q960 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) rfl
   have q962 := Oom.fuse_left _ _ _ _ _ _ q48 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q963 := Oom.fuse_left _ _ _ _ _ _ q962 q212 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q964 := Oom.fuse_cancel _ _ _ _ _ _ q963 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q965 := Oom.fuse_cancel _ _ _ _ _ _ q964 q953 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q966 := Oom.fuse_both _ _ _ _ _ _ q965 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q967 := Oom.fuse_cancel _ _ _ _ _ _ q946 q212 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q968 := Oom.fuse_both _ _ _ _ _ _ q967 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q969 := Oom.fuse_pos _ _ _ _ _ _ q968 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ q214 q237)
   have q971 := peak_le (fun (q970 : Fin B × Fin b) => Nat.le_refl q8)
   have q972 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
   have q973 := And.right (And.right (@Oom.Laws.L_add_up _ q6 q7 rfl))
   let q975 := Oom.L q6
   let q976 := Oom.L q5
   have q979 := fun (q974 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q975 (Oom.dot (Int.ofNat 1) q976 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q977 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q975 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q6)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q975 _ _ _ (@Oom.Order.step _ _ _ q976 _ _ rfl) rfl) q974) q977
   have q980 := Oom.fuse_left _ _ _ _ _ _ q459 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q981 := Oom.fuse_left _ _ _ _ _ _ q980 q976 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q982 := Oom.fuse_cancel _ _ _ _ _ _ q981 q975 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q983 := Oom.fuse_both _ _ _ _ _ _ q982 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q984 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin t))
   have q985 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q976 q342)) q984
   have q986 := Oom.fuse_left _ _ _ _ _ _ q485 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q987 := Oom.fuse_cancel _ _ _ _ _ _ q986 q976 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q988 := Oom.fuse_both _ _ _ _ _ _ q987 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q989 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q990 := Oom.fuse_both _ _ _ _ _ _ q989 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q991 := Oom.fuse_pos _ _ _ _ _ _ q990 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
   have q992 := Oom.fuse_pos _ _ _ _ _ _ q988 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q991 q985
   have q993 := Oom.fuse_neg _ _ _ _ _ _ q983 rfl rfl rfl false false q992
   have q994 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
   have q995 := Oom.fuse_cancel _ _ _ _ _ _ q994 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q996 := Oom.fuse_both _ _ _ _ _ _ q995 Oom.dotU (Int.negSucc 1) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q997 := Oom.fuse_pos _ _ _ _ _ _ q996 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q476
   have q998 := Oom.fuse_cancel _ _ _ _ _ _ q459 q975 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q999 := Oom.fuse_both _ _ _ _ _ _ q998 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1000 := Oom.fuse_neg _ _ _ _ _ _ q999 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q997
   have q1001 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q979 q993 q1000)
   have q1002 := Oom.fuse_cancel _ _ _ _ _ _ q485 q975 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1003 := Oom.fuse_both _ _ _ _ _ _ q1002 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1004 := Oom.fuse_pos _ _ _ _ _ _ q1003 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1001
   have q1005 := Oom.fuse_left _ _ _ _ _ _ q459 q975 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1006 := Oom.L q7
   have q1007 := Oom.fuse_cancel _ _ _ _ _ _ q1005 q1006 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1008 := Oom.fuse_both _ _ _ _ _ _ q1007 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1009 := Oom.fuse_neg _ _ _ _ _ _ q1008 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1004
   have q1010 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
   have q1011 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q1011 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1013 := Oom.fuse_both _ _ _ _ _ _ q1012 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1014 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1015 := Oom.fuse_both _ _ _ _ _ _ q1014 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1016 := Oom.fuse_pos _ _ _ _ _ _ q1015 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q1017 := Oom.fuse_neg _ _ _ _ _ _ q1013 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1016
   have q1018 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
   have q1019 := Oom.fuse_both _ _ _ _ _ _ q1014 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1020 := Oom.fuse_pos _ _ _ _ _ _ q1019 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q1021 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q1020
   have q1022 := Oom.fuse_cancel _ _ _ _ _ _ q1011 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1023 := Oom.fuse_both _ _ _ _ _ _ q1022 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1024 := Oom.fuse_neg _ _ _ _ _ _ q1023 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1016
   have q1025 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1018) q1024 q1021
   have q1026 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1027 := Oom.fuse_both _ _ _ _ _ _ q1026 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1028 := Oom.fuse_pos _ _ _ _ _ _ q1027 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1025)
   have q1029 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q1028
   have q1030 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1010) q1017 q1029
   have q1031 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1032 := Oom.fuse_both _ _ _ _ _ _ q1031 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1033 := Oom.fuse_pos _ _ _ _ _ _ q1032 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1030)
   have q1034 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1006 q342))) _ q1033
   have q1035 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1006 (Oom.dot (Int.ofNat 1) q975 Oom.dotZ)))) _ _ q973 q1009 q1034
   have q1036 := Oom.fuse_cancel _ _ _ _ _ _ q485 q1006 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1037 := Oom.fuse_both _ _ _ _ _ _ q1036 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1038 := Oom.fuse_pos _ _ _ _ _ _ q1037 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1035)
   have q1039 := Oom.fuse_left _ _ _ _ _ _ q459 q1006 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1040 := Oom.L q8
   have q1041 := Oom.fuse_cancel _ _ _ _ _ _ q1039 q1040 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1042 := Oom.fuse_both _ _ _ _ _ _ q1041 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1043 := Oom.fuse_neg _ _ _ _ _ _ q1042 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1038
   have q1044 := Oom.fuse_pos _ _ _ _ _ _ q357 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q476
   have q1045 := Oom.fuse_left _ _ _ _ _ _ q48 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1046 := Oom.fuse_cancel _ _ _ _ _ _ q1045 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1047 := Oom.fuse_both _ _ _ _ _ _ q1046 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1048 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q912
   have q1049 := Oom.fuse_pos _ _ _ _ _ _ q1047 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1044 q1048
   have q1050 := Oom.fuse_left _ _ _ _ _ _ q459 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1051 := Oom.fuse_cancel _ _ _ _ _ _ q1050 q1040 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1052 := Oom.fuse_both _ _ _ _ _ _ q1051 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1053 := Oom.fuse_neg _ _ _ _ _ _ q1052 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1049
   have q1054 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1040 (Oom.dot (Int.ofNat 1) q1006 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1040
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q972 q1043 q1053
   have q1055 := Oom.fuse_cancel _ _ _ _ _ _ q485 q1040 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1056 := Oom.fuse_both _ _ _ _ _ _ q1055 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1057 := Oom.fuse_pos _ _ _ _ _ _ q1056 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1054)
   have q1058 := Oom.fuse_left _ _ _ _ _ _ q459 q1040 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1059 := Oom.fuse_cancel _ _ _ _ _ _ q1058 q953 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1060 := Oom.fuse_both _ _ _ _ _ _ q1059 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1061 := Oom.fuse_neg _ _ _ _ _ _ q1060 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1057
   have q1062 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q953 (Oom.dot (Int.ofNat 1) q1040 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q971) q1061
   have q1063 := Oom.fuse_pos _ _ _ _ _ _ q966 rfl rfl rfl true _ q969 (Oom.FM.Forward.toHolds _ _ q1062)
   have q1064 := Oom.fuse_neg _ _ _ _ _ _ q961 rfl rfl rfl false false q1063
   have q1065 := Oom.fuse_cancel _ _ _ _ _ _ q962 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1066 := Oom.fuse_both _ _ _ _ _ _ q1065 Oom.dotU (Int.negSucc 2) (Int.negSucc 2) (Int.negSucc 5) rfl
   have q1067 := Oom.fuse_cancel _ _ _ _ _ _ q994 q179 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1068 := Oom.fuse_both _ _ _ _ _ _ q1067 Oom.dotU (Int.negSucc 5) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1069 := Oom.fuse_pos _ _ _ _ _ _ q1068 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
   have q1070 := Oom.fuse_pos _ _ _ _ _ _ q1066 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1069 q476
   have q1071 := Oom.fuse_cancel _ _ _ _ _ _ q941 q952 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1072 := Oom.fuse_both _ _ _ _ _ _ q1071 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q1073 := Oom.fuse_neg _ _ _ _ _ _ q1072 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1070
   have q1074 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q956 q1064 q1073)
   have q1075 := Oom.fuse_cancel _ _ _ _ _ _ q947 q952 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1076 := Oom.fuse_both _ _ _ _ _ _ q1075 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1077 := Oom.fuse_pos _ _ _ _ _ _ q1076 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1074
   have q1078 := Oom.fuse_left _ _ _ _ _ _ q941 q952 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1079 := Oom.fuse_cancel _ _ _ _ _ _ q1078 q942 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1080 := Oom.fuse_both _ _ _ _ _ _ q1079 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1081 := Oom.fuse_neg _ _ _ _ _ _ q1080 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1077
   have q1082 := @Oom.sum_bound (Fin B × Fin b) (Fintype.ofFinite (Fin B × Fin b)) (fun i => q8)
   have q1083 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q942 (Oom.dot (Int.ofNat 1) q952 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1082) q1081
   have q1084 := Oom.fuse_pos _ _ _ _ _ _ q949 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1083)
   have q1085 := Oom.fuse_neg _ _ _ _ _ _ q945 rfl rfl rfl false false q1084
   have q1086 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q914 (Oom.dot (Int.ofNat 1) q942 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q9 _ (@Oom.eq_le q9 _ rfl)) q1085
   have q1102 := Oom.fuse_left _ _ _ _ _ _ q903 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1103 := Oom.fuse_cancel _ _ _ _ _ _ q1102 (Oom.L (2 ^ shield 1000100)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1104 := Oom.fuse_both _ _ _ _ _ _ q1103 Oom.dotU (Int.negSucc 1000099) (Int.ofNat 1000100) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1108 := fun (q1087 : Oom.Miss false (Oom.dot (Int.ofNat 1000100) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000100)) Oom.dotZ)) → False)
     (q1088 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q829 → Oom.Miss true q831 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q833 → Oom.Miss true q834 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000099) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000100)) q889)) → Oom.Miss true (Oom.dot (Int.negSucc 1000099) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000100)) Oom.dotZ)) → False)
     (q1089 : Oom.Miss true q886) (q1090 : Oom.Miss true q917) (q1091 : Oom.Miss true q829) (q1092 : Oom.Miss true q831) (q1093 : Oom.Miss true q832) (q1094 : Oom.Miss true q887) (q1095 : Oom.Miss true q888) (q1096 : Oom.Miss true q833)
     (q1097 : Oom.Miss true q834) (q1098 : Oom.Miss true q890) => have q1100 := (fun (q1099 : Oom.Miss false (Oom.dot (Int.ofNat 1000100) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000100)) Oom.dotZ))) => q1087 q1099 :);
     have q1107 := (fun (q1101 : Oom.Holds false (Oom.dot (Int.ofNat 1000100) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000100)) Oom.dotZ))) => have q1105 := (Oom.fuse_pos _ _ _ _ _ _ q1104 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1098 q1101 :); (q1088 q1089 q1090 q1091 q1092 q1093 q1094 q1095 q1096 q1097 q1105 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q48 _ _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero q1101) :) :); (Oom.pivot _ _ q1100 q1107 :)
   have q1109 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 1000100))
   have q1110 := And.left (Oom.Laws.V_num _ _ (shield_eq 1000100))
   have q1111 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1000100) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000100)) Oom.dotZ)) q1110
   have q1112 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.V (shield 1000100)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1113 := Oom.fuse_both _ _ _ _ _ _ q1112 Oom.dotU (Int.negSucc 1000099) (Int.ofNat 1000100) (Int.ofNat 0) rfl
   have q1114 := Oom.fuse_pos _ _ _ _ _ _ q1113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1111
   have q1115 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.V (shield 1000100)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1116 := Oom.fuse_cancel _ _ _ _ _ _ q1115 (Oom.L (2 ^ shield 1000100)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1117 := Oom.fuse_both _ _ _ _ _ _ q1116 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000100) (Int.negSucc 1000099) (@Eq.refl ℤ (Int.negSucc 1000099))
   have q1118 := Oom.fuse_neg _ _ _ _ _ _ q1117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1114
   have q1119 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000100)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000100)) Oom.dotZ)))) _ q1109 q1118
   let q1121 := 1 + q19
   let q1122 := Oom.L q1121
   let q1123 := Oom.dot (Int.negSucc 1000100) Oom.dotU (Oom.dot (Int.ofNat 1) q1122 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000100)) q242))
   have q1140 := Oom.fuse_right _ _ _ _ _ _ q48 q212 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1141 := Oom.fuse_left _ _ _ _ _ _ q1140 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1142 := Oom.fuse_right _ _ _ _ _ _ q1141 (Oom.L (2 ^ shield 1000100)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1143 := Oom.fuse_cancel _ _ _ _ _ _ q1142 q1122 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1144 := Oom.fuse_both _ _ _ _ _ _ q1143 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000100) (Int.negSucc 1000099) rfl
   have q1146 := Oom.fuse_cancel _ _ _ _ _ _ q48 q212 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1147 := Oom.fuse_right _ _ _ _ _ _ q1146 (Oom.L (2 ^ shield 1000100)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1148 := Oom.fuse_cancel _ _ _ _ _ _ q1147 q1122 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1149 := Oom.fuse_both _ _ _ _ _ _ q1148 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000100) (Int.negSucc 1000099) (@Eq.refl ℤ (Int.negSucc 1000099))
   have q1152 := fun (q1120 : Oom.Miss true q1123 → Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q829 → Oom.Miss true q831 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q833 → Oom.Miss true q834 → False)
     (q1124 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 q275)) → False)
     (q1125 : Oom.Miss true q886) (q1126 : Oom.Miss true q917) (q1127 : Oom.Miss true q829) (q1128 : Oom.Miss true q831) (q1129 : Oom.Miss true q832) (q1130 : Oom.Miss true q887) (q1131 : Oom.Miss true q888) (q1132 : Oom.Miss true q833)
     (q1133 : Oom.Miss true q834) (q1134 : Oom.Miss true (Oom.dot (Int.negSucc 1000099) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000100)) q889))) (q1135 : Oom.Miss true (Oom.dot (Int.negSucc 1000099) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (2 ^ shield 1000100)) Oom.dotZ))) => have q1138 := (fun (q1136 : Oom.Miss true q1123) => q1120 q1136 q1125 q1126 q1127 q1128 q1129 q1130 q1131 q1132 q1133 :); have q1151 := (fun (q1139 : Oom.Holds true q1123) =>
     have q1145 := (Oom.fuse_pos _ _ _ _ _ _ q1144 rfl rfl rfl false _ q1134 q1139 :); have q1150 := (Oom.fuse_pos _ _ _ _ _ _ q1149 rfl rfl rfl false _ q1135 q1139 :); (q1124 q1145 q1150 :) :); (Oom.pivot _ _ q1138 q1151 :)
   let q1154 := 2 ^ shield 1000100 * q1121
   let q1155 := Oom.L q1154
   let q1156 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1155 (Oom.dot (Int.ofNat 1) q1122 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000100)) Oom.dotZ)))
   let q1157 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1155 Oom.dotZ)
   let q1159 := Oom.dot (Int.ofNat 1000015) Oom.dotU q830
   let q1160 := Oom.dot (Int.ofNat 1) (Oom.L w) Oom.dotZ
   let q1161 := Oom.dot (Int.negSucc 0) q824 q1160
   let q1162 := Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q1155 q1161)
   let q1163 := Oom.dot (Int.ofNat 1) q562 Oom.dotZ
   let q1164 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1155 (Oom.dot (Int.negSucc 0) q824 q1163))
   let q1176 := Oom.dot (Int.ofNat 1000101) Oom.dotU (Oom.dot (Int.negSucc 0) q1155 q275)
   have q1177 := Oom.fuse_right _ _ _ _ _ _ q122 q212 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1178 := Oom.fuse_left _ _ _ _ _ _ q1177 (Oom.L (2 ^ shield 1000100)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1179 := Oom.fuse_left _ _ _ _ _ _ q1178 q1122 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1180 := Oom.fuse_cancel _ _ _ _ _ _ q1179 q1155 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1181 := Oom.fuse_both _ _ _ _ _ _ q1180 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000101) (Int.negSucc 1000100) rfl
   have q1188 := Oom.fuse_left _ _ _ _ _ _ q525 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1189 := Oom.fuse_left _ _ _ _ _ _ q1188 q824 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1190 := Oom.fuse_cancel _ _ _ _ _ _ q1189 q1155 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1191 := Oom.fuse_both _ _ _ _ _ _ q1190 Oom.dotU (Int.ofNat 8) (Int.ofNat 1000101) (Int.ofNat 1000109) rfl
   have q1193 := Oom.fuse_left _ _ _ _ _ _ q525 q562 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1194 := Oom.fuse_left _ _ _ _ _ _ q1193 q824 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1195 := Oom.fuse_cancel _ _ _ _ _ _ q1194 q1155 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1196 := Oom.fuse_both _ _ _ _ _ _ q1195 Oom.dotU (Int.ofNat 6) (Int.ofNat 1000101) (Int.ofNat 1000107) (@Eq.refl ℤ (Int.ofNat 1000107))
   have q1198 := Oom.fuse_left _ _ _ _ _ _ q525 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1199 := Oom.fuse_left _ _ _ _ _ _ q1198 q824 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1200 := Oom.fuse_cancel _ _ _ _ _ _ q1199 q1155 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1201 := Oom.fuse_both _ _ _ _ _ _ q1200 Oom.dotU (Int.ofNat 7) (Int.ofNat 1000101) (Int.ofNat 1000108) (@Eq.refl ℤ (Int.ofNat 1000108))
   have q1205 := fun (q1153 : Oom.Miss false q1156 → Oom.Miss false q1157 → False)
     (q1158 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q829 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q1162 → Oom.Miss true q1164 → Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q1155 (Oom.dot (Int.negSucc 0) q824 q342))) → False) (q1165 : Oom.Miss true q1123) (q1166 : Oom.Miss true q886) (q1167 : Oom.Miss true q917) (q1168 : Oom.Miss true q829)
     (q1169 : Oom.Miss true q831) (q1170 : Oom.Miss true q832) (q1171 : Oom.Miss true q887) (q1172 : Oom.Miss true q888) (q1173 : Oom.Miss true q833) (q1174 : Oom.Miss true q834) => have q1183 := (Oom.weaken true true (Int.negSucc 1000101)
     (Int.negSucc 1000009) q242 rfl q1166 :); have q1185 := (fun (q1175 : Oom.Miss false q1176) => have q1182 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) q1156 q1176 q1123 q1181 rfl rfl rfl false false q1165 q1175 :);
     have q1184 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) q1157 q1176 (Oom.dot (Int.negSucc 1000101) Oom.dotU q242) (@Oom.fuse_both _ _ _ _ _ q242 (@Oom.fuse_cancel _ _ _ _ q275 q242 q1177 q1155 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ rfl) rfl rfl rfl false false q1183 q1175 :); (q1153 q1182 q1184 :) :); have q1187 := (Oom.weaken true true (Int.ofNat 1000015) (Int.ofNat 1000109) q830 rfl q1169 :); have q1204 := (fun
     (q1186 : Oom.Holds false q1176) => have q1192 := (Oom.fuse_pos _ _ _ _ _ _ q1191 rfl rfl rfl true _ q1169 q1186 :); have q1197 := (Oom.fuse_pos _ _ _ _ _ _ q1196 rfl rfl rfl true _ q1173 q1186 :);
     have q1202 := (Oom.fuse_pos _ _ _ _ _ _ q1201 rfl rfl rfl true _ q1174 q1186 :); (q1158 q1166 q1167 q1168 q1187 q1170 q1171 q1172 q1192 q1197 q1202 :) :); (Oom.pivot _ _ q1185 q1204 :)
   have q1209 := fun (q1206 : Oom.Miss false q1156) (q1207 : Oom.Miss false q1157) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1154)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1155 _ _ _
     (@Oom.Order.step _ _ _ q1122 _ _ rfl) rfl) q1206) q1207
   let q1211 := 1 + q5
   let q1212 := Oom.L q1211
   let q1213 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1212 q342)
   let q1215 := Oom.dot (Int.ofNat 1) q1155 q828
   have q1229 := Oom.fuse_right _ _ _ _ _ _ q48 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1230 := Oom.fuse_left _ _ _ _ _ _ q1229 q824 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1231 := Oom.fuse_left _ _ _ _ _ _ q1230 q1155 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1232 := Oom.fuse_cancel _ _ _ _ _ _ q1231 q1212 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1233 := Oom.fuse_both _ _ _ _ _ _ q1232 Oom.dotU (Int.ofNat 6) (Int.ofNat 1) (Int.ofNat 7) rfl
   have q1237 := fun (q1210 : Oom.Miss false q1213 → False)
     (q1214 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q829 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q1162 → Oom.Miss true q1164 → Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1212 q1215)) → False) (q1216 : Oom.Miss true q886) (q1217 : Oom.Miss true q917) (q1218 : Oom.Miss true q829) (q1219 : Oom.Miss true q1159) (q1220 : Oom.Miss true q832)
     (q1221 : Oom.Miss true q887) (q1222 : Oom.Miss true q888) (q1223 : Oom.Miss true q1162) (q1224 : Oom.Miss true q1164) (q1225 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q1155 (Oom.dot
     (Int.negSucc 0) q824 q342)))) => have q1227 := (fun (q1226 : Oom.Miss false q1213) => q1210 q1226 :); have q1236 := (fun (q1228 : Oom.Holds false q1213) =>
     have q1234 := (Oom.fuse_pos _ _ _ _ _ _ q1233 rfl rfl rfl true _ q1225 q1228 :); (q1214 q1216 q1217 q1218 q1219 q1220 q1221 q1222 q1223 q1224 q1234 :) :); (Oom.pivot _ _ q1227 q1236 :)
   have q1238 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1211))
   have q1239 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
   have q1240 := Oom.fuse_cancel _ _ _ _ _ _ q1239 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1241 := Oom.fuse_both _ _ _ _ _ _ q1240 Oom.dotU (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q1242 := Oom.fuse_pos _ _ _ _ _ _ q1241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q476
   have q1243 := Oom.fuse_both _ _ _ _ _ _ q1046 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1244 := Oom.fuse_pos _ _ _ _ _ _ q1243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1242 q1048
   have q1245 := Oom.fuse_cancel _ _ _ _ _ _ q1050 q1212 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1246 := Oom.fuse_both _ _ _ _ _ _ q1245 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1247 := Oom.fuse_neg _ _ _ _ _ _ q1246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1244
   have q1248 := Oom.fuse_left _ _ _ _ _ _ q459 q976 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1249 := Oom.fuse_cancel _ _ _ _ _ _ q1248 q1212 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1250 := Oom.fuse_both _ _ _ _ _ _ q1249 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1251 := Oom.fuse_cancel _ _ _ _ _ _ q485 q976 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1252 := Oom.fuse_both _ _ _ _ _ _ q1251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1253 := Oom.fuse_pos _ _ _ _ _ _ q1252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q985
   have q1254 := Oom.fuse_neg _ _ _ _ _ _ q1250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1253
   have q1255 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1212 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1212 (Oom.dot (Int.ofNat 1) q976 Oom.dotZ)))) _ q1238 q1247 q1254
   let q1257 := q1211 + q561
   let q1258 := Oom.L q1257
   let q1259 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1258 q1215)
   have q1275 := Oom.fuse_right _ _ _ _ _ _ q48 q824 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1276 := Oom.fuse_right _ _ _ _ _ _ q1275 q1155 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1277 := Oom.fuse_left _ _ _ _ _ _ q1276 q1212 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1278 := Oom.fuse_cancel _ _ _ _ _ _ q1277 q1258 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1279 := Oom.fuse_both _ _ _ _ _ _ q1278 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) rfl
   have q1281 := Oom.fuse_left _ _ _ _ _ _ q48 q562 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1282 := Oom.fuse_right _ _ _ _ _ _ q1281 q824 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1283 := Oom.fuse_right _ _ _ _ _ _ q1282 q1155 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1284 := Oom.fuse_cancel _ _ _ _ _ _ q1283 q1258 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1285 := Oom.fuse_both _ _ _ _ _ _ q1284 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) rfl
   have q1288 := fun (q1256 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q829 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q1162 → Oom.Miss true q1164 → Oom.Miss true q1259 → False)
     (q1260 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1258 (Oom.dot (Int.ofNat 1) q1212 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1258 q1163)) → False)
     (q1261 : Oom.Miss true q886) (q1262 : Oom.Miss true q917) (q1263 : Oom.Miss true q829) (q1264 : Oom.Miss true q1159) (q1265 : Oom.Miss true q832) (q1266 : Oom.Miss true q887) (q1267 : Oom.Miss true q888) (q1268 : Oom.Miss true q1162)
     (q1269 : Oom.Miss true q1164) (q1270 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1212 q1215))) => have q1273 := (fun (q1271 : Oom.Miss true q1259) =>
     q1256 q1261 q1262 q1263 q1264 q1265 q1266 q1267 q1268 q1269 q1271 :); have q1287 := (fun (q1274 : Oom.Holds true q1259) => have q1280 := (Oom.fuse_pos _ _ _ _ _ _ q1279 rfl rfl rfl false _ q1270 q1274 :);
     have q1286 := (Oom.fuse_pos _ _ _ _ _ _ q1285 rfl rfl rfl false _ q1269 q1274 :); (q1260 q1280 q1286 :) :); (Oom.pivot _ _ q1273 q1287 :)
   let q1290 := Oom.L (q1154 * q1257)
   let q1291 := Oom.dot (Int.ofNat 1) q1290 q828
   let q1292 := Oom.dot (Int.ofNat 5) Oom.dotU q1291
   let q1294 := Oom.dot (Int.ofNat 1) q1155 Oom.dotZ
   have q1309 := Oom.fuse_left _ _ _ _ _ _ q1275 q1155 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1310 := Oom.fuse_left _ _ _ _ _ _ q1309 q1258 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1311 := Oom.fuse_cancel _ _ _ _ _ _ q1310 q1290 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1312 := Oom.fuse_both _ _ _ _ _ _ q1311 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1316 := fun (q1289 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q829 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q1292 → Oom.Miss true q1162 → Oom.Miss true q1164 → False)
     (q1293 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1290 (Oom.dot (Int.ofNat 1) q1258 q1294))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1290 Oom.dotZ)) → False)
     (q1295 : Oom.Miss true q886) (q1296 : Oom.Miss true q917) (q1297 : Oom.Miss true q829) (q1298 : Oom.Miss true q1159) (q1299 : Oom.Miss true q832) (q1300 : Oom.Miss true q887) (q1301 : Oom.Miss true q888) (q1302 : Oom.Miss true q1162)
     (q1303 : Oom.Miss true q1164) (q1304 : Oom.Miss true q1259) => have q1307 := (fun (q1305 : Oom.Miss true q1292) => q1289 q1295 q1296 q1297 q1298 q1299 q1300 q1301 q1305 q1302 q1303 :); have q1315 := (fun
     (q1308 : Oom.Holds true q1292) => have q1313 := (Oom.fuse_pos _ _ _ _ _ _ q1312 rfl rfl rfl false _ q1304 q1308 :); (q1293 q1313 (@Oom.fuse_pos _ _ _ _ q1292 q829 (@Oom.fuse_both _ _ _ _ q1291 q828
     (@Oom.fuse_cancel _ _ _ _ q828 q828 q1275 q1290 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1297 q1308) :) :); (Oom.pivot _ _ q1307 q1315 :)
   let q1318 := Oom.L q11
   let q1319 := Oom.dot (Int.ofNat 1) q1290 Oom.dotZ
   let q1320 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1318 q1319)
   let q1322 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1318 q828)
   have q1336 := Oom.fuse_left _ _ _ _ _ _ q48 q824 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1337 := Oom.fuse_right _ _ _ _ _ _ q1336 q1290 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1338 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q1318 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1339 := Oom.fuse_both _ _ _ _ _ _ q1338 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1344 := fun (q1317 : Oom.Miss false q1320 → False)
     (q1321 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q829 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q1322 → Oom.Miss true q1292 → Oom.Miss true q1162 → Oom.Miss true q1164 → False)
     (q1323 : Oom.Miss true q886) (q1324 : Oom.Miss true q917) (q1325 : Oom.Miss true q829) (q1326 : Oom.Miss true q1159) (q1327 : Oom.Miss true q832) (q1328 : Oom.Miss true q887) (q1329 : Oom.Miss true q888) (q1330 : Oom.Miss true q1292)
     (q1331 : Oom.Miss true q1162) (q1332 : Oom.Miss true q1164) => have q1334 := (fun (q1333 : Oom.Miss false q1320) => q1317 q1333 :); have q1340 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 5) q1291 rfl q1330 :); have q1343 := (fun
     (q1335 : Oom.Holds false q1320) => have q1341 := (Oom.fuse_pos _ _ _ _ _ _ q1339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1340 q1335 :);
     (q1321 q1323 q1324 q1325 q1326 q1327 q1328 q1329 q1341 q1330 q1331 q1332 :) :); (Oom.pivot _ _ q1334 q1343 :)
   have q1345 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
   have q1346 := Oom.fuse_right _ _ _ _ _ _ q122 q1290 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1347 := Oom.L q10
   have q1348 := Oom.fuse_left _ _ _ _ _ _ q1346 q1347 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1349 := Oom.fuse_cancel _ _ _ _ _ _ q1348 q1318 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1350 := Oom.fuse_both _ _ _ _ _ _ q1349 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1351 := Oom.fuse_cancel _ _ _ _ _ _ q48 q1290 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1352 := Oom.fuse_cancel _ _ _ _ _ _ q1351 q1347 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1353 := Oom.fuse_both _ _ _ _ _ _ q1352 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1354 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1347 q1319)) (@Oom.Laws.L_leRow q10 _ (@Oom.eq_le q10 _ rfl))
   have q1355 := Oom.fuse_pos _ _ _ _ _ _ q1353 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1354
   have q1356 := Oom.fuse_neg _ _ _ _ _ _ q1350 rfl rfl rfl false false q1355
   let q1357 := Oom.dot (Int.ofNat 1) q1347 Oom.dotZ
   have q1358 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1318 q1357))) _ _ (And.right q1345) q1356 (@Oom.FM.Forward.constImp _ _ q1028)
   let q1360 := Oom.L q14
   let q1361 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1360 q1319)
   let q1363 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1360 q828)
   have q1378 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q1360 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1379 := Oom.fuse_both _ _ _ _ _ _ q1378 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1383 := fun (q1359 : Oom.Miss false q1361 → False)
     (q1362 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q829 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q1322 → Oom.Miss true q1363 → Oom.Miss true q1162 → Oom.Miss true q1164 → False)
     (q1364 : Oom.Miss true q886) (q1365 : Oom.Miss true q917) (q1366 : Oom.Miss true q829) (q1367 : Oom.Miss true q1159) (q1368 : Oom.Miss true q832) (q1369 : Oom.Miss true q887) (q1370 : Oom.Miss true q888) (q1371 : Oom.Miss true q1322)
     (q1372 : Oom.Miss true q1292) (q1373 : Oom.Miss true q1162) (q1374 : Oom.Miss true q1164) => have q1376 := (fun (q1375 : Oom.Miss false q1361) => q1359 q1375 :); have q1382 := (fun (q1377 : Oom.Holds false q1361) =>
     have q1380 := (Oom.fuse_pos _ _ _ _ _ _ q1379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1372 q1377 :); (q1362 q1364 q1365 q1366 q1367 q1368 q1369 q1370 q1371 q1380 q1373 q1374 :) :);
     (Oom.pivot _ _ q1376 q1382 :)
   have q1384 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q14))
   have q1385 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q13))
   let q1386 := q19 * peak fun (i : Fin B × Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
   have q1387 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1386))
   have q1389 := fun (q1388 : Fin B × Fin b) => Nat.le_refl (0 + 0)
   have q1390 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1391 := Oom.L (peak fun (i : Fin B × Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
   have q1392 := Oom.fuse_cancel _ _ _ _ _ _ q1390 q1391 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1393 := Oom.fuse_both _ _ _ _ _ _ q1392 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1394 := Oom.fuse_both _ _ _ _ _ _ q1026 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1395 := Oom.fuse_pos _ _ _ _ _ _ q1394 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1025)
   have q1396 := Oom.fuse_neg _ _ _ _ _ _ q1393 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1395
   have q1397 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1391 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q1389)) q1396
   have q1398 := Oom.fuse_cancel _ _ _ _ _ _ q48 q1391 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1399 := Oom.fuse_both _ _ _ _ _ _ q1398 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1400 := Oom.fuse_pos _ _ _ _ _ _ q1399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1397)
   let q1401 := Oom.L q1386
   let q1402 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1401 Oom.dotZ)
   have q1403 := Oom.FM.Forward.constImp (Oom.Miss false q1402) _ q1400
   have q1404 := Oom.FM.Forward.lift2 (Oom.Miss false q1402) _ _ (And.right q1387) (@Oom.FM.Forward.trivialImp _) q1403
   have q1405 := Oom.fuse_cancel _ _ _ _ _ _ q48 q1401 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1406 := Oom.fuse_both _ _ _ _ _ _ q1405 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1407 := Oom.fuse_pos _ _ _ _ _ _ q1406 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1404)
   have q1408 := Oom.fuse_left _ _ _ _ _ _ q122 q1401 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1409 := @Oom.L (@Finset.sum (Fin B × Fin b) ℕ _ (@Finset.univ (Fin B × Fin b) (Fintype.ofFinite (Fin B × Fin b))) (fun i => 0 + 0))
   have q1410 := Oom.fuse_cancel _ _ _ _ _ _ q1408 q1409 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1411 := Oom.fuse_both _ _ _ _ _ _ q1410 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1412 := Oom.fuse_neg _ _ _ _ _ _ q1411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1407
   have q1413 := @Oom.sum_bound (Fin B × Fin b) (Fintype.ofFinite (Fin B × Fin b)) (fun i => 0 + 0)
   have q1414 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1409 (Oom.dot (Int.ofNat 1) q1401 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1413) q1412
   have q1415 := Oom.fuse_cancel _ _ _ _ _ _ q48 q1409 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1416 := Oom.fuse_both _ _ _ _ _ _ q1415 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1417 := Oom.fuse_pos _ _ _ _ _ _ q1416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1414)
   have q1418 := Oom.fuse_left _ _ _ _ _ _ q122 q1409 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1419 := Oom.L q12
   have q1420 := Oom.fuse_cancel _ _ _ _ _ _ q1418 q1419 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1421 := Oom.fuse_both _ _ _ _ _ _ q1420 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1422 := Oom.fuse_neg _ _ _ _ _ _ q1421 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1417
   have q1423 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1419 (Oom.dot (Int.ofNat 1) q1409 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q12 _ (@Oom.eq_le q12 _ rfl)) q1422
   have q1424 := Oom.fuse_cancel _ _ _ _ _ _ q48 q1419 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1425 := Oom.fuse_both _ _ _ _ _ _ q1424 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1426 := Oom.fuse_pos _ _ _ _ _ _ q1425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1423)
   have q1427 := Oom.fuse_left _ _ _ _ _ _ q122 q1419 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1428 := Oom.L q13
   have q1429 := Oom.fuse_cancel _ _ _ _ _ _ q1427 q1428 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1430 := Oom.fuse_both _ _ _ _ _ _ q1429 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1431 := Oom.fuse_neg _ _ _ _ _ _ q1430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1426
   have q1432 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1428 (Oom.dot (Int.ofNat 1) q1419 Oom.dotZ)))) _ _ (And.right q1385) q1431 (@Oom.FM.Forward.constImp _ _ q1020)
   have q1433 := Oom.fuse_cancel _ _ _ _ _ _ q48 q1428 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1434 := Oom.fuse_both _ _ _ _ _ _ q1433 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1435 := Oom.fuse_pos _ _ _ _ _ _ q1434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1432)
   have q1436 := Oom.FM.Forward.constImp (Oom.Miss false q1361) _ q1435
   have q1437 := Oom.fuse_cancel _ _ _ _ _ _ q1348 q1360 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1438 := Oom.fuse_both _ _ _ _ _ _ q1437 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1439 := Oom.fuse_neg _ _ _ _ _ _ q1438 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1355
   have q1440 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1360 q1357))) _ _ (And.right q1384) q1439 q1436
   let q1442 := width (Fin n × (Fin w → Bool))
   let q1443 := 1 + q1442
   let q1444 := Oom.L q1443
   let q1445 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q1444 q1160)
   have q1461 := Oom.fuse_right _ _ _ _ _ _ q48 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1462 := Oom.fuse_left _ _ _ _ _ _ q1461 q824 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1463 := Oom.fuse_left _ _ _ _ _ _ q1462 q1155 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1464 := Oom.fuse_cancel _ _ _ _ _ _ q1463 q1444 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1465 := Oom.fuse_both _ _ _ _ _ _ q1464 Oom.dotU (Int.ofNat 6) (Int.ofNat 2) (Int.ofNat 8) rfl
   have q1469 := fun (q1441 : Oom.Miss false q1445 → False)
     (q1446 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q829 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q1322 → Oom.Miss true q1363 → Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1444 q1215)) → Oom.Miss true q1164 → False) (q1447 : Oom.Miss true q886) (q1448 : Oom.Miss true q917) (q1449 : Oom.Miss true q829) (q1450 : Oom.Miss true q1159)
     (q1451 : Oom.Miss true q832) (q1452 : Oom.Miss true q887) (q1453 : Oom.Miss true q888) (q1454 : Oom.Miss true q1322) (q1455 : Oom.Miss true q1363) (q1456 : Oom.Miss true q1162) (q1457 : Oom.Miss true q1164) => have q1459 := (fun
     (q1458 : Oom.Miss false q1445) => q1441 q1458 :); have q1468 := (fun (q1460 : Oom.Holds false q1445) => have q1466 := (Oom.fuse_pos _ _ _ _ _ _ q1465 rfl rfl rfl true _ q1456 q1460 :);
     (q1446 q1447 q1448 q1449 q1450 q1451 q1452 q1453 q1454 q1455 q1466 q1457 :) :); (Oom.pivot _ _ q1459 q1468 :)
   let q1470 := Oom.L q1442
   have q1471 := @And.left (Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1444 (Oom.dot 1 (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1444 (Oom.dot 1 q1470 Oom.dotZ))) → False) ((Oom.Miss false
     (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1444 (Oom.dot 1 (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 q1470 Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1444
     (Oom.dot 1 q1470 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 (Oom.L 1) Oom.dotZ)) → False)) (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1443))
   have q1472 := Oom.fuse_right _ _ _ _ _ _ q122 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1473 := Oom.fuse_left _ _ _ _ _ _ q1472 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1474 := Oom.fuse_cancel _ _ _ _ _ _ q1473 q1444 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1475 := Oom.fuse_both _ _ _ _ _ _ q1474 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1476 := Oom.fuse_left _ _ _ _ _ _ q48 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1477 := Oom.fuse_cancel _ _ _ _ _ _ q1476 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1478 := Oom.fuse_both _ _ _ _ _ _ q1477 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1479 := Oom.fuse_pos _ _ _ _ _ _ q662 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q587 q345 q606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1044 (@Oom.FM.Forward.toHolds _ q587 q638))
     (Oom.FM.Forward.toHolds _ _ q694)
   have q1480 := Oom.fuse_pos _ _ _ _ _ _ q1478 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1479 q1048
   have q1481 := Oom.fuse_neg _ _ _ _ _ _ q1475 rfl rfl rfl false false q1480
   have q1483 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin w) (Fin.fintype w)) (fun (q1482 : Fin w) => instFinitePinBool)
   have q1484 := Oom.eq_le _ _ (@width_prod _ _ _ _ (@instFinitePinFin n) q1483)
   let q1485 := width (Fin n)
   have q1486 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1485 + width (Fin w → Bool)))
   have q1487 := Oom.fuse_right _ _ _ _ _ _ q48 q586 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1488 := Oom.fuse_left _ _ _ _ _ _ q1487 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1489 := Oom.fuse_cancel _ _ _ _ _ _ q1488 (Oom.L q1485) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1490 := Oom.fuse_both _ _ _ _ _ _ q1489 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1491 := Oom.fuse_cancel _ _ _ _ _ _ q48 q586 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1492 := Oom.fuse_cancel _ _ _ _ _ _ q1491 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1493 := Oom.fuse_both _ _ _ _ _ _ q1492 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1494 := Oom.fuse_pos _ _ _ _ _ _ q1493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q694)
   have q1495 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin n))
   have q1496 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1485) (Oom.dot (Int.ofNat 1) q586 Oom.dotZ))) q1495
   have q1497 := Oom.fuse_pos _ _ _ _ _ _ q1490 rfl rfl rfl true _ q1494 q1496
   have q1498 := Oom.fuse_left _ _ _ _ _ _ q1472 (Oom.L q1485) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1499 := Oom.L (q1485 + width (Fin w → Bool))
   have q1500 := Oom.fuse_cancel _ _ _ _ _ _ q1498 q1499 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1501 := Oom.fuse_both _ _ _ _ _ _ q1500 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1502 := Oom.fuse_neg _ _ _ _ _ _ q1501 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1497
   have q1503 := @width_pi _ _ _ (@Finite.of_fintype (Fin w) (Fin.fintype w)) (fun (q1482 : Fin w) => instFinitePinBool)
   have q1504 := @Finite.of_fintype (Fin w) (Fin.fintype w)
   have q1505 := @Eq.refl ℕ (@Finset.sum (Fin w) ℕ _ (@Finset.univ (Fin w) (Fintype.ofFinite (Fin w))) (fun i => width Bool))
   have q1506 := Oom.eq_le (tally fun (i : Fin w) => width Bool) _ q1505
   let q1508 := Oom.L (Nat.card (Fin w) * peak fun (i : Fin w) => width Bool)
   let q1509 := Oom.L (peak fun (i : Fin w) => width Bool)
   let q1510 := Oom.L (Nat.card (Fin w))
   have q1513 := fun (q1507 : Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1508 (Oom.dot (Int.ofNat (nat_lit 1)) q1509 (Oom.dot (Int.ofNat (nat_lit 1)) q1510 Oom.dotZ)))))
     (q1511 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1508 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1508 _ _ _
     (@Oom.Order.step _ _ q1510 q1509 _ _ rfl) rfl) q1507) q1511
   have q1514 := Oom.fuse_left _ _ _ _ _ _ q1472 q1510 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1515 := Oom.fuse_left _ _ _ _ _ _ q1514 q1509 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1516 := Oom.fuse_cancel _ _ _ _ _ _ q1515 q1508 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1517 := Oom.fuse_both _ _ _ _ _ _ q1516 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1518 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin w))
   have q1519 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1510 q1160)) q1518
   have q1520 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1521 := Oom.fuse_cancel _ _ _ _ _ _ q1520 q1510 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1522 := Oom.fuse_both _ _ _ _ _ _ q1521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1523 := Oom.fuse_pos _ _ _ _ _ _ q1522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1519
   have q1525 := peak_le (fun (q1524 : Fin w) => Nat.le_refl (width Bool))
   have q1526 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1527 := Oom.fuse_both _ _ _ _ _ _ q1526 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1528 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1529 := Oom.fuse_cancel _ _ _ _ _ _ q1528 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1530 := Oom.fuse_both _ _ _ _ _ _ q1529 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1531 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1532 := Oom.fuse_both _ _ _ _ _ _ q1531 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1533 := Oom.fuse_pos _ _ _ _ _ _ q1532 rfl rfl rfl true _ Oom.miss_zero q1048
   have q1534 := Oom.fuse_neg _ _ _ _ _ _ q1530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1533
   have q1535 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q1534
   have q1536 := Oom.fuse_pos _ _ _ _ _ _ q1527 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1535)
   have q1537 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1538 := Oom.fuse_cancel _ _ _ _ _ _ q1537 q1509 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1539 := Oom.fuse_both _ _ _ _ _ _ q1538 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1540 := Oom.fuse_neg _ _ _ _ _ _ q1539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1536
   have q1541 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1509 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1525) q1540
   have q1542 := Oom.fuse_left _ _ _ _ _ _ q1476 q1510 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1543 := Oom.fuse_cancel _ _ _ _ _ _ q1542 q1509 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1544 := Oom.fuse_both _ _ _ _ _ _ q1543 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1545 := Oom.fuse_pos _ _ _ _ _ _ q1544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1523 (Oom.FM.Forward.toHolds _ _ q1541)
   have q1546 := Oom.fuse_neg _ _ _ _ _ _ q1517 rfl rfl rfl false false q1545
   have q1547 := Oom.FM.Forward.lift2 _ _ _ q1513 q1546 (@Oom.fuse_neg _ _ _ _ _ q642 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1160 _ q1472 q1508 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1479)
   have q1548 := Oom.fuse_cancel _ _ _ _ _ _ q1520 q1508 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1549 := Oom.fuse_both _ _ _ _ _ _ q1548 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1550 := Oom.fuse_pos _ _ _ _ _ _ q1549 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1547)
   have q1551 := Oom.fuse_left _ _ _ _ _ _ q1472 q1508 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1552 := @Oom.L (@Finset.sum (Fin w) ℕ _ (@Finset.univ (Fin w) (Fintype.ofFinite (Fin w))) (fun i => width Bool))
   have q1553 := Oom.fuse_cancel _ _ _ _ _ _ q1551 q1552 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1554 := Oom.fuse_both _ _ _ _ _ _ q1553 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1555 := Oom.fuse_neg _ _ _ _ _ _ q1554 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1550
   have q1556 := @Oom.sum_bound (Fin w) (Fintype.ofFinite (Fin w)) (fun i => width Bool)
   have q1557 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1552 (Oom.dot (Int.ofNat 1) q1508 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1556) q1555
   have q1558 := Oom.fuse_cancel _ _ _ _ _ _ q1520 q1552 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1559 := Oom.fuse_both _ _ _ _ _ _ q1558 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1560 := Oom.fuse_pos _ _ _ _ _ _ q1559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1557)
   have q1561 := Oom.fuse_left _ _ _ _ _ _ q1472 q1552 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1562 := Oom.L (tally fun (i : Fin w) => width Bool)
   have q1563 := Oom.fuse_cancel _ _ _ _ _ _ q1561 q1562 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1564 := Oom.fuse_both _ _ _ _ _ _ q1563 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1565 := Oom.fuse_neg _ _ _ _ _ _ q1564 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1560
   have q1566 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 (Oom.dot (Int.ofNat 1) q1552 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1506) q1565
   have q1567 := Oom.fuse_cancel _ _ _ _ _ _ q1520 q1562 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1568 := Oom.fuse_both _ _ _ _ _ _ q1567 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1569 := Oom.fuse_pos _ _ _ _ _ _ q1568 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1566)
   have q1570 := Oom.fuse_left _ _ _ _ _ _ q1472 q1562 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1571 := Oom.L (width (Fin w → Bool))
   have q1572 := Oom.fuse_cancel _ _ _ _ _ _ q1570 q1571 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1573 := Oom.fuse_both _ _ _ _ _ _ q1572 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1574 := Oom.fuse_neg _ _ _ _ _ _ q1573 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1569
   have q1575 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1571 (Oom.dot (Int.ofNat (nat_lit 1)) q1562 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
     (Oom.eq_le _ _ q1503)) q1574
   have q1576 := Oom.fuse_cancel _ _ _ _ _ _ q1520 q1571 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1577 := Oom.fuse_both _ _ _ _ _ _ q1576 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1578 := Oom.fuse_pos _ _ _ _ _ _ q1577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1575)
   have q1579 := Oom.fuse_left _ _ _ _ _ _ q1472 q1571 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1580 := Oom.fuse_cancel _ _ _ _ _ _ q1579 q1499 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1581 := Oom.fuse_both _ _ _ _ _ _ q1580 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1582 := Oom.fuse_neg _ _ _ _ _ _ q1581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1578
   have q1583 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1499 (Oom.dot (Int.ofNat 1) (Oom.L q1485) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1499 (Oom.dot (Int.ofNat 1) q1571 Oom.dotZ)))) _ (And.left q1486) q1502 q1582
   have q1584 := Oom.fuse_cancel _ _ _ _ _ _ q1520 q1499 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1585 := Oom.fuse_both _ _ _ _ _ _ q1584 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1586 := Oom.fuse_pos _ _ _ _ _ _ q1585 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1583)
   have q1587 := Oom.fuse_left _ _ _ _ _ _ q1472 q1499 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1588 := Oom.fuse_cancel _ _ _ _ _ _ q1587 q1470 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1589 := Oom.fuse_both _ _ _ _ _ _ q1588 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1590 := Oom.fuse_neg _ _ _ _ _ _ q1589 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1586
   have q1591 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1470 (Oom.dot (Int.ofNat 1) q1499 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1484) q1590
   have q1592 := Oom.fuse_cancel _ _ _ _ _ _ q1520 q1470 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1593 := Oom.fuse_both _ _ _ _ _ _ q1592 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1594 := Oom.fuse_pos _ _ _ _ _ _ q1593 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1591)
   have q1595 := Oom.fuse_left _ _ _ _ _ _ q1472 q1470 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1596 := Oom.fuse_cancel _ _ _ _ _ _ q1595 q1444 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1597 := Oom.fuse_both _ _ _ _ _ _ q1596 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1598 := Oom.fuse_neg _ _ _ _ _ _ q1597 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1594
   let q1599 := Oom.dot (Int.ofNat 1) q1470 Oom.dotZ
   have q1600 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1444 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1444 q1599))) _ q1471 q1481 q1598
   let q1602 := q1443 + q561
   let q1603 := Oom.L q1602
   let q1604 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1603 q1215)
   have q1621 := Oom.fuse_left _ _ _ _ _ _ q1276 q1444 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1622 := Oom.fuse_cancel _ _ _ _ _ _ q1621 q1603 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1623 := Oom.fuse_both _ _ _ _ _ _ q1622 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q1627 := fun (q1601 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q829 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q1322 → Oom.Miss true q1363 → Oom.Miss true q1604 → False)
     (q1605 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1603 (Oom.dot (Int.ofNat 1) q1444 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1603 q1163)) → False)
     (q1606 : Oom.Miss true q886) (q1607 : Oom.Miss true q917) (q1608 : Oom.Miss true q829) (q1609 : Oom.Miss true q1159) (q1610 : Oom.Miss true q832) (q1611 : Oom.Miss true q887) (q1612 : Oom.Miss true q888) (q1613 : Oom.Miss true q1322)
     (q1614 : Oom.Miss true q1363) (q1615 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1444 q1215))) (q1616 : Oom.Miss true q1164) => have q1619 := (fun (q1617 : Oom.Miss true q1604) =>
     q1601 q1606 q1607 q1608 q1609 q1610 q1611 q1612 q1613 q1614 q1617 :); have q1626 := (fun (q1620 : Oom.Holds true q1604) => have q1624 := (Oom.fuse_pos _ _ _ _ _ _ q1623 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1615 q1620 :); (q1605 q1624 (@Oom.fuse_pos _ _ _ _ q1604 q1164 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q1163 q1215 _ q1283 q1603 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 6))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1616 q1620) :) :); (Oom.pivot _ _ q1619 q1626 :)
   let q1629 := Oom.L (q1154 * q1602)
   let q1630 := Oom.dot (Int.ofNat 1) q1629 q828
   let q1631 := Oom.dot (Int.ofNat 5) Oom.dotU q1630
   let q1632 := Oom.dot (Int.ofNat 2) Oom.dotU q828
   have q1649 := Oom.fuse_left _ _ _ _ _ _ q1309 q1603 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1650 := Oom.fuse_cancel _ _ _ _ _ _ q1649 q1629 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1651 := Oom.fuse_both _ _ _ _ _ _ q1650 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1655 := fun (q1628 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q1631 → Oom.Miss true q1632 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q1322 → Oom.Miss true q1363 → False)
     (q1633 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1629 (Oom.dot (Int.ofNat 1) q1603 q1294))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1629 Oom.dotZ)) → False)
     (q1634 : Oom.Miss true q886) (q1635 : Oom.Miss true q917) (q1636 : Oom.Miss true q829) (q1637 : Oom.Miss true q1159) (q1638 : Oom.Miss true q832) (q1639 : Oom.Miss true q887) (q1640 : Oom.Miss true q888) (q1641 : Oom.Miss true q1322)
     (q1642 : Oom.Miss true q1363) (q1643 : Oom.Miss true q1604) => have q1645 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 4) q828 rfl q1636 :); have q1647 := (fun (q1644 : Oom.Miss true q1631) =>
     q1628 q1634 q1635 q1644 q1645 q1637 q1638 q1639 q1640 q1641 q1642 :); have q1654 := (fun (q1648 : Oom.Holds true q1631) => have q1652 := (Oom.fuse_pos _ _ _ _ _ _ q1651 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1643 q1648 :); (q1633 q1652 (@Oom.fuse_pos _ _ _ _ q1631 q829 (@Oom.fuse_both _ _ _ _ q1630 q828 (@Oom.fuse_cancel _ _ _ _ q828 q828 q1275 q1629 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1636 q1648) :) :); (Oom.pivot _ _ q1647 q1654 :)
   let q1657 := Oom.L q15
   let q1658 := Oom.dot (Int.ofNat 1) q1629 Oom.dotZ
   let q1659 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1657 q1658)
   let q1661 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1657 q828)
   have q1676 := Oom.fuse_right _ _ _ _ _ _ q1336 q1629 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1677 := Oom.fuse_cancel _ _ _ _ _ _ q1676 q1657 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1678 := Oom.fuse_both _ _ _ _ _ _ q1677 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1682 := fun (q1656 : Oom.Miss false q1659 → False)
     (q1660 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q1661 → Oom.Miss true q1632 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q1322 → Oom.Miss true q1363 → Oom.Miss true q1631 → False)
     (q1662 : Oom.Miss true q886) (q1663 : Oom.Miss true q917) (q1664 : Oom.Miss true q1631) (q1665 : Oom.Miss true q1632) (q1666 : Oom.Miss true q1159) (q1667 : Oom.Miss true q832) (q1668 : Oom.Miss true q887) (q1669 : Oom.Miss true q888)
     (q1670 : Oom.Miss true q1322) (q1671 : Oom.Miss true q1363) => have q1673 := (fun (q1672 : Oom.Miss false q1659) => q1656 q1672 :); have q1675 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 5) q1630 rfl q1664 :); have q1681 := (fun
     (q1674 : Oom.Holds false q1659) => have q1679 := (Oom.fuse_pos _ _ _ _ _ _ q1678 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1675 q1674 :);
     (q1660 q1662 q1663 q1679 q1665 q1666 q1667 q1668 q1669 q1670 q1671 q1664 :) :); (Oom.pivot _ _ q1673 q1681 :)
   let q1684 := Oom.L q16
   let q1685 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1684 q1658)
   have q1703 := fun (q1683 : Oom.Miss false q1685 → False)
     (q1686 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q1661 → Oom.Miss true q1632 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q1322 → Oom.Miss true q1363 → Oom.Miss true
     (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1684 q828)) → False) (q1687 : Oom.Miss true q886) (q1688 : Oom.Miss true q917) (q1689 : Oom.Miss true q1661) (q1690 : Oom.Miss true q1632) (q1691 : Oom.Miss true q1159)
     (q1692 : Oom.Miss true q832) (q1693 : Oom.Miss true q887) (q1694 : Oom.Miss true q888) (q1695 : Oom.Miss true q1322) (q1696 : Oom.Miss true q1363) (q1697 : Oom.Miss true q1631) => have q1699 := (fun (q1698 : Oom.Miss false q1685) =>
     q1683 q1698 :); have q1702 := (fun (q1700 : Oom.Holds false q1685) => q1686 q1687 q1688 q1689 q1690 q1691 q1692 q1693 q1694 q1695 q1696 (@Oom.fuse_pos _ _ _ _ q1685 q1631 (@Oom.fuse_both _ _ _ _ _ q1630
     (@Oom.fuse_cancel _ _ _ q828 q1658 q1630 q1676 q1684 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1697 q1700) :); (Oom.pivot _ _ q1699 q1702 :)
   have q1704 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q16))
   have q1705 := Oom.fuse_right _ _ _ _ _ _ q122 q1629 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1706 := Oom.fuse_left _ _ _ _ _ _ q1705 q1657 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1707 := Oom.fuse_cancel _ _ _ _ _ _ q1706 q1684 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1708 := Oom.fuse_both _ _ _ _ _ _ q1707 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1709 := Oom.FM.Forward.toHolds _ q1659 (@Oom.Laws.L_leRow q15 _ (@Oom.eq_le q15 _ rfl))
   have q1710 := Oom.fuse_cancel _ _ _ _ _ _ q48 q1629 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1711 := Oom.fuse_cancel _ _ _ _ _ _ q1710 q1657 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1712 := Oom.fuse_both _ _ _ _ _ _ q1711 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1713 := Oom.fuse_pos _ _ _ _ _ _ q1712 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1709
   have q1714 := Oom.fuse_neg _ _ _ _ _ _ q1708 rfl rfl rfl false false q1713
   have q1715 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1684 (Oom.dot (Int.ofNat 1) q1657 Oom.dotZ)))) _ _ (And.right q1704) q1714 (@Oom.FM.Forward.constImp _ _ q1028)
   let q1717 := Oom.L q17
   let q1718 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1717 q828)
   have q1735 := Oom.fuse_left _ _ _ _ _ _ q1275 q1360 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1736 := Oom.fuse_cancel _ _ _ _ _ _ q1735 q1717 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1737 := Oom.fuse_both _ _ _ _ _ _ q1736 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1739 := Oom.fuse_left _ _ _ _ _ _ q1275 q1684 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1740 := Oom.fuse_cancel _ _ _ _ _ _ q1739 q1717 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1741 := Oom.fuse_both _ _ _ _ _ _ q1740 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1744 := fun (q1716 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q1661 → Oom.Miss true q1632 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → Oom.Miss true q1322 → Oom.Miss true q1718 → False)
     (q1719 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1717 (Oom.dot (Int.ofNat 1) q1360 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1717 (Oom.dot
     (Int.ofNat 1) q1684 Oom.dotZ))) → False) (q1720 : Oom.Miss true q886) (q1721 : Oom.Miss true q917) (q1722 : Oom.Miss true q1661) (q1723 : Oom.Miss true q1632) (q1724 : Oom.Miss true q1159) (q1725 : Oom.Miss true q832)
     (q1726 : Oom.Miss true q887) (q1727 : Oom.Miss true q888) (q1728 : Oom.Miss true q1322) (q1729 : Oom.Miss true q1363) (q1730 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1684 q828))) => have q1733 := (fun
     (q1731 : Oom.Miss true q1718) => q1716 q1720 q1721 q1722 q1723 q1724 q1725 q1726 q1727 q1728 q1731 :); have q1743 := (fun (q1734 : Oom.Holds true q1718) => have q1738 := (Oom.fuse_pos _ _ _ _ _ _ q1737 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1729 q1734 :); have q1742 := (Oom.fuse_pos _ _ _ _ _ _ q1741 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1730 q1734 :); (q1719 q1738 q1742 :) :);
     (Oom.pivot _ _ q1733 q1743 :)
   let q1746 := Oom.L q18
   let q1747 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1746 q828)
   have q1763 := Oom.fuse_left _ _ _ _ _ _ q1275 q1318 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1764 := Oom.fuse_cancel _ _ _ _ _ _ q1763 q1746 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1765 := Oom.fuse_both _ _ _ _ _ _ q1764 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1767 := Oom.fuse_left _ _ _ _ _ _ q1275 q1717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1768 := Oom.fuse_cancel _ _ _ _ _ _ q1767 q1746 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1769 := Oom.fuse_both _ _ _ _ _ _ q1768 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1772 := fun (q1745 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q1661 → Oom.Miss true q1747 → Oom.Miss true q1632 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q887 → Oom.Miss true q888 → False)
     (q1748 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1746 (Oom.dot (Int.ofNat 1) q1318 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1746 (Oom.dot
     (Int.ofNat 1) q1717 Oom.dotZ))) → False) (q1749 : Oom.Miss true q886) (q1750 : Oom.Miss true q917) (q1751 : Oom.Miss true q1661) (q1752 : Oom.Miss true q1632) (q1753 : Oom.Miss true q1159) (q1754 : Oom.Miss true q832)
     (q1755 : Oom.Miss true q887) (q1756 : Oom.Miss true q888) (q1757 : Oom.Miss true q1322) (q1758 : Oom.Miss true q1718) => have q1761 := (fun (q1759 : Oom.Miss true q1747) =>
     q1745 q1749 q1750 q1751 q1759 q1752 q1753 q1754 q1755 q1756 :); have q1771 := (fun (q1762 : Oom.Holds true q1747) => have q1766 := (Oom.fuse_pos _ _ _ _ _ _ q1765 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1757 q1762 :); have q1770 := (Oom.fuse_pos _ _ _ _ _ _ q1769 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1758 q1762 :); (q1748 q1766 q1770 :) :); (Oom.pivot _ _ q1761 q1771 :)
   let q1774 := 1 + Nat.card (Fin t)
   let q1775 := 2 ^ shield 1000000 * q1774 ^ 8
   let q1776 := Oom.L q1775
   let q1777 := Oom.dot (Int.ofNat 1000008) Oom.dotU (Oom.dot (Int.negSucc 0) q1776 (Oom.dot (Int.ofNat 8) (Oom.L t) Oom.dotZ))
   let q1779 := Oom.dot (Int.negSucc 1000007) Oom.dotU (Oom.dot (Int.ofNat 1) q1776 q889)
   let q1780 := Oom.dot (Int.ofNat 1) q1776 q242
   let q1781 := Oom.dot (Int.negSucc 1000008) Oom.dotU q1780
   have q1794 := Oom.fuse_right _ _ _ _ _ _ q903 (Oom.L t) (Int.ofNat 8) (Int.ofNat 8) rfl
   have q1795 := Oom.fuse_left _ _ _ _ _ _ q1794 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1796 := Oom.fuse_cancel _ _ _ _ _ _ q1795 q1776 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1797 := Oom.fuse_both _ _ _ _ _ _ q1796 Oom.dotU (Int.negSucc 1000007) (Int.ofNat 1000008) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1799 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L t) (Int.negSucc 7) (Int.ofNat 8) rfl
   have q1800 := Oom.fuse_cancel _ _ _ _ _ _ q1799 q1776 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1801 := Oom.fuse_both _ _ _ _ _ _ q1800 Oom.dotU (Int.negSucc 1000007) (Int.ofNat 1000008) (Int.ofNat 0) rfl
   have q1803 := Oom.fuse_cancel _ _ _ _ _ _ q1794 q1776 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1804 := Oom.fuse_both _ _ _ _ _ _ q1803 Oom.dotU (Int.negSucc 1000008) (Int.ofNat 1000008) (Int.negSucc 0) rfl
   have q1808 := fun (q1773 : Oom.Miss false q1777 → False)
     (q1778 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q1661 → Oom.Miss true q1747 → Oom.Miss true q1632 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q1779 → Oom.Miss true (Oom.dot (Int.negSucc 1000007) Oom.dotU
     (Oom.dot (Int.ofNat 1) q1776 (Oom.dot (Int.negSucc 7) (Oom.L t) Oom.dotZ))) → Oom.Miss true q1781 → False) (q1782 : Oom.Miss true q886) (q1783 : Oom.Miss true q917) (q1784 : Oom.Miss true q1661) (q1785 : Oom.Miss true q1747)
     (q1786 : Oom.Miss true q1632) (q1787 : Oom.Miss true q1159) (q1788 : Oom.Miss true q832) (q1789 : Oom.Miss true q887) (q1790 : Oom.Miss true q888) => have q1792 := (fun (q1791 : Oom.Miss false q1777) => q1773 q1791 :);
     have q1807 := (fun (q1793 : Oom.Holds false q1777) => have q1798 := (Oom.fuse_pos _ _ _ _ _ _ q1797 rfl rfl rfl true _ q1789 q1793 :); have q1802 := (Oom.fuse_pos _ _ _ _ _ _ q1801 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ Oom.miss_zero q1793 :); have q1805 := (Oom.fuse_pos _ _ _ _ _ _ q1804 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1790 q1793 :);
     (q1778 q1782 q1783 q1784 q1785 q1786 q1787 q1788 q1798 q1802 q1805 :) :); (Oom.pivot _ _ q1792 q1807 :)
   let q1810 := Oom.L (q1774 ^ 8)
   have q1813 := fun (q1809 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1776 (Oom.dot (Int.ofNat 1) q1810 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000000)) Oom.dotZ))))) (q1811 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1776 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ q1775 rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1776 _ _ _ (@Oom.Order.step _ _ _ q1810 _ _ rfl) rfl) q1809) q1811
   have q1814 := Oom.fuse_right _ _ _ _ _ _ q122 (Oom.L t) (Int.ofNat 8) (Int.negSucc 7) rfl
   have q1815 := Oom.fuse_left _ _ _ _ _ _ q1814 (Oom.L (2 ^ shield 1000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1816 := Oom.fuse_left _ _ _ _ _ _ q1815 q1810 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1817 := Oom.fuse_cancel _ _ _ _ _ _ q1816 q1776 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1818 := Oom.fuse_both _ _ _ _ _ _ q1817 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000008) (Int.negSucc 1000007) rfl
   have q1819 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 1000000))
   have q1820 := And.left (Oom.Laws.V_num _ _ (shield_eq 1000000))
   have q1821 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1000000) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000)) Oom.dotZ)) q1820
   have q1822 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.V (shield 1000000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1823 := Oom.fuse_both _ _ _ _ _ _ q1822 Oom.dotU (Int.negSucc 999999) (Int.ofNat 1000000) (Int.ofNat 0) rfl
   have q1824 := Oom.fuse_pos _ _ _ _ _ _ q1823 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1821
   have q1825 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.V (shield 1000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1826 := Oom.fuse_cancel _ _ _ _ _ _ q1825 (Oom.L (2 ^ shield 1000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1827 := Oom.fuse_both _ _ _ _ _ _ q1826 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000000) (Int.negSucc 999999) (@Eq.refl ℤ (Int.negSucc 999999))
   have q1828 := Oom.fuse_neg _ _ _ _ _ _ q1827 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1824
   have q1829 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000000)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000)) Oom.dotZ)))) _ q1819 q1828
   have q1830 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L (2 ^ shield 1000000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1831 := Oom.fuse_both _ _ _ _ _ _ q1830 Oom.dotU (Int.negSucc 999999) (Int.ofNat 1000000) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1832 := Oom.fuse_pos _ _ _ _ _ _ q1831 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1829)
   have q1833 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 8)
   have q1834 := Oom.fuse_right _ _ _ _ _ _ q1833 (Oom.L t) (Int.ofNat 8) (Int.negSucc 0) rfl
   let q1835 := Oom.L q1774
   have q1836 := Oom.fuse_left _ _ _ _ _ _ q1834 q1835 (Int.ofNat 8) (Int.ofNat 1) rfl
   have q1837 := Oom.fuse_cancel _ _ _ _ _ _ q1836 q1810 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1838 := Oom.fuse_both _ _ _ _ _ _ q1837 Oom.dotU (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 0) rfl
   have q1839 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1774))
   have q1840 := Oom.fuse_right _ _ _ _ _ _ q122 (Oom.L t) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1841 := Oom.fuse_left _ _ _ _ _ _ q1840 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1842 := Oom.fuse_cancel _ _ _ _ _ _ q1841 q1835 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1843 := Oom.fuse_both _ _ _ _ _ _ q1842 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1844 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
   have q1845 := Oom.fuse_cancel _ _ _ _ _ _ q1844 (Oom.L t) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1846 := Oom.fuse_both _ _ _ _ _ _ q1845 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 0) rfl
   have q1847 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q121 q126)
   have q1848 := Oom.fuse_pos _ _ _ _ _ _ q1846 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1847
   have q1849 := Oom.fuse_left _ _ _ _ _ _ q48 (Oom.L t) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1850 := Oom.fuse_cancel _ _ _ _ _ _ q1849 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1851 := Oom.fuse_both _ _ _ _ _ _ q1850 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1852 := Oom.fuse_pos _ _ _ _ _ _ q1851 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1848 q1048
   have q1853 := Oom.fuse_neg _ _ _ _ _ _ q1843 rfl rfl rfl false false q1852
   have q1854 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin t))
   have q1855 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin t))) (Oom.dot (Int.ofNat 1) (Oom.L t) Oom.dotZ))) q1854
   have q1856 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L t) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1857 := Oom.fuse_cancel _ _ _ _ _ _ q1856 (Oom.L (Nat.card (Fin t))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1858 := Oom.fuse_both _ _ _ _ _ _ q1857 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1859 := Oom.fuse_pos _ _ _ _ _ _ q1858 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1855
   have q1860 := Oom.fuse_left _ _ _ _ _ _ q1840 (Oom.L (Nat.card (Fin t))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1861 := Oom.fuse_cancel _ _ _ _ _ _ q1860 q1835 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1862 := Oom.fuse_both _ _ _ _ _ _ q1861 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1863 := Oom.fuse_neg _ _ _ _ _ _ q1862 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1859
   have q1864 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1835 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1835 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin t))) Oom.dotZ)))) _ q1839 q1853 q1863
   have q1865 := Oom.fuse_cancel _ _ _ _ _ _ q1856 q1835 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1866 := Oom.fuse_both _ _ _ _ _ _ q1865 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1867 := Oom.fuse_pos _ _ _ _ _ _ q1866 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1864)
   have q1868 := Oom.fuse_neg _ _ _ _ _ _ q1838 rfl rfl rfl false false q1867
   have q1869 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8) (Int.ofNat 73)
   have q1870 := Oom.fuse_cancel _ _ _ _ _ _ q1869 (Oom.L t) (Int.negSucc 7) (Int.ofNat 1) rfl
   have q1871 := Oom.fuse_both _ _ _ _ _ _ q1870 Oom.dotU (Int.negSucc 8) (Int.negSucc 7) (Int.negSucc 0) rfl
   have q1872 := Oom.fuse_pos _ _ _ _ _ _ q1871 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1847
   have q1873 := Oom.fuse_cancel _ _ _ _ _ _ q1814 q1810 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1874 := Oom.fuse_both _ _ _ _ _ _ q1873 Oom.dotU (Int.negSucc 0) (Int.ofNat 8) (Int.negSucc 8) rfl
   have q1875 := Oom.fuse_neg _ _ _ _ _ _ q1874 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1872
   have q1876 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1810 (Oom.dot (Int.ofNat 8) q1835 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1810 Oom.dotZ))) _ (@Oom.Laws.L_powRow_up q1774 _ _ rfl 8 rfl (@Eq.refl Bool true)) q1868 q1875
   have q1877 := Oom.fuse_left _ _ _ _ _ _ q1799 (Oom.L (2 ^ shield 1000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1878 := Oom.fuse_cancel _ _ _ _ _ _ q1877 q1810 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1879 := Oom.fuse_both _ _ _ _ _ _ q1878 Oom.dotU (Int.negSucc 1000007) (Int.ofNat 8) (Int.negSucc 999999) (@Eq.refl ℤ (Int.negSucc 999999))
   have q1880 := Oom.fuse_pos _ _ _ _ _ _ q1879 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1832 (Oom.FM.Forward.toHolds _ _ q1876)
   have q1881 := Oom.fuse_neg _ _ _ _ _ _ q1818 rfl rfl rfl false false q1880
   have q1882 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8) (Int.ofNat 1000073)
   have q1883 := Oom.fuse_cancel _ _ _ _ _ _ q1882 (Oom.L t) (Int.negSucc 7) (Int.ofNat 1) rfl
   have q1884 := Oom.fuse_both _ _ _ _ _ _ q1883 Oom.dotU (Int.negSucc 1000008) (Int.negSucc 7) (Int.negSucc 0) rfl
   have q1885 := Oom.fuse_pos _ _ _ _ _ _ q1884 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1847
   have q1886 := Oom.fuse_cancel _ _ _ _ _ _ q1814 q1776 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1887 := Oom.fuse_both _ _ _ _ _ _ q1886 Oom.dotU (Int.negSucc 0) (Int.ofNat 1000008) (Int.negSucc 1000008) rfl
   have q1888 := Oom.fuse_neg _ _ _ _ _ _ q1887 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1885
   let q1890 := Oom.L q20
   let q1891 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1890 (Oom.dot (Int.negSucc 7) (Oom.L t) Oom.dotZ))
   let q1893 := Oom.dot (Int.ofNat 1) q1776 Oom.dotZ
   have q1907 := Oom.fuse_right _ _ _ _ _ _ q48 (Oom.L t) (Int.negSucc 7) (Int.negSucc 7) rfl
   have q1908 := Oom.fuse_left _ _ _ _ _ _ q1907 q1776 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1909 := Oom.fuse_cancel _ _ _ _ _ _ q1908 q1890 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1910 := Oom.fuse_both _ _ _ _ _ _ q1909 Oom.dotU (Int.negSucc 1000007) (Int.ofNat 0) (Int.negSucc 1000007) (@Eq.refl ℤ (Int.negSucc 1000007))
   have q1914 := fun (q1889 : Oom.Miss false q1891 → False)
     (q1892 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q1661 → Oom.Miss true q1747 → Oom.Miss true q1632 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q1779 → Oom.Miss true (Oom.dot (Int.negSucc 1000007) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1890 q1893)) → Oom.Miss true q1781 → False) (q1894 : Oom.Miss true q886) (q1895 : Oom.Miss true q917) (q1896 : Oom.Miss true q1661) (q1897 : Oom.Miss true q1747) (q1898 : Oom.Miss true q1632)
     (q1899 : Oom.Miss true q1159) (q1900 : Oom.Miss true q832) (q1901 : Oom.Miss true q1779) (q1902 : Oom.Miss true (Oom.dot (Int.negSucc 1000007) Oom.dotU (Oom.dot (Int.ofNat 1) q1776 (Oom.dot (Int.negSucc 7) (Oom.L t) Oom.dotZ))))
     (q1903 : Oom.Miss true q1781) => have q1905 := (fun (q1904 : Oom.Miss false q1891) => q1889 q1904 :); have q1913 := (fun (q1906 : Oom.Holds false q1891) =>
     have q1911 := (Oom.fuse_pos _ _ _ _ _ _ q1910 rfl rfl rfl true _ q1902 q1906 :); (q1892 q1894 q1895 q1896 q1897 q1898 q1899 q1900 q1901 q1911 q1903 :) :); (Oom.pivot _ _ q1905 q1913 :)
   have q1915 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q20) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
   let q1917 := Oom.L (q19 / q20)
   let q1918 := Oom.dot (Int.negSucc 1000007) Oom.dotU (Oom.dot (Int.ofNat 1) q1917 q1780)
   have q1934 := Oom.fuse_right _ _ _ _ _ _ q1146 q1776 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1935 := Oom.fuse_left _ _ _ _ _ _ q1934 q1890 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1936 := Oom.fuse_cancel _ _ _ _ _ _ q1935 q1917 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1937 := Oom.fuse_both _ _ _ _ _ _ q1936 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000007) (Int.negSucc 1000007) (@Eq.refl ℤ (Int.negSucc 1000007))
   have q1939 := Oom.fuse_right _ _ _ _ _ _ q1140 q1776 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1940 := Oom.fuse_cancel _ _ _ _ _ _ q1939 q1917 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1941 := Oom.fuse_both _ _ _ _ _ _ q1940 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000007) (Int.negSucc 1000008) rfl
   have q1944 := fun (q1916 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q1661 → Oom.Miss true q1747 → Oom.Miss true q1632 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q1779 → Oom.Miss true q1918 → False)
     (q1919 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1917 (Oom.dot (Int.negSucc 0) q1890 q275))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1917 Oom.dotZ)) → False)
     (q1920 : Oom.Miss true q886) (q1921 : Oom.Miss true q917) (q1922 : Oom.Miss true q1661) (q1923 : Oom.Miss true q1747) (q1924 : Oom.Miss true q1632) (q1925 : Oom.Miss true q1159) (q1926 : Oom.Miss true q832)
     (q1927 : Oom.Miss true q1779) (q1928 : Oom.Miss true (Oom.dot (Int.negSucc 1000007) Oom.dotU (Oom.dot (Int.negSucc 0) q1890 q1893))) (q1929 : Oom.Miss true q1781) => have q1932 := (fun (q1930 : Oom.Miss true q1918) =>
     q1916 q1920 q1921 q1922 q1923 q1924 q1925 q1926 q1927 q1930 :); have q1943 := (fun (q1933 : Oom.Holds true q1918) => have q1938 := (Oom.fuse_pos _ _ _ _ _ _ q1937 rfl rfl rfl false _ q1928 q1933 :);
     have q1942 := (Oom.fuse_pos _ _ _ _ _ _ q1941 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1929 q1933 :); (q1919 q1938 q1942 :) :); (Oom.pivot _ _ q1932 q1943 :)
   let q1946 := Nat.card { j : Fin q19 // j.val < q19 / q20 }
   let q1947 := Oom.L q1946
   let q1948 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1947 (Oom.dot (Int.ofNat 1) q1917 Oom.dotZ))
   have q1962 := Oom.fuse_left _ _ _ _ _ _ q903 q1776 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1963 := Oom.fuse_right _ _ _ _ _ _ q1962 q1917 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1964 := Oom.fuse_cancel _ _ _ _ _ _ q1963 q1947 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1965 := Oom.fuse_both _ _ _ _ _ _ q1964 Oom.dotU (Int.negSucc 1000007) (Int.ofNat 0) (Int.negSucc 1000007) (@Eq.refl ℤ (Int.negSucc 1000007))
   have q1969 := fun (q1945 : Oom.Miss false q1948 → False)
     (q1949 : Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q1661 → Oom.Miss true q1747 → Oom.Miss true q1632 → Oom.Miss true q1159 → Oom.Miss true q832 → Oom.Miss true q1779 → Oom.Miss true (Oom.dot (Int.negSucc 1000007) Oom.dotU
     (Oom.dot (Int.ofNat 1) q1947 q1780)) → False) (q1950 : Oom.Miss true q886) (q1951 : Oom.Miss true q917) (q1952 : Oom.Miss true q1661) (q1953 : Oom.Miss true q1747) (q1954 : Oom.Miss true q1632) (q1955 : Oom.Miss true q1159)
     (q1956 : Oom.Miss true q832) (q1957 : Oom.Miss true q1779) (q1958 : Oom.Miss true q1918) => have q1960 := (fun (q1959 : Oom.Miss false q1948) => q1945 q1959 :); have q1968 := (fun (q1961 : Oom.Holds false q1948) =>
     have q1966 := (Oom.fuse_pos _ _ _ _ _ _ q1965 rfl rfl rfl true _ q1958 q1961 :); (q1949 q1950 q1951 q1952 q1953 q1954 q1955 q1956 q1957 q1966 :) :); (Oom.pivot _ _ q1960 q1968 :)
   let q1971 := 1 + q1946
   let q1972 := Oom.L q1971
   let q1973 := Oom.dot (Int.negSucc 1000008) Oom.dotU (Oom.dot (Int.ofNat 1) q1972 q1780)
   have q1988 := Oom.fuse_right _ _ _ _ _ _ q1141 q1776 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1989 := Oom.fuse_cancel _ _ _ _ _ _ q1988 q1972 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1990 := Oom.fuse_both _ _ _ _ _ _ q1989 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000008) (Int.negSucc 1000007) (@Eq.refl ℤ (Int.negSucc 1000007))
   have q1992 := Oom.fuse_left _ _ _ _ _ _ q1939 q1947 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1993 := Oom.fuse_cancel _ _ _ _ _ _ q1992 q1972 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1994 := Oom.fuse_both _ _ _ _ _ _ q1993 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000008) (Int.negSucc 1000007) (@Eq.refl ℤ (Int.negSucc 1000007))
   have q1997 := fun (q1970 : Oom.Miss true q1973 → Oom.Miss true q886 → Oom.Miss true q917 → Oom.Miss true q1661 → Oom.Miss true q1747 → Oom.Miss true q1632 → Oom.Miss true q1159 → Oom.Miss true q832 → False) (q1974 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1972 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1972 (Oom.dot
     (Int.ofNat 1) q1947 Oom.dotZ))) → False) (q1975 : Oom.Miss true q886) (q1976 : Oom.Miss true q917) (q1977 : Oom.Miss true q1661) (q1978 : Oom.Miss true q1747) (q1979 : Oom.Miss true q1632) (q1980 : Oom.Miss true q1159)
     (q1981 : Oom.Miss true q832) (q1982 : Oom.Miss true q1779) (q1983 : Oom.Miss true (Oom.dot (Int.negSucc 1000007) Oom.dotU (Oom.dot (Int.ofNat 1) q1947 q1780))) => have q1986 := (fun (q1984 : Oom.Miss true q1973) =>
     q1970 q1984 q1975 q1976 q1977 q1978 q1979 q1980 q1981 :); have q1996 := (fun (q1987 : Oom.Holds true q1973) => have q1991 := (Oom.fuse_pos _ _ _ _ _ _ q1990 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1982 q1987 :); have q1995 := (Oom.fuse_pos _ _ _ _ _ _ q1994 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1983 q1987 :); (q1974 q1991 q1995 :) :); (Oom.pivot _ _ q1986 q1996 :)
   let q1999 := q1775 * q1971
   let q2000 := Oom.L q1999
   let q2001 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2000 (Oom.dot (Int.ofNat 1) q1972 q1893))
   let q2002 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2000 Oom.dotZ)
   let q2004 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2000 (Oom.dot (Int.negSucc 0) q824 q565))
   let q2014 := Oom.dot (Int.ofNat 1000009) Oom.dotU (Oom.dot (Int.negSucc 0) q2000 q275)
   have q2015 := Oom.fuse_left _ _ _ _ _ _ q1177 q1776 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2016 := Oom.fuse_left _ _ _ _ _ _ q2015 q1972 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2017 := Oom.fuse_cancel _ _ _ _ _ _ q2016 q2000 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2018 := Oom.fuse_both _ _ _ _ _ _ q2017 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000009) (Int.negSucc 1000008) (@Eq.refl ℤ (Int.negSucc 1000008))
   have q2023 := Oom.fuse_left _ _ _ _ _ _ q525 q539 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2024 := Oom.fuse_left _ _ _ _ _ _ q2023 q824 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2025 := Oom.fuse_cancel _ _ _ _ _ _ q2024 q2000 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2026 := Oom.fuse_both _ _ _ _ _ _ q2025 Oom.dotU (Int.ofNat 4) (Int.ofNat 1000009) (Int.ofNat 1000013) (@Eq.refl ℤ (Int.ofNat 1000013))
   have q2030 := fun (q1998 : Oom.Miss false q2001 → Oom.Miss false q2002 → False) (q2003 : Oom.Miss true q917 → Oom.Miss true q1661 → Oom.Miss true q1747 → Oom.Miss true q1632 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
     (Int.ofNat 1) q2000 q1161)) → Oom.Miss true q2004 → False) (q2005 : Oom.Miss true q1973) (q2006 : Oom.Miss true q886) (q2007 : Oom.Miss true q917) (q2008 : Oom.Miss true q1661) (q2009 : Oom.Miss true q1747)
     (q2010 : Oom.Miss true q1632) (q2011 : Oom.Miss true q1159) (q2012 : Oom.Miss true q832) => have q2021 := (fun (q2013 : Oom.Miss false q2014) => have q2019 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0)
     (Int.ofNat 1) q2001 q2014 q1973 q2018 rfl rfl rfl false false q2005 q2013 :); have q2020 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) q2002 q2014 q886 (@Oom.fuse_both _ _ _ _ _ q242
     (@Oom.fuse_cancel _ _ _ _ q275 q242 q1177 q2000 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) rfl rfl rfl false false q2006 q2013 :); (q1998 q2019 q2020 :) :); have q2029 := (fun (q2022 : Oom.Holds false q2014) =>
     have q2027 := (Oom.fuse_pos _ _ _ _ _ _ q2026 rfl rfl rfl true _ q2012 q2022 :); (q2003 q2007 q2008 q2009 q2010 (@Oom.fuse_pos _ _ _ _ q2014 q1159 (@Oom.fuse_both _ _ _ _ _ q830 (@Oom.fuse_cancel _ _ _ q1161 q275 q830 q1189 q2000 _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2011 q2022) q2027 :) :); (Oom.pivot _ _ q2021 q2029 :)
   have q2034 := fun (q2031 : Oom.Miss false q2001) (q2032 : Oom.Miss false q2002) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1999)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2000 _ _ _
     (@Oom.Order.step _ _ q1776 q1972 _ q1893 rfl) rfl) q2031) q2032
   let q2036 := q1211 + q1442
   let q2037 := Oom.L q2036
   let q2038 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q2037 q1160)
   let q2040 := Oom.dot (Int.ofNat 1) q2000 q828
   let q2041 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2037 q2040)
   have q2051 := Oom.fuse_left _ _ _ _ _ _ q1462 q2000 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2052 := Oom.fuse_cancel _ _ _ _ _ _ q2051 q2037 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2053 := Oom.fuse_both _ _ _ _ _ _ q2052 Oom.dotU (Int.ofNat 4) (Int.ofNat 2) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q2056 := fun (q2035 : Oom.Miss false q2038 → False) (q2039 : Oom.Miss true q917 → Oom.Miss true q1661 → Oom.Miss true q1747 → Oom.Miss true q1632 → Oom.Miss true q2041 → Oom.Miss true q2004 → False) (q2042 : Oom.Miss true q917)
     (q2043 : Oom.Miss true q1661) (q2044 : Oom.Miss true q1747) (q2045 : Oom.Miss true q1632) (q2046 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q2000 q1161))) (q2047 : Oom.Miss true q2004) => have q2049 := (fun
     (q2048 : Oom.Miss false q2038) => q2035 q2048 :); have q2055 := (fun (q2050 : Oom.Holds false q2038) => have q2054 := (Oom.fuse_pos _ _ _ _ _ _ q2053 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2046 q2050 :);
     (q2039 q2042 q2043 q2044 q2045 q2054 q2047 :) :); (Oom.pivot _ _ q2049 q2055 :)
   have q2057 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2036))
   have q2058 := Oom.fuse_left _ _ _ _ _ _ q48 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2059 := Oom.fuse_right _ _ _ _ _ _ q2058 q586 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2060 := Oom.fuse_cancel _ _ _ _ _ _ q2059 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2061 := Oom.fuse_both _ _ _ _ _ _ q2060 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2062 := Oom.fuse_cancel _ _ _ _ _ _ q48 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2063 := Oom.fuse_cancel _ _ _ _ _ _ q2062 q586 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2064 := Oom.fuse_both _ _ _ _ _ _ q2063 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2065 := Oom.fuse_pos _ _ _ _ _ _ q2064 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q638)
   have q2066 := Oom.fuse_pos _ _ _ _ _ _ q2061 rfl rfl rfl true _ q2065 (Oom.FM.Forward.toHolds _ _ q694)
   have q2067 := Oom.fuse_left _ _ _ _ _ _ q1229 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2068 := Oom.fuse_cancel _ _ _ _ _ _ q2067 q1212 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2069 := Oom.fuse_both _ _ _ _ _ _ q2068 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2070 := Oom.fuse_pos _ _ _ _ _ _ q2069 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2066 (Oom.FM.Forward.toHolds _ _ q1255)
   have q2071 := Oom.fuse_left _ _ _ _ _ _ q1472 q1212 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2072 := Oom.fuse_cancel _ _ _ _ _ _ q2071 q2037 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2073 := Oom.fuse_both _ _ _ _ _ _ q2072 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2074 := Oom.fuse_neg _ _ _ _ _ _ q2073 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2070
   have q2075 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2037 (Oom.dot (Int.ofNat 1) q1212 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2037 q1599))) _ q2057 q2074 (@Oom.fuse_neg _ _ _ _ q2038 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q1599 q1160 _ q1595 q2037 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1594)
   let q2077 := Nat.clog 2 q1946
   let q2078 := Oom.L q2077
   let q2079 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2078 q565)
   have q2090 := Oom.fuse_right _ _ _ _ _ _ q48 q539 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2091 := Oom.fuse_left _ _ _ _ _ _ q2090 q824 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2092 := Oom.fuse_left _ _ _ _ _ _ q2091 q2000 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2093 := Oom.fuse_cancel _ _ _ _ _ _ q2092 q2078 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2094 := Oom.fuse_both _ _ _ _ _ _ q2093 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q2097 := fun (q2076 : Oom.Miss false q2079 → False) (q2080 : Oom.Miss true q917 → Oom.Miss true q1661 → Oom.Miss true q1747 → Oom.Miss true q1632 → Oom.Miss true q2041 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
     (Int.ofNat 1) q2078 q2040)) → False) (q2081 : Oom.Miss true q917) (q2082 : Oom.Miss true q1661) (q2083 : Oom.Miss true q1747) (q2084 : Oom.Miss true q1632) (q2085 : Oom.Miss true q2041) (q2086 : Oom.Miss true q2004) =>
     have q2088 := (fun (q2087 : Oom.Miss false q2079) => q2076 q2087 :); have q2096 := (fun (q2089 : Oom.Holds false q2079) => have q2095 := (Oom.fuse_pos _ _ _ _ _ _ q2094 rfl rfl rfl true _ q2086 q2089 :);
     (q2080 q2081 q2082 q2083 q2084 q2085 q2095 :) :); (Oom.pivot _ _ q2088 q2096 :)
   have q2098 := @Finite.card_subtype_le _ (@Finite.of_fintype (Fin q19) (Fin.fintype q19)) (fun j => j.val < q19 / q20)
   have q2099 := Oom.fuse_right _ _ _ _ _ _ q122 q539 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2100 := Oom.L (Nat.clog 2 (Nat.card (Fin q19)))
   have q2101 := Oom.fuse_left _ _ _ _ _ _ q2099 q2100 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2102 := Oom.fuse_cancel _ _ _ _ _ _ q2101 q2078 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2103 := Oom.fuse_both _ _ _ _ _ _ q2102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2104 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Nat.card_fin q19))
   have q2105 := Oom.fuse_cancel _ _ _ _ _ _ q48 q539 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2106 := Oom.fuse_cancel _ _ _ _ _ _ q2105 q562 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2107 := Oom.fuse_both _ _ _ _ _ _ q2106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2108 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q562 q565)) (@Oom.Laws.L_leRow q561 _ (@Oom.Push.cLog q19 _ (Oom.eq_le _ _ (Nat.card_prod (Fin B) (Fin b)))))
   have q2109 := Oom.fuse_pos _ _ _ _ _ _ q2107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2108
   have q2110 := Oom.fuse_left _ _ _ _ _ _ q2099 q562 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2111 := Oom.fuse_cancel _ _ _ _ _ _ q2110 q2100 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2112 := Oom.fuse_both _ _ _ _ _ _ q2111 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2113 := Oom.fuse_neg _ _ _ _ _ _ q2112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2109
   have q2114 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2100 q1163))) _ (Oom.Laws.L_leRow _ _ q2104) q2113
   have q2115 := Oom.fuse_cancel _ _ _ _ _ _ q2105 q2100 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2116 := Oom.fuse_both _ _ _ _ _ _ q2115 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2117 := Oom.fuse_pos _ _ _ _ _ _ q2116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2114)
   have q2118 := Oom.fuse_neg _ _ _ _ _ _ q2103 rfl rfl rfl false false q2117
   have q2119 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2078 (Oom.dot (Int.ofNat 1) q2100 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ q2098)) q2118
   let q2121 := q2036 + q2077
   let q2122 := Oom.L q2121
   let q2123 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2122 q2040)
   have q2134 := Oom.fuse_right _ _ _ _ _ _ q1275 q2000 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2135 := Oom.fuse_left _ _ _ _ _ _ q2134 q2037 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2136 := Oom.fuse_cancel _ _ _ _ _ _ q2135 q2122 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2137 := Oom.fuse_both _ _ _ _ _ _ q2136 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2139 := Oom.fuse_left _ _ _ _ _ _ q2134 q2078 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2140 := Oom.fuse_cancel _ _ _ _ _ _ q2139 q2122 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2141 := Oom.fuse_both _ _ _ _ _ _ q2140 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2144 := fun (q2120 : Oom.Miss true q917 → Oom.Miss true q1661 → Oom.Miss true q1747 → Oom.Miss true q2123 → Oom.Miss true q1632 → False) (q2124 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2122
     (Oom.dot (Int.ofNat 1) q2037 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2122 (Oom.dot (Int.ofNat 1) q2078 Oom.dotZ))) → False) (q2125 : Oom.Miss true q917) (q2126 : Oom.Miss true q1661)
     (q2127 : Oom.Miss true q1747) (q2128 : Oom.Miss true q1632) (q2129 : Oom.Miss true q2041) (q2130 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2078 q2040))) => have q2132 := (fun
     (q2131 : Oom.Miss true q2123) => q2120 q2125 q2126 q2127 q2131 q2128 :); have q2143 := (fun (q2133 : Oom.Holds true q2123) => have q2138 := (Oom.fuse_pos _ _ _ _ _ _ q2137 rfl rfl rfl false _ q2129 q2133 :);
     have q2142 := (Oom.fuse_pos _ _ _ _ _ _ q2141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2130 q2133 :); (q2124 q2138 q2142 :) :); (Oom.pivot _ _ q2132 q2143 :)
   let q2146 := Oom.L (q1999 * q2121)
   let q2147 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2146 q828)
   have q2157 := Oom.fuse_left _ _ _ _ _ _ q1275 q2000 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2158 := Oom.fuse_left _ _ _ _ _ _ q2157 q2122 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2159 := Oom.fuse_cancel _ _ _ _ _ _ q2158 q2146 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2160 := Oom.fuse_both _ _ _ _ _ _ q2159 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2164 := fun (q2145 : Oom.Miss true q917 → Oom.Miss true q1661 → Oom.Miss true q1747 → Oom.Miss true q2147 → False) (q2148 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2146 (Oom.dot (Int.ofNat 1) q2122
     (Oom.dot (Int.ofNat 1) q2000 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2146 Oom.dotZ)) → False) (q2149 : Oom.Miss true q917) (q2150 : Oom.Miss true q1661) (q2151 : Oom.Miss true q1747)
     (q2152 : Oom.Miss true q2123) (q2153 : Oom.Miss true q1632) => have q2155 := (fun (q2154 : Oom.Miss true q2147) => q2145 q2149 q2150 q2151 q2154 :); have q2163 := (fun (q2156 : Oom.Holds true q2147) =>
     have q2161 := (Oom.fuse_pos _ _ _ _ _ _ q2160 rfl rfl rfl false _ q2152 q2156 :); (q2148 q2161 (@Oom.fuse_pos _ _ _ _ q2147 q1632 (@Oom.fuse_both _ _ _ _ _ q828 (@Oom.fuse_cancel _ _ _ _ q828 q828 q1275 q2146 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2153 q2156) :) :); (Oom.pivot _ _ q2155 q2163 :)
   let q2166 := Oom.L q21
   let q2167 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2166 (Oom.dot (Int.ofNat 1) q2146 Oom.dotZ))
   have q2176 := Oom.fuse_right _ _ _ _ _ _ q1336 q2146 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2177 := Oom.fuse_cancel _ _ _ _ _ _ q2176 q2166 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2178 := Oom.fuse_both _ _ _ _ _ _ q2177 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2181 := fun (q2165 : Oom.Miss false q2167 → False) (q2168 : Oom.Miss true q917 → Oom.Miss true q1661 → Oom.Miss true q1747 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2166 q828)) → False)
     (q2169 : Oom.Miss true q917) (q2170 : Oom.Miss true q1661) (q2171 : Oom.Miss true q1747) (q2172 : Oom.Miss true q2147) => have q2174 := (fun (q2173 : Oom.Miss false q2167) => q2165 q2173 :); have q2180 := (fun
     (q2175 : Oom.Holds false q2167) => have q2179 := (Oom.fuse_pos _ _ _ _ _ _ q2178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2172 q2175 :); (q2168 q2169 q2170 q2171 q2179 :) :); (Oom.pivot _ _ q2174 q2180 :)
   let q2183 := Oom.L q22
   let q2184 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2183 q828)
   have q2193 := Oom.fuse_left _ _ _ _ _ _ q1275 q1746 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2194 := Oom.fuse_cancel _ _ _ _ _ _ q2193 q2183 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2195 := Oom.fuse_both _ _ _ _ _ _ q2194 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2197 := Oom.fuse_left _ _ _ _ _ _ q1275 q2166 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2198 := Oom.fuse_cancel _ _ _ _ _ _ q2197 q2183 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2199 := Oom.fuse_both _ _ _ _ _ _ q2198 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2202 := fun (q2182 : Oom.Miss true q917 → Oom.Miss true q2184 → Oom.Miss true q1661 → False) (q2185 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2183 (Oom.dot
     (Int.ofNat 1) q1746 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2183 (Oom.dot (Int.ofNat 1) q2166 Oom.dotZ))) → False) (q2186 : Oom.Miss true q917) (q2187 : Oom.Miss true q1661)
     (q2188 : Oom.Miss true q1747) (q2189 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2166 q828))) => have q2191 := (fun (q2190 : Oom.Miss true q2184) => q2182 q2186 q2190 q2187 :); have q2201 := (fun
     (q2192 : Oom.Holds true q2184) => have q2196 := (Oom.fuse_pos _ _ _ _ _ _ q2195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2188 q2192 :); have q2200 := (Oom.fuse_pos _ _ _ _ _ _ q2199 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2189 q2192 :); (q2185 q2196 q2200 :) :); (Oom.pivot _ _ q2191 q2201 :)
   let q2204 := Oom.L q23
   let q2205 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2204 (Oom.dot (Int.ofNat 1) q2183 Oom.dotZ))
   have q2213 := Oom.fuse_right _ _ _ _ _ _ q1336 q2183 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2214 := Oom.fuse_cancel _ _ _ _ _ _ q2213 q2204 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2215 := Oom.fuse_both _ _ _ _ _ _ q2214 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2218 := fun (q2203 : Oom.Miss false q2205 → False) (q2206 : Oom.Miss true q917 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2204 q828)) → Oom.Miss true q1661 → False) (q2207 : Oom.Miss true q917)
     (q2208 : Oom.Miss true q2184) (q2209 : Oom.Miss true q1661) => have q2211 := (fun (q2210 : Oom.Miss false q2205) => q2203 q2210 :); have q2217 := (fun (q2212 : Oom.Holds false q2205) => have q2216 := (Oom.fuse_pos _ _ _ _ _ _ q2215
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2208 q2212 :); (q2206 q2207 q2216 q2209 :) :); (Oom.pivot _ _ q2211 q2217 :)
   have q2219 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q23))
   have q2220 := Oom.FM.Forward.lift2 (Oom.Miss false q2205) _ _ (And.right q2219) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q1020)
   let q2222 := Oom.L q24
   let q2223 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2222 q828)
   have q2231 := Oom.fuse_left _ _ _ _ _ _ q1275 q2204 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2232 := Oom.fuse_cancel _ _ _ _ _ _ q2231 q2222 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2233 := Oom.fuse_both _ _ _ _ _ _ q2232 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2235 := Oom.fuse_left _ _ _ _ _ _ q1275 q1657 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2236 := Oom.fuse_cancel _ _ _ _ _ _ q2235 q2222 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2237 := Oom.fuse_both _ _ _ _ _ _ q2236 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2240 := fun (q2221 : Oom.Miss true q917 → Oom.Miss true q2223 → False) (q2224 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2222 (Oom.dot (Int.ofNat 1) q2204 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2222 (Oom.dot (Int.ofNat 1) q1657 Oom.dotZ))) → False) (q2225 : Oom.Miss true q917) (q2226 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2204 q828)))
     (q2227 : Oom.Miss true q1661) => have q2229 := (fun (q2228 : Oom.Miss true q2223) => q2221 q2225 q2228 :); have q2239 := (fun (q2230 : Oom.Holds true q2223) => have q2234 := (Oom.fuse_pos _ _ _ _ _ _ q2233 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2226 q2230 :); have q2238 := (Oom.fuse_pos _ _ _ _ _ _ q2237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2227 q2230 :); (q2224 q2234 q2238 :) :);
     (Oom.pivot _ _ q2229 q2239 :)
   let q2242 := Oom.L q25
   let q2243 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2242 q828)
   have q2249 := Oom.fuse_left _ _ _ _ _ _ q1275 q914 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2250 := Oom.fuse_cancel _ _ _ _ _ _ q2249 q2242 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2251 := Oom.fuse_both _ _ _ _ _ _ q2250 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2253 := Oom.fuse_left _ _ _ _ _ _ q1275 q2222 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2254 := Oom.fuse_cancel _ _ _ _ _ _ q2253 q2242 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2255 := Oom.fuse_both _ _ _ _ _ _ q2254 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2259 := fun (q2241 : Oom.Miss true q2243 → False) (q2244 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2242 (Oom.dot (Int.ofNat 1) q914 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2242 (Oom.dot (Int.ofNat 1) q2222 Oom.dotZ))) → False) (q2245 : Oom.Miss true q917) (q2246 : Oom.Miss true q2223) => have q2257 := (fun (q2248 : Oom.Holds true q2243) =>
     have q2252 := (Oom.fuse_pos _ _ _ _ _ _ q2251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2245 q2248 :); have q2256 := (Oom.fuse_pos _ _ _ _ _ _ q2255 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2246 q2248 :); (q2244 q2252 q2256 :) :); (Oom.pivot _ _ (fun (q2247 : Oom.Miss true q2243) => q2241 q2247) q2257 :)
   let q2261 := Oom.L q27
   let q2262 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2261 (Oom.dot (Int.ofNat 1) q2242 Oom.dotZ))
   have q2268 := Oom.fuse_right _ _ _ _ _ _ q1336 q2242 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2269 := Oom.fuse_cancel _ _ _ _ _ _ q2268 q2261 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2270 := Oom.fuse_both _ _ _ _ _ _ q2269 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2273 := fun (q2260 : Oom.Miss false q2262 → False) (q2263 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2261 q828)) → False) (q2264 : Oom.Miss true q2243) => have q2266 := (fun
     (q2265 : Oom.Miss false q2262) => q2260 q2265 :); have q2272 := (fun (q2267 : Oom.Holds false q2262) => have q2271 := (Oom.fuse_pos _ _ _ _ _ _ q2270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2264 q2267 :);
     (q2263 q2271 :) :); (Oom.pivot _ _ q2266 q2272 :)
   have q2274 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q27))
   have q2275 := @Eq.refl ℕ (@Finset.sum (Fin t × Fin m) ℕ _ (@Finset.univ (Fin t × Fin m) (Fintype.ofFinite (Fin t × Fin m))) (fun i => 0))
   have q2276 := Oom.eq_le (tally fun (i : Fin t × Fin m) => OfNat.ofNat (nat_lit 0)) _ q2275
   let q2277 := Nat.card (Fin t × Fin m) * peak fun (i : Fin t × Fin m) => OfNat.ofNat (nat_lit 0)
   have q2278 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2277))
   have q2280 := peak_le (fun (q2279 : Fin t × Fin m) => Nat.le_refl 0)
   let q2281 := Oom.L (peak fun (i : Fin t × Fin m) => OfNat.ofNat (nat_lit 0))
   have q2282 := Oom.fuse_cancel _ _ _ _ _ _ q1011 q2281 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2283 := Oom.fuse_both _ _ _ _ _ _ q2282 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2284 := Oom.fuse_neg _ _ _ _ _ _ q2283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1016
   have q2285 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q2281 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _
     (Oom.Laws.L_leRow _ _ q2280) q2284
   have q2286 := Oom.fuse_cancel _ _ _ _ _ _ q48 q2281 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2287 := Oom.fuse_both _ _ _ _ _ _ q2286 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2288 := Oom.fuse_pos _ _ _ _ _ _ q2287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2285)
   let q2289 := Oom.L q2277
   let q2290 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2289 Oom.dotZ)
   have q2291 := Oom.FM.Forward.constImp (Oom.Miss false q2290) _ q2288
   have q2292 := Oom.FM.Forward.lift2 (Oom.Miss false q2290) _ _ (And.right q2278) (@Oom.FM.Forward.trivialImp _) q2291
   have q2293 := Oom.fuse_cancel _ _ _ _ _ _ q48 q2289 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2294 := Oom.fuse_both _ _ _ _ _ _ q2293 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q2295 := Oom.fuse_pos _ _ _ _ _ _ q2294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2292)
   have q2296 := Oom.fuse_left _ _ _ _ _ _ q122 q2289 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2297 := @Oom.L (@Finset.sum (Fin t × Fin m) ℕ _ (@Finset.univ (Fin t × Fin m) (Fintype.ofFinite (Fin t × Fin m))) (fun i => 0))
   have q2298 := Oom.fuse_cancel _ _ _ _ _ _ q2296 q2297 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2299 := Oom.fuse_both _ _ _ _ _ _ q2298 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2300 := Oom.fuse_neg _ _ _ _ _ _ q2299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2295
   have q2301 := @Oom.sum_bound (Fin t × Fin m) (Fintype.ofFinite (Fin t × Fin m)) (fun i => 0)
   have q2302 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2297 (Oom.dot (Int.ofNat 1) q2289 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2301) q2300
   have q2303 := Oom.fuse_cancel _ _ _ _ _ _ q48 q2297 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2304 := Oom.fuse_both _ _ _ _ _ _ q2303 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q2305 := Oom.fuse_pos _ _ _ _ _ _ q2304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2302)
   have q2306 := Oom.fuse_left _ _ _ _ _ _ q122 q2297 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2307 := Oom.L (tally fun (i : Fin t × Fin m) => OfNat.ofNat (nat_lit 0))
   have q2308 := Oom.fuse_cancel _ _ _ _ _ _ q2306 q2307 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2309 := Oom.fuse_both _ _ _ _ _ _ q2308 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2310 := Oom.fuse_neg _ _ _ _ _ _ q2309 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2305
   have q2311 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2307 (Oom.dot (Int.ofNat 1) q2297 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2276) q2310
   have q2312 := Oom.fuse_cancel _ _ _ _ _ _ q48 q2307 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2313 := Oom.fuse_both _ _ _ _ _ _ q2312 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2314 := Oom.fuse_pos _ _ _ _ _ _ q2313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2311)
   have q2315 := Oom.FM.Forward.constImp (Oom.Miss false q2262) _ q2314
   have q2316 := Oom.FM.Forward.lift2 (Oom.Miss false q2262) _ _ (And.left q2274) (@Oom.FM.Forward.trivialImp _) q2315
   have q2320 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q25))
   have q2322 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q24))
   have q2324 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q22))
   have q2329 := fun (q2326 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2146 (Oom.dot (Int.ofNat 1) q2122 (Oom.dot (Int.ofNat 1) q2000 Oom.dotZ))))) (q2327 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2146 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q1999 q2121 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2146 _ _ _ (@Oom.Order.step _ _ q2000 q2122 _ _ rfl) rfl) q2326) q2327
   have q2330 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2121))
   have q2333 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1971))
   have q2339 := fun (q2336 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1917 (Oom.dot (Int.negSucc 0) q1890 q275)))) (q2337 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1917 Oom.dotZ))) => And.left (@Oom.Laws.L_div_up q19 q20 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1917 _ _ _ (@Oom.Order.step _ _ q212 q1890 _ q275 rfl) rfl) q2336) q2337
   have q2342 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q18))
   have q2343 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q17))
   have q2349 := fun (q2346 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1629 (Oom.dot (Int.ofNat 1) q1603 q1294)))) (q2347 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1629 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q1154 q1602 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1629 _ _ _ (@Oom.Order.step _ _ q1155 q1603 _ q1294 rfl) rfl) q2346) q2347
   have q2350 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1602))
   have q2356 := fun (q2353 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1290 (Oom.dot (Int.ofNat 1) q1258 q1294)))) (q2354 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1290 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q1154 q1257 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1290 _ _ _ (@Oom.Order.step _ _ q1155 q1258 _ q1294 rfl) rfl) q2353) q2354
   have q2358 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1257))
   have q2360 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1121))
   have q2368 := @And.left (Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q510 (Oom.dot 1 q395 Oom.dotZ))) → Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q510 (Oom.dot 1 q433 Oom.dotZ))) → False) ((Oom.Miss false (Oom.dot 0 Oom.dotU
     (Oom.dot (-1) q510 (Oom.dot 1 q395 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 q433 Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q510 (Oom.dot 1 q433 Oom.dotZ))) → Oom.Miss false
     (Oom.dot 0 Oom.dotU (Oom.dot 1 q395 Oom.dotZ)) → False)) (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q509))
   have q2384 := fun (q2376 : Oom.Miss false q56 → False) (q2377 : Oom.Miss false q59 → False) (q2378 : Oom.Miss false q32) => have q2382 := (fun (q2380 : Oom.Holds false q56) =>
     have q2381 := (Oom.fuse_pos _ _ _ _ _ _ q66 rfl rfl rfl false _ q2378 q2380 :); (q2377 q2381 :) :); (Oom.pivot _ _ (fun (q2379 : Oom.Miss false q56) => q2376 q2379) q2382 :)
   have q2397 := fun (q2385 : Oom.Miss false q77 → False) (q2386 : Oom.Miss false q59 → Oom.Miss false q80 → Oom.Miss true q81 → Oom.Miss true q82 → False) (q2387 : Oom.Miss false q59) => have q2391 := (Oom.weaken true false
     (Int.negSucc 1023) (Int.negSucc 0) q58 rfl q2387 :); have q2393 := (Oom.weaken true false (Int.negSucc 959) (Int.negSucc 0) q58 rfl q2387 :); have q2395 := (fun (q2389 : Oom.Holds false q77) =>
     have q2390 := (Oom.fuse_pos _ _ _ _ _ _ q89 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2389 :); have q2392 := (Oom.fuse_pos _ _ _ _ _ _ q94 rfl rfl rfl true _ q2391 q2389 :);
     have q2394 := (Oom.fuse_pos _ _ _ _ _ _ q99 rfl rfl rfl true _ q2393 q2389 :); (q2386 q2387 q2390 q2392 q2394 :) :); (Oom.pivot _ _ (fun (q2388 : Oom.Miss false q77) => q2385 q2388) q2395 :)
   have q2411 := fun (q2398 : Oom.Miss false q133 → False) (q2399 : Oom.Miss false q59 → Oom.Miss false q135 → Oom.Miss true q137 → Oom.Miss true q138 → False) (q2400 : Oom.Miss false q59) (q2401 : Oom.Miss false q80)
     (q2402 : Oom.Miss true q81) (q2403 : Oom.Miss true q82) => have q2409 := (fun (q2405 : Oom.Holds false q133) => have q2406 := (Oom.fuse_pos _ _ _ _ _ _ q148 rfl rfl rfl false _ q2401 q2405 :);
     have q2407 := (Oom.fuse_pos _ _ _ _ _ _ q152 rfl rfl rfl true _ q2402 q2405 :); have q2408 := (Oom.fuse_pos _ _ _ _ _ _ q158 rfl rfl rfl true _ q2403 q2405 :); (q2399 q2400 q2406 q2407 q2408 :) :);
     (Oom.pivot _ _ (fun (q2404 : Oom.Miss false q133) => q2398 q2404) q2409 :)
   have q2424 := fun (q2412 : Oom.Miss false q180 → Oom.Miss false q59 → Oom.Miss false q135 → False) (q2413 : Oom.Miss true q183 → Oom.Miss true q184 → False) (q2414 : Oom.Miss false q59) (q2415 : Oom.Miss false q135)
     (q2416 : Oom.Miss true q137) (q2417 : Oom.Miss true q138) => have q2419 := (fun (q2418 : Oom.Miss false q180) => q2412 q2418 q2414 q2415 :); have q2423 := (fun (q2420 : Oom.Holds false q180) =>
     have q2421 := (Oom.fuse_pos _ _ _ _ _ _ q196 rfl rfl rfl true _ q2416 q2420 :); have q2422 := (Oom.fuse_pos _ _ _ _ _ _ q202 rfl rfl rfl true _ q2417 q2420 :); (q2413 q2421 q2422 :) :); (Oom.pivot _ _ q2419 q2423 :)
   let q2427 := Oom.dot (Int.negSucc 890) Oom.dotU q216
   let q2428 := Oom.dot (Int.negSucc 1) q179 Oom.dotZ
   let q2429 := Oom.dot (Int.negSucc 1001891) Oom.dotU (Oom.dot (Int.ofNat 1) q212 q2428)
   let q2430 := Oom.dot (Int.negSucc 1784) Oom.dotU (Oom.dot (Int.ofNat 2) q212 q2428)
   have q2435 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 891)
   have q2436 := Oom.fuse_cancel _ _ _ _ _ _ q2435 q179 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2437 := Oom.fuse_cancel _ _ _ _ _ _ q2436 q212 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2438 := Oom.fuse_both _ _ _ _ _ _ q2437 Oom.dotU (Int.negSucc 890) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2441 := Oom.fuse_both _ _ _ _ _ _ q48 q179 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2442 := Oom.fuse_cancel _ _ _ _ _ _ q2441 q212 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2443 := Oom.fuse_both _ _ _ _ _ _ q2442 Oom.dotU (Int.negSucc 1001891) (Int.ofNat 0) (Int.negSucc 1001891) rfl
   have q2445 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1785)
   have q2446 := Oom.fuse_cancel _ _ _ _ _ _ q2445 q179 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q2447 := Oom.fuse_cancel _ _ _ _ _ _ q2446 q212 (Int.ofNat 2) (Int.negSucc 0) rfl
   have q2448 := Oom.fuse_both _ _ _ _ _ _ q2447 Oom.dotU (Int.negSucc 1784) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2452 := fun (q2425 : Oom.Miss false q214 → False) (q2426 : Oom.Miss true q183 → Oom.Miss true q2427 → Oom.Miss true q2429 → Oom.Miss true q2430 → Oom.Miss true q184 → False) (q2431 : Oom.Miss true q183)
     (q2432 : Oom.Miss true q184) => have q2440 := (Oom.weaken true true (Int.negSucc 1001891) (Int.ofNat 0) q182 rfl q2431 :); have q2450 := (fun (q2434 : Oom.Holds false q214) =>
     have q2439 := (Oom.fuse_pos _ _ _ _ _ _ q2438 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2434 :); have q2444 := (Oom.fuse_pos _ _ _ _ _ _ q2443 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2440 q2434 :); have q2449 := (Oom.fuse_pos _ _ _ _ _ _ q2448 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2434 :); (q2426 q2431 q2439 q2444 q2449 q2432 :) :);
     (Oom.pivot _ _ (fun (q2433 : Oom.Miss false q214) => q2425 q2433) q2450 :)
   have q2467 := fun (q2453 : Oom.Miss false q239 → False) (q2454 : Oom.Miss false q241 → Oom.Miss true q243 → Oom.Miss true q2427 → Oom.Miss true q2429 → Oom.Miss true q2430 → Oom.Miss true q244 → False) (q2455 : Oom.Miss true q183)
     (q2456 : Oom.Miss true q2427) (q2457 : Oom.Miss true q2429) (q2458 : Oom.Miss true q2430) (q2459 : Oom.Miss true q184) => have q2462 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0) q182 rfl q2455 :); have q2465 := (fun
     (q2461 : Oom.Holds false q239) => have q2463 := (Oom.fuse_pos _ _ _ _ _ _ q254 rfl rfl rfl true _ q2455 q2461 :); have q2464 := (Oom.fuse_pos _ _ _ _ _ _ q259 rfl rfl rfl true _ q2459 q2461 :);
     (q2454 q2462 q2463 q2456 q2457 q2458 q2464 :) :); (Oom.pivot _ _ (fun (q2460 : Oom.Miss false q239) => q2453 q2460) q2465 :)
   let q2470 := Oom.dot (Int.negSucc 1001889) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L n) (Oom.dot (Int.ofNat 1) q212 q213))
   let q2471 := Oom.dot (Int.negSucc 1) (Oom.L n) q275
   let q2472 := Oom.dot (Int.negSucc 1001891) Oom.dotU q2471
   let q2473 := Oom.dot (Int.negSucc 1784) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L n) (Oom.dot (Int.ofNat 2) q212 Oom.dotZ))
   have q2484 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.negSucc 890) (Int.ofNat 0) (Int.negSucc 890) rfl
   have q2486 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
   have q2487 := Oom.fuse_both _ _ _ _ _ _ q2486 q179 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2488 := Oom.fuse_left _ _ _ _ _ _ q2487 q212 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2489 := Oom.fuse_cancel _ _ _ _ _ _ q2488 (Oom.L n) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q2490 := Oom.fuse_both _ _ _ _ _ _ q2489 Oom.dotU (Int.negSucc 1001889) (Int.ofNat 0) (Int.negSucc 1001889) rfl
   have q2493 := Oom.fuse_right _ _ _ _ _ _ q2486 q179 (Int.negSucc 0) (Int.negSucc 1) rfl
   have q2494 := Oom.fuse_left _ _ _ _ _ _ q2493 q212 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2495 := Oom.fuse_cancel _ _ _ _ _ _ q2494 (Oom.L n) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q2496 := Oom.fuse_both _ _ _ _ _ _ q2495 Oom.dotU (Int.negSucc 1001891) (Int.ofNat 0) (Int.negSucc 1001891) (@Eq.refl ℤ (Int.negSucc 1001891))
   have q2498 := Oom.fuse_left _ _ _ _ _ _ q2493 q212 (Int.ofNat 2) (Int.ofNat 2) rfl
   have q2499 := Oom.fuse_cancel _ _ _ _ _ _ q2498 (Oom.L n) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q2500 := Oom.fuse_both _ _ _ _ _ _ q2499 Oom.dotU (Int.negSucc 1784) (Int.ofNat 0) (Int.negSucc 1784) (@Eq.refl ℤ (Int.negSucc 1784))
   have q2505 := fun (q2468 : Oom.Miss false q269 → False)
     (q2469 : Oom.Miss false q272 → Oom.Miss true q243 → Oom.Miss true q274 → Oom.Miss true q436 → Oom.Miss true q2470 → Oom.Miss true q2472 → Oom.Miss true q2473 → Oom.Miss true q244 → False) (q2474 : Oom.Miss false q241)
     (q2475 : Oom.Miss true q243) (q2476 : Oom.Miss true q2427) (q2477 : Oom.Miss true q2429) (q2478 : Oom.Miss true q2430) (q2479 : Oom.Miss true q244) => have q2491 := (Oom.weaken true true (Int.negSucc 1001889)
     (Int.negSucc 890) q216 rfl q2476 :); have q2503 := (fun (q2481 : Oom.Holds false q269) => have q2482 := (Oom.fuse_pos _ _ _ _ _ _ q288 rfl rfl rfl false _ q2474 q2481 :); have q2483 := (Oom.fuse_pos _ _ _ _ _ _ q293 rfl rfl rfl true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q2481 :); have q2485 := (Oom.fuse_pos _ _ _ _ _ _ q2484 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2476 q2481 :);
     have q2492 := (Oom.fuse_pos _ _ _ _ _ _ q2490 rfl rfl rfl true _ q2491 q2481 :); have q2497 := (Oom.fuse_pos _ _ _ _ _ _ q2496 rfl rfl rfl true _ q2477 q2481 :); have q2501 := (Oom.fuse_pos _ _ _ _ _ _ q2500 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2478 q2481 :); (q2469 q2482 q2475 q2483 q2485 q2492 q2497 q2501 q2479 :) :); (Oom.pivot _ _ (fun (q2480 : Oom.Miss false q269) => q2468 q2480) q2503 :)
   have q2522 := fun (q2506 : Oom.Miss false q272 → Oom.Miss true q243 → Oom.Miss true q274 → Oom.Miss true q436 → Oom.Miss true q321 → Oom.Miss true q2470 → Oom.Miss true q2472 → Oom.Miss true q2473 → False) (q2507 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 127) (Oom.L t) q76)) → False) (q2508 : Oom.Miss false q272) (q2509 : Oom.Miss true q243) (q2510 : Oom.Miss true q274) (q2511 : Oom.Miss true q436) (q2512 : Oom.Miss true q2470)
     (q2513 : Oom.Miss true q2472) (q2514 : Oom.Miss true q2473) (q2515 : Oom.Miss true q244) => have q2518 := (fun (q2516 : Oom.Miss true q321) => q2506 q2508 q2509 q2510 q2511 q2516 q2512 q2513 q2514 :); have q2521 := (fun
     (q2519 : Oom.Holds true q321) => q2507 (@Oom.fuse_pos _ _ _ _ q321 q244 q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2515 q2519) :); (Oom.pivot _ _ q2518 q2521 :)
   have q2536 := Oom.fuse_left _ _ _ _ _ _ q448 (Oom.L n) (Int.negSucc 1) (Int.negSucc 1) rfl
   have q2537 := Oom.fuse_cancel _ _ _ _ _ _ q2536 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2538 := Oom.fuse_both _ _ _ _ _ _ q2537 Oom.dotU (Int.negSucc 1001888) (Int.negSucc 2) (Int.negSucc 1001891) rfl
   have q2542 := Oom.fuse_both _ _ _ _ _ _ q450 Oom.dotU (Int.negSucc 893) (Int.negSucc 2) (Int.negSucc 896) rfl
   have q2548 := fun (q2523 : Oom.Miss false q343 → False) (q2524 : Oom.Miss false q272 → Oom.Miss false q345 → Oom.Miss true q243 → Oom.Miss true q274 → Oom.Miss true q346 → Oom.Miss true q436 → Oom.Miss true q321 → Oom.Miss true (Oom.dot
     (Int.negSucc 893) Oom.dotU q398) → Oom.Miss true q2470 → Oom.Miss true (Oom.dot (Int.negSucc 1001888) Oom.dotU (Oom.dot (Int.negSucc 0) q341 q2471)) → Oom.Miss true q2473 → False) (q2525 : Oom.Miss false q272)
     (q2526 : Oom.Miss true q243) (q2527 : Oom.Miss true q274) (q2528 : Oom.Miss true q436) (q2529 : Oom.Miss true q321) (q2530 : Oom.Miss true q2470) (q2531 : Oom.Miss true q2472) (q2532 : Oom.Miss true q2473) =>
     have q2540 := (Oom.weaken true false (Int.negSucc 1000998) (Int.negSucc 0) q271 rfl q2525 :); have q2543 := (Oom.weaken true true (Int.negSucc 896) (Int.negSucc 890) q276 rfl q2528 :); have q2546 := (fun
     (q2534 : Oom.Holds false q343) => have q2535 := (Oom.fuse_pos _ _ _ _ _ _ q357 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2534 :); have q2539 := (Oom.fuse_pos _ _ _ _ _ _ q2538 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2531 q2534 :); have q2541 := (Oom.fuse_pos _ _ _ _ _ _ q362 rfl rfl rfl true _ q2540 q2534 :); have q2544 := (Oom.fuse_pos _ _ _ _ _ _ q2542 rfl rfl rfl true _ q2543 q2534 :);
     (q2524 q2525 q2535 q2526 q2527 q2541 q2528 q2529 q2544 q2530 q2539 q2532 :) :); (Oom.pivot _ _ (fun (q2533 : Oom.Miss false q343) => q2523 q2533) q2546 :)
   let q2551 := Oom.dot (Int.negSucc 0) q539 Oom.dotZ
   have q2567 := Oom.fuse_right _ _ _ _ _ _ q608 q212 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2568 := Oom.fuse_both _ _ _ _ _ _ q2567 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
   have q2569 := Oom.fuse_cancel _ _ _ _ _ _ q2568 q341 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2570 := Oom.fuse_cancel _ _ _ _ _ _ q2569 q539 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2571 := Oom.fuse_both _ _ _ _ _ _ q2570 Oom.dotU (Int.negSucc 1000996) (Int.negSucc 892) (Int.negSucc 1001889) rfl
   have q2573 := Oom.fuse_both _ _ _ _ _ _ q525 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
   have q2574 := Oom.fuse_right _ _ _ _ _ _ q2573 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2575 := Oom.fuse_cancel _ _ _ _ _ _ q2574 q539 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2576 := Oom.fuse_both _ _ _ _ _ _ q2575 Oom.dotU (Int.negSucc 1000995) (Int.negSucc 892) (Int.negSucc 1001888) (@Eq.refl ℤ (Int.negSucc 1001888))
   have q2578 := Oom.fuse_both _ _ _ _ _ _ q48 q212 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q2579 := Oom.fuse_both _ _ _ _ _ _ q2578 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
   have q2580 := Oom.fuse_cancel _ _ _ _ _ _ q2579 q341 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2581 := Oom.fuse_cancel _ _ _ _ _ _ q2580 q539 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2582 := Oom.fuse_both _ _ _ _ _ _ q2581 Oom.dotU (Int.negSucc 891) (Int.negSucc 892) (Int.negSucc 1784) rfl
   have q2586 := fun (q2549 : Oom.Miss false q272 → Oom.Miss false q345 → Oom.Miss true q243 → Oom.Miss true q274 → Oom.Miss true q346 → Oom.Miss true q436 → Oom.Miss true q541 → Oom.Miss true q321 → False)
     (q2550 : Oom.Miss false q272 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q2551) → Oom.Miss true q243 → Oom.Miss true (Oom.dot (Int.negSucc 1000996) Oom.dotU (Oom.dot (Int.negSucc 0) q539 q589)) → Oom.Miss true (Oom.dot
     (Int.negSucc 1000995) Oom.dotU (Oom.dot (Int.negSucc 0) q539 q271)) → Oom.Miss true q436 → Oom.Miss true q321 → Oom.Miss true (Oom.dot (Int.negSucc 891) Oom.dotU (Oom.dot (Int.negSucc 0) q539 q592)) → False)
     (q2552 : Oom.Miss false q272) (q2553 : Oom.Miss false q345) (q2554 : Oom.Miss true q243) (q2555 : Oom.Miss true q274) (q2556 : Oom.Miss true q346) (q2557 : Oom.Miss true q436) (q2558 : Oom.Miss true q321) (q2559 : Oom.Miss true
     (Oom.dot (Int.negSucc 893) Oom.dotU q398)) (q2560 : Oom.Miss true q2470) (q2561 : Oom.Miss true (Oom.dot (Int.negSucc 1001888) Oom.dotU (Oom.dot (Int.negSucc 0) q341 q2471))) (q2562 : Oom.Miss true q2473) => have q2565 := (fun
     (q2563 : Oom.Miss true q541) => q2549 q2552 q2553 q2554 q2555 q2556 q2557 q2563 q2558 :); have q2585 := (fun (q2566 : Oom.Holds true q541) => have q2572 := (Oom.fuse_pos _ _ _ _ _ _ q2571 rfl rfl rfl true _ q2560 q2566 :);
     have q2577 := (Oom.fuse_pos _ _ _ _ _ _ q2576 rfl rfl rfl true _ q2561 q2566 :); have q2583 := (Oom.fuse_pos _ _ _ _ _ _ q2582 rfl rfl rfl true _ q2562 q2566 :); (q2550 q2552 (@Oom.fuse_pos _ _ _ _ q541 _
     (@Oom.fuse_both _ _ _ q2551 q540 q398 (@Oom.fuse_cancel _ _ _ _ q398 q398 q527 q539 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q2559 q2566) q2554 q2572 q2577 q2557 q2558 q2583 :) :); (Oom.pivot _ _ q2565 q2585 :)
   let q2588 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q562 q2551)
   let q2590 := Oom.dot (Int.negSucc 0) q562 Oom.dotZ
   have q2602 := Oom.fuse_right _ _ _ _ _ _ q48 q539 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2603 := Oom.fuse_cancel _ _ _ _ _ _ q2602 q562 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2604 := Oom.fuse_both _ _ _ _ _ _ q2603 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2606 := Oom.fuse_right _ _ _ _ _ _ q664 q539 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2607 := Oom.fuse_cancel _ _ _ _ _ _ q2606 q562 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2608 := Oom.fuse_both _ _ _ _ _ _ q2607 Oom.dotU (Int.negSucc 1000996) (Int.ofNat 0) (Int.negSucc 1000996) (@Eq.refl ℤ (Int.negSucc 1000996))
   have q2610 := Oom.fuse_right _ _ _ _ _ _ q360 q539 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2611 := Oom.fuse_cancel _ _ _ _ _ _ q2610 q562 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2612 := Oom.fuse_both _ _ _ _ _ _ q2611 Oom.dotU (Int.negSucc 1000995) (Int.ofNat 0) (Int.negSucc 1000995) (@Eq.refl ℤ (Int.negSucc 1000995))
   have q2615 := Oom.fuse_cancel _ _ _ _ _ _ q449 q539 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2616 := Oom.fuse_cancel _ _ _ _ _ _ q2615 q562 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2617 := Oom.fuse_both _ _ _ _ _ _ q2616 Oom.dotU (Int.negSucc 986) (Int.ofNat 0) (Int.negSucc 986) rfl
   have q2619 := Oom.fuse_right _ _ _ _ _ _ q683 q539 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2620 := Oom.fuse_cancel _ _ _ _ _ _ q2619 q562 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2621 := Oom.fuse_both _ _ _ _ _ _ q2620 Oom.dotU (Int.negSucc 891) (Int.ofNat 0) (Int.negSucc 891) (@Eq.refl ℤ (Int.negSucc 891))
   have q2625 := fun (q2587 : Oom.Miss false q2588 → False) (q2589 : Oom.Miss false q272 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q2590) → Oom.Miss true q243 → Oom.Miss true (Oom.dot (Int.negSucc 1000996) Oom.dotU (Oom.dot
     (Int.negSucc 0) q562 q589)) → Oom.Miss true (Oom.dot (Int.negSucc 1000995) Oom.dotU (Oom.dot (Int.negSucc 0) q562 q271)) → Oom.Miss true q436 → Oom.Miss true (Oom.dot (Int.negSucc 986) Oom.dotU (Oom.dot
     (Int.negSucc 0) q562 q590)) → Oom.Miss true q321 → Oom.Miss true (Oom.dot (Int.negSucc 891) Oom.dotU (Oom.dot (Int.negSucc 0) q562 q592)) → False) (q2591 : Oom.Miss false q272) (q2592 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q2551)) (q2593 : Oom.Miss true q243) (q2594 : Oom.Miss true (Oom.dot (Int.negSucc 1000996) Oom.dotU (Oom.dot (Int.negSucc 0) q539 q589))) (q2595 : Oom.Miss true (Oom.dot (Int.negSucc 1000995) Oom.dotU (Oom.dot
     (Int.negSucc 0) q539 q271))) (q2596 : Oom.Miss true q436) (q2597 : Oom.Miss true q321) (q2598 : Oom.Miss true (Oom.dot (Int.negSucc 891) Oom.dotU (Oom.dot (Int.negSucc 0) q539 q592))) => have q2600 := (fun
     (q2599 : Oom.Miss false q2588) => q2587 q2599 :); have q2614 := (Oom.weaken true true (Int.negSucc 986) (Int.negSucc 890) q276 rfl q2596 :); have q2624 := (fun (q2601 : Oom.Holds false q2588) =>
     have q2605 := (Oom.fuse_pos _ _ _ _ _ _ q2604 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2592 q2601 :); have q2609 := (Oom.fuse_pos _ _ _ _ _ _ q2608 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2594 q2601 :); have q2613 := (Oom.fuse_pos _ _ _ _ _ _ q2612 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2595 q2601 :); have q2618 := (Oom.fuse_pos _ _ _ _ _ _ q2617
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2614 q2601 :); have q2622 := (Oom.fuse_pos _ _ _ _ _ _ q2621 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2598 q2601 :);
     (q2589 q2591 q2605 q2593 q2609 q2613 q2596 q2618 q2597 q2622 :) :); (Oom.pivot _ _ q2600 q2624 :)
   have q2628 := fun (q2626 : Oom.Miss false q2588) => Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ q265) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q539 q562 _ q2551 rfl) q2626)
   let q2630 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q586 q2590)
   have q2644 := Oom.fuse_right _ _ _ _ _ _ q48 q562 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2645 := Oom.fuse_cancel _ _ _ _ _ _ q2644 q586 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2646 := Oom.fuse_both _ _ _ _ _ _ q2645 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2648 := Oom.fuse_right _ _ _ _ _ _ q664 q562 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2649 := Oom.fuse_cancel _ _ _ _ _ _ q2648 q586 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2650 := Oom.fuse_both _ _ _ _ _ _ q2649 Oom.dotU (Int.negSucc 1000996) (Int.ofNat 0) (Int.negSucc 1000996) (@Eq.refl ℤ (Int.negSucc 1000996))
   have q2652 := Oom.fuse_right _ _ _ _ _ _ q360 q562 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2653 := Oom.fuse_cancel _ _ _ _ _ _ q2652 q586 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2654 := Oom.fuse_both _ _ _ _ _ _ q2653 Oom.dotU (Int.negSucc 1000995) (Int.ofNat 0) (Int.negSucc 1000995) (@Eq.refl ℤ (Int.negSucc 1000995))
   have q2656 := Oom.fuse_right _ _ _ _ _ _ q673 q562 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2657 := Oom.fuse_cancel _ _ _ _ _ _ q2656 q586 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2658 := Oom.fuse_both _ _ _ _ _ _ q2657 Oom.dotU (Int.negSucc 986) (Int.ofNat 0) (Int.negSucc 986) (@Eq.refl ℤ (Int.negSucc 986))
   have q2661 := Oom.fuse_cancel _ _ _ _ _ _ q449 q562 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2662 := Oom.fuse_cancel _ _ _ _ _ _ q2661 q586 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2663 := Oom.fuse_both _ _ _ _ _ _ q2662 Oom.dotU (Int.negSucc 892) (Int.ofNat 0) (Int.negSucc 892) rfl
   have q2665 := Oom.fuse_right _ _ _ _ _ _ q683 q562 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2666 := Oom.fuse_cancel _ _ _ _ _ _ q2665 q586 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2667 := Oom.fuse_both _ _ _ _ _ _ q2666 Oom.dotU (Int.negSucc 891) (Int.ofNat 0) (Int.negSucc 891) (@Eq.refl ℤ (Int.negSucc 891))
   have q2671 := fun (q2629 : Oom.Miss false q2630 → False) (q2631 : Oom.Miss false q272 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q586 Oom.dotZ)) → Oom.Miss true q243 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000996) Oom.dotU (Oom.dot (Int.negSucc 0) q586 q589)) → Oom.Miss true (Oom.dot (Int.negSucc 1000995) Oom.dotU (Oom.dot (Int.negSucc 0) q586 q271)) → Oom.Miss true q436 → Oom.Miss true (Oom.dot (Int.negSucc 986) Oom.dotU
     (Oom.dot (Int.negSucc 0) q586 q590)) → Oom.Miss true q321 → Oom.Miss true (Oom.dot (Int.negSucc 892) Oom.dotU (Oom.dot (Int.negSucc 0) q586 q591)) → Oom.Miss true (Oom.dot (Int.negSucc 891) Oom.dotU (Oom.dot
     (Int.negSucc 0) q586 q592)) → False) (q2632 : Oom.Miss false q272) (q2633 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q2590)) (q2634 : Oom.Miss true q243) (q2635 : Oom.Miss true (Oom.dot (Int.negSucc 1000996) Oom.dotU (Oom.dot
     (Int.negSucc 0) q562 q589))) (q2636 : Oom.Miss true (Oom.dot (Int.negSucc 1000995) Oom.dotU (Oom.dot (Int.negSucc 0) q562 q271))) (q2637 : Oom.Miss true q436) (q2638 : Oom.Miss true (Oom.dot (Int.negSucc 986) Oom.dotU (Oom.dot
     (Int.negSucc 0) q562 q590))) (q2639 : Oom.Miss true q321) (q2640 : Oom.Miss true (Oom.dot (Int.negSucc 891) Oom.dotU (Oom.dot (Int.negSucc 0) q562 q592))) => have q2642 := (fun (q2641 : Oom.Miss false q2630) => q2629 q2641 :);
     have q2660 := (Oom.weaken true true (Int.negSucc 892) (Int.negSucc 890) q276 rfl q2637 :); have q2670 := (fun (q2643 : Oom.Holds false q2630) => have q2647 := (Oom.fuse_pos _ _ _ _ _ _ q2646 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2633 q2643 :); have q2651 := (Oom.fuse_pos _ _ _ _ _ _ q2650 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2635 q2643 :); have q2655 := (Oom.fuse_pos _ _ _ _ _ _ q2654
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2636 q2643 :); have q2659 := (Oom.fuse_pos _ _ _ _ _ _ q2658 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2638 q2643 :);
     have q2664 := (Oom.fuse_pos _ _ _ _ _ _ q2663 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2660 q2643 :); have q2668 := (Oom.fuse_pos _ _ _ _ _ _ q2667 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2640 q2643 :); (q2631 q2632 q2647 q2634 q2651 q2655 q2637 q2659 q2639 q2664 q2668 :) :); (Oom.pivot _ _ q2642 q2670 :)
   have q2674 := fun (q2672 : Oom.Miss false q2630) => Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ hc)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q562 q586 _ q2590 rfl) q2672)
   have q2681 := fun (q1 : Nat.lt q3 q27) => have q2319 := (fun (q2317 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2261 q828))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q824 q2261 _ q828 rfl) q2317) :); have q2321 := (Oom.combine _ _ _ q2259 (Oom.combine _ _ _ q2273 q2316 q2319) q2320 :); have q2323 := (Oom.combine _ _ _ q2218 q2220 (Oom.combine _ _ _ q2240 q2321 q2322) :);
     have q2325 := (Oom.combine _ _ _ q2181 (@Oom.Laws.L_leRow q21 _ (@Oom.eq_le q21 _ rfl)) (Oom.combine _ _ _ q2202 q2323 q2324) :); have q2331 := (Oom.combine _ _ _ q2144 (Oom.combine _ _ _ q2164 q2325 q2329) q2330 :);
     have q2332 := (Oom.combine _ _ _ q2056 q2075 (Oom.combine _ _ _ q2097 q2119 q2331) :); have q2334 := (Oom.combine _ _ _ q1997 (Oom.combine _ _ _ q2030 q2034 q2332) q2333 :); have q2335 := (Oom.combine _ _ _ q1969
     (@Oom.Laws.L_leRow q1946 _ (@prefix_size q19 _)) q2334 :); have q2340 := (Oom.combine _ _ _ q1914 q1915 (Oom.combine _ _ _ q1944 q2335 q2339) :); have q2341 := (Oom.combine _ _ _ q1808
     (Oom.FM.Forward.lift2 _ _ _ q1813 q1881 q1888) q2340 :); have q2344 := (Oom.combine _ _ _ q1744 (Oom.combine _ _ _ q1772 q2341 q2342) q2343 :); have q2345 := (Oom.combine _ _ _ q1682 (@Oom.Laws.L_leRow q15 _ (@Oom.eq_le q15 _ rfl))
     (Oom.combine _ _ _ q1703 q1715 q2344) :); have q2351 := (Oom.combine _ _ _ q1627 (Oom.combine _ _ _ q1655 q2345 q2349) q2350 :); have q2352 := (Oom.combine _ _ _ q1383 q1440 (Oom.combine _ _ _ q1469 q1600 q2351) :);
     have q2357 := (Oom.combine _ _ _ q1316 (Oom.combine _ _ _ q1344 q1358 q2352) q2356 :); have q2359 := (Oom.combine _ _ _ q1237 q1255 (Oom.combine _ _ _ q1288 q2357 q2358) :); have q2361 := (Oom.combine _ _ _ q1152
     (Oom.combine _ _ _ q1205 q1209 q2359) q2360 :); have q2362 := (Oom.combine _ _ _ q939 q1086 (Oom.combine _ _ _ q1108 q1119 q2361) :); have q2363 := (Oom.combine _ _ _ q883 (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q3))
     (Oom.combine _ _ _ q911 q912 q2362) :); have q2364 := (Oom.combine _ _ _ q822 (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q2)) q2363 :); have q2365 := (Oom.combine _ _ _ q691 q694 (Oom.combine _ _ _ q744 q755 q2364) :);
     have q2366 := (Oom.combine _ _ _ q584 (Oom.combine _ _ _ q635 q638 q2365) (@Oom.Laws.L_leRow q561 _ (@Oom.Push.cLog q19 _ (Oom.eq_le _ _ (Nat.card_prod (Fin B) (Fin b))))) :); have q2367 := (Oom.combine _ _ _ q559 q2366
     (@Oom.Laws.L_leRow _ q509 (@Oom.C.mul _ _)) :); have q2369 := (Oom.combine _ _ _ q457 q507 (Oom.combine _ _ _ q537 q2367 q2368) :); have q2370 := (Oom.combine _ _ _ q371 (Oom.FM.Forward.lift1 _ _ q374 q393)
     (Oom.combine _ _ _ q419 q431 q2369) :); have q2371 := (Oom.combine _ _ _ q306 (Oom.FM.Forward.lift1 _ _ q309 q318) (Oom.combine _ _ _ q339 q2370 q129) :); have q2372 := (Oom.combine _ _ _ q236 q237
     (Oom.combine _ _ _ q263 q267 q2371) :); have q2373 := (Oom.combine _ _ _ q162 (Oom.FM.Forward.lift1 _ _ q165 q177) (Oom.combine _ _ _ q205 q210 q2372) :); have q2374 := (Oom.combine _ _ _ q70 q73 (Oom.combine _ _ _ q104 q130 q2373) :);
     have q2375 := (Oom.combine _ _ _ q53 (And.right (Oom.Laws.L_ltRow _ _ hB)) q2374 :); have q2675 := (Oom.combine _ _ _ q2625 q2628 (Oom.combine _ _ _ q2671 q2674 q2365) :); have q2676 := (Oom.combine _ _ _ q2548
     (Oom.FM.Forward.lift1 _ _ q374 q393) (Oom.combine _ _ _ q2586 q2366 q2675) :); have q2677 := (Oom.combine _ _ _ q2505 (Oom.FM.Forward.lift1 _ _ q309 q318) (Oom.combine _ _ _ q2522 q2676 q129) :);
     have q2678 := (Oom.combine _ _ _ q2452 q237 (Oom.combine _ _ _ q2467 q267 q2677) :); have q2679 := (Oom.combine _ _ _ q2411 (Oom.FM.Forward.lift1 _ _ q165 q177) (Oom.combine _ _ _ q2424 q210 q2678) :);
     have q2680 := (Oom.combine _ _ _ q2384 q73 (Oom.combine _ _ _ q2397 q130 q2679) :); (Oom.combine _ _ _ q41 q2375 q2680 :)
   exact Nat.le_of_not_gt q2681)

set_option maxHeartbeats 4000000 in
lemma run_gates (ht : 256 ≤ t) (hb : b = t ^ 128)
    (hB : 0 < B) (hn : n = B * b) (hm : n = t * m) (hw : Nat.clog 2 n ≤ w) :
    Gates (fun p : Call n w × Witness B b n w => f.run p.1 p.2) (2 ^ shield 1002000 * n * w) := by
  have bn : b ≤ n := by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                         have q3 := Oom.fuse_right _ _ _ _ _ _ q2 (Oom.L t) (Int.ofNat 128) (Int.negSucc 127) rfl
                         have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                         have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                         have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                         have q8 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L t) (Int.negSucc 127) (Int.ofNat 128) rfl
                         have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L b) (Int.ofNat 1) (Int.negSucc 0) rfl
                         have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                         have q11 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (t ^ 128)) _ (@Eq.refl ℕ 128) (@Eq.refl Bool true)
                         have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 1025)
                         have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L t) (Int.negSucc 127) (Int.ofNat 1) rfl
                         have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 0) rfl
                         have q17 := fun (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L t) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ ht (@Oom.Order.restore _ _ _ _
                           (@Oom.Order.step _ _ _ _ _ _ rfl) q15)
                         have q18 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L t) (Int.ofNat 1) (Int.ofNat 1) rfl
                         have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 8) rfl
                         have q21 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 8) (Int.negSucc 7) (Int.ofNat 0) rfl
                         have q23 := Oom.fuse_pos _ _ _ _ _ _ q22 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 256 rfl 8 (@Eq.refl Bool true)))
                         have q24 := Oom.fuse_neg _ _ _ _ _ _ q20 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q23
                         have q25 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q17 q24)
                         have q26 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q25
                         let q27 := Oom.L (t ^ 128)
                         have q28 := Oom.fuse_cancel _ _ _ _ _ _ q3 q27 (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                         have q30 := Oom.fuse_neg _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q26
                         have q31 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q27 (Oom.dot (Int.ofNat 128) (Oom.L t) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                           (Oom.dot (Int.negSucc 0) q27 Oom.dotZ))) _ q11 (@Oom.FM.Forward.trivialImp _) q30
                         have q32 := Oom.fuse_cancel _ _ _ _ _ _ q8 q27 (Int.ofNat 1) (Int.negSucc 0) rfl
                         have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                         have q34 := Oom.fuse_pos _ _ _ _ _ _ q33 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q31)
                         have q35 := Oom.fuse_left _ _ _ _ _ _ q3 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
                         have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                         have q38 := Oom.fuse_neg _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q34
                         have q39 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L b) (Oom.dot (Int.ofNat 1) q27 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ hb)) q38
                         have q40 := Oom.fuse_pos _ _ _ _ _ _ q10 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q39)
                         have q41 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl true true q40
                         let q43 := Oom.L (B * b)
                         have q45 := fun (q42 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) (Oom.dot (Int.negSucc 0) q43 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ hn))
                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q43 _ _ _ rfl) q42)
                         have q46 := Oom.fuse_right _ _ _ _ _ _ q2 (Oom.L t) (Int.negSucc 127) (Int.ofNat 128) rfl
                         have q47 := Oom.fuse_left _ _ _ _ _ _ q46 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                         have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                         have q50 := Oom.fuse_left _ _ _ _ _ _ q46 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q51 := Oom.fuse_left _ _ _ _ _ _ q50 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 q43 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                         have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                         have q54 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L t) (Int.ofNat 128) (Int.ofNat 128) rfl
                         have q55 := Oom.fuse_left _ _ _ _ _ _ q54 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                         have q60 := fun (q58 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L b) (Oom.dot (Int.negSucc 0) q27 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ hb))
                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q27 _ _ _ rfl) q58)
                         have q61 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L t) (Int.ofNat 128) (Int.negSucc 127) rfl
                         have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q27 (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                         have q64 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (t ^ 128)) _ (@Eq.refl ℕ 128) (@Eq.refl Bool true)
                         have q65 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q27 (Oom.dot (Int.negSucc 127) (Oom.L t) Oom.dotZ))) q64
                         have q66 := Oom.fuse_pos _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q65
                         have q67 := Oom.fuse_left _ _ _ _ _ _ q46 q27 (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                         have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                         have q70 := Oom.fuse_neg _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q66
                         have q71 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q60 q70)
                         have q72 := Oom.fuse_cancel _ _ _ _ _ _ q61 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                         have q74 := Oom.fuse_pos _ _ _ _ _ _ q73 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q71
                         have q75 := Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ hB))
                         have q76 := Oom.fuse_pos _ _ _ _ _ _ q57 rfl rfl rfl true _ q74 q75
                         have q77 := Oom.fuse_neg _ _ _ _ _ _ q53 rfl rfl rfl false false q76
                         have q78 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                         have q80 := Oom.fuse_pos _ _ _ _ _ _ q79 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q75
                         let q81 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 127) (Oom.L t) Oom.dotZ))
                         have q82 := Oom.FM.Forward.constImp (Oom.Miss false q81) _ q80
                         have q83 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.L t) (Int.negSucc 127) (Int.negSucc 127) rfl
                         have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                         have q86 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q25
                         have q87 := Oom.fuse_pos _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q86 q71
                         have q88 := Oom.FM.Forward.constImp (Oom.Miss false q81) _ q87
                         have q89 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 0) (Oom.L B) (Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ))))) (Oom.Miss false
                           (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L B) Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ))) _ (Oom.Laws.L_mulRow_lo _ _ _
                           (@Eq.refl ℕ (B * b))) q77 q82 q88
                         have q90 := Oom.fuse_cancel _ _ _ _ _ _ q61 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                         have q92 := Oom.fuse_pos _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q89)
                         have q93 := Oom.fuse_neg _ _ _ _ _ _ q49 rfl rfl rfl false false q92
                         have q94 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q45 q93)
                         have q95 := Oom.fuse_cancel _ _ _ _ _ _ q61 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                         have q97 := Oom.fuse_pos _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q94
                         have q99 := fun (q1 : Nat.lt n b) => Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) (Oom.dot (Int.ofNat 1) (Oom.L b) Oom.dotZ)))) _ (And.left
                           (Oom.Laws.L_ltRow _ _ q1)) q41 q97
                         exact Nat.le_of_not_gt q99)
  have tn : t ≤ n := by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 127)
                         have q3 := Oom.fuse_both _ _ _ _ _ _ q2 (Oom.L t) (Int.ofNat 1) (Int.negSucc 127) (Int.negSucc 0) rfl
                         have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q5 := Oom.fuse_both _ _ _ _ _ _ q4 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                         have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
                         have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L t) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 0) rfl
                         have q11 := fun (q9 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L t) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ ht (@Oom.Order.restore _ _ _ _
                           (@Oom.Order.step _ _ _ _ _ _ rfl) q9)
                         have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                         have q13 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L t) (Int.ofNat 1) (Int.ofNat 1) rfl
                         have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 8) rfl
                         have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                         have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 8) (Int.negSucc 7) (Int.ofNat 0) rfl
                         have q19 := Oom.fuse_pos _ _ _ _ _ _ q18 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 256 rfl 8 rfl))
                         have q20 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q19
                         have q21 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q11 q20)
                         have q22 := Oom.fuse_pos _ _ _ _ _ _ q8 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q21
                         let q24 := Oom.L (B * b)
                         have q26 := fun (q23 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) (Oom.dot (Int.negSucc 0) q24 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ hn))
                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q24 _ _ _ rfl) q23)
                         have q27 := Oom.fuse_right _ _ _ _ _ _ q12 (Oom.L t) (Int.negSucc 127) (Int.ofNat 128) rfl
                         have q28 := Oom.fuse_left _ _ _ _ _ _ q27 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                         have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                         have q31 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q32 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q24 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                         have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                         have q35 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.L t) (Int.ofNat 128) (Int.ofNat 128) rfl
                         have q36 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                         let q40 := Oom.L (t ^ 128)
                         have q42 := fun (q39 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L b) (Oom.dot (Int.negSucc 0) q40 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ hb))
                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q40 _ _ _ rfl) q39)
                         have q43 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L t) (Int.ofNat 128) (Int.negSucc 127) rfl
                         have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 q40 (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                         have q46 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (t ^ 128)) _ (@Eq.refl ℕ 128) (@Eq.refl Bool true)
                         have q47 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q40 (Oom.dot (Int.negSucc 127) (Oom.L t) Oom.dotZ))) q46
                         have q48 := Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q47
                         have q49 := Oom.fuse_left _ _ _ _ _ _ q27 q40 (Int.negSucc 0) (Int.negSucc 0) rfl
                         have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                         have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                         have q52 := Oom.fuse_neg _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q48
                         have q53 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q42 q52)
                         have q54 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                         have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q53
                         have q57 := Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ hB))
                         have q58 := Oom.fuse_pos _ _ _ _ _ _ q38 rfl rfl rfl true _ q56 q57
                         have q59 := Oom.fuse_neg _ _ _ _ _ _ q34 rfl rfl rfl false false q58
                         have q60 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                         have q62 := Oom.fuse_pos _ _ _ _ _ _ q61 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q57
                         let q63 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q24 (Oom.dot (Int.negSucc 127) (Oom.L t) Oom.dotZ))
                         have q64 := Oom.FM.Forward.constImp (Oom.Miss false q63) _ q62
                         have q65 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 1025)
                         have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 (Oom.L t) (Int.negSucc 127) (Int.ofNat 1) rfl
                         have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 0) rfl
                         have q68 := Oom.fuse_pos _ _ _ _ _ _ q67 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q21
                         have q69 := Oom.fuse_right _ _ _ _ _ _ q16 (Oom.L t) (Int.negSucc 127) (Int.negSucc 127) rfl
                         have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                         have q72 := Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q68 q53
                         have q73 := Oom.FM.Forward.constImp (Oom.Miss false q63) _ q72
                         have q74 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q24 (Oom.dot (Int.negSucc 0) (Oom.L B) (Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ))))) (Oom.Miss false
                           (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L B) Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ))) _ (Oom.Laws.L_mulRow_lo _ _ _
                           (@Eq.refl ℕ (B * b))) q59 q64 q73
                         have q75 := Oom.fuse_cancel _ _ _ _ _ _ q43 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
                         have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                         have q77 := Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q74)
                         have q78 := Oom.fuse_neg _ _ _ _ _ _ q30 rfl rfl rfl false false q77
                         have q79 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q26 q78)
                         have q80 := Oom.fuse_pos _ _ _ _ _ _ q5 rfl rfl rfl true _ q22 q79
                         have q81 := fun (q1 : Nat.lt n t) => And.left (Oom.Laws.L_ltRow _ _ q1) q80
                         exact Nat.le_of_not_gt q81)
  (suffices q0 : OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) ^ shield (OfNat.ofNat (nat_lit 1001000)) * n * w + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 40) * B * b * (OfNat.ofNat
     (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) n + Nat.clog (OfNat.ofNat (nat_lit 2)) b) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 40) * B * b * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat
     (nat_lit 2)) n + Nat.clog (OfNat.ofNat (nat_lit 2)) b) + ((tally fun (i : Slots t m) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width (Fin t)) + Nat.card
     (Slots t m)) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1) + (((tally fun (i : Fin B) => OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + tally fun (i : Fin b) =>
     OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0)) + tally fun (i : Fin B) => OfNat.ofNat (nat_lit 0) + ((tally fun
     (i : Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + tally fun (i : Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + tally fun (i : Fin t) => (tally fun
     (i : Fin m) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + ((tally fun (i : Fin m) => OfNat.ofNat (nat_lit 0)) + tally fun (i : Fin m) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat
     (nat_lit 0))) ≤ OfNat.ofNat (nat_lit 2) ^ shield (OfNat.ofNat (nat_lit 1002000)) * n * w from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Cost.own (Call n w × Witness B b n w) instBusProd
      have q2 := Cost.snd (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q1)
      have q3 := Cost.map (Cost.fst q2) (@correct_gates _ _ _ m _ _ f ht hb hB hn hw)
      have q4 := @Cost.weaken _ _ _ (Slots t m → Rec n w) _ instBusForall _ (fun s => s) q1 (fun s => correct f s.2.2.1)
      have q5 := Cost.map (Cost.fst (Cost.snd q4)) (@Local.check_gates B b n w)
      have q6 := @Finite.instProd _ _ (@Finite.of_fintype (Fin t) (Fin.fintype t)) (@Finite.of_fintype (Fin m) (Fin.fintype m))
      let q8 := Deck.own (Call n w × Witness B b n w)
      have q9 := @Cost.last (Call n w × Witness B b n w) (Slots t m → Rec n w) instBusForall q8 (fun s => correct f s.2.2.1)
      let q11 := Deck.add q8 fun s => correct f s.2.2.1
      have q16 := fun (q7 : Slots t m) => have q10 := (Cost.map (Cost.fst (Cost.eval q9 q7)) (@read_gates t b B m n f) :); have q12 := (@Cost.const (Call n w × Witness B b n w) (Fin t) instBusFin q11 q7.1 :); have q13 := (Cost.fst q10 :);
        have q14 := (@Cost.pair (Call n w × Witness B b n w) (((0 + 0) : ℕ) :) ((0 : ℕ) :) (Fin t) (Fin t) _ _ ((q11 : (Deck (Call n w × Witness B b n w))) :) (((fun s => key f ((fun s =>
        correct f s.2.2.1) s q7)) : (Call n w × Witness B b n w → Fin t)) :) (((fun s => q7.1) : (Call n w × Witness B b n w → Fin t)) :) q13 q12 :); (Cost.map q14 (@Gates.eq_pin _ _ (@instFinitePinFin t)) :)
      have q17 := Cost.map (@Cost.lam _ _ _ q6 _ _ _ _ q16) (@Gates.allFin _ q6)
      have q18 := Cost.map (Cost.snd (Cost.snd q4)) (@Local.check_gates B b n w)
      let q19 := 0 + 2 ^ 40 * B * b * (1 + Nat.clog 2 n + Nat.clog 2 b)
      let q20 := (tally fun (i : Slots t m) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width (Fin t)) + Nat.card (Slots t m)
      have q21 := @Cost.pair (Call n w × Witness B b n w) ((q19 : ℕ) :) ((q20 : ℕ) :) Prop Prop _ _ ((q11 : (Deck (Call n w × Witness B b n w))) :) (((fun s => Local.check s.2.2) : (Call n w × Witness B b n w → Prop)) :) (((fun s => buck f
        ((fun s => correct f s.2.2.1) s)) : (Call n w × Witness B b n w → Prop)) :) q18 q17
      have q22 := Cost.map (Cost.pair q5 (Cost.map q21 Gates.andProp)) Gates.andProp
      let q27 := 4 * w
      have q28 := @Local.socket._proof_1 n w
      have q38 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin w) (Fin.fintype w)) (fun (q37 : Fin w) => instFinitePinBool)
      have q39 := @instFinitePinProd _ _ _ _ (@instFinitePinFin n) q38
      have q43 := fun (q23 : Fin B) => have q24 := (Cost.eval (Cost.snd (Cost.fst (Cost.snd q4))) q23 :); have q30 := (fun (q25 : Fin b) => have q26 := (Cost.eval (Cost.fst (Cost.fst (Cost.snd q4))) (q23, q25) :); (@Cost.map
        (Call n w × Witness B b n w) 0 0 (Rec n w) (Bits q27) _ _ q11 (fun s => s.2.1.1 (q23, q25)) (fun x => pad q27 x) q26 (@pad_gates q27 _ _ (@Local.socket._proof_1 n w)) :) :); have q31 := (@Cost.lam _ _ _ (@Finite.of_fintype (Fin b)
        (Fin.fintype b)) _ _ _ _ q30 :); have q40 : (∀ (q32 : Fin b), Cost q11 (fun s => pad q27 (input f s.1 (q23, q32))) (0 + 0 + (0 + 0) + 0)) := (fun (q32 : Fin b) => let q33 := (DFunLike.coe (Equiv.symm f.split) (DFunLike.coe f.place
        (q23, q32)) :); have q34 := (Cost.eval (Cost.map (Cost.fst q4) (@Call.bus_proj_dst n w)) q33 :); have q35 := (Cost.eval (Cost.map (Cost.fst q4) (@Call.bus_proj_src n w)) q33 :); (@Cost.map (Call n w × Witness B b n w)
        (0 + 0 + (0 + 0)) 0 (Rec n w) (Bits q27) _ _ q11 (fun s => input f s.1 (q23, q32)) (fun x => pad q27 x) (Cost.pair q34 q35) (@pad_gates q27 _ _ (@Local.socket._proof_1 n w)) :) :); have q41 := (@Cost.lam _ _ _ (@Finite.of_fintype
        (Fin b) (Fin.fintype b)) _ _ _ _ q40 :); (Cost.map (Cost.pair q24 (Cost.pair q31 q41)) (@Call.bus_mk b q27) :)
      have q44 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin B) (Fin.fintype B)) _ _ _ _ q43
      have q58 := fun (q45 : Fin B) => have q46 := (Cost.eval (Cost.snd (Cost.snd (Cost.snd q4))) q45 :); have q50 := (fun (q47 : Fin b) => have q48 := (Cost.eval (Cost.fst (Cost.snd (Cost.snd q4))) (q45, q47) :); (@Cost.map
        (Call n w × Witness B b n w) 0 0 (Rec n w) (Bits q27) _ _ q11 (fun s => s.2.2.1 (q45, q47)) (fun x => pad q27 x) q48 (@pad_gates q27 _ _ (@Local.socket._proof_1 n w)) :) :); have q51 := (@Cost.lam _ _ _ (@Finite.of_fintype (Fin b)
        (Fin.fintype b)) _ _ _ _ q50 :); have q55 := (fun (q52 : Fin b) => have q53 := (Cost.eval (Cost.fst (Cost.fst (Cost.snd q4))) (DFunLike.coe f.weave (q45, q52)) :); (@Cost.map (Call n w × Witness B b n w) 0 0 (Rec n w)
        (Bits q27) instBusProd instBusForall q11 (fun s => woven f s.2.1 (q45, q52)) (fun x => pad q27 x) q53 (@pad_gates q27 _ _ (@Local.socket._proof_1 n w)) :) :); have q56 := (@Cost.lam _ _ _ (@Finite.of_fintype (Fin b)
        (Fin.fintype b)) _ _ _ _ q55 :); (Cost.map (Cost.pair q46 (Cost.pair q51 q56)) (@Call.bus_mk b q27) :)
      have q59 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin B) (Fin.fintype B)) _ _ _ _ q58
      have q60 := @Finite.of_fintype (Fin B) (Fin.fintype B)
      have q61 := @Finite.of_fintype (Fin b) (Fin.fintype b)
      let q62 := tally fun (i : Fin B) => OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + tally fun (i : Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat
        (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0)
      let q63 := tally fun (i : Fin B) => OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + tally fun (i : Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat
        (nat_lit 0)
      have q64 := @Cost.pair (Call n w × Witness B b n w) q62 q63 (Fin B → Call b q27) (Fin B → Call b q27) _ _ q11 (fun s => Local.socket (input f s.1) s.2.1) (fun s => Local.socket (woven f s.2.1) s.2.2) q44 q59
      have q65 := Cost.map q64 (@concat_gates B B (Call b q27) Call.bus)
      have q79 := fun (q66 : Fin t) => have q69 := (fun (q67 : Fin m) => have q68 := (Cost.map (Cost.fst (Cost.eval q9 (q66, q67))) (@read_gates t b B m n f) :); (Cost.snd q68 :) :); have q70 := (@Cost.lam _ _ _ (@Finite.of_fintype (Fin m)
        (Fin.fintype m)) _ _ _ _ q69 :); have q72 := (fun (q71 : Fin m) => Cost.snd (Cost.eval q9 (q66, q71)) :); have q73 := (@Cost.lam _ _ _ (@Finite.of_fintype (Fin m) (Fin.fintype m)) _ _ _ _ q72 :); have q76 := (fun (q74 : Fin m) =>
        Cost.eval (Cost.map (Cost.fst q4) (@Call.bus_proj_tgt n w)) (DFunLike.coe (Equiv.symm f.split) (q66, q74)) :); have q77 := (@Cost.lam _ _ _ (@Finite.of_fintype (Fin m) (Fin.fintype m)) _ _ _ _ q76 :);
        (Cost.map (Cost.pair q70 (Cost.pair q73 q77)) (@Call.bus_mk m w) :)
      have q80 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin t) (Fin.fintype t)) _ _ _ _ q79
      let q81 := q62 + q63 + OfNat.ofNat (nat_lit 0)
      have q82 := @Finite.of_fintype (Fin t) (Fin.fintype t)
      have q83 := @Finite.of_fintype (Fin m) (Fin.fintype m)
      let q84 := tally fun (i : Fin t) => (tally fun (i : Fin m) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + ((tally fun (i : Fin m) => OfNat.ofNat (nat_lit 0)) + tally fun (i : Fin m) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat
        (nat_lit 0)) + OfNat.ofNat (nat_lit 0)
      have q85 := @Cost.pair (Call n w × Witness B b n w) ((q81 : ℕ) :) ((q84 : ℕ) :) (Fin (B + B) → Call b q27) (Fin t → Call m w) _ _ ((q11 : (Deck (Call n w × Witness B b n w))) :) (((fun s => concat (Local.socket (input f s.1) s.2.1)
        (Local.socket (woven f s.2.1) s.2.2)) : (Call n w × Witness B b n w → Fin (B + B) → Call b q27)) :) (((fun s => child f s.1 ((fun s => correct f s.2.2.1) s)) : (Call n w × Witness B b n w → Fin t → Call m w)) :) q65 q80
      exact @Cost.le (Call n w × Witness B b n w) (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) ^ shield (OfNat.ofNat (nat_lit 1001000)) * n * w + (q19 + (q19 + q20 + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1) + (q81 + q84)) :)
        (2 ^ shield 1002000 * n * w :) (Prop × (Fin (B + B) → Call b q27) × (Fin t → Call m w)) _ q8 (fun p => run f p.1 p.2) (Cost.bind q3 (Cost.pair q22 q85)) q0))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := 2 ^ shield 1002000 * n
   let q3 := q2 * w
   let q4 := 2 ^ shield 1001000 * n
   let q5 := q4 * w
   let q6 := 0 + q5
   let q7 := 2 ^ 40 * B
   let q8 := 1 + Nat.clog 2 n
   let q9 := q8 + Nat.clog 2 b
   let q10 := q7 * b * q9
   let q11 := 0 + q10
   have q12 := @Finite.instProd _ _ (@Finite.of_fintype (Fin t) (Fin.fintype t)) (@Finite.of_fintype (Fin m) (Fin.fintype m))
   let q13 := 2 * width (Fin t)
   let q14 := 0 + 0 + 0 + q13
   let q15 := tally fun (i : Fin t × Fin m) => q14
   let q16 := q15 + Nat.card (Fin t × Fin m)
   let q17 := q11 + q16
   let q18 := q17 + 1
   let q19 := q11 + q18
   let q20 := q19 + 1
   have q21 := @Finite.of_fintype (Fin B) (Fin.fintype B)
   have q22 := @Finite.of_fintype (Fin b) (Fin.fintype b)
   let q23 := tally fun (i : Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
   let q24 := tally fun (i : Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0)
   let q25 := q23 + q24
   let q26 := 0 + q25
   let q27 := q26 + 0
   let q28 := tally fun (i : Fin B) => q27
   let q29 := q23 + q23
   let q30 := 0 + q29
   let q31 := q30 + 0
   let q32 := tally fun (i : Fin B) => q31
   let q33 := q28 + q32
   let q34 := q33 + 0
   have q35 := @Finite.of_fintype (Fin t) (Fin.fintype t)
   have q36 := @Finite.of_fintype (Fin m) (Fin.fintype m)
   let q37 := tally fun (i : Fin m) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
   let q38 := (tally fun (i : Fin m) => OfNat.ofNat (nat_lit 0)) + q37
   let q39 := q37 + q38
   let q40 := q39 + 0
   let q41 := tally fun (i : Fin t) => q40
   let q42 := q34 + q41
   let q43 := q20 + q42
   let q44 := q6 + q43
   let q46 := t ^ 128
   let q47 := Oom.L q46
   let q48 := Oom.dot (Int.ofNat 1) q47 Oom.dotZ
   let q49 := Oom.dot (Int.negSucc 1023) Oom.dotU q48
   let q51 := Oom.dot (Int.negSucc 0) q47 Oom.dotZ
   let q52 := Oom.dot (Int.negSucc 0) Oom.dotU q51
   let q53 := Oom.dot (Int.negSucc 128249343) Oom.dotU (Oom.dot (Int.negSucc 126) q47 Oom.dotZ)
   have q56 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1025)
   have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.negSucc 0) (Int.negSucc 1023) (Int.negSucc 0) rfl
   have q60 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 127) (Int.ofNat 128379392)
   have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q47 (Int.negSucc 126) (Int.ofNat 1) rfl
   have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.negSucc 128249343) (Int.negSucc 1023) (Int.negSucc 0) rfl
   have q66 := fun (q45 : Oom.Miss false q49 → False) (q50 : Oom.Miss false q52 → Oom.Miss true q53 → False) => have q64 := (fun (q55 : Oom.Holds false q49) => have q59 := (Oom.fuse_pos _ _ _ _ _ _ q58 rfl rfl rfl false _
     (Oom.miss_neg false (Int.negSucc 0) rfl) q55 :); have q63 := (Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55 :); (q50 q59 q63 :) :);
     (Oom.pivot _ _ (fun (q54 : Oom.Miss false q49) => q45 q54) q64 :)
   let q68 := Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L t) Oom.dotZ)
   have q73 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 1)
   have q74 := Oom.fuse_left _ _ _ _ _ _ q73 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.L t) (Int.negSucc 127) (Int.ofNat 1) rfl
   have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 1023) rfl
   have q80 := fun (q67 : Oom.Miss false q68 → False) (q69 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 127) (Oom.L t) q48)) → False) (q70 : Oom.Miss false q49) => have q78 := (fun (q72 : Oom.Holds false q68) =>
     have q77 := (Oom.fuse_pos _ _ _ _ _ _ q76 rfl rfl rfl false _ q70 q72 :); (q69 q77 :) :); (Oom.pivot _ _ (fun (q71 : Oom.Miss false q68) => q67 q71) q78 :)
   have q83 := fun (q81 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L t) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ ht (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ _ _ _ rfl) q81)
   have q84 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q85 := Oom.fuse_left _ _ _ _ _ _ q84 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 (Oom.L t) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 8) rfl
   have q88 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 8) (Int.negSucc 7) (Int.ofNat 0) rfl
   have q91 := Oom.fuse_pos _ _ _ _ _ _ q90 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 256 rfl 8 (@Eq.refl Bool true)))
   have q92 := Oom.fuse_neg _ _ _ _ _ _ q87 rfl rfl rfl false false q91
   have q95 := fun (q93 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 127) (Oom.L t) q48))) => Oom.Laws.L_powRow_lo _ _ _ rfl _ rfl rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q47 _ _ q48 rfl) q93)
   have q96 := Oom.combine _ _ _ q80 (Oom.FM.Forward.lift1 _ _ q83 q92) q95
   let q98 := Oom.dot (Int.ofNat 1) (Oom.L b) q51
   let q99 := Oom.dot (Int.negSucc 45) Oom.dotU q98
   let q101 := Oom.dot (Int.negSucc 0) (Oom.L b) q48
   have q107 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 46)
   have q108 := Oom.fuse_cancel _ _ _ _ _ _ q107 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 0) (Int.negSucc 45) (Int.negSucc 0) rfl
   have q113 := fun (q97 : Oom.Miss false q52 → Oom.Miss true q99 → Oom.Miss true q53 → False) (q100 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q101) → False) (q102 : Oom.Miss false q52) (q103 : Oom.Miss true q53) => have q105 := (fun
     (q104 : Oom.Miss true q99) => q97 q102 q104 q103 :); have q112 := (fun (q106 : Oom.Holds true q99) => have q111 := (Oom.fuse_pos _ _ _ _ _ _ q110 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q106 :); (q100 q111 :) :);
     (Oom.pivot _ _ q105 q112 :)
   let q115 := Oom.dot (Int.ofNat 0) Oom.dotU q98
   let q117 := Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ
   let q118 := Oom.dot (Int.negSucc 0) Oom.dotU q117
   let q119 := Oom.dot (Int.negSucc 1001946) Oom.dotU q101
   let q120 := Oom.dot (Int.negSucc 127) (Oom.L b) q48
   let q121 := Oom.dot (Int.negSucc 128249343) Oom.dotU q120
   have q127 := Oom.fuse_right _ _ _ _ _ _ q88 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q131 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1001947)
   have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.negSucc 1001946) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q136 := Oom.fuse_both _ _ _ _ _ _ q73 q47 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 126) rfl
   have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 (Oom.L b) (Int.negSucc 127) (Int.ofNat 1) rfl
   have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.negSucc 128249343) (Int.ofNat 0) (Int.negSucc 128249343) (@Eq.refl ℤ (Int.negSucc 128249343))
   have q142 := fun (q114 : Oom.Miss false q115 → False) (q116 : Oom.Miss false q52 → Oom.Miss true q99 → Oom.Miss false q118 → Oom.Miss true q119 → Oom.Miss true q121 → False) (q122 : Oom.Miss false q52) (q123 : Oom.Miss true q99)
     (q124 : Oom.Miss true q53) => have q140 := (fun (q126 : Oom.Holds false q115) => have q130 := (Oom.fuse_pos _ _ _ _ _ _ q129 rfl rfl rfl false _ q122 q126 :); have q135 := (Oom.fuse_pos _ _ _ _ _ _ q134 rfl rfl rfl true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q126 :); have q139 := (Oom.fuse_pos _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q124 q126 :); (q116 q122 q123 q130 q135 q139 :) :);
     (Oom.pivot _ _ (fun (q125 : Oom.Miss false q115) => q114 q125) q140 :)
   have q145 := fun (q143 : Oom.Miss false q115) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ hb)) (@Oom.Order.restore _ _ _ q98 (@Oom.Order.step _ _ q47 _ _ q51 rfl) q143)
   let q147 := Oom.dot (Int.negSucc 1001993) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L m) q51)
   let q148 := Oom.dot (Int.negSucc 2003940) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L m) q117)
   let q150 := Oom.dot (Int.negSucc 0) (Oom.L m) Oom.dotZ
   let q151 := Oom.dot (Int.negSucc 0) Oom.dotU q150
   have q158 := Oom.fuse_right _ _ _ _ _ _ q84 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q159 := Oom.fuse_left _ _ _ _ _ _ q158 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.negSucc 2003940) (Int.negSucc 1001993) (Int.negSucc 1001946) (@Eq.refl ℤ (Int.negSucc 1001946))
   have q165 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2003950)
   have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.negSucc 1001955) (Int.negSucc 1001993) (Int.negSucc 0) rfl
   have q171 := Oom.fuse_cancel _ _ _ _ _ _ q127 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.negSucc 0) (Int.negSucc 1001993) (Int.negSucc 1001994) rfl
   have q175 := fun (q146 : Oom.Miss false q52 → Oom.Miss true q99 → Oom.Miss true q147 → Oom.Miss false q118 → Oom.Miss true q148 → Oom.Miss true q119 → Oom.Miss true q121 → False) (q149 : Oom.Miss false q151 → Oom.Miss true (Oom.dot
     (Int.negSucc 1001955) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L m) q48)) → Oom.Miss false q118 → Oom.Miss true q119 → False) (q152 : Oom.Miss false q52) (q153 : Oom.Miss true q99) (q154 : Oom.Miss false q118) (q155 : Oom.Miss true q119)
     (q156 : Oom.Miss true q121) => have q163 := (fun (q157 : Oom.Miss true q147) => have q162 := (Oom.fuse_neg _ _ _ _ _ _ q161 rfl rfl rfl true _ q155 q157 :); (q146 q152 q153 q157 q154 q162 q155 q156 :) :);
     have q170 := (Oom.weaken true false (Int.negSucc 1001994) (Int.negSucc 0) q51 rfl q152 :); have q174 := (fun (q164 : Oom.Holds true q147) => have q169 := (Oom.fuse_pos _ _ _ _ _ _ q168 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q164 :); have q173 := (Oom.fuse_pos _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q170 q164 :); (q149 q173 q169 q154 q155 :) :); (Oom.pivot _ _ q163 q174 :)
   let q178 := Oom.dot (Int.negSucc 128249215) Oom.dotU (Oom.dot (Int.ofNat 128) (Oom.L m) q120)
   have q190 := Oom.fuse_left _ _ _ _ _ _ q88 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q191 := Oom.fuse_cancel _ _ _ _ _ _ q190 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.negSucc 1001993) (Int.negSucc 0) (Int.negSucc 1001994) rfl
   have q194 := Oom.fuse_left _ _ _ _ _ _ q74 (Oom.L b) (Int.negSucc 127) (Int.negSucc 127) rfl
   have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 (Oom.L m) (Int.ofNat 128) (Int.negSucc 0) rfl
   have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.negSucc 128249215) (Int.negSucc 0) (Int.negSucc 128249343) rfl
   have q199 := fun (q176 : Oom.Miss false q52 → Oom.Miss true q99 → Oom.Miss true q147 → Oom.Miss false q151 → Oom.Miss false q118 → Oom.Miss true q148 → Oom.Miss true q119 → False)
     (q177 : Oom.Miss false q52 → Oom.Miss true q99 → Oom.Miss true q147 → Oom.Miss false q118 → Oom.Miss true q178 → Oom.Miss true q121 → False) (q179 : Oom.Miss false q52) (q180 : Oom.Miss true q99) (q181 : Oom.Miss true q147)
     (q182 : Oom.Miss false q118) (q183 : Oom.Miss true q148) (q184 : Oom.Miss true q119) (q185 : Oom.Miss true q121) => have q187 := (fun (q186 : Oom.Miss false q151) => q176 q179 q180 q181 q186 q182 q183 q184 :);
     have q189 := (Oom.weaken true false (Int.negSucc 1001994) (Int.negSucc 0) q51 rfl q179 :); have q198 := (fun (q188 : Oom.Holds false q151) => have q193 := (Oom.fuse_pos _ _ _ _ _ _ q192 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q189 q188 :); have q197 := (Oom.fuse_pos _ _ _ _ _ _ q196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q185 q188 :); (q177 q179 q180 q193 q182 q197 q185 :) :);
     (Oom.pivot _ _ q187 q198 :)
   let q201 := Oom.L (t * m)
   let q202 := Oom.dot (Int.negSucc 1001992) Oom.dotU (Oom.dot (Int.ofNat 1) q201 q51)
   let q203 := Oom.dot (Int.ofNat 1) q201 q117
   let q204 := Oom.dot (Int.negSucc 1001946) Oom.dotU q203
   let q206 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q201 Oom.dotZ)
   let q207 := Oom.dot (Int.ofNat 1) (Oom.L m) Oom.dotZ
   let q208 := Oom.dot (Int.negSucc 0) q201 q207
   let q209 := Oom.dot (Int.negSucc 1001993) Oom.dotU q208
   let q210 := Oom.dot (Int.negSucc 0) q201 q48
   have q219 := Oom.fuse_left _ _ _ _ _ _ q84 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q220 := Oom.fuse_right _ _ _ _ _ _ q219 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.negSucc 1001992) (Int.negSucc 1001946) (Int.negSucc 45) rfl
   have q226 := Oom.fuse_right _ _ _ _ _ _ q88 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 q201 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.negSucc 0) (Int.negSucc 1001946) (Int.negSucc 1001947) rfl
   have q231 := Oom.fuse_left _ _ _ _ _ _ q226 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 q201 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.negSucc 1001993) (Int.negSucc 1001946) (Int.negSucc 2003940) (@Eq.refl ℤ (Int.negSucc 2003940))
   have q235 := Oom.fuse_left _ _ _ _ _ _ q88 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q236 := Oom.fuse_right _ _ _ _ _ _ q235 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q237 := Oom.fuse_cancel _ _ _ _ _ _ q236 q201 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.negSucc 1001947) (Int.negSucc 1001946) (Int.negSucc 2003894) (@Eq.refl ℤ (Int.negSucc 2003894))
   have q242 := fun (q200 : Oom.Miss false q52 → Oom.Miss true q202 → Oom.Miss true q147 → Oom.Miss false q151 → Oom.Miss false q118 → Oom.Miss true q204 → False)
     (q205 : Oom.Miss false q206 → Oom.Miss true q209 → Oom.Miss false q151 → Oom.Miss true (Oom.dot (Int.negSucc 1001947) Oom.dotU q210) → Oom.Miss false q118 → Oom.Miss true q119 → False) (q211 : Oom.Miss false q52)
     (q212 : Oom.Miss true q99) (q213 : Oom.Miss true q147) (q214 : Oom.Miss false q151) (q215 : Oom.Miss false q118) (q216 : Oom.Miss true q148) (q217 : Oom.Miss true q119) => have q224 := (fun (q218 : Oom.Miss true q204) =>
     have q223 := (Oom.fuse_neg _ _ _ _ _ _ q222 rfl rfl rfl true _ q212 q218 :); (q200 q211 q223 q213 q214 q215 q218 :) :); have q229 := (Oom.weaken true false (Int.negSucc 1001947) (Int.negSucc 0) q117 rfl q215 :);
     have q239 := (Oom.weaken true true (Int.negSucc 2003894) (Int.negSucc 1001946) q101 rfl q217 :); have q241 := (fun (q225 : Oom.Holds true q204) => have q230 := (Oom.fuse_pos _ _ _ _ _ _ q228 rfl rfl rfl false _ q229 q225 :);
     have q234 := (Oom.fuse_pos _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q216 q225 :); have q240 := (Oom.fuse_pos _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q239 q225 :); (q205 q230 q234 q214 q240 q215 q217 :) :); (Oom.pivot _ _ q224 q241 :)
   let q244 := Oom.dot (Int.negSucc 1001946) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L B) Oom.dotZ)
   have q255 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1001948)
   have q256 := Oom.fuse_cancel _ _ _ _ _ _ q255 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.negSucc 0) (Int.negSucc 1001946) (Int.negSucc 0) rfl
   have q259 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q260 := Oom.fuse_left _ _ _ _ _ _ q259 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.negSucc 1001946) (Int.negSucc 1001946) rfl
   have q265 := fun (q243 : Oom.Miss false q52 → Oom.Miss true q244 → Oom.Miss true q202 → Oom.Miss true q147 → Oom.Miss false q151 → False) (q245 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L B) Oom.dotZ)) → Oom.Miss false q118 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L B) q203)) → False) (q246 : Oom.Miss false q52) (q247 : Oom.Miss true q202) (q248 : Oom.Miss true q147)
     (q249 : Oom.Miss false q151) (q250 : Oom.Miss false q118) (q251 : Oom.Miss true q204) => have q253 := (fun (q252 : Oom.Miss true q244) => q243 q246 q252 q247 q248 q249 :); have q264 := (fun (q254 : Oom.Holds true q244) =>
     have q258 := (Oom.fuse_pos _ _ _ _ _ _ q257 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q254 :); have q263 := (Oom.fuse_pos _ _ _ _ _ _ q262 rfl rfl rfl false _ q251 q254 :); (q245 q258 q250 q263 :) :);
     (Oom.pivot _ _ q253 q264 :)
   let q267 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) q51)
   let q269 := Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ
   let q270 := Oom.dot (Int.negSucc 0) Oom.dotU q269
   let q271 := Oom.dot (Int.ofNat 1) (Oom.L B) q48
   let q272 := Oom.dot (Int.negSucc 0) (Oom.L n) q271
   let q273 := Oom.dot (Int.negSucc 1001946) Oom.dotU q272
   let q274 := Oom.dot (Int.negSucc 0) (Oom.L n) q207
   have q282 := Oom.fuse_cancel _ _ _ _ _ _ q127 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q285 := Oom.fuse_cancel _ _ _ _ _ _ q88 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q286 := Oom.fuse_left _ _ _ _ _ _ q285 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q287 := Oom.fuse_cancel _ _ _ _ _ _ q286 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.negSucc 1001946) (Int.ofNat 0) (Int.negSucc 1001946) rfl
   have q290 := Oom.fuse_left _ _ _ _ _ _ q127 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.negSucc 1001992) (Int.ofNat 0) (Int.negSucc 1001992) (@Eq.refl ℤ (Int.negSucc 1001992))
   have q294 := Oom.fuse_left _ _ _ _ _ _ q127 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.negSucc 1001993) (Int.ofNat 0) (Int.negSucc 1001993) (@Eq.refl ℤ (Int.negSucc 1001993))
   have q300 := fun (q266 : Oom.Miss false q267 → False) (q268 : Oom.Miss false q270 → Oom.Miss true q273 → Oom.Miss true (Oom.dot (Int.negSucc 1001992) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) (Oom.dot
     (Int.ofNat 1) q201 Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.negSucc 1001993) Oom.dotU q274) → Oom.Miss false q151 → False) (q275 : Oom.Miss false q52) (q276 : Oom.Miss true q244) (q277 : Oom.Miss true q202) (q278 : Oom.Miss true q147)
     (q279 : Oom.Miss false q151) => have q298 := (fun (q281 : Oom.Holds false q267) => have q284 := (Oom.fuse_pos _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q275 q281 :);
     have q289 := (Oom.fuse_pos _ _ _ _ _ _ q288 rfl rfl rfl true _ q276 q281 :); have q293 := (Oom.fuse_pos _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q277 q281 :);
     have q297 := (Oom.fuse_pos _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q278 q281 :); (q268 q284 q289 q293 q297 q279 :) :);
     (Oom.pivot _ _ (fun (q280 : Oom.Miss false q267) => q266 q280) q298 :)
   have q303 := fun (q301 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) q117))) => Oom.Laws.L_leRow _ _ bn (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ q117 rfl) q301)
   have q304 := Oom.fuse_cancel _ _ _ _ _ _ q159 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q306 := Oom.fuse_cancel _ _ _ _ _ _ q285 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q308 := Oom.fuse_pos _ _ _ _ _ _ q307 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q145)
   have q309 := Oom.fuse_neg _ _ _ _ _ _ q305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q308
   let q311 := Oom.dot (Int.ofNat 1) (Oom.L t) q274
   let q312 := Oom.dot (Int.negSucc 1001992) Oom.dotU q311
   let q314 := Oom.dot (Int.ofNat 1) q201 q150
   have q323 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q324 := Oom.fuse_left _ _ _ _ _ _ q323 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q325 := Oom.fuse_right _ _ _ _ _ _ q324 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 (Oom.L t) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.ofNat 0) (Int.negSucc 1001992) (Int.negSucc 1001992) rfl
   have q329 := Oom.fuse_right _ _ _ _ _ _ q88 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q330 := Oom.fuse_right _ _ _ _ _ _ q329 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 (Oom.L t) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.negSucc 0) (Int.negSucc 1001992) (Int.negSucc 1001993) rfl
   have q335 := fun (q310 : Oom.Miss false q270 → Oom.Miss true q312 → Oom.Miss true q273 → False) (q313 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L t) q314)) → Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L t) Oom.dotZ)) → Oom.Miss false q151 → False) (q315 : Oom.Miss false q270) (q316 : Oom.Miss true q273) (q317 : Oom.Miss true (Oom.dot (Int.negSucc 1001992) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L n) (Oom.dot (Int.ofNat 1) q201 Oom.dotZ)))) (q318 : Oom.Miss true (Oom.dot (Int.negSucc 1001993) Oom.dotU q274)) (q319 : Oom.Miss false q151) => have q321 := (fun (q320 : Oom.Miss true q312) =>
     q310 q315 q320 q316 :); have q334 := (fun (q322 : Oom.Holds true q312) => have q328 := (Oom.fuse_pos _ _ _ _ _ _ q327 rfl rfl rfl false _ q317 q322 :); have q333 := (Oom.fuse_pos _ _ _ _ _ _ q332 rfl rfl rfl false _ q318 q322 :);
     (q313 q328 q333 q319 :) :); (Oom.pivot _ _ q321 q334 :)
   let q337 := Oom.L (Nat.clog 2 t)
   let q338 := Oom.dot (Int.ofNat 1) q337 Oom.dotZ
   let q339 := Oom.dot (Int.negSucc 2) Oom.dotU q338
   let q341 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q337 Oom.dotZ)
   let q342 := Oom.dot (Int.negSucc 1001995) Oom.dotU (Oom.dot (Int.negSucc 0) q337 q269)
   have q348 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
   have q349 := Oom.fuse_cancel _ _ _ _ _ _ q348 q337 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q353 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q354 := Oom.fuse_cancel _ _ _ _ _ _ q353 q337 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.negSucc 1001995) (Int.negSucc 2) (Int.negSucc 1001998) rfl
   have q359 := fun (q336 : Oom.Miss false q339 → False) (q340 : Oom.Miss false q270 → Oom.Miss false q341 → Oom.Miss true q342 → Oom.Miss true q312 → Oom.Miss true q273 → False) (q343 : Oom.Miss false q270) (q344 : Oom.Miss true q312)
     (q345 : Oom.Miss true q273) => have q352 := (Oom.weaken true false (Int.negSucc 1001998) (Int.negSucc 0) q269 rfl q343 :); have q357 := (fun (q347 : Oom.Holds false q339) => have q351 := (Oom.fuse_pos _ _ _ _ _ _ q350
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q347 :); have q356 := (Oom.fuse_pos _ _ _ _ _ _ q355 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q352 q347 :); (q340 q343 q351 q356 q344 q345 :) :); (Oom.pivot _ _ (fun (q346 : Oom.Miss false q339) => q336 q346) q357 :)
   have q362 := fun (q360 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q337 (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 256)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ ht) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q337 _ _ rfl) q360)
   have q364 := Oom.C.num _ _ (@Eq.refl ℕ 256) 8 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q366 := fun (q363 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 256)) (Oom.dot (Int.negSucc 0) (Oom.L 8) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ q364))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q363)
   have q367 := Oom.fuse_left _ _ _ _ _ _ q84 (Oom.L 8) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q368 := Oom.fuse_cancel _ _ _ _ _ _ q367 (Oom.L (Nat.clog 2 256)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 3) rfl
   have q370 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L 8) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 0) rfl
   have q372 := Oom.fuse_pos _ _ _ _ _ _ q371 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 8 rfl 3 (@Eq.refl Bool true)))
   have q373 := Oom.fuse_neg _ _ _ _ _ _ q369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q372
   have q374 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q366 q373)
   have q375 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L (Nat.clog 2 256)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 0) rfl
   have q377 := Oom.fuse_pos _ _ _ _ _ _ q376 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q374
   have q378 := Oom.fuse_left _ _ _ _ _ _ q84 (Oom.L (Nat.clog 2 256)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q379 := Oom.fuse_cancel _ _ _ _ _ _ q378 q337 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q380 := Oom.fuse_both _ _ _ _ _ _ q379 Oom.dotU (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q381 := Oom.fuse_neg _ _ _ _ _ _ q380 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q377
   let q383 := Oom.dot (Int.negSucc 1001952) Oom.dotU q272
   let q384 := Oom.L (Nat.clog 2 q46)
   let q385 := Oom.dot (Int.negSucc 0) q337 q272
   let q386 := Oom.dot (Int.negSucc 1001953) Oom.dotU (Oom.dot (Int.ofNat 1) q384 q385)
   have q397 := Oom.fuse_right _ _ _ _ _ _ q88 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q398 := Oom.fuse_right _ _ _ _ _ _ q397 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q399 := Oom.fuse_right _ _ _ _ _ _ q398 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q400 := Oom.fuse_cancel _ _ _ _ _ _ q399 q337 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q401 := Oom.fuse_cancel _ _ _ _ _ _ q400 q384 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q402 := Oom.fuse_both _ _ _ _ _ _ q401 Oom.dotU (Int.ofNat 7) (Int.negSucc 1001953) (Int.negSucc 1001946) rfl
   have q405 := fun (q382 : Oom.Miss false q270 → Oom.Miss false q341 → Oom.Miss true q342 → Oom.Miss true q312 → Oom.Miss true q383 → Oom.Miss true q386 → False) (q387 : Oom.Miss false (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
     (Int.negSucc 0) q384 q338)) → False) (q388 : Oom.Miss false q270) (q389 : Oom.Miss false q341) (q390 : Oom.Miss true q342) (q391 : Oom.Miss true q312) (q392 : Oom.Miss true q273) => have q394 := (Oom.weaken true true
     (Int.negSucc 1001952) (Int.negSucc 1001946) q272 rfl q392 :); have q395 := (fun (q393 : Oom.Miss true q386) => q382 q388 q389 q390 q391 q394 q393 :); have q404 := (fun (q396 : Oom.Holds true q386) =>
     have q403 := (Oom.fuse_pos _ _ _ _ _ _ q402 rfl rfl rfl false _ q392 q396 :); (q387 q403 :) :); (Oom.pivot _ _ q395 q404 :)
   let q407 := Oom.L (Nat.clog 2 b)
   let q408 := Oom.dot (Int.negSucc 1001953) Oom.dotU (Oom.dot (Int.ofNat 1) q407 q385)
   have q419 := Oom.fuse_right _ _ _ _ _ _ q399 q337 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q420 := Oom.fuse_left _ _ _ _ _ _ q419 q384 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q421 := Oom.fuse_cancel _ _ _ _ _ _ q420 q407 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q422 := Oom.fuse_both _ _ _ _ _ _ q421 Oom.dotU (Int.ofNat 0) (Int.negSucc 1001953) (Int.negSucc 1001953) (@Eq.refl ℤ (Int.negSucc 1001953))
   have q425 := fun (q406 : Oom.Miss false q270 → Oom.Miss false q341 → Oom.Miss true q342 → Oom.Miss true q312 → Oom.Miss true q383 → Oom.Miss true q408 → False) (q409 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q407 (Oom.dot (Int.ofNat 1) q384 Oom.dotZ))) → False) (q410 : Oom.Miss false q270) (q411 : Oom.Miss false q341) (q412 : Oom.Miss true q342) (q413 : Oom.Miss true q312) (q414 : Oom.Miss true q383)
     (q415 : Oom.Miss true q386) => have q417 := (fun (q416 : Oom.Miss true q408) => q406 q410 q411 q412 q413 q414 q416 :); have q424 := (fun (q418 : Oom.Holds true q408) =>
     have q423 := (Oom.fuse_pos _ _ _ _ _ _ q422 rfl rfl rfl false _ q415 q418 :); (q409 q423 :) :); (Oom.pivot _ _ q417 q424 :)
   let q427 := Oom.L (Nat.clog 2 n)
   let q428 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q427 (Oom.dot (Int.negSucc 0) q337 Oom.dotZ))
   let q430 := Oom.dot (Int.ofNat 1) q337 q311
   let q431 := Oom.dot (Int.ofNat 1) q407 q272
   have q440 := Oom.fuse_right _ _ _ _ _ _ q88 q337 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q441 := Oom.fuse_cancel _ _ _ _ _ _ q440 q427 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q444 := Oom.fuse_right _ _ _ _ _ _ q353 q337 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q445 := Oom.fuse_cancel _ _ _ _ _ _ q444 q427 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q446 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.negSucc 1001995) (Int.ofNat 0) (Int.negSucc 1001995) (@Eq.refl ℤ (Int.negSucc 1001995))
   have q448 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L m) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q449 := Oom.fuse_left _ _ _ _ _ _ q448 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q450 := Oom.fuse_left _ _ _ _ _ _ q449 (Oom.L t) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q451 := Oom.fuse_cancel _ _ _ _ _ _ q450 q337 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q427 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.negSucc 1001992) (Int.ofNat 0) (Int.negSucc 1001992) rfl
   have q455 := Oom.fuse_left _ _ _ _ _ _ q235 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q456 := Oom.fuse_left _ _ _ _ _ _ q455 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q457 := Oom.fuse_right _ _ _ _ _ _ q456 q337 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q458 := Oom.fuse_left _ _ _ _ _ _ q457 q407 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q459 := Oom.fuse_cancel _ _ _ _ _ _ q458 q427 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q460 := Oom.fuse_both _ _ _ _ _ _ q459 Oom.dotU (Int.negSucc 1001953) (Int.ofNat 0) (Int.negSucc 1001953) rfl
   have q464 := fun (q426 : Oom.Miss false q428 → False) (q429 : Oom.Miss false q270 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q427 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 1001995) Oom.dotU
     (Oom.dot (Int.negSucc 0) q427 q269)) → Oom.Miss true (Oom.dot (Int.negSucc 1001992) Oom.dotU (Oom.dot (Int.negSucc 0) q427 q430)) → Oom.Miss true q383 → Oom.Miss true (Oom.dot (Int.negSucc 1001953) Oom.dotU (Oom.dot
     (Int.negSucc 0) q427 q431)) → False) (q432 : Oom.Miss false q270) (q433 : Oom.Miss false q341) (q434 : Oom.Miss true q342) (q435 : Oom.Miss true q312) (q436 : Oom.Miss true q383) (q437 : Oom.Miss true q408) => have q462 := (fun
     (q439 : Oom.Holds false q428) => have q443 := (Oom.fuse_pos _ _ _ _ _ _ q442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q433 q439 :); have q447 := (Oom.fuse_pos _ _ _ _ _ _ q446 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q434 q439 :); have q454 := (Oom.fuse_pos _ _ _ _ _ _ q453 rfl rfl rfl true _ q435 q439 :); have q461 := (Oom.fuse_pos _ _ _ _ _ _ q460 rfl rfl rfl true _ q437 q439 :);
     (q429 q432 q443 q447 q454 q436 q461 :) :); (Oom.pivot _ _ (fun (q438 : Oom.Miss false q428) => q426 q438) q462 :)
   have q467 := fun (q465 : Oom.Miss false q428) => Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ tn) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q337 q427 _ _ rfl) q465)
   let q469 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L w) (Oom.dot (Int.negSucc 0) q427 Oom.dotZ))
   let q471 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L w) Oom.dotZ)
   let q472 := Oom.dot (Int.negSucc 0) (Oom.L w) q269
   let q473 := Oom.dot (Int.negSucc 0) (Oom.L w) q430
   let q474 := Oom.dot (Int.negSucc 0) (Oom.L w) (Oom.dot (Int.ofNat 1) q427 q272)
   let q475 := Oom.dot (Int.negSucc 0) (Oom.L w) q431
   have q484 := Oom.fuse_right _ _ _ _ _ _ q88 q427 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q485 := Oom.fuse_cancel _ _ _ _ _ _ q484 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q488 := Oom.fuse_right _ _ _ _ _ _ q353 q427 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q489 := Oom.fuse_cancel _ _ _ _ _ _ q488 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.negSucc 1001995) (Int.ofNat 0) (Int.negSucc 1001995) (@Eq.refl ℤ (Int.negSucc 1001995))
   have q492 := Oom.fuse_left _ _ _ _ _ _ q450 q337 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q493 := Oom.fuse_right _ _ _ _ _ _ q492 q427 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q494 := Oom.fuse_cancel _ _ _ _ _ _ q493 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.negSucc 1001992) (Int.ofNat 0) (Int.negSucc 1001992) (@Eq.refl ℤ (Int.negSucc 1001992))
   have q497 := Oom.fuse_cancel _ _ _ _ _ _ q456 q427 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q498 := Oom.fuse_cancel _ _ _ _ _ _ q497 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q499 := Oom.fuse_both _ _ _ _ _ _ q498 Oom.dotU (Int.negSucc 1001952) (Int.ofNat 0) (Int.negSucc 1001952) (@Eq.refl ℤ (Int.negSucc 1001952))
   have q501 := Oom.fuse_left _ _ _ _ _ _ q456 q407 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q502 := Oom.fuse_right _ _ _ _ _ _ q501 q427 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q503 := Oom.fuse_cancel _ _ _ _ _ _ q502 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q504 := Oom.fuse_both _ _ _ _ _ _ q503 Oom.dotU (Int.negSucc 1001953) (Int.ofNat 0) (Int.negSucc 1001953) (@Eq.refl ℤ (Int.negSucc 1001953))
   have q508 := fun (q468 : Oom.Miss false q469 → False) (q470 : Oom.Miss false q270 → Oom.Miss false q471 → Oom.Miss true (Oom.dot (Int.negSucc 1001995) Oom.dotU q472) → Oom.Miss true (Oom.dot
     (Int.negSucc 1001992) Oom.dotU q473) → Oom.Miss true (Oom.dot (Int.negSucc 1001952) Oom.dotU q474) → Oom.Miss true (Oom.dot (Int.negSucc 1001953) Oom.dotU q475) → False) (q476 : Oom.Miss false q270) (q477 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q427 Oom.dotZ))) (q478 : Oom.Miss true (Oom.dot (Int.negSucc 1001995) Oom.dotU (Oom.dot (Int.negSucc 0) q427 q269))) (q479 : Oom.Miss true (Oom.dot (Int.negSucc 1001992) Oom.dotU
     (Oom.dot (Int.negSucc 0) q427 q430))) (q480 : Oom.Miss true q383) (q481 : Oom.Miss true (Oom.dot (Int.negSucc 1001953) Oom.dotU (Oom.dot (Int.negSucc 0) q427 q431))) => have q506 := (fun (q483 : Oom.Holds false q469) =>
     have q487 := (Oom.fuse_pos _ _ _ _ _ _ q486 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q477 q483 :); have q491 := (Oom.fuse_pos _ _ _ _ _ _ q490 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q478 q483 :); have q496 := (Oom.fuse_pos _ _ _ _ _ _ q495 rfl rfl rfl true _ q479 q483 :); have q500 := (Oom.fuse_pos _ _ _ _ _ _ q499 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q480 q483 :); have q505 := (Oom.fuse_pos _ _ _ _ _ _ q504 rfl rfl rfl true _ q481 q483 :); (q470 q476 q487 q491 q496 q500 q505 :) :); (Oom.pivot _ _ (fun (q482 : Oom.Miss false q469) => q468 q482) q506 :)
   have q511 := fun (q509 : Oom.Miss false q469) => Oom.Laws.L_leRow _ _ hw (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q427 _ _ _ rfl) q509)
   let q514 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1002000)) q269
   have q524 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999)
   have q525 := Oom.fuse_cancel _ _ _ _ _ _ q524 (Oom.L (2 ^ shield 1002000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q526 := Oom.fuse_both _ _ _ _ _ _ q525 Oom.dotU (Int.ofNat 1001001) (Int.negSucc 1001999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 998))
   have q528 := Oom.fuse_left _ _ _ _ _ _ q353 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q529 := Oom.fuse_cancel _ _ _ _ _ _ q528 (Oom.L (2 ^ shield 1002000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.ofNat 4) (Int.negSucc 1001999) (Int.negSucc 1001995) (@Eq.refl ℤ (Int.negSucc 1001995))
   have q532 := Oom.fuse_left _ _ _ _ _ _ q492 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 (Oom.L (2 ^ shield 1002000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.ofNat 7) (Int.negSucc 1001999) (Int.negSucc 1001992) (@Eq.refl ℤ (Int.negSucc 1001992))
   have q536 := Oom.fuse_left _ _ _ _ _ _ q456 q427 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q537 := Oom.fuse_left _ _ _ _ _ _ q536 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q538 := Oom.fuse_cancel _ _ _ _ _ _ q537 (Oom.L (2 ^ shield 1002000)) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.ofNat 47) (Int.negSucc 1001999) (Int.negSucc 1001952) (@Eq.refl ℤ (Int.negSucc 1001952))
   have q541 := Oom.fuse_left _ _ _ _ _ _ q501 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q542 := Oom.fuse_cancel _ _ _ _ _ _ q541 (Oom.L (2 ^ shield 1002000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 46) (Int.negSucc 1001999) (Int.negSucc 1001953) (@Eq.refl ℤ (Int.negSucc 1001953))
   have q546 := Oom.fuse_cancel _ _ _ _ _ _ q353 (Oom.L (2 ^ shield 1002000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q547 := Oom.fuse_both _ _ _ _ _ _ q546 Oom.dotU (Int.negSucc 0) (Int.negSucc 1001999) (Int.negSucc 1002000) (@Eq.refl ℤ (Int.negSucc 1002000))
   have q550 := fun (q512 : Oom.Miss false (Oom.dot (Int.negSucc 1001999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1002000)) Oom.dotZ)) → False) (q513 : Oom.Miss true (Oom.dot (Int.ofNat 1001001) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L (2 ^ shield 1002000)) Oom.dotZ)) → Oom.Miss false q270 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q514) → Oom.Miss false q471 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 1002000)) q472)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1002000)) q473)) → Oom.Miss true (Oom.dot (Int.ofNat 47) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ shield 1002000)) q474)) → Oom.Miss true (Oom.dot (Int.ofNat 46) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1002000)) q475)) → False) (q515 : Oom.Miss false q270) (q516 : Oom.Miss false q471) (q517 : Oom.Miss true
     (Oom.dot (Int.negSucc 1001995) Oom.dotU q472)) (q518 : Oom.Miss true (Oom.dot (Int.negSucc 1001992) Oom.dotU q473)) (q519 : Oom.Miss true (Oom.dot (Int.negSucc 1001952) Oom.dotU q474)) (q520 : Oom.Miss true (Oom.dot
     (Int.negSucc 1001953) Oom.dotU q475)) => have q522 := (fun (q521 : Oom.Miss false (Oom.dot (Int.negSucc 1001999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1002000)) Oom.dotZ))) => q512 q521 :);
     have q545 := (Oom.weaken false false (Int.negSucc 1002000) (Int.negSucc 0) q269 rfl q515 :); have q549 := (fun (q523 : Oom.Holds false (Oom.dot (Int.negSucc 1001999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (2 ^ shield 1002000)) Oom.dotZ))) => have q527 := (Oom.fuse_pos _ _ _ _ _ _ q526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q523 :);
     have q531 := (Oom.fuse_pos _ _ _ _ _ _ q530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q517 q523 :); have q535 := (Oom.fuse_pos _ _ _ _ _ _ q534 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q518 q523 :); have q540 := (Oom.fuse_pos _ _ _ _ _ _ q539 rfl rfl rfl true _ q519 q523 :); have q544 := (Oom.fuse_pos _ _ _ _ _ _ q543 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q520 q523 :); have q548 := (Oom.fuse_pos _ _ _ _ _ _ q547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q545 q523 :); (q513 q527 q515 q548 q516 q531 q535 q540 q544 :) :);
     (Oom.pivot _ _ q522 q549 :)
   have q551 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 1002000))
   have q552 := And.right (Oom.Laws.V_num _ _ (shield_eq 1002000))
   have q553 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 1001999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1002000)) Oom.dotZ)) q552
   have q554 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.V (shield 1002000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.ofNat 1002000) (Int.negSucc 1001999) (Int.ofNat 0) rfl
   have q556 := Oom.fuse_pos _ _ _ _ _ _ q555 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q553
   have q557 := Oom.fuse_left _ _ _ _ _ _ q84 (Oom.V (shield 1002000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q558 := Oom.fuse_cancel _ _ _ _ _ _ q557 (Oom.L (2 ^ shield 1002000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q559 := Oom.fuse_both _ _ _ _ _ _ q558 Oom.dotU (Int.ofNat 0) (Int.negSucc 1001999) (Int.ofNat 1002000) (@Eq.refl ℤ (Int.ofNat 1002000))
   have q560 := Oom.fuse_neg _ _ _ _ _ _ q559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q556
   have q561 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1002000)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1002000)) Oom.dotZ)))) _ q551 q560
   let q563 := Oom.L q2
   let q564 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q563 q514)
   let q566 := Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ
   let q567 := Oom.dot (Int.negSucc 0) q563 (Oom.dot (Int.negSucc 0) (Oom.L w) Oom.dotZ)
   let q568 := Oom.dot (Int.ofNat 1) q337 (Oom.dot (Int.ofNat 1) (Oom.L t) q207)
   let q569 := Oom.dot (Int.ofNat 1) q427 q271
   let q570 := Oom.dot (Int.ofNat 1) q407 q271
   have q583 := Oom.fuse_right _ _ _ _ _ _ q88 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q584 := Oom.fuse_right _ _ _ _ _ _ q583 (Oom.L (2 ^ shield 1002000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q585 := Oom.fuse_cancel _ _ _ _ _ _ q584 q563 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q586 := Oom.fuse_both _ _ _ _ _ _ q585 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q588 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q589 := Oom.fuse_right _ _ _ _ _ _ q588 (Oom.L (2 ^ shield 1002000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 q563 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.ofNat 1001001) (Int.ofNat 0) (Int.ofNat 1001001) (@Eq.refl ℤ (Int.ofNat 1001001))
   have q593 := Oom.fuse_left _ _ _ _ _ _ q583 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q594 := Oom.fuse_right _ _ _ _ _ _ q593 (Oom.L (2 ^ shield 1002000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q595 := Oom.fuse_cancel _ _ _ _ _ _ q594 q563 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q596 := Oom.fuse_both _ _ _ _ _ _ q595 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q598 := Oom.fuse_right _ _ _ _ _ _ q448 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q599 := Oom.fuse_left _ _ _ _ _ _ q598 (Oom.L t) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q600 := Oom.fuse_left _ _ _ _ _ _ q599 q337 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q601 := Oom.fuse_left _ _ _ _ _ _ q600 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q602 := Oom.fuse_right _ _ _ _ _ _ q601 (Oom.L (2 ^ shield 1002000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q603 := Oom.fuse_cancel _ _ _ _ _ _ q602 q563 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q604 := Oom.fuse_both _ _ _ _ _ _ q603 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q606 := Oom.fuse_right _ _ _ _ _ _ q455 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q607 := Oom.fuse_left _ _ _ _ _ _ q606 q427 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q608 := Oom.fuse_left _ _ _ _ _ _ q607 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q609 := Oom.fuse_right _ _ _ _ _ _ q608 (Oom.L (2 ^ shield 1002000)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q610 := Oom.fuse_cancel _ _ _ _ _ _ q609 q563 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q611 := Oom.fuse_both _ _ _ _ _ _ q610 Oom.dotU (Int.ofNat 47) (Int.ofNat 0) (Int.ofNat 47) rfl
   have q613 := Oom.fuse_left _ _ _ _ _ _ q606 q407 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q614 := Oom.fuse_left _ _ _ _ _ _ q613 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q615 := Oom.fuse_right _ _ _ _ _ _ q614 (Oom.L (2 ^ shield 1002000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q616 := Oom.fuse_cancel _ _ _ _ _ _ q615 q563 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q617 := Oom.fuse_both _ _ _ _ _ _ q616 Oom.dotU (Int.ofNat 46) (Int.ofNat 0) (Int.ofNat 46) rfl
   have q620 := fun (q562 : Oom.Miss false q564 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1002000)) Oom.dotZ)) → Oom.Miss false q270 → False) (q565 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q563 Oom.dotZ)) → Oom.Miss false q471 → Oom.Miss true (Oom.dot (Int.ofNat 1001001) Oom.dotU (Oom.dot (Int.negSucc 0) q563 q566)) → Oom.Miss true (Oom.dot
     (Int.ofNat 4) Oom.dotU q567) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q563 (Oom.dot (Int.negSucc 0) (Oom.L w) q568))) → Oom.Miss true (Oom.dot (Int.ofNat 47) Oom.dotU (Oom.dot (Int.negSucc 0) q563
     (Oom.dot (Int.negSucc 0) (Oom.L w) q569))) → Oom.Miss true (Oom.dot (Int.ofNat 46) Oom.dotU (Oom.dot (Int.negSucc 0) q563 (Oom.dot (Int.negSucc 0) (Oom.L w) q570))) → False) (q571 : Oom.Miss true (Oom.dot (Int.ofNat 1001001) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1002000)) Oom.dotZ))) (q572 : Oom.Miss false q270) (q573 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q514)) (q574 : Oom.Miss false q471) (q575 : Oom.Miss true (Oom.dot
     (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1002000)) q472))) (q576 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1002000)) q473))) (q577 : Oom.Miss true (Oom.dot
     (Int.ofNat 47) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1002000)) q474))) (q578 : Oom.Miss true (Oom.dot (Int.ofNat 46) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1002000)) q475))) =>
     have q580 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 1001001) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1002000)) Oom.dotZ) rfl q571 :); have q581 := (fun (q579 : Oom.Miss false q564) => q562 q579 q580 q572 :);
     have q619 := (fun (q582 : Oom.Holds false q564) => have q587 := (Oom.fuse_pos _ _ _ _ _ _ q586 rfl rfl rfl false _ q573 q582 :); have q592 := (Oom.fuse_pos _ _ _ _ _ _ q591 rfl rfl rfl true _ q571 q582 :);
     have q597 := (Oom.fuse_pos _ _ _ _ _ _ q596 rfl rfl rfl true _ q575 q582 :); have q605 := (Oom.fuse_pos _ _ _ _ _ _ q604 rfl rfl rfl true _ q576 q582 :); have q612 := (Oom.fuse_pos _ _ _ _ _ _ q611 rfl rfl rfl true _ q577 q582 :);
     have q618 := (Oom.fuse_pos _ _ _ _ _ _ q617 rfl rfl rfl true _ q578 q582 :); (q565 q587 q574 q592 q597 q605 q612 q618 :) :); (Oom.pivot _ _ q581 q619 :)
   let q622 := Oom.L q3
   let q623 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q622 q567)
   let q625 := Oom.dot (Int.ofNat 1) (Oom.L w) q566
   let q626 := Oom.dot (Int.negSucc 0) q622 Oom.dotZ
   let q627 := Oom.dot (Int.ofNat 4) Oom.dotU q626
   let q628 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q622 q568)
   let q629 := Oom.dot (Int.ofNat 47) Oom.dotU (Oom.dot (Int.negSucc 0) q622 q569)
   let q630 := Oom.dot (Int.ofNat 46) Oom.dotU (Oom.dot (Int.negSucc 0) q622 q570)
   have q641 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q642 := Oom.fuse_cancel _ _ _ _ _ _ q641 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q643 := Oom.fuse_right _ _ _ _ _ _ q642 q563 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q644 := Oom.fuse_cancel _ _ _ _ _ _ q643 q622 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q645 := Oom.fuse_both _ _ _ _ _ _ q644 Oom.dotU (Int.ofNat 1001001) (Int.ofNat 0) (Int.ofNat 1001001) rfl
   have q647 := Oom.fuse_right _ _ _ _ _ _ q88 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q648 := Oom.fuse_right _ _ _ _ _ _ q647 q563 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q649 := Oom.fuse_cancel _ _ _ _ _ _ q648 q622 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q650 := Oom.fuse_both _ _ _ _ _ _ q649 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q652 := Oom.fuse_left _ _ _ _ _ _ q448 (Oom.L t) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q653 := Oom.fuse_left _ _ _ _ _ _ q652 q337 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q654 := Oom.fuse_right _ _ _ _ _ _ q653 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q655 := Oom.fuse_right _ _ _ _ _ _ q654 q563 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q656 := Oom.fuse_cancel _ _ _ _ _ _ q655 q622 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q657 := Oom.fuse_both _ _ _ _ _ _ q656 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q659 := Oom.fuse_left _ _ _ _ _ _ q455 q427 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q660 := Oom.fuse_right _ _ _ _ _ _ q659 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q661 := Oom.fuse_right _ _ _ _ _ _ q660 q563 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q662 := Oom.fuse_cancel _ _ _ _ _ _ q661 q622 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q663 := Oom.fuse_both _ _ _ _ _ _ q662 Oom.dotU (Int.ofNat 47) (Int.ofNat 0) (Int.ofNat 47) rfl
   have q665 := Oom.fuse_left _ _ _ _ _ _ q455 q407 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q666 := Oom.fuse_right _ _ _ _ _ _ q665 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q667 := Oom.fuse_right _ _ _ _ _ _ q666 q563 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q668 := Oom.fuse_cancel _ _ _ _ _ _ q667 q622 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q669 := Oom.fuse_both _ _ _ _ _ _ q668 Oom.dotU (Int.ofNat 46) (Int.ofNat 0) (Int.ofNat 46) rfl
   have q672 := fun (q621 : Oom.Miss false q623 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q563 Oom.dotZ)) → Oom.Miss false q471 → False) (q624 : Oom.Miss true (Oom.dot (Int.ofNat 1001001) Oom.dotU (Oom.dot
     (Int.negSucc 0) q622 q625)) → Oom.Miss true q627 → Oom.Miss true q628 → Oom.Miss true q629 → Oom.Miss true q630 → False) (q631 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q563 Oom.dotZ)))
     (q632 : Oom.Miss false q471) (q633 : Oom.Miss true (Oom.dot (Int.ofNat 1001001) Oom.dotU (Oom.dot (Int.negSucc 0) q563 q566))) (q634 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q567)) (q635 : Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q563 (Oom.dot (Int.negSucc 0) (Oom.L w) q568)))) (q636 : Oom.Miss true (Oom.dot (Int.ofNat 47) Oom.dotU (Oom.dot (Int.negSucc 0) q563 (Oom.dot (Int.negSucc 0) (Oom.L w) q569))))
     (q637 : Oom.Miss true (Oom.dot (Int.ofNat 46) Oom.dotU (Oom.dot (Int.negSucc 0) q563 (Oom.dot (Int.negSucc 0) (Oom.L w) q570)))) => have q639 := (fun (q638 : Oom.Miss false q623) => q621 q638 q631 q632 :); have q671 := (fun
     (q640 : Oom.Holds false q623) => have q646 := (Oom.fuse_pos _ _ _ _ _ _ q645 rfl rfl rfl true _ q633 q640 :); have q651 := (Oom.fuse_pos _ _ _ _ _ _ q650 rfl rfl rfl true _ q634 q640 :);
     have q658 := (Oom.fuse_pos _ _ _ _ _ _ q657 rfl rfl rfl true _ q635 q640 :); have q664 := (Oom.fuse_pos _ _ _ _ _ _ q663 rfl rfl rfl true _ q636 q640 :); have q670 := (Oom.fuse_pos _ _ _ _ _ _ q669 rfl rfl rfl true _ q637 q640 :);
     (q624 q646 q651 q658 q664 q670 :) :); (Oom.pivot _ _ q639 q671 :)
   let q674 := Oom.L q6
   let q675 := Oom.dot (Int.ofNat 1001000) Oom.dotU (Oom.dot (Int.negSucc 0) q674 q625)
   let q677 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q674 q626)
   have q685 := Oom.fuse_right _ _ _ _ _ _ q88 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q686 := Oom.fuse_right _ _ _ _ _ _ q685 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q687 := Oom.fuse_left _ _ _ _ _ _ q686 q622 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q688 := Oom.fuse_cancel _ _ _ _ _ _ q687 q674 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q689 := Oom.fuse_both _ _ _ _ _ _ q688 Oom.dotU (Int.ofNat 1) (Int.ofNat 1001000) (Int.ofNat 1001001) rfl
   have q693 := fun (q673 : Oom.Miss false q675 → False) (q676 : Oom.Miss true q677 → Oom.Miss true q627 → Oom.Miss true q628 → Oom.Miss true q629 → Oom.Miss true q630 → False) (q678 : Oom.Miss true (Oom.dot (Int.ofNat 1001001) Oom.dotU
     (Oom.dot (Int.negSucc 0) q622 q625))) (q679 : Oom.Miss true q627) (q680 : Oom.Miss true q628) (q681 : Oom.Miss true q629) (q682 : Oom.Miss true q630) => have q691 := (fun (q684 : Oom.Holds false q675) =>
     have q690 := (Oom.fuse_pos _ _ _ _ _ _ q689 rfl rfl rfl true _ q678 q684 :); (q676 q690 q679 q680 q681 q682 :) :); (Oom.pivot _ _ (fun (q683 : Oom.Miss false q675) => q673 q683) q691 :)
   have q694 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q6))
   have q695 := Oom.fuse_right _ _ _ _ _ _ q84 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q696 := Oom.fuse_right _ _ _ _ _ _ q695 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
   let q697 := Oom.L q5
   have q698 := Oom.fuse_left _ _ _ _ _ _ q696 q697 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q699 := Oom.fuse_cancel _ _ _ _ _ _ q698 q674 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q700 := Oom.fuse_both _ _ _ _ _ _ q699 Oom.dotU (Int.ofNat 0) (Int.ofNat 1001000) (Int.negSucc 1000999) rfl
   have q701 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q702 := Oom.fuse_cancel _ _ _ _ _ _ q701 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q703 := Oom.fuse_cancel _ _ _ _ _ _ q702 q697 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q704 := Oom.fuse_both _ _ _ _ _ _ q703 Oom.dotU (Int.negSucc 1000999) (Int.ofNat 1001000) (Int.ofNat 0) rfl
   have q705 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q5))
   have q706 := Oom.fuse_cancel _ _ _ _ _ _ q695 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q707 := Oom.L q4
   have q708 := Oom.fuse_left _ _ _ _ _ _ q706 q707 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q709 := Oom.fuse_cancel _ _ _ _ _ _ q708 q697 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q710 := Oom.fuse_both _ _ _ _ _ _ q709 Oom.dotU (Int.ofNat 0) (Int.ofNat 1001000) (Int.negSucc 1000999) (@Eq.refl ℤ (Int.negSucc 1000999))
   have q711 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q4))
   have q712 := Oom.fuse_cancel _ _ _ _ _ _ q84 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q713 := Oom.fuse_left _ _ _ _ _ _ q712 (Oom.L (2 ^ shield 1001000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q714 := Oom.fuse_cancel _ _ _ _ _ _ q713 q707 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.ofNat 0) (Int.ofNat 1001000) (Int.negSucc 1000999) (@Eq.refl ℤ (Int.negSucc 1000999))
   have q716 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 1001000))
   have q717 := And.left (Oom.Laws.V_num _ _ (shield_eq 1001000))
   have q718 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1001000) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 1001000)) Oom.dotZ)) q717
   have q719 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.V (shield 1001000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q720 := Oom.fuse_both _ _ _ _ _ _ q719 Oom.dotU (Int.negSucc 1000999) (Int.ofNat 1001000) (Int.ofNat 0) rfl
   have q721 := Oom.fuse_pos _ _ _ _ _ _ q720 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q718
   have q722 := Oom.fuse_left _ _ _ _ _ _ q84 (Oom.V (shield 1001000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q723 := Oom.fuse_cancel _ _ _ _ _ _ q722 (Oom.L (2 ^ shield 1001000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q724 := Oom.fuse_both _ _ _ _ _ _ q723 Oom.dotU (Int.ofNat 0) (Int.ofNat 1001000) (Int.negSucc 1000999) (@Eq.refl ℤ (Int.negSucc 1000999))
   have q725 := Oom.fuse_neg _ _ _ _ _ _ q724 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q721
   have q726 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1001000)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 1001000)) Oom.dotZ)))) _ q716 q725
   have q727 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L (2 ^ shield 1001000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q728 := Oom.fuse_both _ _ _ _ _ _ q727 Oom.dotU (Int.negSucc 1000999) (Int.ofNat 1001000) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q729 := Oom.fuse_pos _ _ _ _ _ _ q728 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q726)
   have q730 := Oom.fuse_neg _ _ _ _ _ _ q715 rfl rfl rfl false false q729
   have q731 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1001000)
   have q732 := Oom.fuse_cancel _ _ _ _ _ _ q731 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q733 := Oom.fuse_both _ _ _ _ _ _ q732 Oom.dotU (Int.negSucc 1001000) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q734 := Oom.fuse_pos _ _ _ _ _ _ q733 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base q46))
   have q735 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q303 q309)
   have q736 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.negSucc 1001000) (Int.ofNat 0) (Int.negSucc 1001000) rfl
   have q737 := Oom.fuse_pos _ _ _ _ _ _ q736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q734 q735
   have q738 := Oom.fuse_cancel _ _ _ _ _ _ q695 q707 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q739 := Oom.fuse_both _ _ _ _ _ _ q738 Oom.dotU (Int.negSucc 0) (Int.ofNat 1001000) (Int.negSucc 1001000) rfl
   have q740 := Oom.fuse_neg _ _ _ _ _ _ q739 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q737
   have q741 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q707 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1001000)) q566)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q707 Oom.dotZ))) _ q711 q730 q740
   have q742 := Oom.fuse_cancel _ _ _ _ _ _ q701 q707 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q743 := Oom.fuse_both _ _ _ _ _ _ q742 Oom.dotU (Int.negSucc 1000999) (Int.ofNat 1001000) (Int.ofNat 0) rfl
   have q744 := Oom.fuse_pos _ _ _ _ _ _ q743 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q741)
   have q745 := Oom.fuse_neg _ _ _ _ _ _ q710 rfl rfl rfl false false q744
   have q746 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1001003)
   have q747 := Oom.fuse_cancel _ _ _ _ _ _ q746 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q748 := Oom.fuse_both _ _ _ _ _ _ q747 Oom.dotU (Int.negSucc 1001003) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q749 := Oom.fuse_pos _ _ _ _ _ _ q748 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base q46))
   have q750 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.negSucc 1001003) (Int.ofNat 0) (Int.negSucc 1001003) rfl
   have q751 := Oom.fuse_pos _ _ _ _ _ _ q750 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q749 q735
   have q752 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q362 q381)
   have q753 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.negSucc 1001000) (Int.negSucc 2) (Int.negSucc 1001003) rfl
   have q754 := Oom.fuse_pos _ _ _ _ _ _ q753 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q751 q752
   have q755 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.negSucc 1001000) (Int.ofNat 0) (Int.negSucc 1001000) rfl
   have q756 := Oom.fuse_pos _ _ _ _ _ _ q755 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q754 (Oom.FM.Forward.toHolds _ _ q467)
   have q757 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.negSucc 1001000) (Int.ofNat 0) (Int.negSucc 1001000) rfl
   have q758 := Oom.fuse_pos _ _ _ _ _ _ q757 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q756 (Oom.FM.Forward.toHolds _ _ q511)
   have q759 := Oom.fuse_cancel _ _ _ _ _ _ q696 q697 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q760 := Oom.fuse_both _ _ _ _ _ _ q759 Oom.dotU (Int.negSucc 0) (Int.ofNat 1001000) (Int.negSucc 1001000) rfl
   have q761 := Oom.fuse_neg _ _ _ _ _ _ q760 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q758
   have q762 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q697 (Oom.dot (Int.ofNat 1) q707 (Oom.dot (Int.ofNat 1) (Oom.L w) Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q697 Oom.dotZ))) _ q705 q745 q761
   have q763 := Oom.fuse_pos _ _ _ _ _ _ q704 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q762)
   have q764 := Oom.fuse_neg _ _ _ _ _ _ q700 rfl rfl rfl false false q763
   have q765 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q766 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q767 := Oom.fuse_pos _ _ _ _ _ _ q766 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q768 := Oom.FM.Forward.constImp (Oom.Miss false q675) _ q767
   have q769 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.ofNat 1) q697 Oom.dotZ)))) _ _ (And.right q694) q764 q768
   let q771 := Oom.L (q7 * b)
   let q772 := Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 0) q771 q271)
   let q774 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q771 (Oom.dot (Int.negSucc 0) q622 (Oom.dot (Int.ofNat 1) q427 Oom.dotZ)))
   let q775 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q771 (Oom.dot (Int.negSucc 0) q622 (Oom.dot (Int.ofNat 1) q407 Oom.dotZ)))
   have q783 := Oom.fuse_left _ _ _ _ _ _ q398 q427 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q784 := Oom.fuse_left _ _ _ _ _ _ q783 q622 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q785 := Oom.fuse_cancel _ _ _ _ _ _ q784 q771 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q786 := Oom.fuse_both _ _ _ _ _ _ q785 Oom.dotU (Int.ofNat 7) (Int.ofNat 40) (Int.ofNat 47) (@Eq.refl ℤ (Int.ofNat 47))
   have q788 := Oom.fuse_left _ _ _ _ _ _ q398 q407 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q789 := Oom.fuse_left _ _ _ _ _ _ q788 q622 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q790 := Oom.fuse_cancel _ _ _ _ _ _ q789 q771 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.ofNat 6) (Int.ofNat 40) (Int.ofNat 46) (@Eq.refl ℤ (Int.ofNat 46))
   have q795 := fun (q770 : Oom.Miss false q772 → False) (q773 : Oom.Miss true q677 → Oom.Miss true q627 → Oom.Miss true q628 → Oom.Miss true q774 → Oom.Miss true q775 → False) (q776 : Oom.Miss true q677) (q777 : Oom.Miss true q627)
     (q778 : Oom.Miss true q628) (q779 : Oom.Miss true q629) (q780 : Oom.Miss true q630) => have q793 := (fun (q782 : Oom.Holds false q772) => have q787 := (Oom.fuse_pos _ _ _ _ _ _ q786 rfl rfl rfl true _ q779 q782 :);
     have q792 := (Oom.fuse_pos _ _ _ _ _ _ q791 rfl rfl rfl true _ q780 q782 :); (q773 q776 q777 q778 q787 q792 :) :); (Oom.pivot _ _ (fun (q781 : Oom.Miss false q772) => q770 q781) q793 :)
   have q796 := Oom.fuse_right _ _ _ _ _ _ q84 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q797 := Oom.fuse_left _ _ _ _ _ _ q796 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q798 := Oom.fuse_right _ _ _ _ _ _ q797 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
   let q799 := Oom.L q7
   have q800 := Oom.fuse_left _ _ _ _ _ _ q798 q799 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q801 := Oom.fuse_cancel _ _ _ _ _ _ q800 q771 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q802 := Oom.fuse_both _ _ _ _ _ _ q801 Oom.dotU (Int.ofNat 0) (Int.ofNat 40) (Int.negSucc 39) rfl
   have q803 := Oom.fuse_left _ _ _ _ _ _ q190 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q804 := Oom.fuse_cancel _ _ _ _ _ _ q803 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q805 := Oom.fuse_cancel _ _ _ _ _ _ q804 q799 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q806 := Oom.fuse_both _ _ _ _ _ _ q805 Oom.dotU (Int.negSucc 39) (Int.ofNat 40) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q807 := Oom.fuse_cancel _ _ _ _ _ _ q88 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q808 := Oom.fuse_cancel _ _ _ _ _ _ q807 (Oom.L b) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q809 := Oom.fuse_both _ _ _ _ _ _ q808 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q810 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU q101) (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ hb))
   have q811 := Oom.fuse_pos _ _ _ _ _ _ q809 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q810
   have q812 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q7))
   have q813 := Oom.fuse_cancel _ _ _ _ _ _ q84 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q814 := Oom.fuse_left _ _ _ _ _ _ q813 (Oom.L (2 ^ 40)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q815 := Oom.fuse_cancel _ _ _ _ _ _ q814 q799 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q816 := Oom.fuse_both _ _ _ _ _ _ q815 Oom.dotU (Int.ofNat 0) (Int.ofNat 40) (Int.negSucc 39) (@Eq.refl ℤ (Int.negSucc 39))
   have q817 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.V 40) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q818 := Oom.fuse_both _ _ _ _ _ _ q817 Oom.dotU (Int.negSucc 39) (Int.ofNat 40) (Int.ofNat 0) rfl
   have q819 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 40) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 40)))
   have q820 := Oom.fuse_pos _ _ _ _ _ _ q818 rfl rfl rfl true _ Oom.miss_zero q819
   have q821 := Oom.fuse_left _ _ _ _ _ _ q84 (Oom.V 40) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q822 := Oom.fuse_cancel _ _ _ _ _ _ q821 (Oom.L (2 ^ 40)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q823 := Oom.fuse_both _ _ _ _ _ _ q822 Oom.dotU (Int.ofNat 0) (Int.ofNat 40) (Int.negSucc 39) rfl
   have q824 := Oom.fuse_neg _ _ _ _ _ _ q823 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q820
   have q825 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) (Oom.dot (Int.ofNat 1) (Oom.V 40) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ 40))) q824
   have q826 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L (2 ^ 40)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q827 := Oom.fuse_both _ _ _ _ _ _ q826 Oom.dotU (Int.negSucc 39) (Int.ofNat 40) (Int.ofNat 0) rfl
   have q828 := Oom.fuse_pos _ _ _ _ _ _ q827 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q825)
   have q829 := Oom.fuse_neg _ _ _ _ _ _ q816 rfl rfl rfl false false q828
   have q830 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 41)
   have q831 := Oom.fuse_cancel _ _ _ _ _ _ q830 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q832 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.negSucc 40) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q833 := Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ hB))
   have q834 := Oom.fuse_pos _ _ _ _ _ _ q832 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q833
   have q835 := Oom.fuse_right _ _ _ _ _ _ q84 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q836 := Oom.fuse_cancel _ _ _ _ _ _ q835 q799 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q837 := Oom.fuse_both _ _ _ _ _ _ q836 Oom.dotU (Int.negSucc 0) (Int.ofNat 40) (Int.negSucc 40) rfl
   have q838 := Oom.fuse_neg _ _ _ _ _ _ q837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q834
   have q839 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q799 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 40)) (Oom.dot (Int.ofNat 1) (Oom.L B) Oom.dotZ))))) (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q799 Oom.dotZ))) _ q812 q829 q838
   have q840 := Oom.fuse_pos _ _ _ _ _ _ q806 rfl rfl rfl true _ q811 (Oom.FM.Forward.toHolds _ _ q839)
   have q841 := Oom.fuse_neg _ _ _ _ _ _ q802 rfl rfl rfl false false q840
   have q842 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 40)
   have q843 := Oom.fuse_cancel _ _ _ _ _ _ q842 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q844 := Oom.fuse_both _ _ _ _ _ _ q843 Oom.dotU (Int.negSucc 40) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q845 := Oom.fuse_pos _ _ _ _ _ _ q844 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base q46))
   have q846 := Oom.fuse_cancel _ _ _ _ _ _ q190 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q847 := Oom.fuse_both _ _ _ _ _ _ q846 Oom.dotU (Int.negSucc 40) (Int.ofNat 0) (Int.negSucc 40) rfl
   have q848 := Oom.fuse_pos _ _ _ _ _ _ q847 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q845 q833
   have q849 := Oom.fuse_right _ _ _ _ _ _ q796 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q850 := Oom.fuse_cancel _ _ _ _ _ _ q849 q771 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q851 := Oom.fuse_both _ _ _ _ _ _ q850 Oom.dotU (Int.negSucc 0) (Int.ofNat 40) (Int.negSucc 40) (@Eq.refl ℤ (Int.negSucc 40))
   have q852 := Oom.fuse_neg _ _ _ _ _ _ q851 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q848
   have q853 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q771 (Oom.dot (Int.ofNat 1) q799 (Oom.dot (Int.ofNat 1) (Oom.L b) Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q771 Oom.dotZ))) _ (And.left (@Oom.Laws.L_mulRow_up q7 b _ rfl)) q841 q852
   let q856 := Oom.dot (Int.ofNat 1) (Oom.L 1) q626
   let q857 := Oom.dot (Int.ofNat 4) Oom.dotU q856
   have q866 := Oom.fuse_left _ _ _ _ _ _ q88 q622 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q867 := Oom.fuse_cancel _ _ _ _ _ _ q866 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q868 := Oom.fuse_both _ _ _ _ _ _ q867 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q871 := fun (q854 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False)
     (q855 : Oom.Miss true q677 → Oom.Miss true q857 → Oom.Miss true q628 → Oom.Miss true q627 → Oom.Miss true q774 → Oom.Miss true q775 → False) (q858 : Oom.Miss true q677) (q859 : Oom.Miss true q627) (q860 : Oom.Miss true q628)
     (q861 : Oom.Miss true q774) (q862 : Oom.Miss true q775) => have q864 := (fun (q863 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q854 q863 :); have q870 := (fun
     (q865 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q869 := (Oom.fuse_pos _ _ _ _ _ _ q868 rfl rfl rfl true _ q859 q865 :); (q855 q858 q869 q860 q859 q861 q862 :) :);
     (Oom.pivot _ _ q864 q870 :)
   have q872 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   let q874 := Oom.L q8
   let q875 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q874 (Oom.dot (Int.ofNat 1) q427 Oom.dotZ))
   let q877 := Oom.dot (Int.ofNat 1) q771 q626
   have q886 := Oom.fuse_right _ _ _ _ _ _ q88 q427 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q887 := Oom.fuse_left _ _ _ _ _ _ q886 q622 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q888 := Oom.fuse_left _ _ _ _ _ _ q887 q771 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q889 := Oom.fuse_cancel _ _ _ _ _ _ q888 q874 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q890 := Oom.fuse_both _ _ _ _ _ _ q889 Oom.dotU (Int.ofNat 6) (Int.ofNat 1) (Int.ofNat 7) rfl
   have q894 := fun (q873 : Oom.Miss false q875 → False) (q876 : Oom.Miss true q677 → Oom.Miss true q857 → Oom.Miss true q628 → Oom.Miss true q627 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
     (Int.ofNat 1) q874 q877)) → Oom.Miss true q775 → False) (q878 : Oom.Miss true q677) (q879 : Oom.Miss true q857) (q880 : Oom.Miss true q628) (q881 : Oom.Miss true q627) (q882 : Oom.Miss true q774) (q883 : Oom.Miss true q775) =>
     have q892 := (fun (q885 : Oom.Holds false q875) => have q891 := (Oom.fuse_pos _ _ _ _ _ _ q890 rfl rfl rfl true _ q882 q885 :); (q876 q878 q879 q880 q881 q891 q883 :) :);
     (Oom.pivot _ _ (fun (q884 : Oom.Miss false q875) => q873 q884) q892 :)
   have q895 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
   have q896 := Oom.fuse_right _ _ _ _ _ _ q84 q427 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q897 := Oom.fuse_left _ _ _ _ _ _ q896 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q898 := Oom.fuse_cancel _ _ _ _ _ _ q897 q874 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q899 := Oom.fuse_both _ _ _ _ _ _ q898 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q900 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
   have q901 := Oom.fuse_cancel _ _ _ _ _ _ q900 q337 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q902 := Oom.fuse_both _ _ _ _ _ _ q901 Oom.dotU (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q903 := Oom.fuse_pos _ _ _ _ _ _ q902 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q752
   have q904 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q905 := Oom.fuse_pos _ _ _ _ _ _ q904 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q903 (Oom.FM.Forward.toHolds _ _ q467)
   have q906 := Oom.fuse_left _ _ _ _ _ _ q88 q427 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q907 := Oom.fuse_cancel _ _ _ _ _ _ q906 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q908 := Oom.fuse_both _ _ _ _ _ _ q907 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q909 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q872
   have q910 := Oom.fuse_pos _ _ _ _ _ _ q908 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q905 q909
   have q911 := Oom.fuse_neg _ _ _ _ _ _ q899 rfl rfl rfl false false q910
   have q912 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q874 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false q875) _ q895 q911 (@Oom.FM.Forward.trivialImp _)
   let q914 := Oom.L q9
   let q915 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q914 q877)
   have q926 := Oom.fuse_right _ _ _ _ _ _ q88 q622 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q927 := Oom.fuse_right _ _ _ _ _ _ q926 q771 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q928 := Oom.fuse_left _ _ _ _ _ _ q927 q874 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q929 := Oom.fuse_cancel _ _ _ _ _ _ q928 q914 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q930 := Oom.fuse_both _ _ _ _ _ _ q929 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) rfl
   have q932 := Oom.fuse_left _ _ _ _ _ _ q88 q407 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q933 := Oom.fuse_right _ _ _ _ _ _ q932 q622 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q934 := Oom.fuse_right _ _ _ _ _ _ q933 q771 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q935 := Oom.fuse_cancel _ _ _ _ _ _ q934 q914 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q936 := Oom.fuse_both _ _ _ _ _ _ q935 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) rfl
   have q939 := fun (q913 : Oom.Miss true q677 → Oom.Miss true q857 → Oom.Miss true q628 → Oom.Miss true q915 → Oom.Miss true q627 → False) (q916 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q914 (Oom.dot
     (Int.ofNat 1) q874 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q914 (Oom.dot (Int.ofNat 1) q407 Oom.dotZ))) → False) (q917 : Oom.Miss true q677) (q918 : Oom.Miss true q857)
     (q919 : Oom.Miss true q628) (q920 : Oom.Miss true q627) (q921 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q874 q877))) (q922 : Oom.Miss true q775) => have q924 := (fun (q923 : Oom.Miss true q915) =>
     q913 q917 q918 q919 q923 q920 :); have q938 := (fun (q925 : Oom.Holds true q915) => have q931 := (Oom.fuse_pos _ _ _ _ _ _ q930 rfl rfl rfl false _ q921 q925 :);
     have q937 := (Oom.fuse_pos _ _ _ _ _ _ q936 rfl rfl rfl false _ q922 q925 :); (q916 q931 q937 :) :); (Oom.pivot _ _ q924 q938 :)
   let q941 := Oom.L q10
   let q942 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q941 q626)
   have q952 := Oom.fuse_left _ _ _ _ _ _ q926 q771 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q953 := Oom.fuse_left _ _ _ _ _ _ q952 q914 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q954 := Oom.fuse_cancel _ _ _ _ _ _ q953 q941 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q955 := Oom.fuse_both _ _ _ _ _ _ q954 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q959 := fun (q940 : Oom.Miss true q677 → Oom.Miss true q857 → Oom.Miss true q942 → Oom.Miss true q628 → False) (q943 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q941 (Oom.dot (Int.ofNat 1) q914 (Oom.dot
     (Int.ofNat 1) q771 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q941 Oom.dotZ)) → False) (q944 : Oom.Miss true q677) (q945 : Oom.Miss true q857) (q946 : Oom.Miss true q628)
     (q947 : Oom.Miss true q915) (q948 : Oom.Miss true q627) => have q950 := (fun (q949 : Oom.Miss true q942) => q940 q944 q945 q949 q946 :); have q958 := (fun (q951 : Oom.Holds true q942) =>
     have q956 := (Oom.fuse_pos _ _ _ _ _ _ q955 rfl rfl rfl false _ q947 q951 :); (q943 q956 (@Oom.fuse_pos _ _ _ _ q942 q627 (@Oom.fuse_both _ _ _ _ _ q626 (@Oom.fuse_cancel _ _ _ _ q626 q626 q926 q941 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q948 q951) :) :); (Oom.pivot _ _ q950 q958 :)
   let q961 := Oom.L q11
   let q962 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q961 (Oom.dot (Int.ofNat 1) q941 Oom.dotZ))
   let q964 := Oom.dot (Int.ofNat 1) q961 q626
   let q965 := Oom.dot (Int.ofNat 5) Oom.dotU q964
   have q972 := Oom.fuse_right _ _ _ _ _ _ q866 q941 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q973 := Oom.fuse_cancel _ _ _ _ _ _ q972 q961 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q974 := Oom.fuse_both _ _ _ _ _ _ q973 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q978 := fun (q960 : Oom.Miss false q962 → False) (q963 : Oom.Miss true q677 → Oom.Miss true q857 → Oom.Miss true q965 → Oom.Miss true q628 → False) (q966 : Oom.Miss true q677) (q967 : Oom.Miss true q857) (q968 : Oom.Miss true q942)
     (q969 : Oom.Miss true q628) => have q976 := (fun (q971 : Oom.Holds false q962) => have q975 := (Oom.fuse_pos _ _ _ _ _ _ q974 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q968 q971 :);
     (q963 q966 q967 q975 q969 :) :); (Oom.pivot _ _ (fun (q970 : Oom.Miss false q962) => q960 q970) q976 :)
   have q979 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
   have q980 := Oom.FM.Forward.lift2 (Oom.Miss false q962) _ _ (And.right q979) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q767)
   let q982 := Oom.L q16
   let q983 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q982 q568)
   have q991 := Oom.fuse_right _ _ _ _ _ _ q329 (Oom.L t) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q992 := Oom.fuse_right _ _ _ _ _ _ q991 q337 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q993 := Oom.fuse_left _ _ _ _ _ _ q992 q622 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q994 := Oom.fuse_cancel _ _ _ _ _ _ q993 q982 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q995 := Oom.fuse_both _ _ _ _ _ _ q994 Oom.dotU (Int.ofNat 5) (Int.ofNat 2) (Int.ofNat 7) rfl
   have q999 := fun (q981 : Oom.Miss false q983 → False) (q984 : Oom.Miss true q677 → Oom.Miss true q857 → Oom.Miss true q965 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q982 q626)) → False)
     (q985 : Oom.Miss true q677) (q986 : Oom.Miss true q857) (q987 : Oom.Miss true q965) (q988 : Oom.Miss true q628) => have q997 := (fun (q990 : Oom.Holds false q983) =>
     have q996 := (Oom.fuse_pos _ _ _ _ _ _ q995 rfl rfl rfl true _ q988 q990 :); (q984 q985 q986 q987 q996 :) :); (Oom.pivot _ _ (fun (q989 : Oom.Miss false q983) => q981 q989) q997 :)
   have q1000 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q16))
   have q1001 := Oom.fuse_right _ _ _ _ _ _ q84 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1002 := Oom.fuse_right _ _ _ _ _ _ q1001 (Oom.L t) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1003 := Oom.fuse_right _ _ _ _ _ _ q1002 q337 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1004 := Oom.L q15
   have q1005 := Oom.fuse_left _ _ _ _ _ _ q1003 q1004 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1006 := Oom.fuse_cancel _ _ _ _ _ _ q1005 q982 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1007 := Oom.fuse_both _ _ _ _ _ _ q1006 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q1008 := Oom.fuse_cancel _ _ _ _ _ _ q323 (Oom.L t) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1009 := Oom.fuse_cancel _ _ _ _ _ _ q1008 q337 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1010 := Oom.fuse_cancel _ _ _ _ _ _ q1009 q1004 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1011 := Oom.fuse_both _ _ _ _ _ _ q1010 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q1013 := peak fun (i : Fin t × Fin m) => q14
   let q1014 := Oom.L (Nat.card (Fin t × Fin m) * q1013)
   let q1015 := Oom.L q1013
   let q1016 := Oom.L (Nat.card (Fin t × Fin m))
   have q1019 := fun (q1012 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1014 (Oom.dot (Int.ofNat 1) q1015 (Oom.dot (Int.ofNat 1) q1016 Oom.dotZ))))) (q1017 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1014 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q1013 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1014 _ _ _ (@Oom.Order.step _ _ q1016 q1015 _ _ rfl) rfl) q1012) q1017
   have q1020 := Oom.fuse_left _ _ _ _ _ _ q1003 q1016 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1021 := Oom.fuse_left _ _ _ _ _ _ q1020 q1015 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1022 := Oom.fuse_cancel _ _ _ _ _ _ q1021 q1014 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1023 := Oom.fuse_both _ _ _ _ _ _ q1022 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1024 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1025 := Oom.fuse_left _ _ _ _ _ _ q1024 (Oom.L t) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1026 := Oom.fuse_cancel _ _ _ _ _ _ q1025 q337 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1027 := Oom.fuse_left _ _ _ _ _ _ q1026 q1016 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1028 := Oom.fuse_cancel _ _ _ _ _ _ q1027 q1015 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1029 := Oom.fuse_both _ _ _ _ _ _ q1028 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1030 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod (Fin t) (Fin m)))
   let q1032 := Nat.card (Fin m)
   let q1033 := Oom.L (Nat.card (Fin t) * q1032)
   let q1034 := Oom.L (Nat.card (Fin t))
   have q1036 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin t) * q1032))
   have q1038 := fun (q1031 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1033 (Oom.dot (Int.ofNat 1) (Oom.L q1032) (Oom.dot (Int.ofNat 1) q1034 Oom.dotZ))))) (q1035 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1033 Oom.dotZ))) => And.left q1036 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1033 _ _ _ (@Oom.Order.step _ _ q1034 _ _ _ rfl) rfl) q1031) q1035
   have q1039 := Oom.fuse_left _ _ _ _ _ _ q1002 q1034 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1040 := Oom.fuse_left _ _ _ _ _ _ q1039 (Oom.L q1032) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1041 := Oom.fuse_cancel _ _ _ _ _ _ q1040 q1033 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1042 := Oom.fuse_both _ _ _ _ _ _ q1041 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1043 := Oom.fuse_left _ _ _ _ _ _ q323 (Oom.L t) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1044 := Oom.fuse_left _ _ _ _ _ _ q1043 q1034 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1045 := Oom.fuse_cancel _ _ _ _ _ _ q1044 (Oom.L q1032) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1046 := Oom.fuse_both _ _ _ _ _ _ q1045 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1047 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin t))
   have q1048 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1034 (Oom.dot (Int.ofNat 1) (Oom.L t) Oom.dotZ))) q1047
   have q1049 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L t) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1050 := Oom.fuse_cancel _ _ _ _ _ _ q1049 q1034 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1051 := Oom.fuse_both _ _ _ _ _ _ q1050 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1052 := Oom.fuse_pos _ _ _ _ _ _ q1051 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1048
   have q1053 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin m))
   have q1054 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1032) q207)) q1053
   have q1055 := Oom.fuse_pos _ _ _ _ _ _ q1046 rfl rfl rfl true _ q1052 q1054
   have q1056 := Oom.fuse_neg _ _ _ _ _ _ q1042 rfl rfl rfl false false q1055
   have q1057 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
   have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q1057 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1059 := Oom.fuse_both _ _ _ _ _ _ q1058 Oom.dotU (Int.negSucc 8) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1060 := Oom.fuse_pos _ _ _ _ _ _ q1059 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base m))
   have q1061 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q83 q92)
   have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q1024 (Oom.L t) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 8) rfl
   have q1064 := Oom.fuse_pos _ _ _ _ _ _ q1063 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1060 q1061
   have q1065 := Oom.fuse_cancel _ _ _ _ _ _ q1002 q1033 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1066 := Oom.fuse_both _ _ _ _ _ _ q1065 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1067 := Oom.fuse_neg _ _ _ _ _ _ q1066 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1064
   have q1068 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1038 q1056 q1067)
   have q1069 := Oom.fuse_cancel _ _ _ _ _ _ q1008 q1033 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1070 := Oom.fuse_both _ _ _ _ _ _ q1069 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1071 := Oom.fuse_pos _ _ _ _ _ _ q1070 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1068
   have q1072 := Oom.fuse_left _ _ _ _ _ _ q1002 q1033 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1073 := Oom.fuse_cancel _ _ _ _ _ _ q1072 q1016 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1074 := Oom.fuse_both _ _ _ _ _ _ q1073 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1075 := Oom.fuse_neg _ _ _ _ _ _ q1074 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1071
   have q1076 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1016 (Oom.dot (Int.ofNat 1) q1033 Oom.dotZ)))) _ q1030 q1075
   have q1077 := Oom.fuse_cancel _ _ _ _ _ _ q1008 q1016 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1078 := Oom.fuse_both _ _ _ _ _ _ q1077 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1079 := Oom.fuse_pos _ _ _ _ _ _ q1078 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1076)
   have q1081 := peak_le (fun (q1080 : Fin t × Fin m) => Nat.le_refl q14)
   have q1082 := Oom.fuse_right _ _ _ _ _ _ q84 q337 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1083 := Oom.L q14
   have q1084 := Oom.fuse_left _ _ _ _ _ _ q1082 q1083 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1085 := Oom.fuse_cancel _ _ _ _ _ _ q1084 q1015 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1086 := Oom.fuse_both _ _ _ _ _ _ q1085 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1087 := And.right (And.right (@Oom.Laws.L_add_up _ q13 q14 rfl))
   let q1089 := Oom.L q13
   have q1092 := fun (q1088 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1089 (Oom.dot (Int.ofNat 1) (Oom.L (width (Fin t))) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q1090 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1089 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q13)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1089 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1088) q1090
   have q1093 := Oom.fuse_left _ _ _ _ _ _ q1082 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1094 := Oom.fuse_left _ _ _ _ _ _ q1093 (Oom.L (width (Fin t))) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1095 := Oom.fuse_cancel _ _ _ _ _ _ q1094 q1089 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1096 := Oom.fuse_both _ _ _ _ _ _ q1095 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1097 := Oom.fuse_cancel _ _ _ _ _ _ q88 q337 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1098 := Oom.fuse_left _ _ _ _ _ _ q1097 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1099 := Oom.fuse_cancel _ _ _ _ _ _ q1098 (Oom.L (width (Fin t))) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1100 := Oom.fuse_both _ _ _ _ _ _ q1099 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1101 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin t))
   have q1102 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (Fin t))) q338)) q1101
   have q1103 := Oom.fuse_pos _ _ _ _ _ _ q1100 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q88 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))) q1102
   have q1104 := Oom.fuse_neg _ _ _ _ _ _ q1096 rfl rfl rfl false false q1103
   have q1105 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
   have q1106 := Oom.fuse_cancel _ _ _ _ _ _ q1105 q337 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1107 := Oom.fuse_both _ _ _ _ _ _ q1106 Oom.dotU (Int.negSucc 1) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q1108 := Oom.fuse_pos _ _ _ _ _ _ q1107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q752
   have q1109 := Oom.fuse_cancel _ _ _ _ _ _ q1082 q1089 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1110 := Oom.fuse_both _ _ _ _ _ _ q1109 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1111 := Oom.fuse_neg _ _ _ _ _ _ q1110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1108
   have q1112 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1092 q1104 q1111)
   have q1113 := Oom.fuse_cancel _ _ _ _ _ _ q1097 q1089 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1114 := Oom.fuse_both _ _ _ _ _ _ q1113 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1115 := Oom.fuse_pos _ _ _ _ _ _ q1114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1112
   have q1116 := Oom.fuse_left _ _ _ _ _ _ q1082 q1089 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1117 := Oom.fuse_cancel _ _ _ _ _ _ q1116 q1083 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1118 := Oom.fuse_both _ _ _ _ _ _ q1117 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1119 := Oom.fuse_neg _ _ _ _ _ _ q1118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1115
   have q1120 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
   have q1121 := Oom.fuse_left _ _ _ _ _ _ q84 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1122 := Oom.fuse_cancel _ _ _ _ _ _ q1121 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1123 := Oom.fuse_both _ _ _ _ _ _ q1122 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1124 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1125 := Oom.fuse_pos _ _ _ _ _ _ q1124 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q1126 := Oom.fuse_neg _ _ _ _ _ _ q1123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1125
   have q1127 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
   have q1128 := Oom.fuse_cancel _ _ _ _ _ _ q1121 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1129 := Oom.fuse_both _ _ _ _ _ _ q1128 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1130 := Oom.fuse_neg _ _ _ _ _ _ q1129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1125
   have q1131 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q767
   have q1132 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1127) q1130 q1131
   have q1133 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1134 := Oom.fuse_both _ _ _ _ _ _ q1133 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1135 := Oom.fuse_pos _ _ _ _ _ _ q1134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1132)
   have q1136 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q1135
   have q1137 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1120) q1126 q1136
   have q1138 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1139 := Oom.fuse_both _ _ _ _ _ _ q1138 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1140 := Oom.fuse_pos _ _ _ _ _ _ q1139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1137)
   have q1141 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1083 q338))) _ q1140
   have q1142 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1083 (Oom.dot (Int.ofNat 1) q1089 Oom.dotZ)))) _ _ q1087 q1119 q1141
   have q1143 := Oom.fuse_cancel _ _ _ _ _ _ q1097 q1083 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1144 := Oom.fuse_both _ _ _ _ _ _ q1143 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1145 := Oom.fuse_pos _ _ _ _ _ _ q1144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1142)
   have q1146 := Oom.fuse_neg _ _ _ _ _ _ q1086 rfl rfl rfl false false q1145
   have q1147 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1015 (Oom.dot (Int.ofNat 1) q1083 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1081) q1146
   have q1148 := Oom.fuse_pos _ _ _ _ _ _ q1029 rfl rfl rfl true _ q1079 (Oom.FM.Forward.toHolds _ _ q1147)
   have q1149 := Oom.fuse_neg _ _ _ _ _ _ q1023 rfl rfl rfl false false q1148
   have q1150 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 12)
   have q1151 := Oom.fuse_cancel _ _ _ _ _ _ q1150 (Oom.L m) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1152 := Oom.fuse_both _ _ _ _ _ _ q1151 Oom.dotU (Int.negSucc 12) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1153 := Oom.fuse_pos _ _ _ _ _ _ q1152 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base m))
   have q1154 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.negSucc 4) (Int.negSucc 7) (Int.negSucc 12) rfl
   have q1155 := Oom.fuse_pos _ _ _ _ _ _ q1154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1153 q1061
   have q1156 := Oom.fuse_both _ _ _ _ _ _ q1026 Oom.dotU (Int.negSucc 1) (Int.negSucc 2) (Int.negSucc 4) rfl
   have q1157 := Oom.fuse_pos _ _ _ _ _ _ q1156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1155 q752
   have q1158 := Oom.fuse_cancel _ _ _ _ _ _ q1003 q1014 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1159 := Oom.fuse_both _ _ _ _ _ _ q1158 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1160 := Oom.fuse_neg _ _ _ _ _ _ q1159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1157
   have q1161 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1019 q1149 q1160)
   have q1162 := Oom.fuse_cancel _ _ _ _ _ _ q1009 q1014 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1163 := Oom.fuse_both _ _ _ _ _ _ q1162 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1164 := Oom.fuse_pos _ _ _ _ _ _ q1163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1161
   have q1165 := Oom.fuse_left _ _ _ _ _ _ q1003 q1014 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1166 := @Oom.L (@Finset.sum (Fin t × Fin m) ℕ _ (@Finset.univ (Fin t × Fin m) (Fintype.ofFinite (Fin t × Fin m))) (fun i => q14))
   have q1167 := Oom.fuse_cancel _ _ _ _ _ _ q1165 q1166 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1168 := Oom.fuse_both _ _ _ _ _ _ q1167 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1169 := Oom.fuse_neg _ _ _ _ _ _ q1168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1164
   have q1170 := @Oom.sum_bound (Fin t × Fin m) (Fintype.ofFinite (Fin t × Fin m)) (fun i => q14)
   have q1171 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1166 (Oom.dot (Int.ofNat 1) q1014 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1170) q1169
   have q1172 := Oom.fuse_cancel _ _ _ _ _ _ q1009 q1166 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1173 := Oom.fuse_both _ _ _ _ _ _ q1172 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1174 := Oom.fuse_pos _ _ _ _ _ _ q1173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1171)
   have q1175 := Oom.fuse_left _ _ _ _ _ _ q1003 q1166 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1176 := Oom.fuse_cancel _ _ _ _ _ _ q1175 q1004 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1177 := Oom.fuse_both _ _ _ _ _ _ q1176 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1178 := Oom.fuse_neg _ _ _ _ _ _ q1177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1174
   have q1179 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1004 (Oom.dot (Int.ofNat 1) q1166 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q15 _ (@Oom.eq_le q15 _ rfl)) q1178
   have q1180 := Oom.fuse_pos _ _ _ _ _ _ q1011 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1179)
   have q1181 := Oom.fuse_neg _ _ _ _ _ _ q1007 rfl rfl rfl false false q1180
   have q1182 := Oom.fuse_pos _ _ _ _ _ _ q350 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q752
   have q1183 := Oom.fuse_left _ _ _ _ _ _ q1008 q337 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1184 := Oom.fuse_cancel _ _ _ _ _ _ q1183 q1016 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1185 := Oom.fuse_both _ _ _ _ _ _ q1184 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1186 := Oom.fuse_pos _ _ _ _ _ _ q1185 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1182 (Oom.FM.Forward.toHolds _ _ q1076)
   have q1187 := Oom.fuse_cancel _ _ _ _ _ _ q1020 q982 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1188 := Oom.fuse_both _ _ _ _ _ _ q1187 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1189 := Oom.fuse_neg _ _ _ _ _ _ q1188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1186
   have q1190 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q982 (Oom.dot (Int.ofNat 1) q1004 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q982
     (Oom.dot (Int.ofNat 1) q1016 Oom.dotZ)))) _ q1000 q1181 q1189
   let q1192 := Oom.dot (Int.ofNat 3) Oom.dotU q964
   let q1193 := Oom.L q17
   let q1194 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1193 q626)
   have q1204 := Oom.fuse_left _ _ _ _ _ _ q926 q961 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1205 := Oom.fuse_cancel _ _ _ _ _ _ q1204 q1193 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1206 := Oom.fuse_both _ _ _ _ _ _ q1205 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1208 := Oom.fuse_left _ _ _ _ _ _ q926 q982 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1209 := Oom.fuse_cancel _ _ _ _ _ _ q1208 q1193 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1210 := Oom.fuse_both _ _ _ _ _ _ q1209 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1213 := fun (q1191 : Oom.Miss true q677 → Oom.Miss true q857 → Oom.Miss true q1192 → Oom.Miss true q1194 → False) (q1195 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1193 (Oom.dot
     (Int.ofNat 1) q961 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1193 (Oom.dot (Int.ofNat 1) q982 Oom.dotZ))) → False) (q1196 : Oom.Miss true q677) (q1197 : Oom.Miss true q857)
     (q1198 : Oom.Miss true q965) (q1199 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q982 q626))) => have q1201 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 5) q964 rfl q1198 :); have q1202 := (fun
     (q1200 : Oom.Miss true q1194) => q1191 q1196 q1197 q1201 q1200 :); have q1212 := (fun (q1203 : Oom.Holds true q1194) => have q1207 := (Oom.fuse_pos _ _ _ _ _ _ q1206 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1198 q1203 :); have q1211 := (Oom.fuse_pos _ _ _ _ _ _ q1210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1199 q1203 :); (q1195 q1207 q1211 :) :); (Oom.pivot _ _ q1202 q1212 :)
   let q1215 := Oom.dot (Int.ofNat 2) Oom.dotU q856
   let q1216 := Oom.L q18
   let q1217 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1216 q626)
   have q1227 := Oom.fuse_left _ _ _ _ _ _ q926 q1193 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1228 := Oom.fuse_cancel _ _ _ _ _ _ q1227 q1216 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1229 := Oom.fuse_both _ _ _ _ _ _ q1228 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1231 := Oom.fuse_left _ _ _ _ _ _ q926 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1232 := Oom.fuse_cancel _ _ _ _ _ _ q1231 q1216 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1233 := Oom.fuse_both _ _ _ _ _ _ q1232 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1236 := fun (q1214 : Oom.Miss true q677 → Oom.Miss true q1215 → Oom.Miss true q1192 → Oom.Miss true q1217 → False) (q1218 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1216 (Oom.dot
     (Int.ofNat 1) q1193 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1216 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q1219 : Oom.Miss true q677) (q1220 : Oom.Miss true q857)
     (q1221 : Oom.Miss true q1192) (q1222 : Oom.Miss true q1194) => have q1224 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 4) q856 rfl q1220 :); have q1225 := (fun (q1223 : Oom.Miss true q1217) => q1214 q1219 q1224 q1221 q1223 :);
     have q1235 := (fun (q1226 : Oom.Holds true q1217) => have q1230 := (Oom.fuse_pos _ _ _ _ _ _ q1229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1222 q1226 :); have q1234 := (Oom.fuse_pos _ _ _ _ _ _ q1233
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1220 q1226 :); (q1218 q1230 q1234 :) :); (Oom.pivot _ _ q1225 q1235 :)
   let q1238 := Oom.L q19
   let q1239 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1238 q626)
   have q1248 := Oom.fuse_left _ _ _ _ _ _ q926 q1216 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1249 := Oom.fuse_cancel _ _ _ _ _ _ q1248 q1238 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1250 := Oom.fuse_both _ _ _ _ _ _ q1249 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1254 := fun (q1237 : Oom.Miss true q677 → Oom.Miss true q1239 → Oom.Miss true q1215 → False) (q1240 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1238 (Oom.dot
     (Int.ofNat 1) q961 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1238 (Oom.dot (Int.ofNat 1) q1216 Oom.dotZ))) → False) (q1241 : Oom.Miss true q677) (q1242 : Oom.Miss true q1215)
     (q1243 : Oom.Miss true q1192) (q1244 : Oom.Miss true q1217) => have q1246 := (fun (q1245 : Oom.Miss true q1239) => q1237 q1241 q1245 q1242 :); have q1253 := (fun (q1247 : Oom.Holds true q1239) =>
     have q1251 := (Oom.fuse_pos _ _ _ _ _ _ q1250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1244 q1247 :); (q1240 (@Oom.fuse_pos _ _ _ _ q1239 q1192 (@Oom.fuse_both _ _ _ _ _ q964
     (@Oom.fuse_cancel _ _ _ _ q626 q964 q1204 q1238 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1243 q1247) q1251 :) :);
     (Oom.pivot _ _ q1246 q1253 :)
   let q1256 := Oom.L q20
   let q1257 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1256 q626)
   have q1265 := Oom.fuse_left _ _ _ _ _ _ q926 q1238 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1266 := Oom.fuse_cancel _ _ _ _ _ _ q1265 q1256 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1267 := Oom.fuse_both _ _ _ _ _ _ q1266 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1271 := fun (q1255 : Oom.Miss true q677 → Oom.Miss true q1257 → False) (q1258 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1256 (Oom.dot (Int.ofNat 1) q1238 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1256 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q1259 : Oom.Miss true q677) (q1260 : Oom.Miss true q1239) (q1261 : Oom.Miss true q1215) => have q1263 := (fun
     (q1262 : Oom.Miss true q1257) => q1255 q1259 q1262 :); have q1270 := (fun (q1264 : Oom.Holds true q1257) => have q1268 := (Oom.fuse_pos _ _ _ _ _ _ q1267 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1260 q1264 :); (q1258 q1268 (@Oom.fuse_pos _ _ _ _ q1257 q1215 (@Oom.fuse_both _ _ _ _ _ q856 (@Oom.fuse_cancel _ _ _ _ q626 q856 q1231 q1256 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1261 q1264) :) :); (Oom.pivot _ _ q1263 q1270 :)
   let q1273 := Oom.L q43
   let q1274 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1273 (Oom.dot (Int.ofNat 1) q1256 Oom.dotZ))
   have q1281 := Oom.fuse_right _ _ _ _ _ _ q866 q1256 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1282 := Oom.fuse_cancel _ _ _ _ _ _ q1281 q1273 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1283 := Oom.fuse_both _ _ _ _ _ _ q1282 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1286 := fun (q1272 : Oom.Miss false q1274 → False) (q1275 : Oom.Miss true q677 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1273 q626)) → False) (q1276 : Oom.Miss true q677)
     (q1277 : Oom.Miss true q1257) => have q1279 := (fun (q1278 : Oom.Miss false q1274) => q1272 q1278 :); have q1285 := (fun (q1280 : Oom.Holds false q1274) => have q1284 := (Oom.fuse_pos _ _ _ _ _ _ q1283 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1277 q1280 :); (q1275 q1276 q1284 :) :); (Oom.pivot _ _ q1279 q1285 :)
   have q1287 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q43))
   have q1288 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q42))
   let q1289 := peak fun (i : Fin t) => q40
   let q1290 := Nat.card (Fin t) * q1289
   have q1291 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1290))
   have q1293 := Oom.Laws.L_leRow _ _ (peak_le (fun (q1292 : Fin t) => Nat.le_refl q40))
   have q1294 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q40))
   have q1295 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q39))
   have q1296 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q38))
   let q1297 := q1032 * peak fun (i : Fin m) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
   have q1298 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1297))
   have q1300 := peak_le (fun (q1299 : Fin m) => Nat.le_refl (0 + 0))
   have q1301 := Oom.fuse_left _ _ _ _ _ _ q84 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1302 := Oom.L (peak fun (i : Fin m) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
   have q1303 := Oom.fuse_cancel _ _ _ _ _ _ q1301 q1302 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1304 := Oom.fuse_both _ _ _ _ _ _ q1303 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1305 := Oom.fuse_both _ _ _ _ _ _ q1133 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1306 := Oom.fuse_pos _ _ _ _ _ _ q1305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1132)
   have q1307 := Oom.fuse_neg _ _ _ _ _ _ q1304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1306
   have q1308 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1302 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1300) q1307
   have q1309 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1302 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1310 := Oom.fuse_both _ _ _ _ _ _ q1309 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1311 := Oom.fuse_pos _ _ _ _ _ _ q1310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1308)
   let q1312 := Oom.L q1297
   let q1313 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1312 Oom.dotZ)
   have q1314 := Oom.FM.Forward.constImp (Oom.Miss false q1313) _ q1311
   have q1315 := Oom.FM.Forward.lift2 (Oom.Miss false q1313) _ _ (And.right q1298) (@Oom.FM.Forward.trivialImp _) q1314
   have q1316 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1312 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1317 := Oom.fuse_both _ _ _ _ _ _ q1316 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1318 := Oom.fuse_pos _ _ _ _ _ _ q1317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1315)
   have q1319 := Oom.fuse_left _ _ _ _ _ _ q84 q1312 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1320 := @Oom.L (@Finset.sum (Fin m) ℕ _ (@Finset.univ (Fin m) (Fintype.ofFinite (Fin m))) (fun i => 0 + 0))
   have q1321 := Oom.fuse_cancel _ _ _ _ _ _ q1319 q1320 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1322 := Oom.fuse_both _ _ _ _ _ _ q1321 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1323 := Oom.fuse_neg _ _ _ _ _ _ q1322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1318
   have q1324 := @Oom.sum_bound (Fin m) (Fintype.ofFinite (Fin m)) (fun i => 0 + 0)
   have q1325 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1320 (Oom.dot (Int.ofNat 1) q1312 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1324) q1323
   have q1326 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1320 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1327 := Oom.fuse_both _ _ _ _ _ _ q1326 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1328 := Oom.fuse_pos _ _ _ _ _ _ q1327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1325)
   have q1329 := Oom.fuse_left _ _ _ _ _ _ q84 q1320 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1330 := Oom.L q37
   have q1331 := Oom.fuse_cancel _ _ _ _ _ _ q1329 q1330 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1332 := Oom.fuse_both _ _ _ _ _ _ q1331 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1333 := Oom.fuse_neg _ _ _ _ _ _ q1332 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1328
   have q1334 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1330 (Oom.dot (Int.ofNat 1) q1320 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q37 _ (@Oom.eq_le q37 _ rfl)) q1333
   have q1335 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1330 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1336 := Oom.fuse_both _ _ _ _ _ _ q1335 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1337 := Oom.fuse_pos _ _ _ _ _ _ q1336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1334)
   have q1338 := Oom.fuse_left _ _ _ _ _ _ q84 q1330 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1339 := Oom.L q38
   have q1340 := Oom.fuse_cancel _ _ _ _ _ _ q1338 q1339 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1341 := Oom.fuse_both _ _ _ _ _ _ q1340 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1342 := Oom.fuse_neg _ _ _ _ _ _ q1341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1337
   have q1343 := @Eq.refl ℕ (@Finset.sum (Fin m) ℕ _ (@Finset.univ (Fin m) (Fintype.ofFinite (Fin m))) (fun i => 0))
   have q1344 := Oom.eq_le (tally fun (i : Fin m) => OfNat.ofNat (nat_lit 0)) _ q1343
   have q1345 := @Oom.sum_bound (Fin m) (Fintype.ofFinite (Fin m)) (fun i => 0)
   have q1346 := @Eq.refl ℕ (q1032 * peak fun (i : Fin m) => OfNat.ofNat (nat_lit 0))
   have q1347 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q1346))
   have q1349 := Oom.Laws.L_leRow _ _ (peak_le (fun (q1348 : Fin m) => Nat.le_refl 0))
   let q1350 := Oom.L (peak fun (i : Fin m) => OfNat.ofNat (nat_lit 0))
   have q1351 := Oom.fuse_cancel _ _ _ _ _ _ q1121 q1350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1352 := Oom.fuse_both _ _ _ _ _ _ q1351 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1353 := Oom.fuse_neg _ _ _ _ _ _ q1352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1125
   have q1354 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1350 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ q1349 q1353
   have q1355 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1350 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1356 := Oom.fuse_both _ _ _ _ _ _ q1355 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1357 := Oom.fuse_pos _ _ _ _ _ _ q1356 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1354)
   let q1358 := Oom.L (q1032 * peak fun (i : Fin m) => OfNat.ofNat (nat_lit 0))
   let q1359 := Oom.dot (Int.negSucc (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1358 Oom.dotZ)
   have q1360 := Oom.FM.Forward.constImp (Oom.Miss false q1359) _ q1357
   have q1361 := Oom.FM.Forward.lift2 (Oom.Miss false q1359) _ _ q1347 (@Oom.FM.Forward.trivialImp _) q1360
   have q1362 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1358 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1363 := Oom.fuse_both _ _ _ _ _ _ q1362 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1364 := Oom.fuse_pos _ _ _ _ _ _ q1363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1361)
   have q1365 := Oom.fuse_left _ _ _ _ _ _ q84 q1358 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1366 := @Oom.L (@Finset.sum (Fin m) ℕ _ (@Finset.univ (Fin m) (Fintype.ofFinite (Fin m))) (fun i => 0))
   have q1367 := Oom.fuse_cancel _ _ _ _ _ _ q1365 q1366 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1368 := Oom.fuse_both _ _ _ _ _ _ q1367 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1369 := Oom.fuse_neg _ _ _ _ _ _ q1368 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1364
   have q1370 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1366 (Oom.dot (Int.ofNat 1) q1358 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1345) q1369
   have q1371 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1366 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1372 := Oom.fuse_both _ _ _ _ _ _ q1371 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1373 := Oom.fuse_pos _ _ _ _ _ _ q1372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1370)
   have q1374 := Oom.fuse_left _ _ _ _ _ _ q84 q1366 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1375 := Oom.L (tally fun (i : Fin m) => OfNat.ofNat (nat_lit 0))
   have q1376 := Oom.fuse_cancel _ _ _ _ _ _ q1374 q1375 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1377 := Oom.fuse_both _ _ _ _ _ _ q1376 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1378 := Oom.fuse_neg _ _ _ _ _ _ q1377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1373
   have q1379 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1375 (Oom.dot (Int.ofNat 1) q1366 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1344) q1378
   have q1380 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1375 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1381 := Oom.fuse_both _ _ _ _ _ _ q1380 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1382 := Oom.fuse_pos _ _ _ _ _ _ q1381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1379)
   have q1383 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1339 Oom.dotZ))) _ q1382
   have q1384 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1339 (Oom.dot (Int.ofNat 1) q1330 Oom.dotZ)))) _ _ (And.right q1296) q1342 q1383
   have q1385 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1339 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1386 := Oom.fuse_both _ _ _ _ _ _ q1385 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1387 := Oom.fuse_pos _ _ _ _ _ _ q1386 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1384)
   have q1388 := Oom.fuse_left _ _ _ _ _ _ q84 q1339 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1389 := Oom.L q39
   have q1390 := Oom.fuse_cancel _ _ _ _ _ _ q1388 q1389 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1391 := Oom.fuse_both _ _ _ _ _ _ q1390 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1392 := Oom.fuse_neg _ _ _ _ _ _ q1391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1387
   have q1393 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1389 (Oom.dot (Int.ofNat 1) q1339 Oom.dotZ)))) _ _ (And.right q1295) q1392 (@Oom.FM.Forward.constImp _ _
     (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q1335 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl)
     (Oom.FM.Forward.toHolds _ _ q1334)))
   have q1394 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1389 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1395 := Oom.fuse_both _ _ _ _ _ _ q1394 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1396 := Oom.fuse_pos _ _ _ _ _ _ q1395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1393)
   let q1397 := Oom.L q40
   have q1398 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1397 Oom.dotZ))) _ q1396
   have q1399 := Oom.fuse_cancel _ _ _ _ _ _ q1121 q1397 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1400 := Oom.fuse_both _ _ _ _ _ _ q1399 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1401 := Oom.fuse_neg _ _ _ _ _ _ q1400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1125
   have q1402 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1397 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1294) q1401 q1398
   have q1403 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1397 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1404 := Oom.fuse_both _ _ _ _ _ _ q1403 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1405 := Oom.fuse_pos _ _ _ _ _ _ q1404 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1402)
   have q1406 := Oom.fuse_left _ _ _ _ _ _ q84 q1397 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1407 := Oom.L q1289
   have q1408 := Oom.fuse_cancel _ _ _ _ _ _ q1406 q1407 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1409 := Oom.fuse_both _ _ _ _ _ _ q1408 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1410 := Oom.fuse_neg _ _ _ _ _ _ q1409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1405
   have q1411 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1407 (Oom.dot (Int.ofNat 1) q1397 Oom.dotZ)))) _ q1293 q1410
   have q1412 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1407 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1413 := Oom.fuse_both _ _ _ _ _ _ q1412 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1414 := Oom.fuse_pos _ _ _ _ _ _ q1413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1411)
   let q1415 := Oom.L q1290
   let q1416 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1415 Oom.dotZ)
   have q1417 := Oom.FM.Forward.constImp (Oom.Miss false q1416) _ q1414
   have q1418 := Oom.FM.Forward.lift2 (Oom.Miss false q1416) _ _ (And.right q1291) (@Oom.FM.Forward.trivialImp _) q1417
   have q1419 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1415 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1420 := Oom.fuse_both _ _ _ _ _ _ q1419 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1421 := Oom.fuse_pos _ _ _ _ _ _ q1420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1418)
   have q1422 := Oom.fuse_left _ _ _ _ _ _ q84 q1415 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1423 := @Oom.L (@Finset.sum (Fin t) ℕ _ (@Finset.univ (Fin t) (Fintype.ofFinite (Fin t))) (fun i => q40))
   have q1424 := Oom.fuse_cancel _ _ _ _ _ _ q1422 q1423 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1425 := Oom.fuse_both _ _ _ _ _ _ q1424 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1426 := Oom.fuse_neg _ _ _ _ _ _ q1425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1421
   have q1427 := @Oom.sum_bound (Fin t) (Fintype.ofFinite (Fin t)) (fun i => q40)
   have q1428 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1423 (Oom.dot (Int.ofNat 1) q1415 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1427) q1426
   have q1429 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1423 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1430 := Oom.fuse_both _ _ _ _ _ _ q1429 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1431 := Oom.fuse_pos _ _ _ _ _ _ q1430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1428)
   have q1432 := Oom.fuse_left _ _ _ _ _ _ q84 q1423 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1433 := Oom.L q41
   have q1434 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1433 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1435 := Oom.fuse_both _ _ _ _ _ _ q1434 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1436 := Oom.fuse_neg _ _ _ _ _ _ q1435 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1431
   have q1437 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1433 (Oom.dot (Int.ofNat 1) q1423 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q41 _ (@Oom.eq_le q41 _ rfl)) q1436
   have q1438 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1433 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1439 := Oom.fuse_both _ _ _ _ _ _ q1438 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1440 := Oom.fuse_pos _ _ _ _ _ _ q1439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1437)
   have q1441 := Oom.fuse_left _ _ _ _ _ _ q84 q1433 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1442 := Oom.L q42
   have q1443 := Oom.fuse_cancel _ _ _ _ _ _ q1441 q1442 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1444 := Oom.fuse_both _ _ _ _ _ _ q1443 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1445 := Oom.fuse_neg _ _ _ _ _ _ q1444 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1440
   have q1446 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q34))
   have q1447 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q33))
   let q1448 := peak fun (i : Fin B) => q31
   let q1449 := Nat.card (Fin B) * q1448
   have q1450 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1449))
   have q1452 := Oom.Laws.L_leRow _ _ (peak_le (fun (q1451 : Fin B) => Nat.le_refl q31))
   have q1453 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q31))
   have q1454 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q30))
   have q1455 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q29))
   let q1456 := Nat.card (Fin b) * peak fun (i : Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
   have q1457 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1456))
   have q1459 := peak_le (fun (q1458 : Fin b) => Nat.le_refl (0 + 0))
   let q1460 := Oom.L (peak fun (i : Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
   have q1461 := Oom.fuse_cancel _ _ _ _ _ _ q1301 q1460 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1462 := Oom.fuse_both _ _ _ _ _ _ q1461 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1463 := Oom.fuse_neg _ _ _ _ _ _ q1462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1306
   have q1464 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1460 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1459) q1463
   have q1465 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1460 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1466 := Oom.fuse_both _ _ _ _ _ _ q1465 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1467 := Oom.fuse_pos _ _ _ _ _ _ q1466 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1464)
   let q1468 := Oom.L q1456
   let q1469 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1468 Oom.dotZ)
   have q1470 := Oom.FM.Forward.constImp (Oom.Miss false q1469) _ q1467
   have q1471 := Oom.FM.Forward.lift2 (Oom.Miss false q1469) _ _ (And.right q1457) (@Oom.FM.Forward.trivialImp _) q1470
   have q1472 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1468 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1473 := Oom.fuse_both _ _ _ _ _ _ q1472 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1474 := Oom.fuse_pos _ _ _ _ _ _ q1473 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1471)
   have q1475 := Oom.fuse_left _ _ _ _ _ _ q84 q1468 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1476 := @Oom.L (@Finset.sum (Fin b) ℕ _ (@Finset.univ (Fin b) (Fintype.ofFinite (Fin b))) (fun i => 0 + 0))
   have q1477 := Oom.fuse_cancel _ _ _ _ _ _ q1475 q1476 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1478 := Oom.fuse_both _ _ _ _ _ _ q1477 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1479 := Oom.fuse_neg _ _ _ _ _ _ q1478 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1474
   have q1480 := @Oom.sum_bound (Fin b) (Fintype.ofFinite (Fin b)) (fun i => 0 + 0)
   have q1481 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1476 (Oom.dot (Int.ofNat 1) q1468 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1480) q1479
   have q1482 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1476 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1483 := Oom.fuse_both _ _ _ _ _ _ q1482 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1484 := Oom.fuse_pos _ _ _ _ _ _ q1483 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1481)
   have q1485 := Oom.fuse_left _ _ _ _ _ _ q84 q1476 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1486 := Oom.L q23
   have q1487 := Oom.fuse_cancel _ _ _ _ _ _ q1485 q1486 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1488 := Oom.fuse_both _ _ _ _ _ _ q1487 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1489 := Oom.fuse_neg _ _ _ _ _ _ q1488 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1484
   have q1490 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1486 (Oom.dot (Int.ofNat 1) q1476 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q23 _ (@Oom.eq_le q23 _ rfl)) q1489
   have q1491 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1486 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1492 := Oom.fuse_both _ _ _ _ _ _ q1491 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1493 := Oom.fuse_pos _ _ _ _ _ _ q1492 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1490)
   have q1494 := Oom.fuse_left _ _ _ _ _ _ q84 q1486 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1495 := Oom.L q29
   have q1496 := Oom.fuse_cancel _ _ _ _ _ _ q1494 q1495 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1497 := Oom.fuse_both _ _ _ _ _ _ q1496 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1498 := Oom.fuse_neg _ _ _ _ _ _ q1497 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1493
   have q1499 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1495 (Oom.dot (Int.ofNat 1) q1486 Oom.dotZ)))) _ _ (And.right q1455) q1498 (@Oom.FM.Forward.constImp _ _
     (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q1491 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl)
     (Oom.FM.Forward.toHolds _ _ q1490)))
   have q1500 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1495 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1501 := Oom.fuse_both _ _ _ _ _ _ q1500 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1502 := Oom.fuse_pos _ _ _ _ _ _ q1501 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1499)
   have q1503 := Oom.fuse_left _ _ _ _ _ _ q84 q1495 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1504 := Oom.L q30
   have q1505 := Oom.fuse_cancel _ _ _ _ _ _ q1503 q1504 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1506 := Oom.fuse_both _ _ _ _ _ _ q1505 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1507 := Oom.fuse_neg _ _ _ _ _ _ q1506 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1502
   have q1508 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1504 (Oom.dot (Int.ofNat 1) q1495 Oom.dotZ)))) _ _ (And.right q1454) q1507 (@Oom.FM.Forward.constImp _ _ q767)
   have q1509 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1504 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1510 := Oom.fuse_both _ _ _ _ _ _ q1509 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1511 := Oom.fuse_pos _ _ _ _ _ _ q1510 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1508)
   let q1512 := Oom.L q31
   have q1513 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1512 Oom.dotZ))) _ q1511
   have q1514 := Oom.fuse_cancel _ _ _ _ _ _ q1121 q1512 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1515 := Oom.fuse_both _ _ _ _ _ _ q1514 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1516 := Oom.fuse_neg _ _ _ _ _ _ q1515 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1125
   have q1517 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1512 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1453) q1516 q1513
   have q1518 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1512 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1519 := Oom.fuse_both _ _ _ _ _ _ q1518 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1520 := Oom.fuse_pos _ _ _ _ _ _ q1519 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1517)
   have q1521 := Oom.fuse_left _ _ _ _ _ _ q84 q1512 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1522 := Oom.L q1448
   have q1523 := Oom.fuse_cancel _ _ _ _ _ _ q1521 q1522 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1524 := Oom.fuse_both _ _ _ _ _ _ q1523 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1525 := Oom.fuse_neg _ _ _ _ _ _ q1524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1520
   have q1526 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1522 (Oom.dot (Int.ofNat 1) q1512 Oom.dotZ)))) _ q1452 q1525
   have q1527 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1522 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1528 := Oom.fuse_both _ _ _ _ _ _ q1527 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1529 := Oom.fuse_pos _ _ _ _ _ _ q1528 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1526)
   let q1530 := Oom.L q1449
   let q1531 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1530 Oom.dotZ)
   have q1532 := Oom.FM.Forward.constImp (Oom.Miss false q1531) _ q1529
   have q1533 := Oom.FM.Forward.lift2 (Oom.Miss false q1531) _ _ (And.right q1450) (@Oom.FM.Forward.trivialImp _) q1532
   have q1534 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1530 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1535 := Oom.fuse_both _ _ _ _ _ _ q1534 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1536 := Oom.fuse_pos _ _ _ _ _ _ q1535 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1533)
   have q1537 := Oom.fuse_left _ _ _ _ _ _ q84 q1530 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1538 := @Oom.L (@Finset.sum (Fin B) ℕ _ (@Finset.univ (Fin B) (Fintype.ofFinite (Fin B))) (fun i => q31))
   have q1539 := Oom.fuse_cancel _ _ _ _ _ _ q1537 q1538 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1540 := Oom.fuse_both _ _ _ _ _ _ q1539 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1541 := Oom.fuse_neg _ _ _ _ _ _ q1540 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1536
   have q1542 := @Oom.sum_bound (Fin B) (Fintype.ofFinite (Fin B)) (fun i => q31)
   have q1543 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1538 (Oom.dot (Int.ofNat 1) q1530 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1542) q1541
   have q1544 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1538 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1545 := Oom.fuse_both _ _ _ _ _ _ q1544 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1546 := Oom.fuse_pos _ _ _ _ _ _ q1545 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1543)
   have q1547 := Oom.fuse_left _ _ _ _ _ _ q84 q1538 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1548 := Oom.L q32
   have q1549 := Oom.fuse_cancel _ _ _ _ _ _ q1547 q1548 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1550 := Oom.fuse_both _ _ _ _ _ _ q1549 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1551 := Oom.fuse_neg _ _ _ _ _ _ q1550 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1546
   have q1552 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1548 (Oom.dot (Int.ofNat 1) q1538 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q32 _ (@Oom.eq_le q32 _ rfl)) q1551
   have q1553 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1548 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1554 := Oom.fuse_both _ _ _ _ _ _ q1553 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1555 := Oom.fuse_pos _ _ _ _ _ _ q1554 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1552)
   have q1556 := Oom.fuse_left _ _ _ _ _ _ q84 q1548 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1557 := Oom.L q33
   have q1558 := Oom.fuse_cancel _ _ _ _ _ _ q1556 q1557 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1559 := Oom.fuse_both _ _ _ _ _ _ q1558 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1560 := Oom.fuse_neg _ _ _ _ _ _ q1559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1555
   let q1561 := peak fun (i : Fin B) => q27
   let q1562 := Nat.card (Fin B) * q1561
   have q1563 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1562))
   have q1565 := Oom.Laws.L_leRow _ _ (peak_le (fun (q1564 : Fin B) => Nat.le_refl q27))
   have q1566 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q27))
   have q1567 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q26))
   have q1568 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q25))
   let q1569 := peak fun (i : Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0)
   let q1570 := Nat.card (Fin b) * q1569
   have q1571 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1570))
   have q1573 := fun (q1572 : Fin b) => Nat.le_refl (0 + 0 + (0 + 0) + 0)
   have q1574 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + (0 + 0) + 0))
   have q1575 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + (0 + 0)))
   have q1576 := Oom.fuse_cancel _ _ _ _ _ _ q1301 (Oom.L (0 + 0 + (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1577 := Oom.fuse_both _ _ _ _ _ _ q1576 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1578 := Oom.fuse_neg _ _ _ _ _ _ q1577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1306
   have q1579 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0))) Oom.dotZ))) _ q1135
   have q1580 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)))) _ _ (And.right (And.right q1575)) q1578 q1579
   have q1581 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L (0 + 0 + (0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1582 := Oom.fuse_both _ _ _ _ _ _ q1581 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1583 := Oom.fuse_pos _ _ _ _ _ _ q1582 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1580)
   have q1584 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0) + 0)) Oom.dotZ))) _ q1583
   have q1585 := Oom.fuse_cancel _ _ _ _ _ _ q1121 (Oom.L (0 + 0 + (0 + 0) + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1586 := Oom.fuse_both _ _ _ _ _ _ q1585 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1587 := Oom.fuse_neg _ _ _ _ _ _ q1586 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1125
   have q1588 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0) + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right (And.right q1574)) q1587 q1584
   have q1589 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L (0 + 0 + (0 + 0) + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1590 := Oom.fuse_both _ _ _ _ _ _ q1589 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1591 := Oom.fuse_pos _ _ _ _ _ _ q1590 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1588)
   have q1592 := Oom.fuse_left _ _ _ _ _ _ q84 (Oom.L (0 + 0 + (0 + 0) + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1593 := Oom.L q1569
   have q1594 := Oom.fuse_cancel _ _ _ _ _ _ q1592 q1593 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1595 := Oom.fuse_both _ _ _ _ _ _ q1594 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1596 := Oom.fuse_neg _ _ _ _ _ _ q1595 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1591
   have q1597 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1593 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + (0 + 0) + 0)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q1573)) q1596
   have q1598 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1593 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1599 := Oom.fuse_both _ _ _ _ _ _ q1598 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1600 := Oom.fuse_pos _ _ _ _ _ _ q1599 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1597)
   let q1601 := Oom.L q1570
   let q1602 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1601 Oom.dotZ)
   have q1603 := Oom.FM.Forward.constImp (Oom.Miss false q1602) _ q1600
   have q1604 := Oom.FM.Forward.lift2 (Oom.Miss false q1602) _ _ (And.right q1571) (@Oom.FM.Forward.trivialImp _) q1603
   have q1605 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1601 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1606 := Oom.fuse_both _ _ _ _ _ _ q1605 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1607 := Oom.fuse_pos _ _ _ _ _ _ q1606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1604)
   have q1608 := Oom.fuse_left _ _ _ _ _ _ q84 q1601 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1609 := @Oom.L (@Finset.sum (Fin b) ℕ _ (@Finset.univ (Fin b) (Fintype.ofFinite (Fin b))) (fun i => 0 + 0 + (0 + 0) + 0))
   have q1610 := Oom.fuse_cancel _ _ _ _ _ _ q1608 q1609 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1611 := Oom.fuse_both _ _ _ _ _ _ q1610 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1612 := Oom.fuse_neg _ _ _ _ _ _ q1611 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1607
   have q1613 := @Oom.sum_bound (Fin b) (Fintype.ofFinite (Fin b)) (fun i => 0 + 0 + (0 + 0) + 0)
   have q1614 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1609 (Oom.dot (Int.ofNat 1) q1601 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1613) q1612
   have q1615 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1609 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1616 := Oom.fuse_both _ _ _ _ _ _ q1615 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1617 := Oom.fuse_pos _ _ _ _ _ _ q1616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1614)
   have q1618 := Oom.fuse_left _ _ _ _ _ _ q84 q1609 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1619 := Oom.L q24
   have q1620 := Oom.fuse_cancel _ _ _ _ _ _ q1618 q1619 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1621 := Oom.fuse_both _ _ _ _ _ _ q1620 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1622 := Oom.fuse_neg _ _ _ _ _ _ q1621 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1617
   have q1623 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1619 (Oom.dot (Int.ofNat 1) q1609 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q24 _ (@Oom.eq_le q24 _ rfl)) q1622
   have q1624 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1619 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1625 := Oom.fuse_both _ _ _ _ _ _ q1624 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1626 := Oom.fuse_pos _ _ _ _ _ _ q1625 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1623)
   have q1627 := Oom.fuse_left _ _ _ _ _ _ q84 q1619 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1628 := Oom.L q25
   have q1629 := Oom.fuse_cancel _ _ _ _ _ _ q1627 q1628 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1630 := Oom.fuse_both _ _ _ _ _ _ q1629 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1631 := Oom.fuse_neg _ _ _ _ _ _ q1630 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1626
   have q1632 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1628 (Oom.dot (Int.ofNat 1) q1619 Oom.dotZ)))) _ _ (And.right q1568) q1631 (@Oom.FM.Forward.constImp _ _
     (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q1491 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl)
     (Oom.FM.Forward.toHolds _ _ q1490)))
   have q1633 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1628 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1634 := Oom.fuse_both _ _ _ _ _ _ q1633 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1635 := Oom.fuse_pos _ _ _ _ _ _ q1634 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1632)
   have q1636 := Oom.fuse_left _ _ _ _ _ _ q84 q1628 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1637 := Oom.L q26
   have q1638 := Oom.fuse_cancel _ _ _ _ _ _ q1636 q1637 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1639 := Oom.fuse_both _ _ _ _ _ _ q1638 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1640 := Oom.fuse_neg _ _ _ _ _ _ q1639 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1635
   have q1641 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1637 (Oom.dot (Int.ofNat 1) q1628 Oom.dotZ)))) _ _ (And.right q1567) q1640 (@Oom.FM.Forward.constImp _ _ q767)
   have q1642 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1637 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1643 := Oom.fuse_both _ _ _ _ _ _ q1642 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1644 := Oom.fuse_pos _ _ _ _ _ _ q1643 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1641)
   let q1645 := Oom.L q27
   have q1646 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1645 Oom.dotZ))) _ q1644
   have q1647 := Oom.fuse_cancel _ _ _ _ _ _ q1121 q1645 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1648 := Oom.fuse_both _ _ _ _ _ _ q1647 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1649 := Oom.fuse_neg _ _ _ _ _ _ q1648 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1125
   have q1650 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1645 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1566) q1649 q1646
   have q1651 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1645 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1652 := Oom.fuse_both _ _ _ _ _ _ q1651 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1653 := Oom.fuse_pos _ _ _ _ _ _ q1652 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1650)
   have q1654 := Oom.fuse_left _ _ _ _ _ _ q84 q1645 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1655 := Oom.L q1561
   have q1656 := Oom.fuse_cancel _ _ _ _ _ _ q1654 q1655 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1657 := Oom.fuse_both _ _ _ _ _ _ q1656 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1658 := Oom.fuse_neg _ _ _ _ _ _ q1657 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1653
   have q1659 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1655 (Oom.dot (Int.ofNat 1) q1645 Oom.dotZ)))) _ q1565 q1658
   have q1660 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1655 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1661 := Oom.fuse_both _ _ _ _ _ _ q1660 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1662 := Oom.fuse_pos _ _ _ _ _ _ q1661 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1659)
   let q1663 := Oom.L q1562
   let q1664 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1663 Oom.dotZ)
   have q1665 := Oom.FM.Forward.constImp (Oom.Miss false q1664) _ q1662
   have q1666 := Oom.FM.Forward.lift2 (Oom.Miss false q1664) _ _ (And.right q1563) (@Oom.FM.Forward.trivialImp _) q1665
   have q1667 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1663 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1668 := Oom.fuse_both _ _ _ _ _ _ q1667 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1669 := Oom.fuse_pos _ _ _ _ _ _ q1668 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1666)
   have q1670 := Oom.fuse_left _ _ _ _ _ _ q84 q1663 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1671 := @Oom.L (@Finset.sum (Fin B) ℕ _ (@Finset.univ (Fin B) (Fintype.ofFinite (Fin B))) (fun i => q27))
   have q1672 := Oom.fuse_cancel _ _ _ _ _ _ q1670 q1671 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1673 := Oom.fuse_both _ _ _ _ _ _ q1672 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1674 := Oom.fuse_neg _ _ _ _ _ _ q1673 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1669
   have q1675 := @Oom.sum_bound (Fin B) (Fintype.ofFinite (Fin B)) (fun i => q27)
   have q1676 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1671 (Oom.dot (Int.ofNat 1) q1663 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1675) q1674
   have q1677 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1671 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1678 := Oom.fuse_both _ _ _ _ _ _ q1677 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1679 := Oom.fuse_pos _ _ _ _ _ _ q1678 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1676)
   have q1680 := Oom.fuse_left _ _ _ _ _ _ q84 q1671 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1681 := Oom.L q28
   have q1682 := Oom.fuse_cancel _ _ _ _ _ _ q1680 q1681 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1683 := Oom.fuse_both _ _ _ _ _ _ q1682 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1684 := Oom.fuse_neg _ _ _ _ _ _ q1683 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1679
   have q1685 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1681 (Oom.dot (Int.ofNat 1) q1671 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q28 _ (@Oom.eq_le q28 _ rfl)) q1684
   have q1686 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1681 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1687 := Oom.fuse_both _ _ _ _ _ _ q1686 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1688 := Oom.fuse_pos _ _ _ _ _ _ q1687 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1685)
   have q1689 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1557 Oom.dotZ))) _ q1688
   have q1690 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1557 (Oom.dot (Int.ofNat 1) q1548 Oom.dotZ)))) _ _ (And.right q1447) q1560 q1689
   have q1691 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1557 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1692 := Oom.fuse_both _ _ _ _ _ _ q1691 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1693 := Oom.fuse_pos _ _ _ _ _ _ q1692 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1690)
   let q1694 := Oom.L q34
   have q1695 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1694 Oom.dotZ))) _ q1693
   have q1696 := Oom.fuse_cancel _ _ _ _ _ _ q1121 q1694 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1697 := Oom.fuse_both _ _ _ _ _ _ q1696 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1698 := Oom.fuse_neg _ _ _ _ _ _ q1697 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1125
   have q1699 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1694 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1446) q1698 q1695
   have q1700 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1694 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1701 := Oom.fuse_both _ _ _ _ _ _ q1700 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1702 := Oom.fuse_pos _ _ _ _ _ _ q1701 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1699)
   have q1703 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1442 Oom.dotZ))) _ q1702
   have q1704 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1442 (Oom.dot (Int.ofNat 1) q1433 Oom.dotZ)))) _ _ (And.right q1288) q1445 q1703
   have q1705 := Oom.fuse_cancel _ _ _ _ _ _ q88 q1442 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1706 := Oom.fuse_both _ _ _ _ _ _ q1705 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1707 := Oom.fuse_pos _ _ _ _ _ _ q1706 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1704)
   have q1708 := Oom.FM.Forward.constImp (Oom.Miss false q1274) _ q1707
   have q1709 := Oom.FM.Forward.lift2 (Oom.Miss false q1274) _ _ (And.left q1287) (@Oom.FM.Forward.trivialImp _) q1708
   let q1711 := Oom.L q44
   let q1712 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1711 q626)
   have q1718 := Oom.fuse_left _ _ _ _ _ _ q926 q674 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1719 := Oom.fuse_cancel _ _ _ _ _ _ q1718 q1711 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1720 := Oom.fuse_both _ _ _ _ _ _ q1719 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1722 := Oom.fuse_left _ _ _ _ _ _ q926 q1273 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1723 := Oom.fuse_cancel _ _ _ _ _ _ q1722 q1711 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1724 := Oom.fuse_both _ _ _ _ _ _ q1723 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1728 := fun (q1710 : Oom.Miss true q1712 → False) (q1713 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1711 (Oom.dot (Int.ofNat 1) q674 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1711 (Oom.dot (Int.ofNat 1) q1273 Oom.dotZ))) → False) (q1714 : Oom.Miss true q677) (q1715 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1273 q626))) => have q1726 := (fun
     (q1717 : Oom.Holds true q1712) => have q1721 := (Oom.fuse_pos _ _ _ _ _ _ q1720 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1714 q1717 :); have q1725 := (Oom.fuse_pos _ _ _ _ _ _ q1724 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1715 q1717 :); (q1713 q1721 q1725 :) :); (Oom.pivot _ _ (fun (q1716 : Oom.Miss true q1712) => q1710 q1716) q1726 :)
   have q1732 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q44))
   have q1734 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q20))
   have q1735 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q19))
   have q1737 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q18))
   have q1738 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q17))
   have q1744 := fun (q1741 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q941 (Oom.dot (Int.ofNat 1) q914 (Oom.dot (Int.ofNat 1) q771 Oom.dotZ))))) (q1742 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q941 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q9 q10 rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q941 _ _ _ (@Oom.Order.step _ _ q771 q914 _ _ rfl) rfl) q1741) q1742
   have q1745 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
   have q1752 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ hb))
   let q1755 := Oom.L (Nat.clog 2 t * 128)
   have q1757 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 t * 128))
   have q1759 := fun (q1754 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1755 (Oom.dot (Int.ofNat 1) (Oom.L 128) q338)))) (q1756 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1755 Oom.dotZ))) => And.left q1757 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1755 _ _ _ (@Oom.Order.step _ _ q337 _ _ q338 rfl) rfl) q1754) q1756
   have q1760 := Oom.fuse_cancel _ _ _ _ _ _ q84 q337 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1761 := Oom.fuse_left _ _ _ _ _ _ q1760 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1762 := Oom.fuse_cancel _ _ _ _ _ _ q1761 q1755 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1763 := Oom.fuse_both _ _ _ _ _ _ q1762 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q1764 := Oom.fuse_neg _ _ _ _ _ _ q1763 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q88 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 128 rfl 7 (@Eq.refl Bool true))))
   have q1765 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 11)
   have q1766 := Oom.fuse_cancel _ _ _ _ _ _ q1765 q337 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1767 := Oom.fuse_both _ _ _ _ _ _ q1766 Oom.dotU (Int.negSucc 7) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q1768 := Oom.fuse_pos _ _ _ _ _ _ q1767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q752
   have q1769 := Oom.fuse_cancel _ _ _ _ _ _ q1082 q1755 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1770 := Oom.fuse_both _ _ _ _ _ _ q1769 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
   have q1771 := Oom.fuse_neg _ _ _ _ _ _ q1770 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1768
   have q1772 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1759 q1764 q1771)
   have q1773 := Oom.fuse_cancel _ _ _ _ _ _ q1097 q1755 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1774 := Oom.fuse_both _ _ _ _ _ _ q1773 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1775 := Oom.fuse_pos _ _ _ _ _ _ q1774 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1772
   have q1776 := Oom.fuse_left _ _ _ _ _ _ q1082 q1755 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1777 := Oom.fuse_cancel _ _ _ _ _ _ q1776 q384 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1778 := Oom.fuse_both _ _ _ _ _ _ q1777 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q1779 := Oom.fuse_neg _ _ _ _ _ _ q1778 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1775
   have q1780 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q384 (Oom.dot (Int.ofNat 1) q1755 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.C.pow t 128)) q1779
   have q1786 := fun (q1782 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L t) q314))) (q1783 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L t) Oom.dotZ)))
     (q1784 : Oom.Miss false q151) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q201 _ q150 q314 rfl) q1782) q1783 q1784
   let q1789 := Oom.L (B * b)
   let q1790 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1789 (Oom.dot (Int.negSucc 0) (Oom.L B) q117))
   have q1798 := Oom.fuse_left _ _ _ _ _ _ q226 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1799 := Oom.fuse_right _ _ _ _ _ _ q1798 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1800 := Oom.fuse_cancel _ _ _ _ _ _ q1799 q1789 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1801 := Oom.fuse_both _ _ _ _ _ _ q1800 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1804 := fun (q1788 : Oom.Miss false q1790 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L B) Oom.dotZ)) → Oom.Miss false q118 → False) (q1791 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1789 (Oom.dot (Int.ofNat 1) q201 Oom.dotZ))) → False) (q1792 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L B) Oom.dotZ))) (q1793 : Oom.Miss false q118)
     (q1794 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L B) q203))) => have q1796 := (fun (q1795 : Oom.Miss false q1790) => q1788 q1795 q1792 q1793 :); have q1803 := (fun
     (q1797 : Oom.Holds false q1790) => have q1802 := (Oom.fuse_pos _ _ _ _ _ _ q1801 rfl rfl rfl false _ q1794 q1797 :); (q1791 q1802 :) :); (Oom.pivot _ _ q1796 q1803 :)
   let q1806 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) (Oom.dot (Int.negSucc 0) q1789 Oom.dotZ))
   have q1812 := Oom.fuse_left _ _ _ _ _ _ q88 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1813 := Oom.fuse_right _ _ _ _ _ _ q1812 q1789 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1814 := Oom.fuse_cancel _ _ _ _ _ _ q1813 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1815 := Oom.fuse_both _ _ _ _ _ _ q1814 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1818 := fun (q1805 : Oom.Miss false q1806 → False) (q1807 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) (Oom.dot (Int.ofNat 1) q201 Oom.dotZ))) → False) (q1808 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1789 (Oom.dot (Int.ofNat 1) q201 Oom.dotZ)))) => have q1810 := (fun (q1809 : Oom.Miss false q1806) => q1805 q1809 :); have q1817 := (fun (q1811 : Oom.Holds false q1806) =>
     have q1816 := (Oom.fuse_pos _ _ _ _ _ _ q1815 rfl rfl rfl false _ q1808 q1811 :); (q1807 q1816 :) :); (Oom.pivot _ _ q1810 q1817 :)
   have q1821 := fun (q1819 : Oom.Miss false q1806) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ hn)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1789 _ _ _ rfl) q1819)
   have q1822 := Oom.combine _ _ _ q1818 q1821 (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ hm))
   have q1823 := Oom.combine _ _ _ q1804 (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (B * b))) q1822
   let q1825 := Oom.dot (Int.negSucc 1001946) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L B) q210)
   have q1836 := Oom.fuse_right _ _ _ _ _ _ q397 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1837 := Oom.fuse_cancel _ _ _ _ _ _ q1836 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1838 := Oom.fuse_both _ _ _ _ _ _ q1837 Oom.dotU (Int.negSucc 0) (Int.negSucc 1001946) (Int.negSucc 1001947) rfl
   have q1840 := Oom.fuse_left _ _ _ _ _ _ q397 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1841 := Oom.fuse_cancel _ _ _ _ _ _ q1840 q201 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1842 := Oom.fuse_cancel _ _ _ _ _ _ q1841 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1843 := Oom.fuse_both _ _ _ _ _ _ q1842 Oom.dotU (Int.ofNat 0) (Int.negSucc 1001946) (Int.negSucc 1001946) (@Eq.refl ℤ (Int.negSucc 1001946))
   have q1846 := fun (q1824 : Oom.Miss false q206 → Oom.Miss true q1825 → Oom.Miss true q209 → Oom.Miss false q151 → False) (q1826 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L B) Oom.dotZ)) → Oom.Miss false q118 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L B) q203)) → False) (q1827 : Oom.Miss false q206) (q1828 : Oom.Miss true q209) (q1829 : Oom.Miss false q151)
     (q1830 : Oom.Miss true (Oom.dot (Int.negSucc 1001947) Oom.dotU q210)) (q1831 : Oom.Miss false q118) (q1832 : Oom.Miss true q119) => have q1834 := (fun (q1833 : Oom.Miss true q1825) => q1824 q1827 q1833 q1828 q1829 :);
     have q1845 := (fun (q1835 : Oom.Holds true q1825) => have q1839 := (Oom.fuse_pos _ _ _ _ _ _ q1838 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1830 q1835 :);
     have q1844 := (Oom.fuse_pos _ _ _ _ _ _ q1843 rfl rfl rfl false _ q1832 q1835 :); (q1826 q1839 q1831 q1844 :) :); (Oom.pivot _ _ q1834 q1845 :)
   let q1848 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) (Oom.dot (Int.negSucc 0) q201 Oom.dotZ))
   have q1857 := Oom.fuse_right _ _ _ _ _ _ q88 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1858 := Oom.fuse_cancel _ _ _ _ _ _ q1857 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1859 := Oom.fuse_both _ _ _ _ _ _ q1858 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1861 := Oom.fuse_right _ _ _ _ _ _ q235 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1862 := Oom.fuse_left _ _ _ _ _ _ q1861 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1863 := Oom.fuse_cancel _ _ _ _ _ _ q1862 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1864 := Oom.fuse_both _ _ _ _ _ _ q1863 Oom.dotU (Int.negSucc 1001946) (Int.ofNat 0) (Int.negSucc 1001946) (@Eq.refl ℤ (Int.negSucc 1001946))
   have q1866 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1001993)
   have q1867 := Oom.fuse_cancel _ _ _ _ _ _ q1866 q201 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1868 := Oom.fuse_cancel _ _ _ _ _ _ q1867 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1869 := Oom.fuse_both _ _ _ _ _ _ q1868 Oom.dotU (Int.negSucc 1001992) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1871 := Oom.fuse_right _ _ _ _ _ _ q448 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1872 := Oom.fuse_cancel _ _ _ _ _ _ q1871 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1873 := Oom.fuse_both _ _ _ _ _ _ q1872 Oom.dotU (Int.negSucc 1001993) (Int.ofNat 0) (Int.negSucc 1001993) rfl
   have q1876 := fun (q1847 : Oom.Miss false q1848 → False) (q1849 : Oom.Miss false q270 → Oom.Miss true q273 → Oom.Miss true (Oom.dot (Int.negSucc 1001992) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) (Oom.dot
     (Int.ofNat 1) q201 Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.negSucc 1001993) Oom.dotU q274) → Oom.Miss false q151 → False) (q1850 : Oom.Miss false q206) (q1851 : Oom.Miss true q1825) (q1852 : Oom.Miss true q209)
     (q1853 : Oom.Miss false q151) => have q1855 := (fun (q1854 : Oom.Miss false q1848) => q1847 q1854 :); have q1875 := (fun (q1856 : Oom.Holds false q1848) => have q1860 := (Oom.fuse_pos _ _ _ _ _ _ q1859 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1850 q1856 :); have q1865 := (Oom.fuse_pos _ _ _ _ _ _ q1864 rfl rfl rfl true _ q1851 q1856 :); have q1870 := (Oom.fuse_pos _ _ _ _ _ _ q1869 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q1856 :); have q1874 := (Oom.fuse_pos _ _ _ _ _ _ q1873 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1852 q1856 :); (q1849 q1860 q1865 q1870 q1874 q1853 :) :);
     (Oom.pivot _ _ q1855 q1875 :)
   have q1879 := fun (q1877 : Oom.Miss false q1848) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ hm)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q201 _ _ _ rfl) q1877)
   let q1884 := Oom.dot (Int.negSucc 1001992) Oom.dotU q207
   have q1894 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1001994)
   have q1895 := Oom.fuse_cancel _ _ _ _ _ _ q1894 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1896 := Oom.fuse_both _ _ _ _ _ _ q1895 Oom.dotU (Int.negSucc 1001992) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1900 := fun (q1882 : Oom.Miss false q52 → Oom.Miss true q99 → Oom.Miss true q147 → Oom.Miss false q151 → Oom.Miss false q118 → Oom.Miss true q178 → False)
     (q1883 : Oom.Miss false q52 → Oom.Miss true q1884 → Oom.Miss false q118 → Oom.Miss true q178 → False) (q1885 : Oom.Miss false q52) (q1886 : Oom.Miss true q99) (q1887 : Oom.Miss true q147) (q1888 : Oom.Miss false q118)
     (q1889 : Oom.Miss true q178) (q1890 : Oom.Miss true q121) => have q1892 := (fun (q1891 : Oom.Miss false q151) => q1882 q1885 q1886 q1887 q1891 q1888 q1889 :); have q1899 := (fun (q1893 : Oom.Holds false q151) =>
     have q1897 := (Oom.fuse_pos _ _ _ _ _ _ q1896 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1893 :); have q1898 := (Oom.fuse_pos _ _ _ _ _ _ q196 rfl rfl rfl true _ q1890 q1893 :); (q1883 q1885 q1897 q1888 q1898 :) :);
     (Oom.pivot _ _ q1892 q1899 :)
   have q1913 := Oom.fuse_right _ _ _ _ _ _ q74 (Oom.L b) (Int.negSucc 0) (Int.negSucc 127) rfl
   have q1914 := Oom.fuse_left _ _ _ _ _ _ q1913 (Oom.L m) (Int.ofNat 128) (Int.ofNat 128) rfl
   have q1915 := Oom.fuse_cancel _ _ _ _ _ _ q1914 q201 (Int.negSucc 127) (Int.ofNat 1) rfl
   have q1916 := Oom.fuse_both _ _ _ _ _ _ q1915 Oom.dotU (Int.ofNat 0) (Int.negSucc 1001946) (Int.negSucc 128249215) (@Eq.refl ℤ (Int.negSucc 128249215))
   have q1921 := fun (q1901 : Oom.Miss false q52 → Oom.Miss true q202 → Oom.Miss true q147 → Oom.Miss false q151 → Oom.Miss false q118 → Oom.Miss true q204 → False) (q1902 : Oom.Miss false q206 → Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 127) q201 (Oom.dot (Int.ofNat 128) (Oom.L m) q48))) → False) (q1903 : Oom.Miss false q52) (q1904 : Oom.Miss true q99) (q1905 : Oom.Miss true q147) (q1906 : Oom.Miss false q151)
     (q1907 : Oom.Miss false q118) (q1908 : Oom.Miss true q178) => have q1911 := (fun (q1909 : Oom.Miss true q204) => have q1910 := (Oom.fuse_neg _ _ _ _ _ _ q222 rfl rfl rfl true _ q1904 q1909 :);
     (q1901 q1903 q1910 q1905 q1906 q1907 q1909 :) :); have q1918 := (Oom.weaken true false (Int.negSucc 1001947) (Int.negSucc 0) q117 rfl q1907 :); have q1920 := (fun (q1912 : Oom.Holds true q204) =>
     have q1917 := (Oom.fuse_pos _ _ _ _ _ _ q1916 rfl rfl rfl false _ q1908 q1912 :); have q1919 := (Oom.fuse_pos _ _ _ _ _ _ q228 rfl rfl rfl false _ q1918 q1912 :); (q1902 q1919 q1917 :) :); (Oom.pivot _ _ q1911 q1920 :)
   let q1923 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L t) q208)
   have q1930 := Oom.fuse_right _ _ _ _ _ _ q74 (Oom.L m) (Int.ofNat 1) (Int.ofNat 128) rfl
   have q1931 := Oom.fuse_right _ _ _ _ _ _ q1930 q201 (Int.negSucc 0) (Int.negSucc 127) rfl
   have q1932 := Oom.fuse_cancel _ _ _ _ _ _ q1931 (Oom.L t) (Int.negSucc 127) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1933 := Oom.fuse_both _ _ _ _ _ _ q1932 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1936 := fun (q1922 : Oom.Miss false q1923 → Oom.Miss false q206 → False) (q1924 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 127) (Oom.L t) q48)) → False) (q1925 : Oom.Miss false q206)
     (q1926 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 127) q201 (Oom.dot (Int.ofNat 128) (Oom.L m) q48)))) => have q1928 := (fun (q1927 : Oom.Miss false q1923) => q1922 q1927 q1925 :); have q1935 := (fun
     (q1929 : Oom.Holds false q1923) => have q1934 := (Oom.fuse_pos _ _ _ _ _ _ q1933 rfl rfl rfl false _ q1926 q1929 :); (q1924 q1934 :) :); (Oom.pivot _ _ q1928 q1935 :)
   have q1940 := fun (q1937 : Oom.Miss false q1923) (q1938 : Oom.Miss false q206) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (t * m))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q201 _ q207 q208 rfl) q1937) q1938
   have q1955 := fun (q1942 : Oom.Miss false q52 → Oom.Miss true q1884 → Oom.Miss false q118 → Oom.Miss true q204 → False) (q1943 : Oom.Miss false q206 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 127) q201
     (Oom.dot (Int.ofNat 128) (Oom.L m) q48))) → False) (q1944 : Oom.Miss false q52) (q1945 : Oom.Miss true q1884) (q1946 : Oom.Miss false q118) (q1947 : Oom.Miss true q178) => have q1949 := (fun (q1948 : Oom.Miss true q204) =>
     q1942 q1944 q1945 q1946 q1948 :); have q1951 := (Oom.weaken true false (Int.negSucc 1001947) (Int.negSucc 0) q117 rfl q1946 :); have q1954 := (fun (q1950 : Oom.Holds true q204) =>
     have q1952 := (Oom.fuse_pos _ _ _ _ _ _ q228 rfl rfl rfl false _ q1951 q1950 :); have q1953 := (Oom.fuse_pos _ _ _ _ _ _ q1916 rfl rfl rfl false _ q1947 q1950 :); (q1943 q1952 q1953 :) :); (Oom.pivot _ _ q1949 q1954 :)
   have q1967 := fun (q1956 : Oom.Miss false q52 → Oom.Miss true q244 → Oom.Miss true q1884 → False) (q1957 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L B) Oom.dotZ)) → Oom.Miss false q118 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L B) q203)) → False) (q1958 : Oom.Miss false q52) (q1959 : Oom.Miss true q1884) (q1960 : Oom.Miss false q118)
     (q1961 : Oom.Miss true q204) => have q1963 := (fun (q1962 : Oom.Miss true q244) => q1956 q1958 q1962 q1959 :); have q1966 := (fun (q1964 : Oom.Holds true q244) => q1957 (@Oom.fuse_pos _ _ _ _ q244 _ q257 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1964) q1960 (@Oom.fuse_pos _ _ _ _ q244 q204 q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1961 q1964) :);
     (Oom.pivot _ _ q1963 q1966 :)
   have q1979 := fun (q1968 : Oom.Miss false q267 → False) (q1969 : Oom.Miss false q270 → Oom.Miss true q273 → Oom.Miss true q1884 → False) (q1970 : Oom.Miss false q52) (q1971 : Oom.Miss true q244) (q1972 : Oom.Miss true q1884) =>
     have q1977 := (fun (q1974 : Oom.Holds false q267) => have q1975 := (Oom.fuse_pos _ _ _ _ _ _ q283 rfl rfl rfl false _ q1970 q1974 :); have q1976 := (Oom.fuse_pos _ _ _ _ _ _ q288 rfl rfl rfl true _ q1971 q1974 :);
     (q1969 q1975 q1976 q1972 :) :); (Oom.pivot _ _ (fun (q1973 : Oom.Miss false q267) => q1968 q1973) q1977 :)
   have q1988 := Oom.fuse_cancel _ _ _ _ _ _ q329 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1989 := Oom.fuse_cancel _ _ _ _ _ _ q1988 (Oom.L t) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1990 := Oom.fuse_both _ _ _ _ _ _ q1989 Oom.dotU (Int.ofNat 0) (Int.negSucc 1001992) (Int.negSucc 1001992) rfl
   have q1993 := fun (q1980 : Oom.Miss false q270 → Oom.Miss true q312 → Oom.Miss true q273 → False) (q1981 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L t) q566)) → False) (q1982 : Oom.Miss false q270)
     (q1983 : Oom.Miss true q273) (q1984 : Oom.Miss true q1884) => have q1986 := (fun (q1985 : Oom.Miss true q312) => q1980 q1982 q1985 q1983 :); have q1992 := (fun (q1987 : Oom.Holds true q312) =>
     have q1991 := (Oom.fuse_pos _ _ _ _ _ _ q1990 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1984 q1987 :); (q1981 q1991 :) :); (Oom.pivot _ _ q1986 q1992 :)
   let q1999 := Oom.dot (Int.negSucc 7) Oom.dotU q314
   have q2008 := Oom.fuse_right _ _ _ _ _ _ q88 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2009 := Oom.fuse_cancel _ _ _ _ _ _ q2008 q201 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2010 := Oom.fuse_both _ _ _ _ _ _ q2009 Oom.dotU (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 8) rfl
   have q2013 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1002002)
   have q2014 := Oom.fuse_cancel _ _ _ _ _ _ q2013 (Oom.L m) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2015 := Oom.fuse_cancel _ _ _ _ _ _ q2014 q201 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2016 := Oom.fuse_both _ _ _ _ _ _ q2015 Oom.dotU (Int.negSucc 1001993) (Int.negSucc 7) (Int.negSucc 0) rfl
   have q2018 := Oom.fuse_right _ _ _ _ _ _ q235 (Oom.L m) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2019 := Oom.fuse_cancel _ _ _ _ _ _ q2018 q201 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2020 := Oom.fuse_both _ _ _ _ _ _ q2019 Oom.dotU (Int.negSucc 1001947) (Int.negSucc 7) (Int.negSucc 1001955) (@Eq.refl ℤ (Int.negSucc 1001955))
   have q2023 := fun (q1998 : Oom.Miss false q1999 → Oom.Miss false q151 → False) (q2000 : Oom.Miss false q206 → Oom.Miss true q209 → Oom.Miss false q151 → Oom.Miss true (Oom.dot
     (Int.negSucc 1001947) Oom.dotU q210) → Oom.Miss false q118 → Oom.Miss true q119 → False) (q2001 : Oom.Miss false q151) (q2002 : Oom.Miss true (Oom.dot (Int.negSucc 1001955) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L m) q48)))
     (q2003 : Oom.Miss false q118) (q2004 : Oom.Miss true q119) => have q2006 := (fun (q2005 : Oom.Miss false q1999) => q1998 q2005 q2001 :); have q2011 := (Oom.weaken false false (Int.negSucc 8) (Int.negSucc 0) q150 rfl q2001 :);
     have q2022 := (fun (q2007 : Oom.Holds false q1999) => have q2012 := (Oom.fuse_pos _ _ _ _ _ _ q2010 rfl rfl rfl false _ q2011 q2007 :); have q2017 := (Oom.fuse_pos _ _ _ _ _ _ q2016 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q2007 :); have q2021 := (Oom.fuse_pos _ _ _ _ _ _ q2020 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2002 q2007 :); (q2000 q2012 q2017 q2001 q2021 q2003 q2004 :) :);
     (Oom.pivot _ _ q2006 q2022 :)
   have q2030 := Oom.fuse_left _ _ _ _ _ _ q1024 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2031 := Oom.fuse_cancel _ _ _ _ _ _ q2030 (Oom.L t) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2032 := Oom.fuse_both _ _ _ _ _ _ q2031 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 7) rfl
   have q2034 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 9)
   have q2035 := Oom.fuse_cancel _ _ _ _ _ _ q2034 (Oom.L t) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2036 := Oom.fuse_both _ _ _ _ _ _ q2035 Oom.dotU (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 0) rfl
   have q2040 := fun (q2024 : Oom.Miss false q68 → False) (q2025 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L t) q314)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L t) Oom.dotZ)) → Oom.Miss false q151 → False) (q2026 : Oom.Miss false q1999) (q2027 : Oom.Miss false q151) => have q2038 := (fun (q2029 : Oom.Holds false q68) => have q2033 := (Oom.fuse_pos _ _ _ _ _ _ q2032 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2026 q2029 :); have q2037 := (Oom.fuse_pos _ _ _ _ _ _ q2036 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2029 :); (q2025 q2033 q2037 q2027 :) :);
     (Oom.pivot _ _ (fun (q2028 : Oom.Miss false q68) => q2024 q2028) q2038 :)
   have q2041 := Oom.combine _ _ _ q2040 (Oom.FM.Forward.lift1 _ _ q83 q92) q1786
   have q2045 := fun (q1 : Nat.lt q3 q44) => have q1731 := (fun (q1729 : Oom.Miss true q1712) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q622 q1711 _ q626 rfl) q1729) :);
     have q1733 := (Oom.combine _ _ _ q1286 q1709 (Oom.combine _ _ _ q1728 q1731 q1732) :); have q1736 := (Oom.combine _ _ _ q1254 (Oom.combine _ _ _ q1271 q1733 q1734) q1735 :); have q1739 := (Oom.combine _ _ _ q1213
     (Oom.combine _ _ _ q1236 q1736 q1737) q1738 :); have q1740 := (Oom.combine _ _ _ q978 q980 (Oom.combine _ _ _ q999 q1190 q1739) :); have q1746 := (Oom.combine _ _ _ q939 (Oom.combine _ _ _ q959 q1740 q1744) q1745 :);
     have q1747 := (Oom.combine _ _ _ q871 q872 (Oom.combine _ _ _ q894 q912 q1746) :); have q1748 := (Oom.combine _ _ _ q693 q769 (Oom.combine _ _ _ q795 q853 q1747) :); have q1749 := (Oom.combine _ _ _ q672 (Oom.Laws.L_mulRow_lo _ _ _
     (@Eq.refl ℕ q3)) q1748 :); have q1750 := (Oom.combine _ _ _ q620 (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q2)) q1749 :); have q1751 := (Oom.combine _ _ _ q508 q511 (Oom.combine _ _ _ q550 q561 q1750) :);
     have q1753 := (Oom.combine _ _ _ q425 (Oom.combine _ _ _ q464 q467 q1751) q1752 :); have q1781 := (Oom.combine _ _ _ q359 (Oom.FM.Forward.lift1 _ _ q362 q381) (Oom.combine _ _ _ q405 q1753 q1780) :);
     have q1787 := (Oom.combine _ _ _ q300 (Oom.FM.Forward.lift1 _ _ q303 q309) (Oom.combine _ _ _ q335 q1781 q1786) :); have q1880 := (Oom.combine _ _ _ q1876 q1879 (Oom.combine _ _ _ q335 q1781 q1786) :);
     have q1881 := (Oom.combine _ _ _ q242 (Oom.combine _ _ _ q265 q1787 q1823) (Oom.combine _ _ _ q1846 q1880 q1823) :); have q1941 := (Oom.combine _ _ _ q1921 (Oom.combine _ _ _ q265 q1787 q1823) (Oom.combine _ _ _ q1936 q1940 q95) :);
     have q1994 := (Oom.combine _ _ _ q1993 q1781 (Oom.Laws.L_leRow _ _ tn) :); have q1995 := (Oom.combine _ _ _ q1979 (Oom.FM.Forward.lift1 _ _ q303 q309) q1994 :); have q1996 := (Oom.combine _ _ _ q1955
     (Oom.combine _ _ _ q1967 q1995 q1823) (Oom.combine _ _ _ q1936 q1940 q95) :); have q1997 := (Oom.combine _ _ _ q199 q1881 (Oom.combine _ _ _ q1900 q1941 q1996) :); have q2042 := (Oom.combine _ _ _ q2023 q2041
     (Oom.combine _ _ _ q1846 q1880 q1823) :); have q2043 := (Oom.combine _ _ _ q142 q145 (Oom.combine _ _ _ q175 q1997 q2042) :); have q2044 := (Oom.combine _ _ _ q113 q2043 (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ hb)) :);
     (Oom.combine _ _ _ q66 q96 q2044 :)
   exact Nat.le_of_not_gt q2045)

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Frame
