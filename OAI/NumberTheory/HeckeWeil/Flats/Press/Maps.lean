-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Format
public import OAI.Compat.Mathlib433

/-! Common low-level gates. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

/-- Short-input arbitrary bulk lookup. -/
def tabulate {A B I : Type} [Bus A] (c : Scale) (f : A → B) (x : I → A)
    (_small : 2 * width A ≤ c.h) : I → B := fun i => f (x i)

namespace Circuit

/-- Charge sort cost covering table plus requests, via `batch`. Table size bound `2^(h/2)`
fits easily (`E` incorporates `2^h`). -/
lemma tabulate_gates {A B I : Type}
    [Bus A] [Bus B] [Finite (Pin A)] [Finite (Pin B)] [Finite I]
    (c : Scale) (f : A → B) (small) :
    Gates (fun x : I → A => tabulate c f x small)
      (2 ^ ⌜1000⌝ * sortCost (2 ^ (c.h / 2) + Nat.card I) (c.h + width B)) := by
  let := Bus.finite A
  change Gates (fun x => batch f x) _
  have : width A ≤ c.h / 2 := by omega
  have ha : Nat.card A + Nat.card I ≤ 2 ^ (c.h / 2) + Nat.card I :=
    Nat.add_le_add_right ((Bus.card A).trans (Nat.pow_le_pow_right (by decide) this)) _
  have hb : width A ≤ c.h := by omega
  (suffices q0 : 0 + 0 + 2 ^ shield 80 * sortCost (Nat.card A + Nat.card I) (width A + width B) ≤ 2 ^ shield 1000 * sortCost (2 ^ (c.h / 2) + Nat.card I) (c.h + width B) from (by
      rename_i qi1 qi2 qi3 qi4 qi5 qi6
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Cost.const (I → A) (A → B) instBusForall (Deck.own (I → A)) f
      have q2 := @Cost.pair _ _ _ _ _ _ _ _ _ (fun s => s) q1 (@Cost.own (I → A) instBusForall)
      have q3 := Cost.map q2 (@Gates.batch_wire _ _ _ _ qi3 qi6 qi5 _ qi4)
      exact Cost.le q3 q0))
  simp only [Nat.add_zero, Nat.zero_add]
  unfold sortCost
  gcongr ; (set_option backward.isDefEq.respectTransparency false in
            have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
            have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (shield 1000)) (Int.negSucc 0) (Int.negSucc 0) rfl
            have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L (shield 80)) (Int.ofNat 1) (Int.ofNat 1) rfl
            have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.negSucc 8) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
            have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
            have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L (shield 1000)) (Int.negSucc 0) (Int.ofNat 1) rfl
            have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 9) (Int.negSucc 8) (Int.ofNat 0) rfl
            have q12 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 8) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000)) Oom.dotZ)) (Oom.Laws.L_num_lo _ _ (shield_eq 1000) 9 rfl)
            have q13 := Oom.fuse_pos _ _ _ _ _ _ q11 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q12
            have q14 := Oom.fuse_neg _ _ _ _ _ _ q8 rfl rfl rfl true true q13
            have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
            have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L (shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
            have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 7) (Int.negSucc 8) (Int.negSucc 0) rfl
            have q21 := fun (q1 : Nat.lt (shield 1000) (shield 80)) => have q4 := (fun (q2 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 80)) (Oom.dot (Int.negSucc 0) (Oom.L
              (shield 1000)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q2) :); have q15 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q4 q14) :);
              have q19 := (Oom.fuse_pos _ _ _ _ _ _ q18 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q15 :); (Oom.Laws.L_num_up (shield 80) 80 (shield_eq 80) 7 rfl q19 :)
            exact Nat.le_of_not_gt q21)

lemma add_bit :
    Gates (fun p : ZMod 2 × ZMod 2 => p.1 + p.2) 4096 := by
  apply (Gates.truth _).le
  (set_option backward.isDefEq.respectTransparency false in
   have q5 := fun (q2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (64 * (1 + Nat.card (ZMod 2 × ZMod 2)) * (width (ZMod 2) + width (ZMod 2 × ZMod 2)))) (Oom.dot (Int.ofNat 1) (Oom.L (width
     (ZMod 2) + width (ZMod 2 × ZMod 2))) (Oom.dot (Int.ofNat 1) (Oom.L (64 * (1 + Nat.card (ZMod 2 × ZMod 2)))) Oom.dotZ))))) (q3 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (64 * (1 + Nat.card
     (ZMod 2 × ZMod 2)) * (width (ZMod 2) + width (ZMod 2 × ZMod 2)))) Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q2) q3
   have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q7 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (64 * (1 + Nat.card (ZMod 2 × ZMod 2)))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q8 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L (width (ZMod 2) + width (ZMod 2 × ZMod 2))) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (64 * (1 + Nat.card (ZMod 2 × ZMod 2)) * (width (ZMod 2) + width (ZMod 2 × ZMod 2)))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) rfl
   have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q12 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L (64 * (1 + Nat.card (ZMod 2 × ZMod 2)))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (width (ZMod 2) + width (ZMod 2 × ZMod 2))) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.negSucc 10) (Int.ofNat 2) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
   have q18 := fun (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (64 * (1 + Nat.card (ZMod 2 × ZMod 2)))) (Oom.dot (Int.ofNat 1) (Oom.L (1 + Nat.card (ZMod 2 × ZMod 2))) (Oom.dot (Int.ofNat 1)
     (Oom.L 64) Oom.dotZ))))) (q16 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (64 * (1 + Nat.card (ZMod 2 × ZMod 2)))) Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q15) q16
   have q19 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q20 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L (1 + Nat.card (ZMod 2 × ZMod 2))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.L (64 * (1 + Nat.card (ZMod 2 × ZMod 2)))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
   have q23 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + Nat.card (ZMod 2 × ZMod 2)))
   have q24 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
   have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q27 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 rfl))
   have q28 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L (1 + Nat.card (ZMod 2 × ZMod 2))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q31 := Oom.fuse_neg _ _ _ _ _ _ q30 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q27
   have q35 := fun (q32 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (ZMod 2) * Nat.card (ZMod 2))) (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card (ZMod 2))) Oom.dotZ)))) (q33 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (ZMod 2) * Nat.card (ZMod 2))) Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
     (@Oom.Order.add _ _ _ _ _ rfl) rfl) q32) q33
   have q36 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
   have q37 := Oom.fuse_left _ _ _ _ _ _ q36 (Oom.L (Nat.card (ZMod 2))) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L (Nat.card (ZMod 2) * Nat.card (ZMod 2))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
   have q40 := @Nat.instNeZeroSucc 1
   have q41 := @Nat.card_eq_fintype_card (ZMod 2) (ZMod.fintype 2)
   have q42 := @congrArg _ Prop _ _ (fun _a => _a = 2) (@ZMod.card 2 (ZMod.fintype 2))
   have q43 := Eq.mpr (id (@congrArg _ Prop _ _ (fun _a => _a = 2) q41)) (Eq.mpr (id q42) rfl)
   have q44 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (Nat.card (ZMod 2))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q47 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q49 := Oom.fuse_pos _ _ _ _ _ _ q48 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
   have q50 := Oom.fuse_neg _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q49
   have q51 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (ZMod 2))) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q43)) q50
   have q52 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (Nat.card (ZMod 2))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q51)
   have q55 := Oom.fuse_neg _ _ _ _ _ _ q39 rfl rfl rfl false false q54
   have q56 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 3)
   have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.L (Nat.card (ZMod 2) * Nat.card (ZMod 2))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 2))
   have q59 := Oom.fuse_neg _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q60 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q35 q55 q59)
   have q61 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (Nat.card (ZMod 2) * Nat.card (ZMod 2))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q63 := Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q60
   have q64 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (Nat.card (ZMod 2) * Nat.card (ZMod 2))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 (Oom.L (Nat.card (ZMod 2 × ZMod 2))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q67 := Oom.fuse_neg _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q63
   have q68 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (ZMod 2 × ZMod 2))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (ZMod 2) * Nat.card (ZMod 2))) Oom.dotZ)))) _
     (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Nat.card_prod _ _))) q67
   have q69 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (Nat.card (ZMod 2 × ZMod 2))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q71 := Oom.fuse_pos _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q68)
   have q72 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (Nat.card (ZMod 2 × ZMod 2))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (1 + Nat.card (ZMod 2 × ZMod 2))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q75 := Oom.fuse_neg _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q71
   have q76 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + Nat.card (ZMod 2 × ZMod 2))) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + Nat.card (ZMod 2 × ZMod 2))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (ZMod 2 × ZMod 2))) Oom.dotZ)))) _ (And.left q23) q31 q75
   have q77 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 (Oom.L (1 + Nat.card (ZMod 2 × ZMod 2))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.negSucc 8) (Int.ofNat 3) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
   have q80 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 64) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
   have q82 := Oom.fuse_pos _ _ _ _ _ _ q81 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 64 rfl 6 (@Eq.refl Bool true)))
   have q83 := Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q82 (Oom.FM.Forward.toHolds _ _ q76)
   have q84 := Oom.fuse_neg _ _ _ _ _ _ q22 rfl rfl rfl false false q83
   have q85 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
   have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 (Oom.L (64 * (1 + Nat.card (ZMod 2 × ZMod 2)))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.negSucc 0) (Int.ofNat 9) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 9))
   have q88 := Oom.fuse_neg _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q89 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q18 q84 q88)
   have q90 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (64 * (1 + Nat.card (ZMod 2 × ZMod 2)))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q92 := Oom.fuse_pos _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q89
   have q93 := @Eq.refl ℕ (width (ZMod 2) + width (ZMod 2 × ZMod 2))
   have q94 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L (width (ZMod 2))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q96 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q98 := Oom.fuse_pos _ _ _ _ _ _ q97 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
   have q99 := Oom.fuse_neg _ _ _ _ _ _ q95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q98
   have q100 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (ZMod 2))) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bit)) q99
   have q101 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (width (ZMod 2))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q103 := Oom.fuse_pos _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q100)
   have q104 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (width (ZMod 2))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 (Oom.L (width (ZMod 2) + width (ZMod 2 × ZMod 2))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q107 := Oom.fuse_neg _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q103
   have q108 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width (ZMod 2) + width (ZMod 2)))
   have q109 := Oom.fuse_cancel _ _ _ _ _ _ q104 (Oom.L (width (ZMod 2) + width (ZMod 2))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q111 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q112 := Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q100)
   have q113 := Oom.fuse_neg _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q112
   have q114 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (ZMod 2) + width (ZMod 2))) (Oom.dot (Int.ofNat 1) (Oom.L (width (ZMod 2))) Oom.dotZ)))) (Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (ZMod 2) + width (ZMod 2))) (Oom.dot (Int.ofNat 1) (Oom.L (width (ZMod 2))) Oom.dotZ)))) _ (And.left q108) q113 q113
   have q115 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (width (ZMod 2) + width (ZMod 2))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q117 := Oom.fuse_pos _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q114)
   have q118 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (width (ZMod 2) + width (ZMod 2))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.L (width (ZMod 2 × ZMod 2))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q121 := Oom.fuse_neg _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q117
   have q122 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (ZMod 2 × ZMod 2))) (Oom.dot (Int.ofNat 1) (Oom.L (width (ZMod 2) + width (ZMod 2))) Oom.dotZ)))) _
     (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@width_prod _ _ _ _ instFinitePinZModOfNatNat instFinitePinZModOfNatNat))) q121
   have q123 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (width (ZMod 2 × ZMod 2))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q125 := Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q122)
   have q126 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (width (ZMod 2 × ZMod 2))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 (Oom.L (width (ZMod 2) + width (ZMod 2 × ZMod 2))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q129 := Oom.fuse_neg _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q125
   have q130 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (ZMod 2) + width (ZMod 2 × ZMod 2))) (Oom.dot (Int.ofNat 1) (Oom.L (width (ZMod 2))) Oom.dotZ)))) (Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (ZMod 2) + width (ZMod 2 × ZMod 2))) (Oom.dot (Int.ofNat 1) (Oom.L (width (ZMod 2 × ZMod 2))) Oom.dotZ)))) _ (And.left (Oom.Laws.L_add_up _ _ _ q93)) q107 q129
   have q131 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ q92 (Oom.FM.Forward.toHolds _ _ q130)
   have q132 := Oom.fuse_neg _ _ _ _ _ _ q10 rfl rfl rfl false false q131
   have q133 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 12)
   have q134 := Oom.fuse_cancel _ _ _ _ _ _ q133 (Oom.L (64 * (1 + Nat.card (ZMod 2 × ZMod 2)) * (width (ZMod 2) + width (ZMod 2 × ZMod 2)))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.negSucc 0) (Int.ofNat 11) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 11))
   have q136 := Oom.fuse_neg _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q140 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 4096) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 (Oom.L (64 * (1 + Nat.card (ZMod 2 × ZMod 2)) * (width (ZMod 2) + width (ZMod 2 × ZMod 2)))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.negSucc 11) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
   have q143 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 4096) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 12) (Int.negSucc 11) (Int.ofNat 0) rfl
   have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 4096 rfl 12 (@Eq.refl Bool true)))
   have q146 := Oom.fuse_neg _ _ _ _ _ _ q142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q145
   have q148 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (64 * (1 + Nat.card (ZMod 2 × ZMod 2)) * (width (ZMod 2) + width (ZMod 2 × ZMod 2)))) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 11) (Int.negSucc 11) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q151 := fun (q1 : Nat.lt 4096 (64 * (1 + Nat.card (ZMod 2 × ZMod 2)) * (width (ZMod 2) + width (ZMod 2 × ZMod 2)))) => have q139 := (fun (q137 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (64 * (1 + Nat.card (ZMod 2 × ZMod 2)) * (width (ZMod 2) + width (ZMod 2 × ZMod 2)))) (Oom.dot (Int.negSucc 0) (Oom.L 4096) Oom.dotZ)))) => And.left (@Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ _ _ _ rfl) q137) :); have q147 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q139 q146) :); have q150 := (Oom.fuse_pos _ _ _ _ _ _ q149 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q147 :); (Oom.FM.Forward.lift2 _ _ _ q5 q132 q136 q150 :)
   exact Nat.le_of_not_gt q151)

lemma add_vec {n} :
    Gates (fun p : Vec n × Vec n => p.1 + p.2) (8192 * n) := by
  change Gates (fun p : Vec n × Vec n => fun i => p.1 i + p.2 i) _
  (suffices q0 : (tally fun (i : Fin n) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 4096)) ≤ OfNat.ofNat (nat_lit 8192) * n from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Vec n × Vec n) instBusProd)
      have q3 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Vec n × Vec n) instBusProd)
      have q5 := fun (q1 : Fin n) => Cost.map (Cost.pair (Cost.eval q2 q1) (Cost.eval q3 q1)) add_bit
      have q6 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin n) (Fin.fintype n)) _ _ _ _ q5
      exact Cost.le q6 q0)); (set_option backward.isDefEq.respectTransparency false in
                              let q2 := 8192 * n
                              have q3 := @Finite.of_fintype (Fin n) (Fin.fintype n)
                              let q4 := tally fun (i : Fin n) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 4096)
                              let q6 := Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ
                              let q7 := Oom.dot (Int.ofNat 0) Oom.dotU q6
                              let q9 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ)
                              have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                              have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q18 := fun (q5 : Oom.Miss false q7 → False) (q8 : Oom.Miss false q9 → False) => have q16 := (fun (q11 : Oom.Holds false q7) => have q15 := (Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl false _
                                (Oom.miss_neg false (Int.negSucc 0) rfl) q11 :); (q8 q15 :) :); (Oom.pivot _ _ (fun (q10 : Oom.Miss false q7) => q5 q10) q16 :)
                              let q20 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin n))) q6)
                              have q25 := Oom.fuse_right _ _ _ _ _ _ q12 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.L (Nat.card (Fin n))) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q31 := fun (q19 : Oom.Miss false q20 → False) (q21 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin n))) Oom.dotZ)) → False) (q22 : Oom.Miss false q7) =>
                                have q29 := (fun (q24 : Oom.Holds false q20) => have q28 := (Oom.fuse_pos _ _ _ _ _ _ q27 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q22 q24 :); (q21 q28 :) :);
                                (Oom.pivot _ _ (fun (q23 : Oom.Miss false q20) => q19 q23) q29 :)
                              have q32 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin n))
                              let q34 := peak fun (i : Fin n) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 4096)
                              let q35 := Oom.L (Nat.card (Fin n) * q34)
                              let q36 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q35 Oom.dotZ)
                              let q38 := Oom.dot (Int.ofNat 1) q35 Oom.dotZ
                              have q45 := fun (q33 : Oom.Miss false q36 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin n))) Oom.dotZ)) → False) (q37 : Oom.Miss false (Oom.dot
                                (Int.ofNat 0) Oom.dotU q38) → False) (q39 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin n))) Oom.dotZ))) => have q43 := (fun (q41 : Oom.Holds false q36) => q37
                                (@Oom.fuse_pos _ _ _ _ q36 _ (@Oom.fuse_both _ _ _ q38 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q12 q35 _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false
                                (Int.negSucc 0) rfl) q41) :); (Oom.pivot _ _ (fun (q40 : Oom.Miss false q36) => q33 q40 q39) q43 :)
                              have q46 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin n) * q34))
                              let q48 := @Oom.L (@Finset.sum (Fin n) ℕ _ (@Finset.univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => 0 + 0 + 4096))
                              let q49 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q48 q38)
                              let q51 := Oom.dot (Int.ofNat 1) q48 Oom.dotZ
                              have q55 := Oom.fuse_right _ _ _ _ _ _ q12 q35 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q48 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q61 := fun (q47 : Oom.Miss false q49 → False) (q50 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q51) → False) (q52 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q38)) => have q59 := (fun
                                (q54 : Oom.Holds false q49) => have q58 := (Oom.fuse_pos _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q52 q54 :); (q50 q58 :) :);
                                (Oom.pivot _ _ (fun (q53 : Oom.Miss false q49) => q47 q53) q59 :)
                              let q63 := Oom.L q4
                              let q64 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q63 q51)
                              have q69 := Oom.fuse_right _ _ _ _ _ _ q12 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 q63 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q75 := fun (q62 : Oom.Miss false q64 → False) (q65 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q63 Oom.dotZ)) → False) (q66 : Oom.Miss false (Oom.dot
                                (Int.ofNat 0) Oom.dotU q51)) => have q73 := (fun (q68 : Oom.Holds false q64) => have q72 := (Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q66 q68 :);
                                (q65 q72 :) :); (Oom.pivot _ _ (fun (q67 : Oom.Miss false q64) => q62 q67) q73 :)
                              have q77 := @Oom.sum_bound (Fin n) (Fintype.ofFinite (Fin n)) (fun i => 0 + 0 + 4096)
                              have q86 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 8192) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 12) (Int.negSucc 12) (Int.negSucc 0) rfl
                              have q90 := fun (q80 : Oom.Miss false (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 8192) Oom.dotZ)) → False) (q81 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0)
                                (Oom.L 8192) Oom.dotZ)) → Oom.Miss false q9 → False) (q82 : Oom.Miss false q9) => have q84 := (fun (q83 : Oom.Miss false (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 8192) Oom.dotZ))) =>
                                q80 q83 :); have q89 := (fun (q85 : Oom.Holds false (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 8192) Oom.dotZ))) => have q88 := (Oom.fuse_pos _ _ _ _ _ _ q87 rfl rfl rfl true _
                                (Oom.miss_neg true (Int.negSucc 0) rfl) q85 :); (q81 q88 q82 :) :); (Oom.pivot _ _ q84 q89 :)
                              have q91 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 8192) 13 (@Eq.refl Bool true)
                              let q93 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) (Oom.L 8192) (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ)))
                              have q101 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q102 := Oom.fuse_right _ _ _ _ _ _ q101 (Oom.L 8192) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                              have q107 := fun (q92 : Oom.Miss false q93 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 8192) Oom.dotZ)) → Oom.Miss false q9 → False) (q94 : Oom.Miss true (Oom.dot
                                (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) q6)) → False) (q95 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 8192) Oom.dotZ))) (q96 : Oom.Miss false q9) =>
                                have q98 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 12) (Oom.dot (Int.negSucc 0) (Oom.L 8192) Oom.dotZ) rfl q95 :); have q99 := (fun (q97 : Oom.Miss false q93) => q92 q97 q98 q96 :);
                                have q106 := (fun (q100 : Oom.Holds false q93) => have q105 := (Oom.fuse_pos _ _ _ _ _ _ q104 rfl rfl rfl true _ q95 q100 :); (q94 q105 :) :); (Oom.pivot _ _ q99 q106 :)
                              let q109 := Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q63 q6)
                              have q114 := Oom.fuse_left _ _ _ _ _ _ q25 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q63 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                              have q120 := fun (q108 : Oom.Miss false q109 → False) (q110 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q63 (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))) → False)
                                (q111 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) q6))) => have q118 := (fun (q113 : Oom.Holds false q109) => have q117 := (Oom.fuse_pos _ _ _ _ _ _ q116
                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q111 q113 :); (q110 q117 :) :); (Oom.pivot _ _ (fun (q112 : Oom.Miss false q109) => q108 q112) q118 :)
                              have q121 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                              have q122 := Oom.fuse_right _ _ _ _ _ _ q121 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q123 := Oom.fuse_left _ _ _ _ _ _ q122 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q63 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) rfl
                              let q127 := Oom.L q34
                              have q130 := fun (q126 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q35 (Oom.dot (Int.ofNat 1) q127 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin n))) Oom.dotZ)))))
                                (q128 : Oom.Miss false q36) => And.left q46 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q35 _ _ _ (@Oom.Order.step _ _ _ q127 _ _ rfl) rfl) q126) q128
                              have q131 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.L (Nat.card (Fin n))) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q132 := Oom.fuse_left _ _ _ _ _ _ q131 q127 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 q35 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                              have q135 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q136 := Oom.fuse_left _ _ _ _ _ _ q135 (Oom.L (Nat.card (Fin n))) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q127 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q140 := peak_le (fun (q139 : Fin n) => Nat.le_refl (0 + 0 + 4096))
                              have q141 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 4096))
                              have q142 := Oom.fuse_left _ _ _ _ _ _ q121 (Oom.L 4096) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 (Oom.L (0 + 0 + 4096)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                              have q145 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 4096) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) rfl
                              have q147 := Oom.fuse_pos _ _ _ _ _ _ q146 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4096 rfl 12 (@Eq.refl Bool true)))
                              have q148 := Oom.fuse_neg _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q147
                              have q149 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                              have q150 := Oom.fuse_left _ _ _ _ _ _ q121 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q153 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                              have q155 := Oom.fuse_pos _ _ _ _ _ _ q154 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                              have q156 := Oom.fuse_neg _ _ _ _ _ _ q152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q155
                              have q157 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q158 := Oom.fuse_pos _ _ _ _ _ _ q157 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                              have q159 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q158
                              have q160 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q149) q156 q159
                              have q161 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q163 := Oom.fuse_pos _ _ _ _ _ _ q162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q160)
                              have q164 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 4096)) Oom.dotZ))) _ q163
                              have q165 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 4096)) (Oom.dot (Int.ofNat 1) (Oom.L 4096) Oom.dotZ)))) _ _ (And.right
                                (And.right q141)) q148 q164
                              have q166 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (0 + 0 + 4096)) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q168 := Oom.fuse_pos _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q165)
                              have q169 := Oom.fuse_left _ _ _ _ _ _ q121 (Oom.L (0 + 0 + 4096)) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q127 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                              have q172 := Oom.fuse_neg _ _ _ _ _ _ q171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q168
                              have q173 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q127 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 4096)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q140) q172
                              have q174 := Oom.fuse_pos _ _ _ _ _ _ q138 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q20 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q6 _ q13 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ q20 q32)) (Oom.FM.Forward.toHolds _ _ q173)
                              have q175 := Oom.fuse_neg _ _ _ _ _ _ q134 rfl rfl rfl false false q174
                              have q176 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 12)
                              have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.negSucc 12) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q179 := Oom.fuse_pos _ _ _ _ _ _ q178 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base n))
                              have q180 := Oom.fuse_cancel _ _ _ _ _ _ q122 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.negSucc 0) (Int.ofNat 12) (Int.negSucc 12) rfl
                              have q182 := Oom.fuse_neg _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q179
                              have q183 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q130 q175 q182)
                              have q184 := Oom.fuse_cancel _ _ _ _ _ _ q13 q35 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q185 := Oom.fuse_both _ _ _ _ _ _ q184 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) rfl
                              have q186 := Oom.fuse_pos _ _ _ _ _ _ q185 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q183
                              have q187 := Oom.fuse_left _ _ _ _ _ _ q122 q35 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q188 := Oom.fuse_cancel _ _ _ _ _ _ q187 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q189 := Oom.fuse_both _ _ _ _ _ _ q188 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
                              have q190 := Oom.fuse_neg _ _ _ _ _ _ q189 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q186
                              have q191 := Oom.FM.Forward.lift1 (Oom.Miss false q49) _ (Oom.Laws.L_leRow _ _ q77) q190
                              have q192 := Oom.fuse_cancel _ _ _ _ _ _ q13 q48 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) rfl
                              have q194 := Oom.fuse_pos _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q191)
                              have q195 := Oom.fuse_neg _ _ _ _ _ _ q125 rfl rfl rfl false false q194
                              have q196 := Oom.FM.Forward.lift1 (Oom.Miss false q64) _ (@Oom.Laws.L_leRow q4 _ (@Oom.eq_le q4 _ rfl)) q195
                              have q202 := fun (q1 : Nat.lt q2 q4) => have q76 := (Oom.combine _ _ _ q75 (@Oom.Laws.L_leRow q4 _ (@Oom.eq_le q4 _ rfl)) (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q78 := (Oom.combine _ _ _ q61
                                (Oom.Laws.L_leRow _ _ q77) q76 :); have q79 := (Oom.combine _ _ _ q45 (And.left (And.right q46)) q78 :); have q199 := (fun (q197 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q63
                                (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q63 _ _ rfl) q197) :); have q200 := (Oom.combine _ _ _ q107
                                (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q2)) (Oom.combine _ _ _ q120 q196 q199) :); (Oom.combine _ _ _ q18 (Oom.combine _ _ _ q31 q32 q79) (Oom.combine _ _ _ q90 q91 q200) :)
                              exact Nat.le_of_not_gt q202)

lemma add_lane {n l} :
    Gates (fun p : Lane n l × Lane n l => p.1 + p.2) (65536 * (n + l)) := by
  change Gates (fun p : Lane n l × Lane n l => (p.1.1 + p.2.1, p.1.2 + p.2.2)) _
  (suffices q0 : 0 + 0 + 8192 * n + (0 + 0 + 8192 * l) ≤ 65536 * (n + l) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Lane n l × Lane n l) instBusProd)
      have q2 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Lane n l × Lane n l) instBusProd)
      have q3 := Cost.map (Cost.pair (Cost.fst q1) (Cost.fst q2)) (@add_vec n)
      have q4 := Cost.map (Cost.pair (Cost.snd q1) (Cost.snd q2)) (@add_vec l)
      exact Cost.le (Cost.pair q3 q4) q0)); (set_option backward.isDefEq.respectTransparency false in
                                             let q2 := 0 + 0 + 8192 * n
                                             let q3 := 0 + 0 + 8192 * l
                                             let q4 := q2 + q3
                                             let q6 := Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ
                                             let q7 := Oom.dot (Int.ofNat 0) Oom.dotU q6
                                             let q9 := Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ
                                             let q10 := Oom.dot (Int.negSucc 0) Oom.dotU q9
                                             have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                             have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                             have q19 := fun (q5 : Oom.Miss false q7 → False) (q8 : Oom.Miss false q10 → False) => have q17 := (fun (q12 : Oom.Holds false q7) => have q16 := (Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl false _
                                               (Oom.miss_neg false (Int.negSucc 0) rfl) q12 :); (q8 q16 :) :); (Oom.pivot _ _ (fun (q11 : Oom.Miss false q7) => q5 q11) q17 :)
                                             let q21 := Oom.dot (Int.ofNat 1) (Oom.L l) Oom.dotZ
                                             let q22 := Oom.dot (Int.ofNat 0) Oom.dotU q21
                                             let q24 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L l) Oom.dotZ)
                                             have q28 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L l) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                             have q33 := fun (q20 : Oom.Miss false q7 → Oom.Miss false q22 → False) (q23 : Oom.Miss false q24 → Oom.Miss false q7 → False) (q25 : Oom.Miss false q7) => have q31 := (fun
                                               (q27 : Oom.Holds false q22) => have q30 := (Oom.fuse_pos _ _ _ _ _ _ q29 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q27 :); (q23 q30 q25 :) :);
                                               (Oom.pivot _ _ (fun (q26 : Oom.Miss false q22) => q20 q25 q26) q31 :)
                                             have q43 := fun (q34 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ)) → False) (q35 : Oom.Miss false q7 → Oom.Miss false q22 → Oom.Miss false
                                               (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)) → False) (q36 : Oom.Miss false q7) (q37 : Oom.Miss false q22) => have q39 := (fun (q38 : Oom.Miss false
                                               (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) => q34 q38 :); have q42 := (fun (q40 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                               (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) => q35 q36 q37 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q13 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _
                                               (Oom.miss_neg false (Int.negSucc 0) rfl) q40) :); (Oom.pivot _ _ q39 q42 :)
                                             have q44 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                             have q45 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                             have q46 := Oom.fuse_left _ _ _ _ _ _ q45 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q49 := Oom.fuse_neg _ _ _ _ _ _ q48 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                               (@Oom.fuse_cancel _ _ _ _ _ _ q13 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl)))
                                             have q50 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q52 := Oom.fuse_pos _ _ _ _ _ _ q51 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                             have q53 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q52
                                             have q54 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q44) q49 q53
                                             let q56 := Oom.L (8192 * n)
                                             let q57 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q56 Oom.dotZ)
                                             let q59 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q56 Oom.dotZ)
                                             have q65 := Oom.fuse_cancel _ _ _ _ _ _ q13 q56 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q70 := fun (q55 : Oom.Miss false q57 → Oom.Miss false q7 → False) (q58 : Oom.Miss false q59 → Oom.Miss false q22 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
                                               (Oom.L (0 + 0)) Oom.dotZ)) → False) (q60 : Oom.Miss false q7) (q61 : Oom.Miss false q22) (q62 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                               (0 + 0)) Oom.dotZ))) => have q68 := (fun (q64 : Oom.Holds false q57) => have q67 := (Oom.fuse_pos _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _
                                               (Oom.miss_neg false (Int.negSucc 0) rfl) q64 :); (q58 q67 q61 q62 :) :); (Oom.pivot _ _ (fun (q63 : Oom.Miss false q57) => q55 q63 q60) q68 :)
                                             have q71 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (8192 * n))
                                             let q73 := Oom.L q2
                                             let q74 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q73 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))
                                             let q76 := Oom.dot (Int.ofNat 1) q73 Oom.dotZ
                                             let q77 := Oom.dot (Int.ofNat 0) Oom.dotU q76
                                             have q83 := Oom.fuse_right _ _ _ _ _ _ q13 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 q73 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q89 := fun (q72 : Oom.Miss false q74 → Oom.Miss false q59 → False) (q75 : Oom.Miss false q22 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                               (0 + 0)) Oom.dotZ)) → Oom.Miss false q77 → False) (q78 : Oom.Miss false q59) (q79 : Oom.Miss false q22) (q80 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                               (0 + 0)) Oom.dotZ))) => have q87 := (fun (q82 : Oom.Holds false q74) => have q86 := (Oom.fuse_pos _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                               (@Eq.refl Bool true) false _ q80 q82 :); (q75 q79 q80 q86 :) :); (Oom.pivot _ _ (fun (q81 : Oom.Miss false q74) => q72 q81 q78) q87 :)
                                             have q90 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2))
                                             let q92 := Oom.L (8192 * l)
                                             let q93 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q92 Oom.dotZ)
                                             have q103 := fun (q91 : Oom.Miss false q93 → Oom.Miss false q22 → False) (q94 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q92 Oom.dotZ)) → Oom.Miss false (Oom.dot
                                               (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)) → Oom.Miss false q77 → False) (q95 : Oom.Miss false q22) (q96 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                               (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))) (q97 : Oom.Miss false q77) => have q101 := (fun (q99 : Oom.Holds false q93) => q94 (@Oom.fuse_pos _ _ _ _ q93 _ (@Oom.fuse_both _ _ _ _ _ _
                                               (@Oom.fuse_cancel _ _ _ _ _ _ q13 q92 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false
                                               (Int.negSucc 0) rfl) q99) q96 q97 :); (Oom.pivot _ _ (fun (q98 : Oom.Miss false q93) => q91 q98 q95) q101 :)
                                             have q104 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (8192 * l))
                                             let q106 := Oom.L q3
                                             let q107 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q106 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))
                                             let q109 := Oom.dot (Int.ofNat 1) q106 Oom.dotZ
                                             have q118 := fun (q105 : Oom.Miss false q107 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q92 Oom.dotZ)) → False) (q108 : Oom.Miss false (Oom.dot
                                               (Int.ofNat 0) Oom.dotU q109) → Oom.Miss false q77 → False) (q110 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q92 Oom.dotZ))) (q111 : Oom.Miss false (Oom.dot
                                               (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))) (q112 : Oom.Miss false q77) => have q114 := (fun (q113 : Oom.Miss false q107) => q105 q113 q110 :); have q117 := (fun
                                               (q115 : Oom.Holds false q107) => q108 (@Oom.fuse_pos _ _ _ _ q107 _ (@Oom.fuse_both _ _ _ q109 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q83 q106 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                               (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q111 q115) q112 :); (Oom.pivot _ _ q114 q117 :)
                                             have q119 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                                             let q121 := Oom.L q4
                                             let q122 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q121 q76)
                                             have q129 := Oom.fuse_right _ _ _ _ _ _ q13 q73 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 q121 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q134 := fun (q120 : Oom.Miss false q122 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q109) → False) (q123 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                               (Int.ofNat 1) q121 Oom.dotZ)) → False) (q124 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q109)) (q125 : Oom.Miss false q77) => have q127 := (fun (q126 : Oom.Miss false q122) =>
                                               q120 q126 q124 :); have q133 := (fun (q128 : Oom.Holds false q122) => have q132 := (Oom.fuse_pos _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                               (@Eq.refl Bool true) false _ q125 q128 :); (q123 q132 :) :); (Oom.pivot _ _ q127 q133 :)
                                             have q135 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                                             have q146 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
                                             have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 (Oom.L 65536) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 13) (Int.negSucc 15) (Int.negSucc 0) rfl
                                             have q151 := fun (q139 : Oom.Miss false (Oom.dot (Int.negSucc 15) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ)) → False) (q140 : Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU (Oom.dot
                                               (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)) → Oom.Miss false q24 → Oom.Miss false q7 → False) (q141 : Oom.Miss false q24) (q142 : Oom.Miss false q7) => have q144 := (fun (q143 : Oom.Miss false
                                               (Oom.dot (Int.negSucc 15) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ))) => q139 q143 :); have q150 := (fun (q145 : Oom.Holds false (Oom.dot (Int.negSucc 15) Oom.dotU (Oom.dot
                                               (Int.ofNat 1) (Oom.L 65536) Oom.dotZ))) => have q149 := (Oom.fuse_pos _ _ _ _ _ _ q148 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q145 :); (q140 q149 q141 q142 :) :);
                                               (Oom.pivot _ _ q144 q150 :)
                                             have q152 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 65536) 16 (@Eq.refl Bool true)
                                             let q154 := Oom.L (n + l)
                                             let q155 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q154 (Oom.dot (Int.negSucc 0) (Oom.L l) Oom.dotZ))
                                             let q157 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q154 Oom.dotZ)
                                             let q158 := Oom.dot (Int.negSucc 0) q154 (Oom.dot (Int.negSucc 0) (Oom.L 65536) q21)
                                             have q165 := Oom.fuse_right _ _ _ _ _ _ q13 (Oom.L l) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q154 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                             have q169 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L l) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q170 := Oom.fuse_left _ _ _ _ _ _ q169 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 q154 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 13) (@Eq.refl ℤ (Int.ofNat 13))
                                             have q176 := fun (q153 : Oom.Miss false q155 → False) (q156 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                               (Oom.L 65536) Oom.dotZ)) → Oom.Miss false q157 → Oom.Miss false q7 → Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU q158) → False) (q159 : Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU
                                               (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) (q160 : Oom.Miss false q24) (q161 : Oom.Miss false q7) => have q164 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 13) (Oom.dot
                                               (Int.negSucc 0) (Oom.L 65536) Oom.dotZ) rfl q159 :); have q174 := (fun (q163 : Oom.Holds false q155) => have q168 := (Oom.fuse_pos _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                               (@Eq.refl Bool true) false _ q160 q163 :); have q173 := (Oom.fuse_pos _ _ _ _ _ _ q172 rfl rfl rfl true _ q159 q163 :); (q156 q164 q168 q161 q173 :) :);
                                               (Oom.pivot _ _ (fun (q162 : Oom.Miss false q155) => q153 q162) q174 :)
                                             have q177 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (n + l)))
                                             let q179 := Oom.L (65536 * (n + l))
                                             let q180 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q179 (Oom.dot (Int.negSucc 0) q154 (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)))
                                             let q182 := Oom.dot (Int.negSucc 0) q179 q21
                                             let q183 := Oom.dot (Int.ofNat 13) Oom.dotU q182
                                             have q191 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L l) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q192 := Oom.fuse_right _ _ _ _ _ _ q191 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q193 := Oom.fuse_right _ _ _ _ _ _ q192 q154 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q179 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 13) rfl
                                             have q198 := fun (q178 : Oom.Miss false q180 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)) → Oom.Miss false q157 → False)
                                               (q181 : Oom.Miss false q7 → Oom.Miss true q183 → False) (q184 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) (q185 : Oom.Miss false q157)
                                               (q186 : Oom.Miss false q7) (q187 : Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU q158)) => have q189 := (fun (q188 : Oom.Miss false q180) => q178 q188 q184 q185 :); have q197 := (fun
                                               (q190 : Oom.Holds false q180) => have q196 := (Oom.fuse_pos _ _ _ _ _ _ q195 rfl rfl rfl true _ q187 q190 :); (q181 q186 q196 :) :); (Oom.pivot _ _ q189 q197 :)
                                             have q203 := fun (q199 : Oom.Miss false q180) (q200 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) (q201 : Oom.Miss false q157) =>
                                               Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q179 _ _ _ (@Oom.Order.step _ _ _ q154 _ _ rfl) rfl) q199) q200 q201
                                             have q213 := fun (q204 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ)) → False) (q205 : Oom.Miss false q7 → Oom.Miss false (Oom.dot
                                               (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)) → Oom.Miss true q183 → False) (q206 : Oom.Miss false q7) (q207 : Oom.Miss true q183) => have q209 := (fun
                                               (q208 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) => q204 q208 :); have q212 := (fun (q210 : Oom.Holds false (Oom.dot
                                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) => q205 q206 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q13 _ _ _
                                               (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q210) q207 :); (Oom.pivot _ _ q209 q212 :)
                                             have q224 := fun (q214 : Oom.Miss false q57 → Oom.Miss false q7 → False) (q215 : Oom.Miss false q59 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                               (0 + 0)) Oom.dotZ)) → Oom.Miss true q183 → False) (q216 : Oom.Miss false q7) (q217 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)))
                                               (q218 : Oom.Miss true q183) => have q220 := (fun (q219 : Oom.Miss false q57) => q214 q219 q216 :); have q223 := (fun (q221 : Oom.Holds false q57) =>
                                               have q222 := (Oom.fuse_pos _ _ _ _ _ _ q66 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q221 :); (q215 q222 q217 q218 :) :); (Oom.pivot _ _ q220 q223 :)
                                             have q235 := fun (q225 : Oom.Miss false q74 → Oom.Miss false q59 → False) (q226 : Oom.Miss false q77 → Oom.Miss true q183 → False) (q227 : Oom.Miss false q59) (q228 : Oom.Miss false (Oom.dot
                                               (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))) (q229 : Oom.Miss true q183) => have q231 := (fun (q230 : Oom.Miss false q74) => q225 q230 q227 :); have q234 := (fun
                                               (q232 : Oom.Holds false q74) => q226 (@Oom.fuse_pos _ _ _ q77 q74 _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q228 q232) q229 :); (Oom.pivot _ _ q231 q234 :)
                                             let q237 := Oom.dot (Int.ofNat 13) Oom.dotU (Oom.dot (Int.negSucc 0) q106 q21)
                                             let q239 := Oom.dot (Int.negSucc 0) q179 Oom.dotZ
                                             let q240 := Oom.dot (Int.ofNat 1) q106 q239
                                             have q245 := Oom.fuse_right _ _ _ _ _ _ q13 (Oom.L l) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q246 := Oom.fuse_left _ _ _ _ _ _ q245 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 q106 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.ofNat 13) rfl
                                             have q252 := fun (q236 : Oom.Miss false q237 → False) (q238 : Oom.Miss false q77 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q240) → False) (q241 : Oom.Miss false q77)
                                               (q242 : Oom.Miss true q183) => have q250 := (fun (q244 : Oom.Holds false q237) => have q249 := (Oom.fuse_pos _ _ _ _ _ _ q248 rfl rfl rfl true _ q242 q244 :); (q238 q241 q249 :) :);
                                               (Oom.pivot _ _ (fun (q243 : Oom.Miss false q237) => q236 q243) q250 :)
                                             have q253 := Oom.fuse_right _ _ _ _ _ _ q45 (Oom.L l) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q254 := Oom.fuse_left _ _ _ _ _ _ q253 q92 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q255 := Oom.fuse_cancel _ _ _ _ _ _ q254 q106 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                             have q257 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.L l) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q258 := Oom.fuse_left _ _ _ _ _ _ q257 (Oom.L 8192) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 q92 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                             have q261 := Oom.fuse_neg _ _ _ _ _ _ q260 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q13 _ _ _ (@Eq.refl ℤ
                                               (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _
                                               (@Oom.Laws.L_num_up _ 8192 rfl 13 (@Eq.refl Bool true))))
                                             have q262 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 13)
                                             have q263 := Oom.fuse_cancel _ _ _ _ _ _ q262 (Oom.L l) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.negSucc 13) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q265 := Oom.fuse_pos _ _ _ _ _ _ q264 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base l))
                                             have q266 := Oom.fuse_cancel _ _ _ _ _ _ q253 q92 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.negSucc 0) (Int.ofNat 13) (Int.negSucc 13) rfl
                                             have q268 := Oom.fuse_neg _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q265
                                             have q269 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q92 (Oom.dot (Int.ofNat 1) (Oom.L 8192) q21)))) (Oom.Miss false q93) _
                                               (And.left q104) q261 q268
                                             have q270 := Oom.fuse_cancel _ _ _ _ _ _ q28 q92 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.negSucc 12) (Int.ofNat 13) (Int.ofNat 0) rfl
                                             have q272 := Oom.fuse_pos _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q269)
                                             have q273 := Oom.fuse_neg _ _ _ _ _ _ q256 rfl rfl rfl false false q272
                                             have q274 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q276 := Oom.fuse_pos _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q54)
                                             have q277 := Oom.FM.Forward.constImp (Oom.Miss false q237) _ q276
                                             have q278 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q106 (Oom.dot (Int.ofNat 1) q92 Oom.dotZ)))) _ _ (And.right q119) q273 q277
                                             let q280 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q121 q109)
                                             let q282 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q121 q239)
                                             have q288 := Oom.fuse_left _ _ _ _ _ _ q13 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q289 := Oom.fuse_right _ _ _ _ _ _ q288 q106 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q290 := Oom.fuse_cancel _ _ _ _ _ _ q289 q121 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q294 := fun (q279 : Oom.Miss false q280 → Oom.Miss false q77 → False) (q281 : Oom.Miss true q282 → False) (q283 : Oom.Miss false q77) (q284 : Oom.Miss true (Oom.dot
                                               (Int.ofNat 0) Oom.dotU q240)) => have q286 := (fun (q285 : Oom.Miss false q280) => q279 q285 q283 :); have q293 := (fun (q287 : Oom.Holds false q280) =>
                                               have q292 := (Oom.fuse_pos _ _ _ _ _ _ q291 rfl rfl rfl true _ q284 q287 :); (q281 q292 :) :); (Oom.pivot _ _ q286 q293 :)
                                             let q304 := Oom.dot (Int.ofNat 1) (Oom.L l) q9
                                             let q305 := Oom.dot (Int.negSucc 1) Oom.dotU q304
                                             let q307 := Oom.dot (Int.negSucc 0) (Oom.L l) q6
                                             have q312 := Oom.fuse_right _ _ _ _ _ _ q13 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q313 := Oom.fuse_cancel _ _ _ _ _ _ q312 (Oom.L l) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q314 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 2) rfl
                                             have q317 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                                             have q318 := Oom.fuse_cancel _ _ _ _ _ _ q317 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q319 := Oom.fuse_cancel _ _ _ _ _ _ q318 (Oom.L l) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 0) rfl
                                             have q323 := fun (q303 : Oom.Miss false q10 → Oom.Miss true q305 → False) (q306 : Oom.Miss false q24 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU q307) → False)
                                               (q308 : Oom.Miss false q10) => have q310 := (fun (q309 : Oom.Miss true q305) => q303 q308 q309 :); have q315 := (Oom.weaken true false (Int.negSucc 2) (Int.negSucc 0) q9 rfl q308 :);
                                               have q322 := (fun (q311 : Oom.Holds true q305) => have q316 := (Oom.fuse_pos _ _ _ _ _ _ q314 rfl rfl rfl false _ q315 q311 :); have q321 := (Oom.fuse_pos _ _ _ _ _ _ q320 rfl rfl rfl true _
                                               (Oom.miss_neg true (Int.negSucc 0) rfl) q311 :); (q306 q316 q321 :) :); (Oom.pivot _ _ q310 q322 :)
                                             have q331 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                             have q332 := Oom.fuse_cancel _ _ _ _ _ _ q331 (Oom.L 65536) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.ofNat 14) (Int.negSucc 15) (Int.negSucc 0) rfl
                                             have q335 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q336 := Oom.fuse_left _ _ _ _ _ _ q335 (Oom.L l) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 (Oom.L 65536) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 14) (Int.negSucc 15) (Int.negSucc 1) rfl
                                             have q341 := fun (q324 : Oom.Miss false (Oom.dot (Int.negSucc 15) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ)) → False) (q325 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
                                               (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)) → Oom.Miss false q10 → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) q304)) → False) (q326 : Oom.Miss false q10)
                                               (q327 : Oom.Miss true q305) => have q329 := (fun (q328 : Oom.Miss false (Oom.dot (Int.negSucc 15) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ))) => q324 q328 :); have q340 := (fun
                                               (q330 : Oom.Holds false (Oom.dot (Int.negSucc 15) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ))) => have q334 := (Oom.fuse_pos _ _ _ _ _ _ q333 rfl rfl rfl true _ (Oom.miss_neg true
                                               (Int.negSucc 0) rfl) q330 :); have q339 := (Oom.fuse_pos _ _ _ _ _ _ q338 rfl rfl rfl true _ q327 q330 :); (q325 q334 q326 q339 :) :); (Oom.pivot _ _ q329 q340 :)
                                             let q343 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q154 q9)
                                             have q351 := Oom.fuse_cancel _ _ _ _ _ _ q312 q154 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                             have q354 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q355 := Oom.fuse_left _ _ _ _ _ _ q354 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q356 := Oom.fuse_cancel _ _ _ _ _ _ q355 q154 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                             have q359 := Oom.fuse_left _ _ _ _ _ _ q312 (Oom.L l) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q360 := Oom.fuse_left _ _ _ _ _ _ q359 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q361 := Oom.fuse_cancel _ _ _ _ _ _ q360 q154 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                             have q366 := fun (q342 : Oom.Miss false q343 → False) (q344 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                               (Oom.L 65536) Oom.dotZ)) → Oom.Miss false q157 → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q154 (Oom.dot (Int.negSucc 0) (Oom.L 65536) q6))) → Oom.Miss true
                                               (Oom.dot (Int.ofNat 14) Oom.dotU q158) → False) (q345 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) (q346 : Oom.Miss false q10)
                                               (q347 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) q304))) => have q350 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 14) (Oom.dot
                                               (Int.negSucc 0) (Oom.L 65536) Oom.dotZ) rfl q345 :); have q364 := (fun (q349 : Oom.Holds false q343) => have q353 := (Oom.fuse_pos _ _ _ _ _ _ q352 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                               (@Eq.refl Bool true) false _ q346 q349 :); have q358 := (Oom.fuse_pos _ _ _ _ _ _ q357 rfl rfl rfl true _ q345 q349 :);
                                               have q363 := (Oom.fuse_pos _ _ _ _ _ _ q362 rfl rfl rfl true _ q347 q349 :); (q344 q350 q353 q358 q363 :) :); (Oom.pivot _ _ (fun (q348 : Oom.Miss false q343) => q342 q348) q364 :)
                                             have q367 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (n + l)))
                                             let q370 := Oom.dot (Int.ofNat 14) Oom.dotU q182
                                             have q378 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q379 := Oom.fuse_right _ _ _ _ _ _ q378 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q380 := Oom.fuse_right _ _ _ _ _ _ q379 q154 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 q179 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                             have q384 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                             have q387 := fun (q368 : Oom.Miss false q180 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)) → Oom.Miss false q157 → False)
                                               (q369 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q179 q6)) → Oom.Miss true q370 → False) (q371 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                               (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) (q372 : Oom.Miss false q157) (q373 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q154 (Oom.dot (Int.negSucc 0)
                                               (Oom.L 65536) q6)))) (q374 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q158)) => have q376 := (fun (q375 : Oom.Miss false q180) => q368 q375 q371 q372 :); have q386 := (fun
                                               (q377 : Oom.Holds false q180) => have q383 := (Oom.fuse_pos _ _ _ _ _ _ q382 rfl rfl rfl true _ q373 q377 :); have q385 := (Oom.fuse_pos _ _ _ _ _ _ q384 (@Eq.refl Bool true)
                                               (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q374 q377 :); (q369 q383 q385 :) :); (Oom.pivot _ _ q376 q386 :)
                                             let q389 := Oom.dot (Int.ofNat 13) Oom.dotU (Oom.dot (Int.negSucc 0) q73 q6)
                                             let q391 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q73 q239)
                                             have q396 := Oom.fuse_right _ _ _ _ _ _ q13 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q397 := Oom.fuse_left _ _ _ _ _ _ q396 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q398 := Oom.fuse_cancel _ _ _ _ _ _ q397 q73 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 1) (Int.ofNat 13) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                             have q403 := fun (q388 : Oom.Miss false q389 → False) (q390 : Oom.Miss true q391 → Oom.Miss true q370 → False) (q392 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
                                               (Int.negSucc 0) q179 q6))) (q393 : Oom.Miss true q370) => have q401 := (fun (q395 : Oom.Holds false q389) => have q400 := (Oom.fuse_pos _ _ _ _ _ _ q399 rfl rfl rfl true _ q392 q395 :);
                                               (q390 q400 q393 :) :); (Oom.pivot _ _ (fun (q394 : Oom.Miss false q389) => q388 q394) q401 :)
                                             have q404 := Oom.fuse_right _ _ _ _ _ _ q45 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q405 := Oom.fuse_left _ _ _ _ _ _ q404 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q406 := Oom.fuse_cancel _ _ _ _ _ _ q405 q73 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                             have q408 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q409 := Oom.fuse_left _ _ _ _ _ _ q408 (Oom.L 8192) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q410 := Oom.fuse_cancel _ _ _ _ _ _ q409 q56 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                                             have q412 := Oom.fuse_neg _ _ _ _ _ _ q411 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q13 _ _ _ (@Eq.refl ℤ
                                               (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _
                                               (@Oom.Laws.L_num_up _ 8192 rfl 13 (@Eq.refl Bool true))))
                                             have q413 := Oom.fuse_cancel _ _ _ _ _ _ q404 q56 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.negSucc 0) (Int.ofNat 13) (Int.negSucc 13) rfl
                                             have q415 := Oom.fuse_cancel _ _ _ _ _ _ q262 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.negSucc 13) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q417 := Oom.fuse_pos _ _ _ _ _ _ q416 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base n))
                                             have q418 := Oom.fuse_neg _ _ _ _ _ _ q414 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q417
                                             have q419 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q56 (Oom.dot (Int.ofNat 1) (Oom.L 8192) q6)))) (Oom.Miss false q57) _
                                               (And.left q71) q412 q418
                                             have q420 := Oom.fuse_cancel _ _ _ _ _ _ q14 q56 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q421 := Oom.fuse_both _ _ _ _ _ _ q420 Oom.dotU (Int.negSucc 12) (Int.ofNat 13) (Int.ofNat 0) rfl
                                             have q422 := Oom.fuse_pos _ _ _ _ _ _ q421 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q419)
                                             have q423 := Oom.fuse_neg _ _ _ _ _ _ q407 rfl rfl rfl false false q422
                                             have q424 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q73 (Oom.dot (Int.ofNat 1) q56 Oom.dotZ)))) _ _ (And.right q90) q423
                                               (@Oom.FM.Forward.constImp _ _ q276)
                                             have q434 := fun (q425 : Oom.Miss false q237 → False) (q426 : Oom.Miss true q391 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q240) → False) (q427 : Oom.Miss true q391)
                                               (q428 : Oom.Miss true q370) => have q432 := (fun (q430 : Oom.Holds false q237) => q426 q427 (@Oom.fuse_pos _ _ _ _ q237 q370 (@Oom.fuse_both _ _ _ q240 _ q182 q247 _ _ _ _ (@Eq.refl ℤ
                                               (Int.ofNat 14))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q428 q430) :); (Oom.pivot _ _ (fun (q429 : Oom.Miss false q237) => q425 q429) q432 :)
                                             have q441 := Oom.fuse_right _ _ _ _ _ _ q13 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q442 := Oom.fuse_left _ _ _ _ _ _ q441 q73 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q443 := Oom.fuse_cancel _ _ _ _ _ _ q442 q121 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                             have q446 := Oom.fuse_left _ _ _ _ _ _ q441 q106 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q447 := Oom.fuse_cancel _ _ _ _ _ _ q446 q121 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                             have q452 := fun (q435 : Oom.Miss true q282 → False) (q436 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q121 q76)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                               (Oom.dot (Int.negSucc 0) q121 q109)) → False) (q437 : Oom.Miss true q391) (q438 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q240)) => have q450 := (fun (q440 : Oom.Holds true q282) =>
                                               have q445 := (Oom.fuse_pos _ _ _ _ _ _ q444 rfl rfl rfl false _ q437 q440 :); have q449 := (Oom.fuse_pos _ _ _ _ _ _ q448 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                               (@Eq.refl Bool true) false _ q438 q440 :); (q436 q445 q449 :) :); (Oom.pivot _ _ (fun (q439 : Oom.Miss true q282) => q435 q439) q450 :)
                                             have q453 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                                             have q464 := Oom.fuse_left _ _ _ _ _ _ q378 (Oom.L l) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 (Oom.L 65536) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 14) (Int.negSucc 15) (Int.negSucc 1) rfl
                                             have q470 := fun (q457 : Oom.Miss false (Oom.dot (Int.negSucc 15) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ)) → False) (q458 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
                                               (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)) → Oom.Miss false q24 → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) q307)) → False) (q459 : Oom.Miss false q24)
                                               (q460 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU q307)) => have q462 := (fun (q461 : Oom.Miss false (Oom.dot (Int.negSucc 15) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ))) =>
                                               q457 q461 :); have q469 := (fun (q463 : Oom.Holds false (Oom.dot (Int.negSucc 15) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ))) => have q467 := (Oom.fuse_pos _ _ _ _ _ _ q466
                                               (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q460 q463 :); (q458 (@Oom.fuse_pos _ _ _ _ _ _ q333 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
                                               (Oom.miss_neg true (Int.negSucc 0) rfl) q463) q459 q467 :) :); (Oom.pivot _ _ q462 q469 :)
                                             have q480 := Oom.fuse_right _ _ _ _ _ _ q378 (Oom.L l) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q481 := Oom.fuse_left _ _ _ _ _ _ q480 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q482 := Oom.fuse_cancel _ _ _ _ _ _ q481 q154 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q483 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                             have q488 := fun (q471 : Oom.Miss false q155 → False) (q472 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                               (Oom.L 65536) Oom.dotZ)) → Oom.Miss false q157 → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q154 (Oom.dot (Int.negSucc 0) (Oom.L 65536) q6))) → Oom.Miss true
                                               (Oom.dot (Int.ofNat 14) Oom.dotU q158) → False) (q473 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) (q474 : Oom.Miss false q24)
                                               (q475 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) q307))) => have q478 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 14) (Oom.dot
                                               (Int.negSucc 0) (Oom.L 65536) Oom.dotZ) rfl q473 :); have q486 := (fun (q477 : Oom.Holds false q155) => have q479 := (Oom.fuse_pos _ _ _ _ _ _ q167 rfl rfl rfl false _ q474 q477 :);
                                               have q484 := (Oom.fuse_pos _ _ _ _ _ _ q483 rfl rfl rfl true _ q475 q477 :); (q472 q478 q479 q484 (@Oom.fuse_pos _ _ _ _ q155 _ (@Oom.fuse_both _ _ _ q158 _ _ q171 _ _ _ _ (@Eq.refl ℤ
                                               (Int.ofNat 14))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q473 q477) :) :); (Oom.pivot _ _ (fun (q476 : Oom.Miss false q155) => q471 q476) q486 :)
                                             have q491 := fun (q1 : Nat.lt (65536 * (n + l)) q4) => have q136 := (Oom.combine _ _ _ q134 (And.left q135) (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q137 := (Oom.combine _ _ _ q103
                                               (And.right (And.right q104)) (Oom.combine _ _ _ q118 (And.left q119) q136) :); have q138 := (Oom.combine _ _ _ q70 (And.right (And.right q71)) (Oom.combine _ _ _ q89 (And.left q90) q137) :);
                                               have q297 := (fun (q295 : Oom.Miss true q282) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q179 q121 _ q239 rfl) q295) :);
                                               have q298 := (Oom.combine _ _ _ q252 q278 (Oom.combine _ _ _ q294 (And.right q135) q297) :); have q299 := (Oom.combine _ _ _ q224 (And.right (And.right q71)) (Oom.combine _ _ _ q235
                                               (And.left q90) q298) :); have q300 := (Oom.combine _ _ _ q198 q203 (Oom.combine _ _ _ q213 q54 q299) :); have q301 := (Oom.combine _ _ _ q151 q152 (Oom.combine _ _ _ q176 q177 q300) :);
                                               have q302 := (Oom.combine _ _ _ q33 (Oom.combine _ _ _ q43 q54 q138) q301 :); have q454 := (Oom.combine _ _ _ q434 q278 (Oom.combine _ _ _ q452 q297 q453) :);
                                               have q455 := (Oom.combine _ _ _ q387 q203 (Oom.combine _ _ _ q403 q424 q454) :); have q456 := (Oom.combine _ _ _ q341 q152 (Oom.combine _ _ _ q366 q367 q455) :);
                                               have q489 := (Oom.combine _ _ _ q470 q152 (Oom.combine _ _ _ q488 q177 q455) :); (Oom.combine _ _ _ q19 q302 (Oom.combine _ _ _ q323 q456 q489) :)
                                             exact Nat.le_of_not_gt q491)

lemma add_full {n l k} :
    Gates (fun p : (Lane n l × Vec k) × (Lane n l × Vec k) => p.1 + p.2)
      (2 ^ 20 * (n + l + k)) := by
  change Gates (fun p : (Lane n l × Vec k) × (Lane n l × Vec k) =>
    (p.1.1 + p.2.1, p.1.2 + p.2.2)) _
  (suffices q0 : 0 + 0 + 65536 * (n + l) + (0 + 0 + 8192 * k) ≤ 2 ^ 20 * (n + l + k) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Cost.own ((Lane n l × Vec k) × Lane n l × Vec k) instBusProd
      have q2 := Cost.fst (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q1)
      have q3 := Cost.fst (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q1)
      have q4 := Cost.pair (Cost.map (Cost.pair q2 q3) (@add_lane n l)) (@Cost.map _ _ _ _ _ _ _ _ _ _ (@Cost.pair _ _ _ _ _ _ _ _ _ _ (@Cost.snd _ _ _ _ _ _ _ _ (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q1)) (@Cost.snd _ _ _ _ _ _ _ _
        (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q1))) (@add_vec k))
      exact Cost.le q4 q0)); (set_option backward.isDefEq.respectTransparency false in
                              let q2 := 2 ^ 20 * (n + l + k)
                              let q3 := 0 + 0 + 65536 * (n + l)
                              let q4 := 0 + 0 + 8192 * k
                              let q5 := q3 + q4
                              let q7 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ)
                              have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                              have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q17 := fun (q6 : Oom.Miss false q7 → False) (q8 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ)) → False) => have q15 := (fun (q10 : Oom.Holds false q7) =>
                                have q14 := (Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q10 :); (q8 q14 :) :); (Oom.pivot _ _ (fun (q9 : Oom.Miss false q7) => q6 q9) q15 :)
                              let q19 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L l) Oom.dotZ)
                              have q27 := fun (q18 : Oom.Miss false q7 → Oom.Miss false q19 → False) (q20 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L l) Oom.dotZ)) → False) (q21 : Oom.Miss false q7) =>
                                have q25 := (fun (q23 : Oom.Holds false q19) => q20 (@Oom.fuse_pos _ _ _ _ q19 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q11 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ (Oom.miss_neg false
                                (Int.negSucc 0) rfl) q23) :); (Oom.pivot _ _ (fun (q22 : Oom.Miss false q19) => q18 q21 q22) q25 :)
                              let q29 := Oom.L (n + l)
                              let q30 := Oom.dot (Int.ofNat 1) q29 Oom.dotZ
                              let q31 := Oom.dot (Int.ofNat 0) Oom.dotU q30
                              have q37 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q29 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q43 := fun (q28 : Oom.Miss false q31 → False) (q32 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q29 (Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ))) → Oom.Miss false q19 → False)
                                (q33 : Oom.Miss false q7) (q34 : Oom.Miss false q19) => have q41 := (fun (q36 : Oom.Holds false q31) => have q40 := (Oom.fuse_pos _ _ _ _ _ _ q39 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) false _ q33 q36 :); (q32 q40 q34 :) :); (Oom.pivot _ _ (fun (q35 : Oom.Miss false q31) => q28 q35) q41 :)
                              let q45 := Oom.dot (Int.ofNat 1) (Oom.L k) Oom.dotZ
                              let q46 := Oom.dot (Int.ofNat 0) Oom.dotU q45
                              let q48 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L k) Oom.dotZ)
                              have q52 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q57 := fun (q44 : Oom.Miss false q31 → Oom.Miss false q46 → False) (q47 : Oom.Miss false q48 → Oom.Miss false q31 → False) (q49 : Oom.Miss false q31) => have q55 := (fun (q51 : Oom.Holds false q46) =>
                                have q54 := (Oom.fuse_pos _ _ _ _ _ _ q53 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q51 :); (q47 q54 q49 :) :); (Oom.pivot _ _ (fun (q50 : Oom.Miss false q46) => q44 q49 q50) q55 :)
                              have q67 := fun (q58 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ)) → False) (q59 : Oom.Miss false q31 → Oom.Miss false q46 → Oom.Miss false (Oom.dot
                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)) → False) (q60 : Oom.Miss false q31) (q61 : Oom.Miss false q46) => have q63 := (fun (q62 : Oom.Miss false (Oom.dot
                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) => q58 q62 :); have q66 := (fun (q64 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                (0 + 0)) Oom.dotZ))) => q59 q60 q61 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q11 _ _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q64) :); (Oom.pivot _ _ q63 q66 :)
                              have q68 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                              have q69 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                              have q70 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q73 := Oom.fuse_neg _ _ _ _ _ _ q72 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q11 _ _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl)))
                              have q74 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q76 := Oom.fuse_pos _ _ _ _ _ _ q75 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                              have q77 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q76
                              have q78 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q68) q73 q77
                              let q80 := Oom.L (65536 * (n + l))
                              let q81 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 Oom.dotZ)
                              let q83 := Oom.dot (Int.ofNat 1) q80 Oom.dotZ
                              let q84 := Oom.dot (Int.ofNat 0) Oom.dotU q83
                              have q90 := Oom.fuse_cancel _ _ _ _ _ _ q11 q80 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q95 := fun (q79 : Oom.Miss false q81 → Oom.Miss false q31 → False) (q82 : Oom.Miss false q84 → Oom.Miss false q46 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                (0 + 0)) Oom.dotZ)) → False) (q85 : Oom.Miss false q31) (q86 : Oom.Miss false q46) (q87 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))) => have q93 := (fun
                                (q89 : Oom.Holds false q81) => have q92 := (Oom.fuse_pos _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q89 :);
                                (q82 q92 q86 q87 :) :); (Oom.pivot _ _ (fun (q88 : Oom.Miss false q81) => q79 q88 q85) q93 :)
                              have q96 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (65536 * (n + l)))
                              let q98 := Oom.L q3
                              let q99 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q98 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))
                              let q101 := Oom.dot (Int.ofNat 1) q98 Oom.dotZ
                              let q102 := Oom.dot (Int.ofNat 0) Oom.dotU q101
                              have q108 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 q98 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q114 := fun (q97 : Oom.Miss false q99 → Oom.Miss false q84 → False) (q100 : Oom.Miss false q46 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                (0 + 0)) Oom.dotZ)) → Oom.Miss false q102 → False) (q103 : Oom.Miss false q84) (q104 : Oom.Miss false q46) (q105 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                (0 + 0)) Oom.dotZ))) => have q112 := (fun (q107 : Oom.Holds false q99) => have q111 := (Oom.fuse_pos _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q105 q107 :);
                                (q100 q104 q105 q111 :) :); (Oom.pivot _ _ (fun (q106 : Oom.Miss false q99) => q97 q106 q103) q112 :)
                              have q115 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                              let q117 := Oom.L (8192 * k)
                              let q118 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q117 Oom.dotZ)
                              have q128 := fun (q116 : Oom.Miss false q118 → Oom.Miss false q46 → False) (q119 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q117 Oom.dotZ)) → Oom.Miss false (Oom.dot
                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)) → Oom.Miss false q102 → False) (q120 : Oom.Miss false q46) (q121 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))) (q122 : Oom.Miss false q102) => have q124 := (fun (q123 : Oom.Miss false q118) => q116 q123 q120 :); have q127 := (fun (q125 : Oom.Holds false q118) => q119
                                (@Oom.fuse_pos _ _ _ _ q118 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q11 q117 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
                                (Oom.miss_neg false (Int.negSucc 0) rfl) q125) q121 q122 :); (Oom.pivot _ _ q124 q127 :)
                              have q129 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (8192 * k))
                              let q131 := Oom.L q4
                              let q132 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q131 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))
                              let q134 := Oom.dot (Int.ofNat 1) q131 Oom.dotZ
                              have q143 := fun (q130 : Oom.Miss false q132 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q117 Oom.dotZ)) → False) (q133 : Oom.Miss false (Oom.dot
                                (Int.ofNat 0) Oom.dotU q134) → Oom.Miss false q102 → False) (q135 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q117 Oom.dotZ))) (q136 : Oom.Miss false (Oom.dot
                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))) (q137 : Oom.Miss false q102) => have q139 := (fun (q138 : Oom.Miss false q132) => q130 q138 q135 :); have q142 := (fun
                                (q140 : Oom.Holds false q132) => q133 (@Oom.fuse_pos _ _ _ _ q132 _ (@Oom.fuse_both _ _ _ q134 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q108 q131 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q136 q140) q137 :); (Oom.pivot _ _ q139 q142 :)
                              have q144 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                              let q146 := Oom.L q5
                              let q147 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q146 q101)
                              have q154 := Oom.fuse_right _ _ _ _ _ _ q11 q98 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q146 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q159 := fun (q145 : Oom.Miss false q147 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q134) → False) (q148 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                (Int.ofNat 1) q146 Oom.dotZ)) → False) (q149 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q134)) (q150 : Oom.Miss false q102) => have q152 := (fun (q151 : Oom.Miss false q147) => q145 q151 q149 :);
                                have q158 := (fun (q153 : Oom.Holds false q147) => have q157 := (Oom.fuse_pos _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q150 q153 :); (q148 q157 :) :);
                                (Oom.pivot _ _ q152 q158 :)
                              have q160 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
                              have q171 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 7)
                              have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 13) (Int.negSucc 19) (Int.negSucc 0) rfl
                              have q176 := fun (q164 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q165 : (Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU (Oom.dot
                                (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q48 → Oom.Miss false q31 → False :)) (q166 : Oom.Miss false q48) (q167 : Oom.Miss false q31) => have q169 := (fun (q168 : (Oom.Miss false (Oom.dot
                                (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q164 q168 :); have q175 := (fun (q170 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                (2 ^ 20)) Oom.dotZ)) :)) => have q174 := (Oom.fuse_pos _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q170 :);
                                (q165 q174 q166 q167 :) :); (Oom.pivot _ _ q169 q175 :)
                              have q177 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V 20) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) rfl
                              have q179 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 20) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 20)))
                              have q180 := Oom.fuse_pos _ _ _ _ _ _ q178 rfl rfl rfl true _ Oom.miss_zero q179
                              have q181 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.V 20) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 (Oom.L (2 ^ 20) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) rfl
                              have q184 := Oom.fuse_neg _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q180
                              have q185 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) (Oom.dot (Int.negSucc 0) (Oom.V 20) Oom.dotZ))) :) _ (Oom.Laws.L_powTwo_lo _ _
                                (@Eq.refl ℕ (2 ^ 20 :))) q184
                              let q187 := Oom.L (n + l + k)
                              let q188 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q187 (Oom.dot (Int.negSucc 0) (Oom.L k) Oom.dotZ))
                              let q190 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q187 Oom.dotZ)
                              let q191 := Oom.dot (Int.negSucc 0) q187 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q45)
                              have q197 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q187 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q201 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L k) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q202 := Oom.fuse_left _ _ _ _ _ _ q201 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q187 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 13) (@Eq.refl ℤ (Int.ofNat 13))
                              have q209 := fun (q186 : Oom.Miss false q188 → False) (q189 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q190 → Oom.Miss false q31 → Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU q191) → False :)) (q192 : (Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU (Oom.dot
                                (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q193 : Oom.Miss false q48) (q194 : Oom.Miss false q31) => have q206 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 13) (Oom.dot (Int.negSucc 0) (Oom.L
                                (2 ^ 20)) Oom.dotZ :) rfl q192 :); have q207 := (fun (q196 : Oom.Holds false q188) => have q200 := (Oom.fuse_pos _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) false _ q193 q196 :); have q205 := (Oom.fuse_pos _ _ _ _ _ _ q204 rfl rfl rfl true _ q192 q196 :); (q189 q206 q200 q194 q205 :) :);
                                (Oom.pivot _ _ (fun (q195 : Oom.Miss false q188) => q186 q195) q207 :)
                              have q210 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (n + l + k)))
                              let q212 := Oom.L q2
                              let q213 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q212 (Oom.dot (Int.negSucc 0) q187 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)))
                              let q215 := Oom.dot (Int.negSucc 0) q212 q45
                              let q216 := Oom.dot (Int.ofNat 13) Oom.dotU q215
                              have q224 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q225 := Oom.fuse_right _ _ _ _ _ _ q224 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q226 := Oom.fuse_right _ _ _ _ _ _ q225 q187 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 q212 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 13) rfl
                              have q231 := fun (q211 : (Oom.Miss false q213 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q190 → False :))
                                (q214 : Oom.Miss false q31 → Oom.Miss true q216 → False) (q217 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q218 : Oom.Miss false q190)
                                (q219 : Oom.Miss false q31) (q220 : Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU q191)) => have q222 := (fun (q221 : Oom.Miss false q213) => q211 q221 q217 q218 :); have q230 := (fun
                                (q223 : Oom.Holds false q213) => have q229 := (Oom.fuse_pos _ _ _ _ _ _ q228 rfl rfl rfl true _ q220 q223 :); (q214 q219 q229 :) :); (Oom.pivot _ _ q222 q230 :)
                              have q236 := fun (q232 : Oom.Miss false q213) (q233 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q234 : Oom.Miss false q190) =>
                                Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q212 _ _ _ (@Oom.Order.step _ _ _ q187 _ _ rfl) rfl) q232) q233 q234
                              have q246 := fun (q237 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ)) → False) (q238 : Oom.Miss false q31 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)) → Oom.Miss true q216 → False) (q239 : Oom.Miss false q31) (q240 : Oom.Miss true q216) => have q242 := (fun (q241 : Oom.Miss false (Oom.dot
                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) => q237 q241 :); have q245 := (fun (q243 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                (0 + 0)) Oom.dotZ))) => q238 q239 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q11 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q243) q240 :); (Oom.pivot _ _ q242 q245 :)
                              have q257 := fun (q247 : Oom.Miss false q81 → Oom.Miss false q31 → False) (q248 : Oom.Miss false q84 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                (0 + 0)) Oom.dotZ)) → Oom.Miss true q216 → False) (q249 : Oom.Miss false q31) (q250 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)))
                                (q251 : Oom.Miss true q216) => have q253 := (fun (q252 : Oom.Miss false q81) => q247 q252 q249 :); have q256 := (fun (q254 : Oom.Holds false q81) =>
                                have q255 := (Oom.fuse_pos _ _ _ _ _ _ q91 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q254 :); (q248 q255 q250 q251 :) :); (Oom.pivot _ _ q253 q256 :)
                              have q268 := fun (q258 : Oom.Miss false q99 → Oom.Miss false q84 → False) (q259 : Oom.Miss false q102 → Oom.Miss true q216 → False) (q260 : Oom.Miss false q84) (q261 : Oom.Miss false (Oom.dot
                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))) (q262 : Oom.Miss true q216) => have q264 := (fun (q263 : Oom.Miss false q99) => q258 q263 q260 :); have q267 := (fun
                                (q265 : Oom.Holds false q99) => q259 (@Oom.fuse_pos _ _ _ q102 q99 _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q261 q265) q262 :); (Oom.pivot _ _ q264 q267 :)
                              let q270 := Oom.dot (Int.ofNat 13) Oom.dotU (Oom.dot (Int.negSucc 0) q131 q45)
                              let q272 := Oom.dot (Int.negSucc 0) q212 Oom.dotZ
                              let q273 := Oom.dot (Int.ofNat 1) q131 q272
                              have q278 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q279 := Oom.fuse_left _ _ _ _ _ _ q278 q212 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q280 := Oom.fuse_cancel _ _ _ _ _ _ q279 q131 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.ofNat 13) rfl
                              have q285 := fun (q269 : Oom.Miss false q270 → False) (q271 : Oom.Miss false q102 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q273) → False) (q274 : Oom.Miss false q102) (q275 : Oom.Miss true q216) =>
                                have q283 := (fun (q277 : Oom.Holds false q270) => have q282 := (Oom.fuse_pos _ _ _ _ _ _ q281 rfl rfl rfl true _ q275 q277 :); (q271 q274 q282 :) :);
                                (Oom.pivot _ _ (fun (q276 : Oom.Miss false q270) => q269 q276) q283 :)
                              have q286 := Oom.fuse_right _ _ _ _ _ _ q69 (Oom.L k) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q287 := Oom.fuse_left _ _ _ _ _ _ q286 q117 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 q131 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                              have q290 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q291 := Oom.fuse_left _ _ _ _ _ _ q290 (Oom.L 8192) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 q117 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.ofNat 0) (Int.ofNat 13) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
                              have q294 := Oom.fuse_neg _ _ _ _ _ _ q293 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q11 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 8192 rfl 13 (@Eq.refl Bool true))))
                              have q295 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 13)
                              have q296 := Oom.fuse_cancel _ _ _ _ _ _ q295 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.negSucc 13) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q298 := Oom.fuse_pos _ _ _ _ _ _ q297 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base k))
                              have q299 := Oom.fuse_cancel _ _ _ _ _ _ q286 q117 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.negSucc 0) (Int.ofNat 13) (Int.negSucc 13) rfl
                              have q301 := Oom.fuse_neg _ _ _ _ _ _ q300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q298
                              have q302 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q117 (Oom.dot (Int.ofNat 1) (Oom.L 8192) q45)))) (Oom.Miss false q118) _ (And.left q129) q294 q301
                              have q303 := Oom.fuse_cancel _ _ _ _ _ _ q52 q117 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.negSucc 12) (Int.ofNat 13) (Int.ofNat 0) rfl
                              have q305 := Oom.fuse_pos _ _ _ _ _ _ q304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q302)
                              have q306 := Oom.fuse_neg _ _ _ _ _ _ q289 rfl rfl rfl false false q305
                              have q307 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q309 := Oom.fuse_pos _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q78)
                              have q310 := Oom.FM.Forward.constImp (Oom.Miss false q270) _ q309
                              have q311 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q131 (Oom.dot (Int.ofNat 1) q117 Oom.dotZ)))) _ _ (And.right q144) q306 q310
                              let q313 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q146 q134)
                              let q315 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q146 q272)
                              have q321 := Oom.fuse_left _ _ _ _ _ _ q11 q212 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q322 := Oom.fuse_right _ _ _ _ _ _ q321 q131 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q146 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q327 := fun (q312 : Oom.Miss false q313 → Oom.Miss false q102 → False) (q314 : Oom.Miss true q315 → False) (q316 : Oom.Miss false q102) (q317 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q273)) =>
                                have q319 := (fun (q318 : Oom.Miss false q313) => q312 q318 q316 :); have q326 := (fun (q320 : Oom.Holds false q313) => have q325 := (Oom.fuse_pos _ _ _ _ _ _ q324 rfl rfl rfl true _ q317 q320 :);
                                (q314 q325 :) :); (Oom.pivot _ _ q319 q326 :)
                              have q336 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (n + l)))
                              let q338 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q29 (Oom.dot (Int.negSucc 0) (Oom.L l) Oom.dotZ))
                              let q340 := Oom.dot (Int.negSucc 0) q29 Oom.dotZ
                              let q341 := Oom.dot (Int.negSucc 0) Oom.dotU q340
                              have q345 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.L l) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q346 := Oom.fuse_cancel _ _ _ _ _ _ q345 q29 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q351 := fun (q337 : Oom.Miss false q338 → False) (q339 : Oom.Miss false q341 → False) (q342 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L l) Oom.dotZ))) =>
                                have q349 := (fun (q344 : Oom.Holds false q338) => have q348 := (Oom.fuse_pos _ _ _ _ _ _ q347 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q342 q344 :); (q339 q348 :) :);
                                (Oom.pivot _ _ (fun (q343 : Oom.Miss false q338) => q337 q343) q349 :)
                              have q352 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (n + l)))
                              let q354 := Oom.dot (Int.ofNat 1) (Oom.L k) q340
                              let q355 := Oom.dot (Int.negSucc 5) Oom.dotU q354
                              let q357 := Oom.dot (Int.negSucc 0) (Oom.L k) q30
                              have q362 := Oom.fuse_right _ _ _ _ _ _ q11 q29 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.negSucc 0) (Int.negSucc 5) (Int.negSucc 6) rfl
                              have q367 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 9)
                              have q368 := Oom.fuse_cancel _ _ _ _ _ _ q367 q29 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q369 := Oom.fuse_cancel _ _ _ _ _ _ q368 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.negSucc 2) (Int.negSucc 5) (Int.negSucc 0) rfl
                              have q373 := fun (q353 : Oom.Miss false q341 → Oom.Miss true q355 → False) (q356 : Oom.Miss false q48 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU q357) → False) (q358 : Oom.Miss false q341) =>
                                have q360 := (fun (q359 : Oom.Miss true q355) => q353 q358 q359 :); have q365 := (Oom.weaken true false (Int.negSucc 6) (Int.negSucc 0) q340 rfl q358 :); have q372 := (fun (q361 : Oom.Holds true q355) =>
                                have q366 := (Oom.fuse_pos _ _ _ _ _ _ q364 rfl rfl rfl false _ q365 q361 :); have q371 := (Oom.fuse_pos _ _ _ _ _ _ q370 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q361 :);
                                (q356 q366 q371 :) :); (Oom.pivot _ _ q360 q372 :)
                              have q381 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
                              have q382 := Oom.fuse_cancel _ _ _ _ _ _ q381 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q383 := Oom.fuse_both _ _ _ _ _ _ q382 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 0) rfl
                              have q385 := Oom.fuse_left _ _ _ _ _ _ q11 q29 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q386 := Oom.fuse_left _ _ _ _ _ _ q385 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q387 := Oom.fuse_cancel _ _ _ _ _ _ q386 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q388 := Oom.fuse_both _ _ _ _ _ _ q387 Oom.dotU (Int.ofNat 14) (Int.negSucc 19) (Int.negSucc 5) rfl
                              have q391 := fun (q374 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q375 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
                                (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q341 → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q354)) → False :)) (q376 : Oom.Miss false q341)
                                (q377 : Oom.Miss true q355) => have q379 := (fun (q378 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q374 q378 :); have q390 := (fun
                                (q380 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => have q384 := (Oom.fuse_pos _ _ _ _ _ _ q383 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q380 :); have q389 := (Oom.fuse_pos _ _ _ _ _ _ q388 rfl rfl rfl true _ q377 q380 :); (q375 q384 q376 q389 :) :);
                                (Oom.pivot _ _ q379 q390 :)
                              let q393 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q187 q340)
                              have q400 := Oom.fuse_cancel _ _ _ _ _ _ q362 q187 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q401 := Oom.fuse_both _ _ _ _ _ _ q400 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q403 := Oom.fuse_cancel _ _ _ _ _ _ q11 q29 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q404 := Oom.fuse_left _ _ _ _ _ _ q403 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q405 := Oom.fuse_cancel _ _ _ _ _ _ q404 q187 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
                              have q408 := Oom.fuse_left _ _ _ _ _ _ q362 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q409 := Oom.fuse_left _ _ _ _ _ _ q408 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q410 := Oom.fuse_cancel _ _ _ _ _ _ q409 q187 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                              have q416 := fun (q392 : Oom.Miss false q393 → False) (q394 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q190 → Oom.Miss true
                                (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q187 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q30))) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q191) → False :)) (q395 : (Oom.Miss true
                                (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q396 : Oom.Miss false q341) (q397 : (Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                (2 ^ 20)) q354)) :)) => have q413 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 17) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ :) rfl q395 :); have q414 := (fun (q399 : Oom.Holds false q393) =>
                                have q402 := (Oom.fuse_pos _ _ _ _ _ _ q401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q396 q399 :); have q407 := (Oom.fuse_pos _ _ _ _ _ _ q406 rfl rfl rfl true _ q395 q399 :);
                                have q412 := (Oom.fuse_pos _ _ _ _ _ _ q411 rfl rfl rfl true _ q397 q399 :); (q394 q413 q402 q407 q412 :) :); (Oom.pivot _ _ (fun (q398 : Oom.Miss false q393) => q392 q398) q414 :)
                              have q417 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (n + l + k)))
                              let q420 := Oom.dot (Int.ofNat 14) Oom.dotU q215
                              have q428 := Oom.fuse_left _ _ _ _ _ _ q11 q29 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q429 := Oom.fuse_right _ _ _ _ _ _ q428 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q430 := Oom.fuse_right _ _ _ _ _ _ q429 q187 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q431 := Oom.fuse_cancel _ _ _ _ _ _ q430 q212 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
                              have q434 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                              have q437 := fun (q418 : (Oom.Miss false q213 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q190 → False :)) (q419 : Oom.Miss true
                                (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q212 q30)) → Oom.Miss true q420 → False) (q421 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                (2 ^ 20)) Oom.dotZ)) :)) (q422 : Oom.Miss false q190) (q423 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q187 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q30))) :))
                                (q424 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q191)) => have q426 := (fun (q425 : Oom.Miss false q213) => q418 q425 q421 q422 :); have q436 := (fun (q427 : Oom.Holds false q213) =>
                                have q433 := (Oom.fuse_pos _ _ _ _ _ _ q432 rfl rfl rfl true _ q423 q427 :); have q435 := (Oom.fuse_pos _ _ _ _ _ _ q434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q424 q427 :);
                                (q419 q433 q435 :) :); (Oom.pivot _ _ q426 q436 :)
                              let q439 := Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q98 q30)
                              let q441 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q98 q272)
                              have q446 := Oom.fuse_right _ _ _ _ _ _ q11 q29 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q447 := Oom.fuse_left _ _ _ _ _ _ q446 q212 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q448 := Oom.fuse_cancel _ _ _ _ _ _ q447 q98 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.ofNat 1) (Int.ofNat 16) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
                              have q453 := fun (q438 : Oom.Miss false q439 → False) (q440 : Oom.Miss true q441 → Oom.Miss true q420 → False) (q442 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q212 q30)))
                                (q443 : Oom.Miss true q420) => have q451 := (fun (q445 : Oom.Holds false q439) => have q450 := (Oom.fuse_pos _ _ _ _ _ _ q449 rfl rfl rfl true _ q442 q445 :); (q440 q450 q443 :) :);
                                (Oom.pivot _ _ (fun (q444 : Oom.Miss false q439) => q438 q444) q451 :)
                              have q454 := Oom.fuse_right _ _ _ _ _ _ q69 q29 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q455 := Oom.fuse_left _ _ _ _ _ _ q454 q80 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q456 := Oom.fuse_cancel _ _ _ _ _ _ q455 q98 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q457 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
                              have q458 := Oom.fuse_cancel _ _ _ _ _ _ q69 q29 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q459 := Oom.fuse_left _ _ _ _ _ _ q458 (Oom.L 65536) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q80 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
                              have q462 := Oom.fuse_neg _ _ _ _ _ _ q461 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q11 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 65536 rfl 16 (@Eq.refl Bool true))))
                              have q463 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 16)
                              have q464 := Oom.fuse_cancel _ _ _ _ _ _ q463 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q465 := Oom.fuse_both _ _ _ _ _ _ q464 Oom.dotU (Int.negSucc 16) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q466 := Oom.fuse_pos _ _ _ _ _ _ q465 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base n))
                              have q467 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (n + l)))
                              let q468 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q29 (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ))
                              have q469 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q470 := Oom.fuse_cancel _ _ _ _ _ _ q469 q29 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.negSucc 16) (Int.ofNat 0) (Int.negSucc 16) rfl
                              have q472 := Oom.fuse_pos _ _ _ _ _ _ q471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q466 (Oom.FM.Forward.toHolds _ q468 q467)
                              have q473 := Oom.fuse_cancel _ _ _ _ _ _ q454 q80 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q474 := Oom.fuse_both _ _ _ _ _ _ q473 Oom.dotU (Int.negSucc 0) (Int.ofNat 16) (Int.negSucc 16) rfl
                              have q475 := Oom.fuse_neg _ _ _ _ _ _ q474 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q472
                              have q476 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.ofNat 1) (Oom.L 65536) q30)))) (Oom.Miss false q81) _ (And.left q96) q462 q475
                              have q477 := Oom.fuse_cancel _ _ _ _ _ _ q11 q29 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q478 := Oom.fuse_cancel _ _ _ _ _ _ q477 q80 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q479 := Oom.fuse_both _ _ _ _ _ _ q478 Oom.dotU (Int.negSucc 15) (Int.ofNat 16) (Int.ofNat 0) rfl
                              have q480 := Oom.fuse_pos _ _ _ _ _ _ q479 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q476)
                              have q481 := Oom.fuse_neg _ _ _ _ _ _ q457 rfl rfl rfl false false q480
                              have q482 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q98 q83))) _ _ (And.right q115) q481 (@Oom.FM.Forward.constImp _ _ q309)
                              have q492 := fun (q483 : Oom.Miss false q270 → False) (q484 : Oom.Miss true q441 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q273) → False) (q485 : Oom.Miss true q441) (q486 : Oom.Miss true q420) =>
                                have q490 := (fun (q488 : Oom.Holds false q270) => q484 q485 (@Oom.fuse_pos _ _ _ _ q270 q420 (@Oom.fuse_both _ _ _ q273 _ q215 q280 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 14))) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q486 q488) :); (Oom.pivot _ _ (fun (q487 : Oom.Miss false q270) => q483 q487) q490 :)
                              have q499 := Oom.fuse_right _ _ _ _ _ _ q11 q212 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q500 := Oom.fuse_left _ _ _ _ _ _ q499 q98 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q501 := Oom.fuse_cancel _ _ _ _ _ _ q500 q146 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q502 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q504 := Oom.fuse_left _ _ _ _ _ _ q499 q131 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q505 := Oom.fuse_cancel _ _ _ _ _ _ q504 q146 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q506 := Oom.fuse_both _ _ _ _ _ _ q505 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                              have q510 := fun (q493 : Oom.Miss true q315 → False) (q494 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q146 q101)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                (Int.negSucc 0) q146 q134)) → False) (q495 : Oom.Miss true q441) (q496 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q273)) => have q508 := (fun (q498 : Oom.Holds true q315) =>
                                have q503 := (Oom.fuse_pos _ _ _ _ _ _ q502 rfl rfl rfl false _ q495 q498 :); have q507 := (Oom.fuse_pos _ _ _ _ _ _ q506 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q496 q498 :);
                                (q494 q503 q507 :) :); (Oom.pivot _ _ (fun (q497 : Oom.Miss true q315) => q493 q497) q508 :)
                              have q511 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
                              have q522 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 6)
                              have q523 := Oom.fuse_cancel _ _ _ _ _ _ q522 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.ofNat 14) (Int.negSucc 19) (Int.negSucc 0) rfl
                              have q526 := Oom.fuse_left _ _ _ _ _ _ q428 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q527 := Oom.fuse_cancel _ _ _ _ _ _ q526 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q528 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
                              have q531 := fun (q515 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q516 : (Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
                                (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q48 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q357)) → False :)) (q517 : Oom.Miss false q48)
                                (q518 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU q357)) => have q520 := (fun (q519 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) =>
                                q515 q519 :); have q530 := (fun (q521 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => have q525 := (Oom.fuse_pos _ _ _ _ _ _ q524
                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q521 :); have q529 := (Oom.fuse_pos _ _ _ _ _ _ q528 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) true _ q518 q521 :); (q516 q525 q517 q529 :) :); (Oom.pivot _ _ q520 q530 :)
                              have q540 := Oom.fuse_right _ _ _ _ _ _ q428 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q541 := Oom.fuse_left _ _ _ _ _ _ q540 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q542 := Oom.fuse_cancel _ _ _ _ _ _ q541 q187 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
                              have q546 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                              have q550 := fun (q532 : Oom.Miss false q188 → False) (q533 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q190 → Oom.Miss true
                                (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q187 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q30))) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q191) → False :)) (q534 : (Oom.Miss true
                                (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q535 : Oom.Miss false q48) (q536 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                (2 ^ 20)) q357)) :)) => have q545 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 14) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ :) rfl q534 :); have q548 := (fun (q538 : Oom.Holds false q188) =>
                                have q539 := (Oom.fuse_pos _ _ _ _ _ _ q199 rfl rfl rfl false _ q535 q538 :); have q544 := (Oom.fuse_pos _ _ _ _ _ _ q543 rfl rfl rfl true _ q536 q538 :); have q547 := (Oom.fuse_pos _ _ _ _ _ _ q546
                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q534 q538 :); (q533 q545 q539 q544 q547 :) :); (Oom.pivot _ _ (fun (q537 : Oom.Miss false q188) => q532 q537) q548 :)
                              have q562 := fun (q554 : Oom.Miss false q468 → False) (q555 : Oom.Miss false q341 → False) (q556 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ))) =>
                                have q560 := (fun (q558 : Oom.Holds false q468) => q555 (@Oom.fuse_pos _ _ _ q341 q468 _ (@Oom.fuse_both _ _ _ q340 _ _ q470 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) _ _ q556 q558) :); (Oom.pivot _ _ (fun (q557 : Oom.Miss false q468) => q554 q557) q560 :)
                              have q564 := fun (q1 : Nat.lt q2 q5) => have q161 := (Oom.combine _ _ _ q159 (And.left q160) (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q162 := (Oom.combine _ _ _ q128 (And.right (And.right q129))
                                (Oom.combine _ _ _ q143 (And.left q144) q161) :); have q163 := (Oom.combine _ _ _ q95 (And.right (And.right q96)) (Oom.combine _ _ _ q114 (And.left q115) q162) :); have q330 := (fun
                                (q328 : Oom.Miss true q315) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q212 q146 _ q272 rfl) q328) :); have q331 := (Oom.combine _ _ _ q285 q311
                                (Oom.combine _ _ _ q327 (And.right q160) q330) :); have q332 := (Oom.combine _ _ _ q257 (And.right (And.right q96)) (Oom.combine _ _ _ q268 (And.left q115) q331) :); have q333 := (Oom.combine _ _ _ q231 q236
                                (Oom.combine _ _ _ q246 q78 q332) :); have q334 := (Oom.combine _ _ _ q176 q185 (Oom.combine _ _ _ q209 q210 q333) :); have q335 := (Oom.combine _ _ _ q57 (Oom.combine _ _ _ q67 q78 q163) q334 :);
                                have q512 := (Oom.combine _ _ _ q492 q311 (Oom.combine _ _ _ q510 q330 q511) :); have q513 := (Oom.combine _ _ _ q437 q236 (Oom.combine _ _ _ q453 q482 q512) :); have q514 := (Oom.combine _ _ _ q391 q185
                                (Oom.combine _ _ _ q416 q417 q513) :); have q551 := (Oom.combine _ _ _ q531 q185 (Oom.combine _ _ _ q550 q210 q513) :); have q552 := (Oom.combine _ _ _ q351 q352 (Oom.combine _ _ _ q373 q514 q551) :);
                                have q553 := (Oom.combine _ _ _ q27 (Oom.combine _ _ _ q43 q335 (And.left q336)) q552 :); have q563 := (Oom.combine _ _ _ q562 q467 (Oom.combine _ _ _ q373 q514 q551) :); (Oom.combine _ _ _ q17 q553 q563 :)
                              exact Nat.le_of_not_gt q564)

lemma option_map {A B : Type} (f : A → B) (x : Option A) :
    x.map f = if h : x.isSome then some (f (x.get h)) else none := by
  cases x <;> rfl

end OAI.NumberTheory.HeckeWeil.Flats.Press.Circuit
