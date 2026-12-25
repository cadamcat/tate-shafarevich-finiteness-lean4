-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire
public import Mathlib.Data.Sign.Basic

/-! Circuit encoding and rules on signs. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

def signEquiv : SignType ≃ Option Bool where
  toFun
    | .zero => none
    | .neg => some true
    | .pos => some false
  invFun
    | none => .zero
    | some true => .neg
    | some false => .pos
  left_inv := by intro s; cases s <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

instance : Bus SignType := .equiv signEquiv
instance : Finite (Pin SignType) := inferInstanceAs (Finite (Pin (Option Bool)))
instance : Ready SignType := .equiv signEquiv

theorem width_sign : width SignType = 2 := by
  change width (Option Bool) = _
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := Oom.eq_le _ _ (@width_option _ _ instFinitePinBool)
   have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (width Bool + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L (width (Option Bool))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q7 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width Bool + 1))
   have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q11 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q14 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q16 := Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
   have q17 := Oom.fuse_neg _ _ _ _ _ _ q13 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q16
   have q18 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q17
   have q19 := Oom.fuse_pos _ _ _ _ _ _ q10 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q18)
   have q20 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.L (width Bool + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q23 := Oom.fuse_neg _ _ _ _ _ _ q22 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q19
   have q24 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool + 1)) (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L (width Bool + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (And.left q7) q23 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q11 _ _ _ rfl) _ _ _ _ rfl)
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q16)
   have q25 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (width Bool + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q27 := Oom.fuse_pos _ _ _ _ _ _ q26 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q24)
   have q28 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl false false q27
   have q29 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (width (Option Bool))) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q34 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (width (Option Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q37 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q39 := Oom.fuse_pos _ _ _ _ _ _ q38 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 rfl 1 (@Eq.refl Bool true)))
   have q40 := Oom.fuse_neg _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q39
   have q44 := fun (q1 : Nat.lt 2 (width (Option Bool))) => have q33 := (fun (q31 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (width (Option Bool))) (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)))) =>
     And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q31) :); have q41 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q33 q40) :);
     have q42 := (Oom.fuse_pos _ _ _ _ _ _ q30 rfl rfl rfl false _ Oom.miss_zero q41 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (Option Bool))) (Oom.dot (Int.ofNat 1)
                                                                                            (Oom.L (width Bool + 1)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2) q28 q42 :)
   have q46 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V 2) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 2) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q51 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V (width (Option Bool))) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) rfl
   have q54 := Oom.eq_bwd _ _ (@width_option _ _ instFinitePinBool)
   have q56 := fun (q53 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (width (Option Bool))) (Oom.dot (Int.negSucc 0) (Oom.V (width Bool + 1)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ q54)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q53)
   have q57 := Oom.Laws.V_add_lo _ _ _ (@Eq.refl ℕ (width Bool + 1))
   have q58 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q59 := Oom.fuse_left _ _ _ _ _ _ q58 (Oom.V (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 (Oom.V (width Bool + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q62 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q64 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
   have q65 := Oom.fuse_pos _ _ _ _ _ _ q63 rfl rfl rfl true _ Oom.miss_zero q64
   have q68 := fun (q66 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (width Bool)) (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ width_bool))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q66)
   have q69 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q71 := Oom.fuse_neg _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q65
   have q72 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q68 q71)
   have q73 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 (Oom.V (width Bool)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q76 := Oom.fuse_pos _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q65 q72
   have q77 := Oom.fuse_neg _ _ _ _ _ _ q61 rfl rfl rfl false false q76
   have q78 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (width Bool + 1)) (Oom.dot (Int.negSucc 0) (Oom.V (width Bool)) (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ))))) _ q57 q77
   have q79 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V (width Bool + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) rfl
   have q81 := Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q78)
   have q82 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (width Bool + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 (Oom.V (width (Option Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q85 := Oom.fuse_neg _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q81
   have q86 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q56 q85)
   have q87 := Oom.fuse_pos _ _ _ _ _ _ q52 rfl rfl rfl true _ Oom.miss_zero q86
   have q88 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (width (Option Bool))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.V 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.ofNat 2) rfl
   have q91 := Oom.fuse_neg _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q87
   have q94 := fun (q45 : Nat.lt (width (Option Bool)) 2) => have q50 := (fun (q48 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 2) (Oom.dot (Int.negSucc 0) (Oom.V (width (Option Bool))) Oom.dotZ)))) =>
     Oom.Laws.V_lt _ _ q45 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q48) :); have q92 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q50 q91) :); have q93 := (Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl false _
     (Oom.miss_neg false (Int.negSucc 0) rfl) q92 :); (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 2)) q93 :)
   exact Nat.le_antisymm (Nat.le_of_not_gt q44) (Nat.le_of_not_gt q94))

theorem card_sign : Nat.card SignType = 3 := by
  rw [Nat.card_congr signEquiv]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := Oom.eq_le _ _ (@Finite.card_option _ Bool.instFinite)
   have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (Nat.card Bool + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.V (Nat.card (Option Bool))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q9 := fun (q7 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (Nat.card Bool + 1)) (Oom.dot (Int.ofNat 1) (Oom.V 1) (Oom.dot (Int.ofNat 1) (Oom.V (Nat.card Bool)) Oom.dotZ))))) =>
     Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q7)
   have q10 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q11 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V (Nat.card Bool + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q15 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.V (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q18 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q20 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q22 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 2) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 2)))
   have q23 := Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl true _ Oom.miss_zero q22
   have q24 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.V (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) rfl
   have q27 := Oom.fuse_neg _ _ _ _ _ _ q26 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q23
   have q28 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (Nat.card Bool)) (Oom.dot (Int.ofNat 1) (Oom.V 2) Oom.dotZ)))) _ (Oom.Laws.V_le _ _ (Oom.eq_le _ _ Oom.card_bool)) q27
   have q29 := Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q28)
   have q30 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
   have q31 := Oom.fuse_pos _ _ _ _ _ _ q17 rfl rfl rfl true _ q29 q30
   have q32 := Oom.fuse_neg _ _ _ _ _ _ q13 rfl rfl rfl false false q31
   have q33 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q9 q32)
   have q34 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V (Nat.card Bool + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
   have q36 := Oom.fuse_pos _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q33
   have q37 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl false false q36
   have q38 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V (Nat.card (Option Bool))) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 3) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q43 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V 3) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 0) rfl
   have q45 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 3) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 3)))
   have q46 := Oom.fuse_pos _ _ _ _ _ _ q44 rfl rfl rfl true _ Oom.miss_zero q45
   have q47 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V 3) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 (Oom.V (Nat.card (Option Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.ofNat 3) rfl
   have q50 := Oom.fuse_neg _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q46
   have q54 := fun (q1 : Nat.lt 3 (Nat.card (Option Bool))) => have q42 := (fun (q40 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (Nat.card (Option Bool))) (Oom.dot (Int.negSucc 0)
     (Oom.V 3) Oom.dotZ)))) => Oom.Laws.V_lt _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q40) :); have q51 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q42 q50) :);
     have q52 := (Oom.fuse_pos _ _ _ _ _ _ q39 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q51 :);
     (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (Nat.card (Option Bool))) (Oom.dot (Int.ofNat 1) (Oom.V (Nat.card Bool + 1)) Oom.dotZ)))) _ (Oom.Laws.V_le _ _ q2) q37 q52 :)
   have q56 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 3) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q60 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 0) rfl
   have q62 := Oom.eq_bwd _ _ (@Finite.card_option _ Bool.instFinite)
   have q64 := fun (q61 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (Nat.card (Option Bool))) (Oom.dot (Int.negSucc 0) (Oom.V (Nat.card Bool + 1)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ q62)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q61)
   have q67 := fun (q65 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (Nat.card Bool + 1)) (Oom.dot (Int.negSucc 0) (Oom.V 1) (Oom.dot (Int.negSucc 0) (Oom.V (Nat.card Bool)) Oom.dotZ))))) =>
     Oom.Laws.V_add_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q65)
   have q68 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q69 := Oom.fuse_left _ _ _ _ _ _ q68 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.V (Nat.card Bool + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q72 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V (Nat.card Bool)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) rfl
   have q76 := fun (q74 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (Nat.card Bool)) (Oom.dot (Int.negSucc 0) (Oom.V 2) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ Oom.card_bool))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q74)
   have q77 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V 2) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) rfl
   have q79 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 2) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 2)))
   have q80 := Oom.fuse_pos _ _ _ _ _ _ q78 rfl rfl rfl true _ Oom.miss_zero q79
   have q81 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V 2) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 (Oom.V (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2) rfl
   have q84 := Oom.fuse_neg _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q80
   have q85 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q76 q84)
   have q86 := Oom.fuse_pos _ _ _ _ _ _ q73 rfl rfl rfl true _ Oom.miss_zero q85
   have q87 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
   have q88 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.V (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.V 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 3) (Int.negSucc 0) (Int.ofNat 2) rfl
   have q91 := Oom.fuse_pos _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q86 q87
   have q92 := Oom.fuse_neg _ _ _ _ _ _ q71 rfl rfl rfl false false q91
   have q93 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q67 q92)
   have q94 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V (Nat.card Bool + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 0) rfl
   have q96 := Oom.fuse_pos _ _ _ _ _ _ q95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q93
   have q97 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (Nat.card Bool + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 (Oom.V (Nat.card (Option Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q100 := Oom.fuse_neg _ _ _ _ _ _ q99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q96
   have q101 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q64 q100)
   have q102 := Oom.fuse_pos _ _ _ _ _ _ q60 rfl rfl rfl true _ Oom.miss_zero q101
   have q103 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (Nat.card (Option Bool))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 (Oom.V 3) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.ofNat 3) rfl
   have q106 := Oom.fuse_neg _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q102
   have q110 := fun (q55 : Nat.lt (Nat.card (Option Bool)) 3) => have q59 := (fun (q57 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 3) (Oom.dot (Int.negSucc 0) (Oom.V (Nat.card
     (Option Bool))) Oom.dotZ)))) => Oom.Laws.V_lt _ _ q55 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q57) :); have q107 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q59 q106) :);
     have q108 := (Oom.fuse_pos _ _ _ _ _ _ q56 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q107 :); (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 3)) q108 :)
   exact Nat.le_antisymm (Nat.le_of_not_gt q54) (Nat.le_of_not_gt q110))

lemma Gates.truth {α β : Type} [Finite α] [Bus α] [Finite (Pin α)] [Bus β] [Finite (Pin β)]
    (f : α → β) : Gates f (64 * (1 + Nat.card α) * (width β + width α)) := by
  (suffices q0 : 0 + 0 + 64 * (1 + Nat.card α) * (width β + width α) ≤ 64 * (1 + Nat.card α) * (width β + width α) from (by
      rename_i qi1 qi2 qi3 qi4 qi5
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Cost.const α (α → β) instBusForall (Deck.own α) f
      have q2 := @Cost.read _ _ _ _ _ _ _ _ qi5 qi1 qi3 _ (fun s => s) q1 (@Cost.own α qi2)
      exact Cost.le q2 q0)); (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 _ qi2 _
                              let q2 := 64 * (1 + Nat.card α) * (width β + width α)
                              let q3 := 0 + 0 + q2
                              have q4 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                              have q5 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                              have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                              have q7 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q8 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                              have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                              have q13 := Oom.fuse_pos _ _ _ _ _ _ q12 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                              have q14 := Oom.fuse_neg _ _ _ _ _ _ q9 rfl rfl rfl false false q13
                              have q15 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q16 := Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                              have q17 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q16
                              have q18 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q5) q14 q17
                              have q19 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q21 := Oom.fuse_pos _ _ _ _ _ _ q20 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q18)
                              let q22 := Oom.L q3
                              let q23 := Oom.L q2
                              let q24 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.ofNat 1) q23 Oom.dotZ))
                              have q25 := Oom.FM.Forward.constImp (Oom.Miss false q24) _ q21
                              have q29 := Oom.fuse_cancel _ _ _ _ _ _ q10 q23 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q34 := fun (q1 : Nat.lt q2 q3) => have q28 := (fun (q26 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q22 (Oom.dot (Int.negSucc 0) q23 Oom.dotZ)))) => And.left
                                (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q23 q22 _ _ rfl) q26) :); have q32 := (Oom.fuse_pos _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q28) :); (Oom.FM.Forward.lift2 (Oom.Miss false q24) _ _ (And.right q4) (@Oom.FM.Forward.trivialImp _) q25 q32 :)
                              exact Nat.le_of_not_gt q34)

lemma Gates.neg_sign : Gates (fun s : SignType => -s) 65536 :=
  (truth _).le (by (set_option backward.isDefEq.respectTransparency false in
                    have q5 := fun (q2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (64 * (1 + Nat.card SignType) * (width SignType + width SignType))) (Oom.dot (Int.ofNat 1) (Oom.L
                      (width SignType + width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L (64 * (1 + Nat.card SignType))) Oom.dotZ))))) (q3 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                      (64 * (1 + Nat.card SignType) * (width SignType + width SignType))) Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
                      (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q2) q3
                    have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                    have q7 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (64 * (1 + Nat.card SignType))) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q8 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L (width SignType + width SignType)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                    have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (64 * (1 + Nat.card SignType) * (width SignType + width SignType))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) rfl
                    have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                    have q12 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L (64 * (1 + Nat.card SignType))) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (width SignType + width SignType)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.negSucc 10) (Int.ofNat 2) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
                    have q18 := fun (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (64 * (1 + Nat.card SignType))) (Oom.dot (Int.ofNat 1) (Oom.L (1 + Nat.card SignType)) (Oom.dot (Int.ofNat 1)
                      (Oom.L 64) Oom.dotZ))))) (q16 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (64 * (1 + Nat.card SignType))) Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl)
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q15) q16
                    have q19 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q20 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L (1 + Nat.card SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.L (64 * (1 + Nat.card SignType))) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
                    have q23 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + Nat.card SignType))
                    have q24 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                    have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q27 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 rfl))
                    have q28 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L (1 + Nat.card SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) rfl
                    have q31 := Oom.fuse_neg _ _ _ _ _ _ q30 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q27
                    have q32 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (Nat.card SignType)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                    have q34 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 3) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (Nat.card SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) rfl
                    have q37 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 3) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                    have q39 := Oom.fuse_pos _ _ _ _ _ _ q38 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 3 rfl 2 (@Eq.refl Bool true)))
                    have q40 := Oom.fuse_neg _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q39
                    have q41 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card SignType)) (Oom.dot (Int.ofNat 1) (Oom.L 3) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                      (Oom.eq_le _ _ card_sign)) q40
                    have q42 := Oom.fuse_pos _ _ _ _ _ _ q33 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q41)
                    have q43 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (Nat.card SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L (1 + Nat.card SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) rfl
                    have q46 := Oom.fuse_neg _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q42
                    have q47 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + Nat.card SignType)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                      (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + Nat.card SignType)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card SignType)) Oom.dotZ)))) _ (And.left q23) q31 q46
                    have q48 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L (1 + Nat.card SignType)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.negSucc 8) (Int.ofNat 3) (Int.negSucc 5) rfl
                    have q51 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 64) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                    have q53 := Oom.fuse_pos _ _ _ _ _ _ q52 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 64 rfl 6 (@Eq.refl Bool true)))
                    have q54 := Oom.fuse_pos _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q53 (Oom.FM.Forward.toHolds _ _ q47)
                    have q55 := Oom.fuse_neg _ _ _ _ _ _ q22 rfl rfl rfl false false q54
                    have q56 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                    have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.L (64 * (1 + Nat.card SignType))) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.negSucc 0) (Int.ofNat 9) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 9))
                    have q59 := Oom.fuse_neg _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
                    have q60 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q18 q55 q59)
                    have q61 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (64 * (1 + Nat.card SignType))) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q63 := Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q60
                    have q64 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width SignType + width SignType))
                    have q65 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (width SignType)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                    have q67 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 (Oom.L (width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q70 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                    have q72 := Oom.fuse_pos _ _ _ _ _ _ q71 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
                    have q73 := Oom.fuse_neg _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q72
                    have q74 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                      (Oom.eq_le _ _ width_sign)) q73
                    have q75 := Oom.fuse_pos _ _ _ _ _ _ q66 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q74)
                    have q76 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (width SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 (Oom.L (width SignType + width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
                    have q79 := Oom.fuse_neg _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q75
                    have q80 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width SignType + width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L (width SignType)) Oom.dotZ))))
                      (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width SignType + width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L (width SignType)) Oom.dotZ)))) _ (And.left q64) q79 q79
                    have q81 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ q63 (Oom.FM.Forward.toHolds _ _ q80)
                    have q82 := Oom.fuse_neg _ _ _ _ _ _ q10 rfl rfl rfl false false q81
                    have q83 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 12)
                    have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (64 * (1 + Nat.card SignType) * (width SignType + width SignType))) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.negSucc 0) (Int.ofNat 11) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 11))
                    have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
                    have q90 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 (Oom.L (64 * (1 + Nat.card SignType) * (width SignType + width SignType))) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.negSucc 15) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                    have q93 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 65536) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 16) (Int.negSucc 15) (Int.ofNat 0) rfl
                    have q95 := Oom.fuse_pos _ _ _ _ _ _ q94 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 65536 rfl 16 (@Eq.refl Bool true)))
                    have q96 := Oom.fuse_neg _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q95
                    have q98 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
                    have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 (Oom.L (64 * (1 + Nat.card SignType) * (width SignType + width SignType))) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 11) (Int.negSucc 15) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 4))
                    have q102 := fun (q1 : Nat.lt 65536 (64 * (1 + Nat.card SignType) * (width SignType + width SignType))) => have q89 := (fun (q87 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                      (64 * (1 + Nat.card SignType) * (width SignType + width SignType))) (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)))) => And.left (@Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                      (@Oom.Order.step _ _ _ _ _ _ rfl) q87) :); have q97 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q89 q96) :); have q101 := (Oom.fuse_pos _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true)
                      (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q97 :); (Oom.FM.Forward.lift2 _ _ _ q5 q82 q86 q101 :)
                    exact Nat.le_of_not_gt q102))

lemma Gates.mul_sign :
    Gates (fun p : SignType × SignType => p.1 * p.2) 65536 :=
  (truth _).le (by (set_option backward.isDefEq.respectTransparency false in
                    have q5 := fun (q2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (64 * (1 + Nat.card (SignType × SignType)) * (width SignType + width (SignType × SignType)))) (Oom.dot (Int.ofNat 1)
                      (Oom.L (width SignType + width (SignType × SignType))) (Oom.dot (Int.ofNat 1) (Oom.L (64 * (1 + Nat.card (SignType × SignType)))) Oom.dotZ))))) (q3 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                      (Int.negSucc 0) (Oom.L (64 * (1 + Nat.card (SignType × SignType)) * (width SignType + width (SignType × SignType)))) Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                      (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q2) q3
                    have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                    have q7 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (64 * (1 + Nat.card (SignType × SignType)))) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q8 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L (width SignType + width (SignType × SignType))) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                    have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (64 * (1 + Nat.card (SignType × SignType)) * (width SignType + width (SignType × SignType)))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) rfl
                    have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                    have q12 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L (64 * (1 + Nat.card (SignType × SignType)))) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (width SignType + width (SignType × SignType))) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.negSucc 13) (Int.ofNat 3) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                    have q18 := fun (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (64 * (1 + Nat.card (SignType × SignType)))) (Oom.dot (Int.ofNat 1) (Oom.L (1 + Nat.card (SignType × SignType)))
                      (Oom.dot (Int.ofNat 1) (Oom.L 64) Oom.dotZ))))) (q16 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (64 * (1 + Nat.card (SignType × SignType)))) Oom.dotZ))) => And.left
                      (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q15) q16
                    have q19 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q20 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L (1 + Nat.card (SignType × SignType))) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.L (64 * (1 + Nat.card (SignType × SignType)))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                    have q23 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + Nat.card (SignType × SignType)))
                    have q24 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                    have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q27 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 rfl))
                    have q28 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L (1 + Nat.card (SignType × SignType))) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                    have q31 := Oom.fuse_neg _ _ _ _ _ _ q30 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q27
                    have q32 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod SignType SignType))
                    have q35 := @Eq.refl ℕ (Nat.card SignType * Nat.card SignType)
                    have q37 := fun (q33 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card SignType * Nat.card SignType)) (Oom.dot (Int.ofNat 2) (Oom.L (Nat.card SignType)) Oom.dotZ))))
                      (q34 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card SignType * Nat.card SignType)) Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ q35) (@Oom.Order.restore _ _ _ _
                      (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q33) q34
                    have q38 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                    have q39 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.L (Nat.card SignType)) (Int.ofNat 2) (Int.ofNat 1) rfl
                    have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (Nat.card SignType * Nat.card SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 1) rfl
                    have q42 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (Nat.card SignType)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                    have q44 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 3) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (Nat.card SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) rfl
                    have q47 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 3) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                    have q49 := Oom.fuse_pos _ _ _ _ _ _ q48 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 3 rfl 2 (@Eq.refl Bool true)))
                    have q50 := Oom.fuse_neg _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q49
                    have q51 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card SignType)) (Oom.dot (Int.ofNat 1) (Oom.L 3) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                      (Oom.eq_le _ _ card_sign)) q50
                    have q52 := Oom.fuse_pos _ _ _ _ _ _ q43 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q51)
                    have q53 := Oom.fuse_neg _ _ _ _ _ _ q41 rfl rfl rfl false false q52
                    have q54 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 5)
                    have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 (Oom.L (Nat.card SignType * Nat.card SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 0) rfl
                    have q57 := Oom.fuse_neg _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
                    have q58 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q37 q53 q57)
                    have q59 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (Nat.card SignType * Nat.card SignType)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                    have q61 := Oom.fuse_pos _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q58
                    have q62 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (Nat.card SignType * Nat.card SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L (Nat.card (SignType × SignType))) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                    have q65 := Oom.fuse_neg _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q61
                    have q66 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (SignType × SignType))) (Oom.dot (Int.ofNat 1) (Oom.L
                      (Nat.card SignType * Nat.card SignType)) Oom.dotZ)))) _ q32 q65
                    have q67 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (Nat.card (SignType × SignType))) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                    have q69 := Oom.fuse_pos _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q66)
                    have q70 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (Nat.card (SignType × SignType))) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 (Oom.L (1 + Nat.card (SignType × SignType))) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                    have q73 := Oom.fuse_neg _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q69
                    have q74 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + Nat.card (SignType × SignType))) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false
                      (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + Nat.card (SignType × SignType))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (SignType × SignType))) Oom.dotZ)))) _ (And.left q23) q31 q73
                    have q75 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 (Oom.L (1 + Nat.card (SignType × SignType))) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.negSucc 10) (Int.ofNat 5) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                    have q78 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 64) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                    have q80 := Oom.fuse_pos _ _ _ _ _ _ q79 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 64 rfl 6 (@Eq.refl Bool true)))
                    have q81 := Oom.fuse_pos _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q80 (Oom.FM.Forward.toHolds _ _ q74)
                    have q82 := Oom.fuse_neg _ _ _ _ _ _ q22 rfl rfl rfl false false q81
                    have q83 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 12)
                    have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (64 * (1 + Nat.card (SignType × SignType)))) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.negSucc 0) (Int.ofNat 11) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 11))
                    have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
                    have q87 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q18 q82 q86)
                    have q88 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (64 * (1 + Nat.card (SignType × SignType)))) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q90 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q87
                    have q91 := @Eq.refl ℕ (width SignType + width (SignType × SignType))
                    have q92 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (width SignType)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q94 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 (Oom.L (width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q97 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                    have q99 := Oom.fuse_pos _ _ _ _ _ _ q98 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
                    have q100 := Oom.fuse_neg _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q99
                    have q101 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                      (Oom.eq_le _ _ width_sign)) q100
                    have q102 := Oom.fuse_pos _ _ _ _ _ _ q93 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q101)
                    have q103 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (width SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 (Oom.L (width SignType + width (SignType × SignType))) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                    have q106 := Oom.fuse_neg _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q102
                    have q107 := @width_prod _ _ _ _ instFinitePinSignType instFinitePinSignType
                    have q108 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width SignType + width SignType))
                    have q109 := Oom.fuse_cancel _ _ _ _ _ _ q103 (Oom.L (width SignType + width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
                    have q111 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                    have q112 := Oom.fuse_pos _ _ _ _ _ _ q111 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q101)
                    have q113 := Oom.fuse_neg _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q112
                    have q114 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width SignType + width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L (width SignType)) Oom.dotZ))))
                      (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width SignType + width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L (width SignType)) Oom.dotZ)))) _ (And.left q108) q113 q113
                    have q115 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (width SignType + width SignType)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                    have q117 := Oom.fuse_pos _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q114)
                    have q118 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (width SignType + width SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.L (width (SignType × SignType))) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                    have q121 := Oom.fuse_neg _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q117
                    have q122 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (SignType × SignType))) (Oom.dot (Int.ofNat 1) (Oom.L
                      (width SignType + width SignType)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q107)) q121
                    have q123 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (width (SignType × SignType))) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                    have q125 := Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q122)
                    have q126 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (width (SignType × SignType))) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 (Oom.L (width SignType + width (SignType × SignType))) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                    have q129 := Oom.fuse_neg _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q125
                    have q130 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width SignType + width (SignType × SignType))) (Oom.dot (Int.ofNat 1) (Oom.L
                      (width SignType)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width SignType + width (SignType × SignType))) (Oom.dot (Int.ofNat 1) (Oom.L (width
                      (SignType × SignType))) Oom.dotZ)))) _ (And.left (Oom.Laws.L_add_up _ _ _ q91)) q106 q129
                    have q131 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ q90 (Oom.FM.Forward.toHolds _ _ q130)
                    have q132 := Oom.fuse_neg _ _ _ _ _ _ q10 rfl rfl rfl false false q131
                    have q133 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 15)
                    have q134 := Oom.fuse_cancel _ _ _ _ _ _ q133 (Oom.L (64 * (1 + Nat.card (SignType × SignType)) * (width SignType + width (SignType × SignType)))) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.negSucc 0) (Int.ofNat 14) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 14))
                    have q136 := Oom.fuse_neg _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
                    have q140 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 (Oom.L (64 * (1 + Nat.card (SignType × SignType)) * (width SignType + width (SignType × SignType)))) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.negSucc 15) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                    have q143 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 65536) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 16) (Int.negSucc 15) (Int.ofNat 0) rfl
                    have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 65536 rfl 16 (@Eq.refl Bool true)))
                    have q146 := Oom.fuse_neg _ _ _ _ _ _ q142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q145
                    have q148 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                    have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 (Oom.L (64 * (1 + Nat.card (SignType × SignType)) * (width SignType + width (SignType × SignType)))) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 14) (Int.negSucc 15) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
                    have q152 := fun (q1 : Nat.lt 65536 (64 * (1 + Nat.card (SignType × SignType)) * (width SignType + width (SignType × SignType)))) => have q139 := (fun (q137 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                      (Int.ofNat 1) (Oom.L (64 * (1 + Nat.card (SignType × SignType)) * (width SignType + width (SignType × SignType)))) (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)))) => And.left (@Oom.Laws.L_ltRow _ _ q1)
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q137) :); have q147 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q139 q146) :); have q151 := (Oom.fuse_pos _ _ _ _ _ _ q150 (@Eq.refl Bool true)
                      (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q147 :); (Oom.FM.Forward.lift2 _ _ _ q5 q132 q136 q151 :)
                    exact Nat.le_of_not_gt q152))

lemma Gates.prod_sign_aux {ι : Type} (t : Finset ι) :
    Gates (fun f : ι → SignType => ∏ i ∈ t, f i) (65536 * t.card) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, mul_zero]
    (suffices q0 : @LE.le ℕ _ 0 (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Cost.const (ι → SignType) SignType instBusSignType (Deck.own (ι → SignType)) 1
        exact Cost.le q1 q0)); (set_option backward.isDefEq.respectTransparency false in
                                have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q4 := Oom.fuse_both _ _ _ _ _ _ q3 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                have q7 := fun (q1 : Nat.lt 0 0) => have q5 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q6 := (Oom.fuse_pos _ _ _ _ _ _ q4 rfl rfl rfl false _ (Oom.miss_neg false
                                  (Int.negSucc 0) rfl) q5 :); (Oom.Laws.L_zeroRow _ rfl q6 :)
                                exact Nat.le_of_not_gt q7)
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    (suffices q0 : 0 + (0 + 65536 * Finset.card t) + 65536 ≤ 65536 * (Finset.card t + 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (ι → SignType) instBusForall) i
        have q2 := @Cost.map (ι → SignType) 0 (65536 * Finset.card t) (ι → SignType) SignType _ _ (Deck.own (ι → SignType)) (fun s i => s i) (fun f => ∏ i ∈ t, f i) (@Cost.own (ι → SignType) instBusForall) ih
        exact Cost.le (Cost.map (Cost.pair q1 q2) mul_sign) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := Finset.card t + 1
                                                                   let q3 := 65536 * Finset.card t
                                                                   let q4 := 0 + (0 + q3)
                                                                   let q5 := q4 + 65536
                                                                   let q7 := Oom.V q5
                                                                   let q8 := Oom.V q4
                                                                   have q10 := fun (q6 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 (Oom.dot (Int.ofNat 1) (Oom.V 65536) (Oom.dot
                                                                     (Int.ofNat 1) q8 Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q7 _ _ _ (@Oom.Order.step _ _ q8 _ _ _ rfl) rfl) q6)
                                                                   have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                   have q12 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.V (Finset.card t)) (Int.ofNat 65536) (Int.negSucc 65535) rfl
                                                                   have q13 := Oom.fuse_left _ _ _ _ _ _ q12 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q14 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.V 65536) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                   have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 65536) (Int.negSucc 65535) rfl
                                                                   have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                   have q18 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.V (Finset.card t)) (Int.negSucc 65535) (Int.negSucc 65535) rfl
                                                                   have q19 := Oom.fuse_left _ _ _ _ _ _ q18 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V 65536) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.negSucc 65535) (Int.ofNat 65536) (Int.ofNat 0) rfl
                                                                   let q23 := Oom.V (0 + q3)
                                                                   have q25 := fun (q22 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.ofNat 1)
                                                                     (Oom.V 0) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q8 _ _ _ (@Oom.Order.step _ _ _ q23 _ _ rfl) rfl) q22)
                                                                   have q26 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q27 := Oom.fuse_left _ _ _ _ _ _ q26 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q8 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                   have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                   have q30 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V (Finset.card t)) (Int.negSucc 65535) (Int.ofNat 65536) rfl
                                                                   have q31 := Oom.fuse_left _ _ _ _ _ _ q30 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q23 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                   have q34 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                   have q36 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 0)))
                                                                   have q37 := Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ Oom.miss_zero q36
                                                                   have q40 := fun (q38 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 (Oom.dot (Int.ofNat 1) (Oom.V q3) (Oom.dot (Int.ofNat 1)
                                                                     (Oom.V 0) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q23 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q38)
                                                                   have q41 := Oom.fuse_left _ _ _ _ _ _ q26 (Oom.V q3) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q23 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                   have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                   have q44 := Oom.fuse_cancel _ _ _ _ _ _ q31 (Oom.V q3) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                   have q46 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ q3) _ (@Eq.refl ℕ 65536)
                                                                   have q47 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V q3) (Oom.dot (Int.ofNat 65536) (Oom.V (Finset.card t)) Oom.dotZ))) q46
                                                                   have q48 := Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q37 q47
                                                                   have q49 := Oom.fuse_neg _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q48
                                                                   have q50 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q40 q49)
                                                                   have q51 := Oom.fuse_pos _ _ _ _ _ _ q33 rfl rfl rfl true _ q37 q50
                                                                   have q52 := Oom.fuse_neg _ _ _ _ _ _ q29 rfl rfl rfl false false q51
                                                                   have q53 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q25 q52)
                                                                   have q54 := Oom.fuse_cancel _ _ _ _ _ _ q30 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                   have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q53
                                                                   have q57 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 65536) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 65536) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 65536)))
                                                                   have q58 := Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl true _ q56 q57
                                                                   have q59 := Oom.fuse_neg _ _ _ _ _ _ q16 rfl rfl rfl false false q58
                                                                   let q61 := Oom.V (65536 * q2)
                                                                   have q64 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.V (Finset.card t)) (Int.negSucc 65535) (Int.ofNat 65536) rfl
                                                                   have q65 := Oom.fuse_left _ _ _ _ _ _ q64 q61 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                   have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.negSucc 0) (Int.negSucc 65536) (Int.ofNat 65536) (@Eq.refl ℤ (Int.ofNat 65536))
                                                                   have q68 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 65536)
                                                                   have q69 := Oom.fuse_right _ _ _ _ _ _ q68 (Oom.V (Finset.card t)) (Int.negSucc 65535) (Int.ofNat 1) rfl
                                                                   let q70 := Oom.V q2
                                                                   have q71 := Oom.fuse_left _ _ _ _ _ _ q69 q70 (Int.negSucc 65535) (Int.negSucc 0) rfl
                                                                   have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 q61 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.negSucc 65535) (Int.ofNat 1) rfl
                                                                   have q76 := fun (q74 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q70 (Oom.dot (Int.negSucc 0) (Oom.V 1) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                     (Finset.card t)) Oom.dotZ))))) => Oom.Laws.V_add_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q70 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q74)
                                                                   have q77 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V (Finset.card t)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                   have q78 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                   have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                   have q81 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                   have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                   have q83 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                                                                   have q84 := Oom.fuse_pos _ _ _ _ _ _ q82 rfl rfl rfl true _ Oom.miss_zero q83
                                                                   have q85 := Oom.fuse_neg _ _ _ _ _ _ q80 rfl rfl rfl false false q84
                                                                   have q86 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q76 q85)
                                                                   have q87 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V (Finset.card t)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                   have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                   have q90 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q86
                                                                   have q91 := Oom.fuse_neg _ _ _ _ _ _ q73 rfl rfl rfl false false q90
                                                                   have q92 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q61 (Oom.dot (Int.negSucc 65535) q70 Oom.dotZ)))) _
                                                                     (@Oom.Laws.V_mul_l_lo q2 _ _ rfl 65536 (@Eq.refl ℕ 65536)) q91
                                                                   have q93 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V (Finset.card t)) (Int.ofNat 65536) (Int.negSucc 65535) rfl
                                                                   have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 q61 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                   have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 65536) (Int.negSucc 65535) (Int.ofNat 0) rfl
                                                                   have q96 := Oom.fuse_pos _ _ _ _ _ _ q95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q92)
                                                                   have q97 := Oom.fuse_neg _ _ _ _ _ _ q67 rfl rfl rfl false false q96
                                                                   have q99 := Oom.fuse_cancel _ _ _ _ _ _ q93 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                   have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 65536) (Int.negSucc 65536) (Int.negSucc 0) rfl
                                                                   have q102 := fun (q1 : Nat.lt (65536 * q2) q5) => have q63 := (fun (q60 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot
                                                                     (Int.negSucc 0) q61 Oom.dotZ)))) => Oom.Laws.V_lt _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q61 q7 _ _ rfl) q60) :); have q98 := (Oom.FM.Forward.toHolds _ _
                                                                     (Oom.FM.Forward.lift1 _ _ q63 q97) :); have q101 := (Oom.fuse_pos _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _
                                                                     (Oom.miss_neg false (Int.negSucc 0) rfl) q98 :); (Oom.FM.Forward.lift1 _ _ q10 q59 q101 :)
                                                                   exact Nat.le_of_not_gt q102)

lemma Gates.prod_sign {ι : Type} [Finite ι] (t : Finset ι) :
    Gates (fun f : ι → SignType => ∏ i ∈ t, f i) (65536 * Nat.card ι) := by
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card]
  exact (prod_sign_aux t).le (Nat.mul_le_mul_left _ t.card_le_univ)

theorem cast_sign_prod {R ι : Type*} [CommRing R] (t : Finset ι) (f : ι → SignType) :
    ((∏ i ∈ t, f i : SignType) : R) = ∏ i ∈ t, (f i : R) :=
  map_prod SignType.castHom f t

end OAI.NumberTheory.HeckeWeil.Flats
