-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Tree

/-! Task dictionary namespaces. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable (c : Scale)

/-- Bits available within a slot. -/
def keyspace := c.p ^ ⌜500⌝

/-- Key allocation, a family per slot. -/
def slots : (Fin c.p × Bits (keyspace c)) ↪ c.TaskKey :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [show Fintype.card c.TaskKey = 2 ^ c.keyBits by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 := 2 ^ Scale.keyBits c
                                                        let q3 := Fintype.card (Fin (Scale.keyBits c) → Bool)
                                                        have q4 := @Oom.fcard (Fin (Scale.keyBits c) → Bool) Pi.instFintype
                                                        let q5 := Oom.L q3
                                                        have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                        have q7 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V (c.p ^ shield 512) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        let q8 := Oom.L (Nat.card (Fin (Scale.keyBits c) → Bool))
                                                        have q9 := Oom.fuse_left _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 q5 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                        have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V (c.p ^ shield 512) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q16 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@card_bits (Scale.keyBits c)))
                                                        have q17 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V (Scale.keyBits c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q19 := Oom.eq_le (Scale.keyBits c) _ (@Eq.refl ℕ (c.p ^ shield 512 :))
                                                        have q20 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (Scale.keyBits c)) (Oom.dot (Int.ofNat 1) (Oom.V (c.p ^ shield 512)) Oom.dotZ)) :)
                                                          (Oom.Laws.V_le _ _ q19)
                                                        have q21 := Oom.fuse_pos _ _ _ _ _ _ q18 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q20
                                                        let q22 := Oom.L q2
                                                        have q23 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V (Scale.keyBits c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q22 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q26 := Oom.fuse_neg _ _ _ _ _ _ q25 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q21
                                                        have q27 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.ofNat 1) (Oom.V (Scale.keyBits c)) Oom.dotZ)))) _
                                                          (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q2)) q26
                                                        have q28 := Oom.fuse_cancel _ _ _ _ _ _ q13 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q30 := Oom.fuse_pos _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q27)
                                                        have q31 := Oom.fuse_left _ _ _ _ _ _ q7 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q8 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q34 := Oom.fuse_neg _ _ _ _ _ _ q33 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q30
                                                        let q35 := Oom.dot (Int.ofNat 1) q22 Oom.dotZ
                                                        have q36 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 q35))) _ q16 q34
                                                        have q37 := Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q36)
                                                        have q38 := Oom.fuse_neg _ _ _ _ _ _ q11 rfl rfl rfl false false q37
                                                        let q40 := Oom.dot (Int.negSucc 0) q22 Oom.dotZ
                                                        have q43 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V (c.p ^ shield 512) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q44 := Oom.fuse_left _ _ _ _ _ _ q43 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q5 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q48 := Oom.eq_le _ (Scale.keyBits c) (@Eq.refl ℕ (c.p ^ shield 512 :))
                                                        have q50 := fun (q47 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (Scale.keyBits c)) (Oom.dot (Int.negSucc 0) (Oom.V
                                                          (c.p ^ shield 512)) Oom.dotZ))) :)) => Oom.Laws.V_le _ _ q48 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q47)
                                                        have q51 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V (c.p ^ shield 512) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.V (Scale.keyBits c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q50)
                                                        have q55 := Oom.fuse_left _ _ _ _ _ _ q43 (Oom.V (Scale.keyBits c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q22 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q58 := Oom.fuse_neg _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q54
                                                        have q59 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q22 (Oom.dot (Int.negSucc 0) (Oom.V (Scale.keyBits c)) Oom.dotZ)))) _
                                                          (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q2)) q58
                                                        have q60 := Oom.fuse_cancel _ _ _ _ _ _ q51 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q62 := Oom.fuse_pos _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q59)
                                                        have q63 := Oom.fuse_neg _ _ _ _ _ _ q46 rfl rfl rfl true true q62
                                                        have q65 := Oom.fuse_cancel _ _ _ _ _ _ q51 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q69 := fun (q1 : Nat.lt q2 q3) => have q42 := (fun (q39 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 q40))) => And.left (Oom.Laws.L_ltRow _ _ q1)
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q22 q5 _ q40 rfl) q39) :); have q64 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q42 q63) :);
                                                          have q67 := (Oom.fuse_pos _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero q64 :);
                                                          (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                             (Oom.eq_le _ _ q4)) q38 q67 :)
                                                        have q73 := fun (q71 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                          (Oom.eq_bwd _ _ q4)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q8 q5 _ _ rfl) q71)
                                                        have q75 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@card_bits (Scale.keyBits c)))
                                                        have q77 := fun (q74 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 q40))) => Oom.Laws.L_leRow _ _ q75 (@Oom.Order.restore _ _ _ _
                                                          (@Oom.Order.step _ _ q22 q8 _ q40 rfl) q74)
                                                        have q78 := Oom.fuse_cancel _ _ _ _ _ _ q44 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q80 := Oom.fuse_neg _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q62
                                                        have q81 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q77 q80)
                                                        have q82 := Oom.fuse_cancel _ _ _ _ _ _ q51 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q84 := Oom.fuse_pos _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q81
                                                        have q85 := Oom.fuse_left _ _ _ _ _ _ q43 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q5 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q88 := Oom.fuse_neg _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q84
                                                        have q89 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q73 q88)
                                                        have q90 := Oom.fuse_pos _ _ _ _ _ _ q66 rfl rfl rfl true _ Oom.miss_zero q89
                                                        have q92 := fun (q70 : Nat.lt q3 q2) => Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 q35))) _ (And.left (Oom.Laws.L_ltRow _ _ q70))
                                                          (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q35 _ _ q31 q5 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true)
                                                          (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q30) q90
                                                        exact Nat.le_antisymm (Nat.le_of_not_gt q69) (Nat.le_of_not_gt q92))]
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := keyspace c
     let q3 := Nat.clog 2 (Fintype.card (Fin c.p × (Fin q2 → Bool)))
     have q4 := @Oom.fcard (Fin c.p × (Fin q2 → Bool)) (instFintypeProd (Fin c.p) (Fin q2 → Bool))
     have q5 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ q4))
     let q6 := Oom.L q3
     have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
     let q8 := Oom.V c.dp
     have q9 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 500) (Int.negSucc 499) rfl
     let q10 := Oom.L (Nat.clog 2 (Nat.card (Fin c.p × (Fin q2 → Bool))))
     have q11 := Oom.fuse_left _ _ _ _ _ _ q9 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 q6 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
     have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q8 (Int.negSucc 499) (Int.ofNat 500) rfl
     have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
     have q18 := Oom.eq_le _ _ (Nat.card_prod (Fin c.p) (Fin q2 → Bool))
     let q19 := Nat.card (Fin q2 → Bool)
     have q20 := @Eq.refl ℕ (Nat.clog 2 (Nat.card (Fin c.p)) + Nat.clog 2 q19)
     let q21 := Oom.L (Nat.clog 2 (Nat.card (Fin c.p)))
     have q22 := Oom.fuse_right _ _ _ _ _ _ q14 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q23 := Oom.fuse_right _ _ _ _ _ _ q22 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q24 := Oom.fuse_left _ _ _ _ _ _ q23 q8 (Int.negSucc 499) (Int.negSucc 499) rfl
     have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q21 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q27 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500) (Int.ofNat 1)
     have q28 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q29 := Oom.fuse_both _ _ _ _ _ _ q28 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999998) rfl
     have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q8 (Int.negSucc 499) (Int.ofNat 1) rfl
     have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q32 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 499999999999999999999999999999999999999) (Int.ofNat 499999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999)
     have q33 := @Eq.refl ℤ (Int.negSucc 499999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998)
     have q34 := Oom.fuse_both _ _ _ _ _ _ q32 (Oom.V c.M) (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q33
     have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.V c.dS) (Int.negSucc 499999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q37 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
     have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q42 := fun (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q40)
     have q43 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
     have q44 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q43)
     have q45 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
     have q47 := Oom.fuse_pos _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q44
     have q48 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
     have q51 := Oom.fuse_neg _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q47
     have q52 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q42 q51)
     have q53 := Oom.fuse_pos _ _ _ _ _ _ q39 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q52
     let q55 := Oom.V (shield 1000000000000000000 * c.R)
     have q57 := fun (q54 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q55 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q55 _ _ _ rfl) q54)
     have q58 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
     have q59 := Oom.fuse_left _ _ _ _ _ _ q58 q55 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q62 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
     have q63 := Oom.fuse_right _ _ _ _ _ _ q62 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
     have q64 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
     have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q55 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q68 := Oom.V (shield 1000000000000000000 * c.R0)
     have q70 := fun (q67 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q68 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q68 _ _ _ rfl) q67)
     have q71 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
     have q72 := Oom.fuse_left _ _ _ _ _ _ q71 q68 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q75 := Oom.fuse_right _ _ _ _ _ _ q62 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q76 := Oom.fuse_left _ _ _ _ _ _ q75 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q68 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q81 := fun (q79 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q79)
     have q82 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q83 := Oom.fuse_left _ _ _ _ _ _ q82 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q86 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.M) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
     have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q89 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))
       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
     have q90 := Oom.fuse_pos _ _ _ _ _ _ q88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q89
     have q91 := Oom.fuse_neg _ _ _ _ _ _ q85 rfl rfl rfl false false q90
     have q92 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q81 q91)
     have q93 := Oom.fuse_cancel _ _ _ _ _ _ q86 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q95 := Oom.fuse_pos _ _ _ _ _ _ q94 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q92
     have q96 := Oom.fuse_neg _ _ _ _ _ _ q78 rfl rfl rfl false false q95
     have q97 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q68 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q96
     have q98 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.M) (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
     have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 q68 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q101 := Oom.fuse_pos _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q97)
     have q102 := Oom.fuse_neg _ _ _ _ _ _ q74 rfl rfl rfl false false q101
     have q103 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q70 q102)
     have q104 := Oom.fuse_cancel _ _ _ _ _ _ q98 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q106 := Oom.fuse_pos _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q103
     have q107 := Oom.fuse_neg _ _ _ _ _ _ q66 rfl rfl rfl false false q106
     have q108 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q55 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q107
     have q109 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.M) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
     have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 q55 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q112 := Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q108)
     have q113 := Oom.fuse_neg _ _ _ _ _ _ q61 rfl rfl rfl false false q112
     have q114 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q57 q113)
     have q115 := Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl true _ q53 q114
     let q117 := Oom.V (shield 1000000000000000000 * c.S)
     have q119 := fun (q116 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) q117 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q117 q8 _ _ rfl) q116)
     have q120 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
     have q121 := Oom.fuse_left _ _ _ _ _ _ q120 q117 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 q8 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q124 := Oom.fuse_right _ _ _ _ _ _ q62 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q125 := Oom.fuse_left _ _ _ _ _ _ q124 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
     have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q117 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q130 := fun (q128 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dS)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q128)
     have q131 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
     have q132 := Oom.fuse_left _ _ _ _ _ _ q131 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q135 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.dS) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
     have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q138 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dS)) (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))
       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
     have q139 := Oom.fuse_pos _ _ _ _ _ _ q137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q138
     have q140 := Oom.fuse_neg _ _ _ _ _ _ q134 rfl rfl rfl false false q139
     have q141 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q130 q140)
     have q142 := Oom.fuse_cancel _ _ _ _ _ _ q135 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q144 := Oom.fuse_pos _ _ _ _ _ _ q143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q141
     have q145 := Oom.fuse_neg _ _ _ _ _ _ q127 rfl rfl rfl false false q144
     have q146 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q117 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
       (shield_eq 1000000000000000000)) q145
     have q147 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.dS) (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
     have q148 := Oom.fuse_cancel _ _ _ _ _ _ q147 q117 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q150 := Oom.fuse_pos _ _ _ _ _ _ q149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q146)
     have q151 := Oom.fuse_neg _ _ _ _ _ _ q123 rfl rfl rfl false false q150
     have q152 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q119 q151)
     have q153 := Oom.fuse_pos _ _ _ _ _ _ q31 rfl rfl rfl true _ q115 q152
     have q154 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Nat.card_fin c.p))
     have q155 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.V c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q156 := Oom.fuse_right _ _ _ _ _ _ q155 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 0) rfl
     let q157 := Oom.L (Nat.clog 2 c.p)
     have q158 := Oom.fuse_left _ _ _ _ _ _ q156 q157 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q21 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q161 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q162 := Oom.fuse_cancel _ _ _ _ _ _ q161 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 q157 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q165 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.p_eq c)))
     have q166 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dp))
     have q167 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dp_eq c))
     let q169 := Oom.L (c.M * c.S)
     have q171 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
     have q173 := fun (q168 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q169 (Oom.dot (Int.ofNat 1) (Oom.L c.S) (Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ))))) (q170 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q169 Oom.dotZ))) => And.left q171 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q169 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q168) q170
     have q174 := Oom.fuse_left _ _ _ _ _ _ q156 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q175 := Oom.fuse_left _ _ _ _ _ _ q174 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q169 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q178 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.V c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q179 := Oom.fuse_cancel _ _ _ _ _ _ q178 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q180 := Oom.fuse_left _ _ _ _ _ _ q179 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 (Oom.L c.S) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q183 := Oom.fuse_left _ _ _ _ _ _ q155 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q184 := Oom.fuse_cancel _ _ _ _ _ _ q183 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q185 := Oom.fuse_both _ _ _ _ _ _ q184 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q186 := Oom.fuse_cancel _ _ _ _ _ _ q161 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q188 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
     have q189 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) (Oom.dot (Int.ofNat 1) (Oom.V c.M) Oom.dotZ)) :) q188
     have q190 := Oom.fuse_pos _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q189
     have q191 := Oom.fuse_neg _ _ _ _ _ _ q185 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q190
     have q192 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q191
     have q193 := Oom.fuse_cancel _ _ _ _ _ _ q161 (Oom.L c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q195 := Oom.fuse_pos _ _ _ _ _ _ q194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q192)
     have q196 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
     have q197 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q198 := Oom.fuse_left _ _ _ _ _ _ q197 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q199 := Oom.fuse_cancel _ _ _ _ _ _ q198 (Oom.L c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q200 := Oom.fuse_both _ _ _ _ _ _ q199 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q201 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q204 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS :))
     have q205 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.ofNat 1) (Oom.V c.dS) Oom.dotZ)) :) q204
     have q206 := Oom.fuse_pos _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q205
     have q207 := Oom.fuse_neg _ _ _ _ _ _ q200 rfl rfl rfl false false q206
     have q208 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.S) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) Oom.dotZ))) :) _ q196 q207
     have q209 := Oom.fuse_pos _ _ _ _ _ _ q182 rfl rfl rfl true _ q195 (Oom.FM.Forward.toHolds _ _ q208)
     have q210 := Oom.fuse_neg _ _ _ _ _ _ q177 rfl rfl rfl false false q209
     have q211 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000001) (Int.ofNat 1000000000000000000000000000000000000000000000000000001000000000000000001)
     have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 (Oom.V c.M) (Int.negSucc 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q213 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000001000000000000000000)
     have q214 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q213
     have q215 := Oom.fuse_pos _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q52
     have q216 := Oom.fuse_both _ _ _ _ _ _ q14 (Oom.V c.M) (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000000000) rfl
     have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q219 := Oom.fuse_pos _ _ _ _ _ _ q218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q215 q114
     have q220 := Oom.fuse_cancel _ _ _ _ _ _ q156 q169 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q222 := Oom.fuse_neg _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q219
     have q223 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q173 q210 q222)
     have q224 := Oom.fuse_cancel _ _ _ _ _ _ q162 q169 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q226 := Oom.fuse_pos _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q223
     have q227 := Oom.fuse_left _ _ _ _ _ _ q156 q169 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 (Oom.L c.dp) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q230 := Oom.fuse_neg _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q226
     have q231 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dp) (Oom.dot (Int.ofNat 1) q169 Oom.dotZ)))) _ q167 q230
     have q232 := Oom.fuse_cancel _ _ _ _ _ _ q162 (Oom.L c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q234 := Oom.fuse_pos _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q231)
     let q235 := Oom.L (Nat.clog 2 (2 ^ c.dp))
     have q236 := Oom.fuse_left _ _ _ _ _ _ q156 (Oom.L c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q237 := Oom.fuse_cancel _ _ _ _ _ _ q236 q235 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q239 := Oom.fuse_neg _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q234
     have q240 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q235 (Oom.dot (Int.ofNat 1) (Oom.L c.dp) Oom.dotZ)))) _ q166 q239
     have q241 := Oom.fuse_cancel _ _ _ _ _ _ q162 q235 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q243 := Oom.fuse_pos _ _ _ _ _ _ q242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q240)
     have q244 := Oom.fuse_left _ _ _ _ _ _ q156 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 q157 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q247 := Oom.fuse_neg _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q243
     have q248 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q157 (Oom.dot (Int.ofNat 1) q235 Oom.dotZ)))) _ q165 q247
     have q249 := Oom.fuse_pos _ _ _ _ _ _ q164 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q248)
     have q250 := Oom.fuse_neg _ _ _ _ _ _ q160 rfl rfl rfl false false q249
     have q251 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 (Oom.dot (Int.ofNat 1) q157 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q154) q250
     have q252 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ q153 (Oom.FM.Forward.toHolds _ _ q251)
     have q253 := Oom.fuse_left _ _ _ _ _ _ q9 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
     let q254 := Oom.L (Nat.clog 2 (Nat.card (Fin c.p)) + Nat.clog 2 q19)
     have q255 := Oom.fuse_cancel _ _ _ _ _ _ q253 q254 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q257 := Oom.fuse_neg _ _ _ _ _ _ q256 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q252
     have q258 := @Nat.card_fun _ Bool (@Finite.of_fintype (Fin q2) (Fin.fintype q2))
     have q259 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ q258))
     let q261 := Nat.card (Fin q2)
     let q262 := Oom.L (Nat.clog 2 (Nat.card Bool) * q261)
     have q265 := fun (q260 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q262 (Oom.dot (Int.ofNat 1) (Oom.L q261) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (Nat.card Bool))) Oom.dotZ))))) (q263 : Oom.Miss false
       (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q262 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q261 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q262 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q260) q263
     have q266 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L (Nat.clog 2 (Nat.card Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q267 := Oom.fuse_left _ _ _ _ _ _ q266 (Oom.L q261) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 q262 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q270 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ Oom.card_bool))
     have q271 := Oom.C.num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true) (@Eq.refl Bool true)
     have q272 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q273 := Oom.fuse_cancel _ _ _ _ _ _ q272 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q275 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q277 := Oom.fuse_pos _ _ _ _ _ _ q276 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
     have q278 := Oom.fuse_neg _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q277
     have q279 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q271)) q278
     have q280 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q282 := Oom.fuse_pos _ _ _ _ _ _ q281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q279)
     have q283 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 (Oom.L (Nat.clog 2 (Nat.card Bool))) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q285 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q286 := Oom.fuse_neg _ _ _ _ _ _ q285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q282
     have q287 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Nat.card Bool))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) Oom.dotZ)))) _ q270 q286
     have q288 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L (Nat.clog 2 (Nat.card Bool))) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q290 := Oom.fuse_pos _ _ _ _ _ _ q289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q287)
     have q291 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q2))
     have q292 := Oom.Laws.L_leRow _ _ (Oom.eq_le q2 _ (@Eq.refl ℕ (c.p ^ shield 500 :)))
     have q293 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 500 :)) _ (shield_eq 500) (@Eq.refl Bool true)
     have q294 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 500)
     have q295 := Oom.fuse_right _ _ _ _ _ _ q294 q8 (Int.ofNat 500) (Int.negSucc 0) rfl
     let q296 := Oom.L c.p
     have q297 := Oom.fuse_left _ _ _ _ _ _ q295 q296 (Int.ofNat 500) (Int.ofNat 1) rfl
     let q298 := Oom.L (c.p ^ shield 500)
     have q299 := Oom.fuse_cancel _ _ _ _ _ _ q297 q298 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q301 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
     have q302 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q303 := Oom.fuse_left _ _ _ _ _ _ q302 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q296 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q306 := Oom.fuse_cancel _ _ _ _ _ _ q14 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q307 := Oom.fuse_cancel _ _ _ _ _ _ q306 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q309 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
     have q310 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q8 Oom.dotZ)) :) q309
     have q311 := Oom.fuse_pos _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q310
     have q312 := Oom.fuse_neg _ _ _ _ _ _ q305 rfl rfl rfl false false q311
     have q313 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q296 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q301 q312
     have q314 := Oom.fuse_cancel _ _ _ _ _ _ q306 q296 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q316 := Oom.fuse_pos _ _ _ _ _ _ q315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q313)
     have q317 := Oom.fuse_neg _ _ _ _ _ _ q300 rfl rfl rfl false false q316
     have q318 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000) (Int.ofNat 1)
     have q319 := Oom.fuse_right _ _ _ _ _ _ q318 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
       (Int.negSucc 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 (Oom.V c.dS) (Int.negSucc 499999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q322 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
     have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 (Oom.V c.M) (Int.negSucc 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q324 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     have q325 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q324
     have q326 := Oom.fuse_pos _ _ _ _ _ _ q325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q52
     have q327 := Oom.fuse_pos _ _ _ _ _ _ q321 rfl rfl rfl true _ q326 q114
     have q328 := Oom.fuse_right _ _ _ _ _ _ q27 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999999) rfl
     have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 q8 (Int.negSucc 499) (Int.ofNat 1) rfl
     have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q331 := Oom.fuse_pos _ _ _ _ _ _ q330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q327 q152
     have q332 := Oom.fuse_cancel _ _ _ _ _ _ q9 q298 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q334 := Oom.fuse_neg _ _ _ _ _ _ q333 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q331
     have q335 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q298 (Oom.dot (Int.ofNat 500) q296 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q298 Oom.dotZ))) _ q293 q317 q334
     have q336 := Oom.fuse_cancel _ _ _ _ _ _ q15 q298 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q337 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q338 := Oom.fuse_pos _ _ _ _ _ _ q337 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q335)
     have q339 := Oom.fuse_left _ _ _ _ _ _ q9 q298 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q342 := Oom.fuse_neg _ _ _ _ _ _ q341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q338
     have q343 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.ofNat 1) q298 Oom.dotZ)))) _ q292 q342
     have q344 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q345 := Oom.fuse_both _ _ _ _ _ _ q344 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q346 := Oom.fuse_pos _ _ _ _ _ _ q345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q343)
     have q347 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 (Oom.L q261) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q350 := Oom.fuse_neg _ _ _ _ _ _ q349 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q346
     have q351 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q261) (Oom.dot (Int.ofNat 1) (Oom.L q2) Oom.dotZ)))) _ q291 q350
     have q352 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.L (Nat.clog 2 (Nat.card Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 (Oom.L q261) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q355 := Oom.fuse_pos _ _ _ _ _ _ q354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q290 (Oom.FM.Forward.toHolds _ _ q351)
     have q356 := Oom.fuse_neg _ _ _ _ _ _ q269 rfl rfl rfl false false q355
     have q357 := Oom.FM.Forward.lift2 _ _ _ q265 q356 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q9 q262 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true)
       (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q331)
     have q358 := Oom.fuse_cancel _ _ _ _ _ _ q15 q262 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q360 := Oom.fuse_pos _ _ _ _ _ _ q359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q357)
     have q361 := Oom.fuse_left _ _ _ _ _ _ q9 q262 (Int.ofNat 1) (Int.ofNat 1) rfl
     let q362 := Oom.L (Nat.clog 2 (Nat.card Bool ^ q261))
     have q363 := Oom.fuse_cancel _ _ _ _ _ _ q361 q362 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q365 := Oom.fuse_neg _ _ _ _ _ _ q364 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q360
     have q366 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q362 (Oom.dot (Int.ofNat 1) q262 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q365
     have q367 := Oom.fuse_cancel _ _ _ _ _ _ q15 q362 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q369 := Oom.fuse_pos _ _ _ _ _ _ q368 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q366)
     have q370 := Oom.fuse_left _ _ _ _ _ _ q9 q362 (Int.ofNat 1) (Int.ofNat 1) rfl
     let q371 := Oom.L (Nat.clog 2 q19)
     have q372 := Oom.fuse_cancel _ _ _ _ _ _ q370 q371 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q374 := Oom.fuse_neg _ _ _ _ _ _ q373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q369
     have q375 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q371 (Oom.dot (Int.ofNat 1) q362 Oom.dotZ)))) _ q259 q374
     have q376 := Oom.fuse_cancel _ _ _ _ _ _ q15 q371 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q378 := Oom.fuse_pos _ _ _ _ _ _ q377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q375)
     have q379 := Oom.fuse_left _ _ _ _ _ _ q9 q371 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q254 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q382 := Oom.fuse_neg _ _ _ _ _ _ q381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q378
     have q383 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q254 (Oom.dot (Int.ofNat 1) q21 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q254
       (Oom.dot (Int.ofNat 1) q371 Oom.dotZ)))) _ (And.left (Oom.Laws.L_add_up _ _ _ q20)) q257 q382
     have q384 := Oom.fuse_cancel _ _ _ _ _ _ q15 q254 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
     have q386 := Oom.fuse_pos _ _ _ _ _ _ q385 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q383)
     have q387 := Oom.fuse_left _ _ _ _ _ _ q9 q254 (Int.ofNat 1) (Int.ofNat 1) rfl
     let q388 := Oom.L (Nat.clog 2 (Nat.card (Fin c.p) * q19))
     have q389 := Oom.fuse_cancel _ _ _ _ _ _ q387 q388 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q391 := Oom.fuse_neg _ _ _ _ _ _ q390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q386
     have q392 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q388 (Oom.dot (Int.ofNat 1) q254 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _)) q391
     have q393 := Oom.fuse_cancel _ _ _ _ _ _ q15 q388 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q394 := Oom.fuse_both _ _ _ _ _ _ q393 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
     have q395 := Oom.fuse_pos _ _ _ _ _ _ q394 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q392)
     have q396 := Oom.fuse_left _ _ _ _ _ _ q9 q388 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q397 := Oom.fuse_cancel _ _ _ _ _ _ q396 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q399 := Oom.fuse_neg _ _ _ _ _ _ q398 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q395
     have q400 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q388 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ q18)) q399
     have q401 := Oom.fuse_pos _ _ _ _ _ _ q17 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q400)
     have q402 := Oom.fuse_neg _ _ _ _ _ _ q13 rfl rfl rfl false false q401
     have q403 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 12) (Int.ofNat 1)
     have q404 := Oom.fuse_right _ _ _ _ _ _ q403 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 11999999999999999999999999999999999999) rfl
     have q405 := Oom.fuse_cancel _ _ _ _ _ _ q404 q8 (Int.negSucc 11) (Int.ofNat 1) rfl
     have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q407 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 12000000000000000000000000000000000000) (Int.ofNat 1)
     have q408 := Oom.fuse_right _ _ _ _ _ _ q407 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
       (Int.negSucc 11999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
     have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 (Oom.V c.dS) (Int.negSucc 11999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q411 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       (Int.ofNat 11999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     have q412 := Oom.fuse_cancel _ _ _ _ _ _ q411 (Oom.V c.M) (Int.negSucc 11999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q413 := @Eq.refl ℤ (Int.negSucc 11999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
     have q414 := Oom.fuse_both _ _ _ _ _ _ q412 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q413
     have q415 := Oom.fuse_pos _ _ _ _ _ _ q414 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q52
     have q416 := Oom.fuse_pos _ _ _ _ _ _ q410 rfl rfl rfl true _ q415 q114
     have q417 := Oom.fuse_pos _ _ _ _ _ _ q406 rfl rfl rfl true _ q416 q152
     have q421 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 511) (Int.ofNat 512) rfl
     have q422 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L (Scale.keyBits c)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     let q426 := Oom.L (c.p ^ shield 512)
     have q427 := Oom.eq_le _ (Scale.keyBits c) (@Eq.refl ℕ (c.p ^ shield 512 :))
     have q429 := fun (q425 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Scale.keyBits c)) (Oom.dot (Int.negSucc 0) q426 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q427 (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q426 _ _ _ rfl) q425)
     have q430 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 512 :)) _ (shield_eq 512) (@Eq.refl Bool true)
     have q431 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 512)
     have q432 := Oom.fuse_right _ _ _ _ _ _ q431 q8 (Int.negSucc 511) (Int.ofNat 1) rfl
     have q433 := Oom.fuse_left _ _ _ _ _ _ q432 q296 (Int.negSucc 511) (Int.negSucc 0) rfl
     have q434 := Oom.fuse_cancel _ _ _ _ _ _ q433 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q438 := fun (q436 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q296 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c)))
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q296 _ _ rfl) q436)
     have q439 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q440 := Oom.fuse_left _ _ _ _ _ _ q439 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q441 := Oom.fuse_cancel _ _ _ _ _ _ q440 q296 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q443 := Oom.fuse_cancel _ _ _ _ _ _ q14 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q444 := Oom.fuse_cancel _ _ _ _ _ _ q443 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q445 := Oom.fuse_both _ _ _ _ _ _ q444 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q446 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
     have q447 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)) :) q446
     have q448 := Oom.fuse_pos _ _ _ _ _ _ q445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q447
     have q449 := Oom.fuse_neg _ _ _ _ _ _ q442 rfl rfl rfl false false q448
     have q450 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q438 q449)
     have q451 := Oom.fuse_cancel _ _ _ _ _ _ q443 q296 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q452 := Oom.fuse_both _ _ _ _ _ _ q451 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q453 := Oom.fuse_pos _ _ _ _ _ _ q452 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q450
     have q454 := Oom.fuse_neg _ _ _ _ _ _ q435 rfl rfl rfl false false q453
     have q455 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q426 (Oom.dot (Int.negSucc 511) q296 Oom.dotZ)))) _ q430 q454
     have q456 := Oom.fuse_cancel _ _ _ _ _ _ q14 q8 (Int.ofNat 512) (Int.negSucc 511) rfl
     have q457 := Oom.fuse_cancel _ _ _ _ _ _ q456 q426 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q459 := Oom.fuse_pos _ _ _ _ _ _ q458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q455)
     have q460 := Oom.fuse_left _ _ _ _ _ _ q421 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q461 := Oom.fuse_cancel _ _ _ _ _ _ q460 (Oom.L (Scale.keyBits c)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q463 := Oom.fuse_neg _ _ _ _ _ _ q462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q459
     have q464 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q429 q463)
     have q465 := Oom.fuse_cancel _ _ _ _ _ _ q456 (Oom.L (Scale.keyBits c)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q467 := Oom.fuse_pos _ _ _ _ _ _ q466 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q464
     have q468 := Oom.fuse_neg _ _ _ _ _ _ q424 rfl rfl rfl true true q467
     have q470 := Oom.fuse_both _ _ _ _ _ _ q14 q8 (Int.ofNat 500) (Int.negSucc 511) (Int.negSucc 11) rfl
     have q471 := Oom.fuse_cancel _ _ _ _ _ _ q470 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q472 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
     have q475 := fun (q1 : Nat.lt (Scale.keyBits c) q3) => have q420 := (fun (q418 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) (Oom.L (Scale.keyBits c)) Oom.dotZ)))) => And.left
       (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q6 _ _ rfl) q418) :); have q469 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q420 q468) :); have q473 := (Oom.fuse_pos _ _ _ _ _ _ q472
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q417 q469 :);
       (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) q10 Oom.dotZ)))) _ q5 q402 q473 :)
     exact Nat.le_of_not_gt q475))).some

/-- Slot number by dictionary key. -/
def part : c.TaskKey → ℕ := Function.extend (slots c) (fun p => p.1.val) (fun _ => 0)

variable {c : Scale}

/-- Dictionary obligation that can be fulfilled within an interval of slots. -/
def Reserved (l h : ℕ) (P : c.Dictionary → Prop) : Prop :=
  l ≤ h ∧ ∃ d : c.Dictionary, ∀ e : c.Dictionary,
    (∀ i k, l ≤ part c k → part c k < h → e i k = d i k) → P e

namespace Reserved

variable {P Q : c.Dictionary → Prop} {l m h : ℕ}

lemma exists_dict (p : Reserved l h P) : ∃ d, P d :=
  p.2.imp fun d f => f d (fun _ _ _ _ => rfl)

lemma and (p : Reserved l m P) (q : Reserved m h Q) :
    Reserved l h (fun d => P d ∧ Q d) := by
  obtain ⟨a, d, hd⟩ := p
  obtain ⟨b, e, he⟩ := q
  refine ⟨a.trans b, fun i k => if part c k < m then d i k else e i k,
    fun f hf => ⟨hd f (fun i k s t => ?_), he f (fun i k s t => ?_)⟩⟩
  · exact (hf i k s (t.trans_le b)).trans (if_pos t)
  · exact (hf i k (a.trans s) t).trans (if_neg (not_lt_of_ge s))

end Reserved

/-- Do-nothing processor for inhabitation. -/
def emptyProcessor (c : Scale) : c.Processor :=
  ⟨default, fun _ => none, fun s _ => s, fun _ => 0⟩

/-- Fulfill a family of processor requirements with one slot. -/
lemma dedicate {A : Type} [Finite A] (P : A → c.Processor → Prop)
    (able : ∀ a, ∃ p, P a p) (small : Nat.clog 2 (Nat.card A) ≤ keyspace c)
    {n} (hn : n < c.p) :
    ∃ key : A → c.TaskKey, Reserved n (n + 1) fun d => ∀ a i, P a (d i (key a)) := by
  let := Fintype.ofFinite A
  choose proc hp using able
  obtain ⟨e⟩ : Nonempty (A ↪ Bits (keyspace c)) :=
    Function.Embedding.nonempty_of_card_le (by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L (Nat.card A)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L (Fintype.card A)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q5 := Oom.fuse_both _ _ _ _ _ _ q4 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                let q7 := Oom.L (Fintype.card (Fin (keyspace c) → Bool))
                                                have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                have q11 := Oom.fuse_right _ _ _ _ _ _ q10 (Oom.L (Nat.card A)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q12 := Oom.fuse_left _ _ _ _ _ _ q11 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (Fintype.card A)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q16 := @Oom.fcard (Fin (keyspace c) → Bool) Pi.instFintype
                                                have q18 := fun (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin (keyspace c) → Bool))) Oom.dotZ)))) =>
                                                  Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ q16)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q7 _ _ rfl) q15)
                                                have q20 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@card_bits (keyspace c)))
                                                have q22 := fun (q19 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin (keyspace c) → Bool))) (Oom.dot (Int.negSucc 0) (Oom.L
                                                  (2 ^ keyspace c)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q20 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q19)
                                                have q23 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ keyspace c :))
                                                have q26 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (keyspace c)) (Oom.dot (Int.negSucc 0) (Oom.V (Nat.clog 2 (Nat.card A))) Oom.dotZ)))) =>
                                                  Oom.Laws.V_le _ _ small (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q24)
                                                have q27 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V (Nat.clog 2 (Nat.card A))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.V (keyspace c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q30 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.V (Nat.clog 2 (Nat.card A))) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q32 := Oom.Laws.V_clog_lo _ _ (@Eq.refl ℕ (Nat.clog 2 (Nat.card A)))
                                                have q33 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (Nat.clog 2 (Nat.card A))) (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card A)) Oom.dotZ))) q32
                                                have q34 := Oom.fuse_pos _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q33
                                                have q35 := Oom.fuse_neg _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q34
                                                have q36 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q26 q35)
                                                have q37 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.V (keyspace c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q39 := Oom.fuse_pos _ _ _ _ _ _ q38 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q36
                                                have q40 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V (keyspace c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L (2 ^ keyspace c) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q43 := Oom.fuse_neg _ _ _ _ _ _ q42 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q39
                                                have q44 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ keyspace c)) (Oom.dot (Int.negSucc 0) (Oom.V
                                                  (keyspace c)) Oom.dotZ))) :) _ q23 q43
                                                have q45 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L (2 ^ keyspace c) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q47 := Oom.fuse_pos _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q44)
                                                have q48 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L (2 ^ keyspace c) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L (Nat.card (Fin (keyspace c) → Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q51 := Oom.fuse_neg _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q47
                                                have q52 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q22 q51)
                                                have q53 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L (Nat.card (Fin (keyspace c) → Bool))) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q55 := Oom.fuse_pos _ _ _ _ _ _ q54 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q52
                                                have q56 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L (Nat.card (Fin (keyspace c) → Bool))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q59 := Oom.fuse_neg _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q55
                                                have q60 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q18 q59)
                                                have q61 := Oom.fuse_cancel _ _ _ _ _ _ q3 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q63 := Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q60
                                                have q64 := Oom.fuse_neg _ _ _ _ _ _ q14 rfl rfl rfl true true q63
                                                have q68 := fun (q1 : Nat.lt (Fintype.card (Fin (keyspace c) → Bool)) (Fintype.card A)) => have q9 := (fun (q6 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                                  (Fintype.card A)) (Oom.dot (Int.negSucc 0) q7 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q7 _ _ _ rfl) q6) :);
                                                  have q65 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q9 q64) :); have q66 := (Oom.fuse_pos _ _ _ _ _ _ q5 rfl rfl rfl false _ Oom.miss_zero q65 :);
                                                  (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Oom.fcard A this)) q66 :)
                                                exact Nat.le_of_not_gt q68))
  let key (a : A) := slots c (⟨n, hn⟩, e a)
  have inj : Function.Injective key := fun _ _ h =>
    e.injective (Prod.mk.inj ((slots c).injective h)).2
  refine ⟨key, Nat.le_succ _, fun _ => Function.extend key proc (fun _ => emptyProcessor c),
    fun d hd a i => ?_⟩
  dsimp only at hd
  have v : part c (key a) = n := (slots c).injective.extend_apply ..
  rw [hd i _ v.ge (by omega), inj.extend_apply]
  exact hp _

end OAI.NumberTheory.HeckeWeil.Flats.Press
