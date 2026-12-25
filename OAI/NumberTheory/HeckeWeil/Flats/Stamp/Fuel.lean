-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Engine

/-!
# Gate count scale
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

namespace Market

variable (M : Market)

/-- Common cost denominator. -/
def denom : ℕ := ∏ a, (M.cost a).den

lemma denom_pos : 0 < M.denom := Finset.prod_pos fun _ _ => Rat.den_pos _

/-- Charge integer per bit. -/
def coin (a : M.A) : ℤ :=
  ↑(M.denom / (M.cost a).den) * (M.cost a).num

lemma coin_eq (a) : (M.coin a : ℝ) = M.denom * (M.cost a : ℝ) := by
  have dvd : (M.cost a).den ∣ M.denom :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  unfold coin
  rw [Int.cast_mul, Int.cast_natCast, show ((M.cost a).num : ℝ) = (M.cost a : ℝ) * (M.cost a).den by
    exact_mod_cast (Rat.mul_den_eq_num _).symm, mul_comm (M.cost a : ℝ),
    ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel dvd]

end Market

namespace Job

variable (J : Job)

/-- Core scale. -/
def base := 2 ^ shield 520 + J.s + Nat.card J.D + Nat.card J.M.A + J.N + J.M.denom +
  ∑ a, (J.M.coin a).natAbs

lemma base_large : J.base ≥ 2 ^ shield 520 := by unfold base; (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 := 2 ^ shield 520 + J.s
                                                               let q3 := q2 + Nat.card J.D
                                                               let q4 := q3 + Nat.card J.M.A
                                                               let q5 := q4 + J.N
                                                               let q6 := q5 + Market.denom J.M
                                                               let q7 := q6 + ∑ a, Int.natAbs (Market.coin J.M a)
                                                               have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                               have q9 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (2 ^ shield 520) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               let q10 := Oom.L q7
                                                               have q11 := Oom.fuse_cancel _ _ _ _ _ _ q9 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 520) (Int.negSucc 519) (@Eq.refl ℤ (Int.negSucc 519))
                                                               have q13 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 520 :))
                                                               have q14 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 520) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 520)) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (shield_eq 520)))
                                                               have q15 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                               have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V (shield 520)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.negSucc 519) (Int.ofNat 520) (Int.ofNat 0) rfl
                                                               have q18 := Oom.fuse_pos _ _ _ _ _ _ q17 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q14
                                                               have q19 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (shield 520)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 520) (Int.negSucc 519) (@Eq.refl ℤ (Int.negSucc 519))
                                                               have q22 := Oom.fuse_neg _ _ _ _ _ _ q21 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q18
                                                               have q23 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 520)) (Oom.dot (Int.ofNat 1) (Oom.V
                                                                 (shield 520)) Oom.dotZ))) :) _ q13 q22
                                                               have q24 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (2 ^ shield 520) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.negSucc 519) (Int.ofNat 520) (Int.ofNat 0) rfl
                                                               have q26 := Oom.fuse_pos _ _ _ _ _ _ q25 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q23)
                                                               have q27 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl true true q26
                                                               have q28 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q6))
                                                               have q29 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q5))
                                                               have q30 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q4))
                                                               have q31 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q3))
                                                               have q32 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                                               have q33 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 520 :))
                                                               have q34 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 519) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 520)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 520)))
                                                               have q35 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V (shield 520)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                               have q37 := Oom.fuse_pos _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q34
                                                               have q38 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (shield 520)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L (2 ^ shield 520) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                                               have q41 := Oom.fuse_neg _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q37
                                                               have q42 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 520)) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                 (shield 520)) Oom.dotZ))) :) _ q33 q41
                                                               have q43 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                               have q45 := Oom.fuse_pos _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q42)
                                                               have q46 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               let q47 := Oom.L q2
                                                               have q48 := Oom.fuse_cancel _ _ _ _ _ _ q46 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                                               have q50 := Oom.fuse_neg _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q45
                                                               have q51 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q47 (Oom.dot (Int.negSucc 0) (Oom.L
                                                                 (2 ^ shield 520)) Oom.dotZ))) :) _ q32 q50
                                                               have q52 := Oom.fuse_cancel _ _ _ _ _ _ q15 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                               have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q51)
                                                               have q55 := Oom.fuse_left _ _ _ _ _ _ q8 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               let q56 := Oom.L q3
                                                               have q57 := Oom.fuse_cancel _ _ _ _ _ _ q55 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                                               have q59 := Oom.fuse_neg _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q54
                                                               have q60 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q56 (Oom.dot (Int.negSucc 0) q47 Oom.dotZ)))) _ q31 q59
                                                               have q61 := Oom.fuse_cancel _ _ _ _ _ _ q15 q56 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                               have q63 := Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q60)
                                                               have q64 := Oom.fuse_left _ _ _ _ _ _ q8 q56 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               let q65 := Oom.L q4
                                                               have q66 := Oom.fuse_cancel _ _ _ _ _ _ q64 q65 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                                               have q68 := Oom.fuse_neg _ _ _ _ _ _ q67 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q63
                                                               have q69 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q65 (Oom.dot (Int.negSucc 0) q56 Oom.dotZ)))) _ q30 q68
                                                               have q70 := Oom.fuse_cancel _ _ _ _ _ _ q15 q65 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                               have q72 := Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q69)
                                                               have q73 := Oom.fuse_left _ _ _ _ _ _ q8 q65 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               let q74 := Oom.L q5
                                                               have q75 := Oom.fuse_cancel _ _ _ _ _ _ q73 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                                               have q77 := Oom.fuse_neg _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q72
                                                               have q78 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q74 (Oom.dot (Int.negSucc 0) q65 Oom.dotZ)))) _ q29 q77
                                                               have q79 := Oom.fuse_cancel _ _ _ _ _ _ q15 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                               have q81 := Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q78)
                                                               have q82 := Oom.fuse_left _ _ _ _ _ _ q8 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               let q83 := Oom.L q6
                                                               have q84 := Oom.fuse_cancel _ _ _ _ _ _ q82 q83 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                                               have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q81
                                                               have q87 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q83 (Oom.dot (Int.negSucc 0) q74 Oom.dotZ)))) _ q28 q86
                                                               have q88 := Oom.fuse_cancel _ _ _ _ _ _ q15 q83 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                               have q90 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q87)
                                                               have q91 := Oom.fuse_left _ _ _ _ _ _ q8 q83 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                                               have q94 := Oom.fuse_neg _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q90
                                                               have q95 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q83 Oom.dotZ)))) _ (And.left
                                                                 (@Oom.Laws.L_add_lo q6 _ q7 rfl)) q94
                                                               have q96 := Oom.fuse_cancel _ _ _ _ _ _ q15 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                               have q98 := Oom.fuse_pos _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q95)
                                                               have q100 := fun (q1 : (Nat.lt q7 (2 ^ shield 520) :)) => Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1)
                                                                 (Oom.L (2 ^ shield 520)) Oom.dotZ))) :) _ (And.left (Oom.Laws.L_ltRow _ _ q1)) q27 q98
                                                               exact Nat.le_of_not_gt q100)

/-- Scale covering truth table costs. -/
def fuel := 2 ^ (J.base ^ 6)

lemma base_fuel : J.base ≤ J.fuel := by
  have h := J.base_large
  exact le_trans (show J.base ≤ J.base ^ 6 by (set_option backward.isDefEq.respectTransparency false in
                                               have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
                                               have q3 := Oom.fuse_both _ _ _ _ _ _ q2 (Oom.L (base J)) (Int.ofNat 1) (Int.negSucc 5) (Int.negSucc 0) rfl
                                               have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L (base J ^ 6) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q5 := Oom.fuse_both _ _ _ _ _ _ q4 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 520)
                                               have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L (base J)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.negSucc 0) rfl
                                               have q11 := fun (q9 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (base J)) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 520)) Oom.dotZ))) :)) =>
                                                 Oom.Laws.L_leRow _ _ h (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q9)
                                               have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                               have q13 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (base J)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                               have q16 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 520 :))
                                               have q17 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 519) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 520)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 520)))
                                               have q18 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                               have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.V (shield 520)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                               have q21 := Oom.fuse_pos _ _ _ _ _ _ q20 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q17
                                               have q22 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.V (shield 520)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.L (2 ^ shield 520) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                               have q25 := Oom.fuse_neg _ _ _ _ _ _ q24 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q21
                                               have q26 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 520)) (Oom.dot (Int.negSucc 0) (Oom.V
                                                 (shield 520)) Oom.dotZ))) :) _ q16 q25
                                               have q27 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                               have q29 := Oom.fuse_pos _ _ _ _ _ _ q28 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q26)
                                               have q30 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q29
                                               have q31 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q11 q30)
                                               have q32 := Oom.fuse_pos _ _ _ _ _ _ q8 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q31
                                               have q33 := Oom.fuse_pos _ _ _ _ _ _ q5 rfl rfl rfl true _ q32 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo _ _ _ rfl 6 rfl (@Eq.refl Bool true)))
                                               have q34 := fun (q1 : (Nat.lt (base J ^ 6) (base J) :)) => And.left (Oom.Laws.L_ltRow _ _ q1) q33
                                               exact Nat.le_of_not_gt q34)) (Nat.lt_two_pow_self.le)

lemma fuel_large : J.fuel ≥ 2 ^ shield 520 := J.base_large.trans J.base_fuel

end Job

namespace Engine

variable (E : Engine)

/-- Linear factor in gate budget. -/
def X := E.toJob.fuel * (1 + E.w + E.b)

/-- Logarithmic factor. -/
def Y := max E.toJob.fuel (Nat.clog 2 E.X)

lemma hw : E.w ≤ E.X := by unfold X; (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := 1 + E.w
                                      let q3 := Job.fuel E.toJob * (q2 + E.b)
                                      have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 520)
                                      have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L E.w) (Int.ofNat 1) (Int.negSucc 0) rfl
                                      let q6 := Oom.L q3
                                      have q7 := Oom.fuse_cancel _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 519))
                                      let q10 := Oom.L (q2 + E.b)
                                      let q11 := Oom.L (Job.fuel E.toJob)
                                      have q15 := fun (q9 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.negSucc 0) q11 Oom.dotZ))))) (q12 : Oom.Miss false (Oom.dot
                                        (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 Oom.dotZ))) (q13 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q6 _ _ _ (@Oom.Order.step _ _ q11 q10 _ _ rfl) rfl) q9) q12 q13
                                      have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                      have q17 := Oom.fuse_right _ _ _ _ _ _ q16 (Oom.L E.w) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q18 := Oom.fuse_left _ _ _ _ _ _ q17 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q19 := Oom.fuse_left _ _ _ _ _ _ q18 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) rfl
                                      have q22 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                      have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.L E.w) (Int.ofNat 1) (Int.negSucc 0) rfl
                                      have q24 := Oom.fuse_left _ _ _ _ _ _ q23 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 520) (Int.ofNat 0) (Int.ofNat 520) rfl
                                      have q29 := fun (q27 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 520)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                        (Job.fuel_large E.toJob) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q11 _ _ rfl) q27)
                                      have q30 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 520 :))
                                      have q31 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 519) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 520)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 520)))
                                      have q32 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.V (shield 520)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                      have q34 := Oom.fuse_pos _ _ _ _ _ _ q33 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q31
                                      have q35 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V (shield 520)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 (Oom.L (2 ^ shield 520) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                      have q38 := Oom.fuse_neg _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q34
                                      have q39 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 520)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 520)) Oom.dotZ))) :) _ q30 q38
                                      have q40 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                      have q42 := Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q39)
                                      have q43 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                      have q46 := Oom.fuse_neg _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q42
                                      have q47 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q29 q46)
                                      have q48 := Oom.fuse_cancel _ _ _ _ _ _ q22 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                      have q50 := Oom.fuse_pos _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q47
                                      have q51 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (q2 + E.b)))
                                      have q52 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                      have q53 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) (Oom.L E.w) Oom.dotZ))) q52
                                      have q54 := Oom.fuse_cancel _ _ _ _ _ _ q23 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                      have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q53
                                      have q57 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                      have q60 := Oom.fuse_neg _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q56
                                      have q61 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ)))) _ q51 q60
                                      have q62 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ q50 (Oom.FM.Forward.toHolds _ _ q61)
                                      have q63 := Oom.fuse_neg _ _ _ _ _ _ q21 rfl rfl rfl false false q62
                                      have q64 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 521)
                                      have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.negSucc 0) (Int.negSucc 519) (Int.negSucc 0) rfl
                                      have q67 := Oom.fuse_pos _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q47
                                      let q68 := Oom.dot (Int.negSucc 519) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) (Oom.L E.w) Oom.dotZ))
                                      have q69 := Oom.FM.Forward.constImp (Oom.Miss false q68) _ q67
                                      have q70 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.L E.w) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                      have q74 := Oom.fuse_right _ _ _ _ _ _ q22 (Oom.L E.w) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                      have q81 := fun (q1 : Nat.lt q3 E.w) => have q72 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q73 := (Oom.fuse_pos _ _ _ _ _ _ q71 rfl rfl rfl false _
                                        (Oom.miss_neg false (Int.negSucc 0) rfl) q72 :); have q77 := (Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q73
                                        (Oom.FM.Forward.toHolds _ _ q61) :); have q78 := (Oom.FM.Forward.constImp (Oom.Miss false q68) _ q77 :); have q79 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q15 q63 q69 q78) :);
                                        have q80 := (Oom.fuse_pos _ _ _ _ _ _ q8 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q79 :); (And.left (Oom.Laws.L_ltRow _ _ q1) q80 :)
                                      exact Nat.le_of_not_gt q81)
lemma hb : E.b ≤ E.X := by unfold X; (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := Job.fuel E.toJob * (1 + E.w + E.b)
                                      have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 520)
                                      have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L E.b) (Int.ofNat 1) (Int.negSucc 0) rfl
                                      let q5 := Oom.L q2
                                      have q6 := Oom.fuse_cancel _ _ _ _ _ _ q4 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q7 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 519))
                                      let q9 := Oom.L (1 + E.w + E.b)
                                      let q10 := Oom.L (Job.fuel E.toJob)
                                      have q14 := fun (q8 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q9 (Oom.dot (Int.negSucc 0) q10 Oom.dotZ))))) (q11 : Oom.Miss false (Oom.dot
                                        (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 Oom.dotZ))) (q12 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q9 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q5 _ _ _ (@Oom.Order.step _ _ q10 q9 _ _ rfl) rfl) q8) q11 q12
                                      have q15 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                      have q16 := Oom.fuse_right _ _ _ _ _ _ q15 (Oom.L E.b) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q17 := Oom.fuse_left _ _ _ _ _ _ q16 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q18 := Oom.fuse_left _ _ _ _ _ _ q17 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) rfl
                                      have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                      have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.L E.b) (Int.ofNat 1) (Int.negSucc 0) rfl
                                      have q23 := Oom.fuse_left _ _ _ _ _ _ q22 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 520) (Int.ofNat 0) (Int.ofNat 520) rfl
                                      have q28 := fun (q26 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 520)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                        (Job.fuel_large E.toJob) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q10 _ _ rfl) q26)
                                      have q29 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 520 :))
                                      have q30 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 519) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 520)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 520)))
                                      have q31 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V (shield 520)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                      have q33 := Oom.fuse_pos _ _ _ _ _ _ q32 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q30
                                      have q34 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.V (shield 520)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (2 ^ shield 520) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                      have q37 := Oom.fuse_neg _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q33
                                      have q38 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 520)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 520)) Oom.dotZ))) :) _ q29 q37
                                      have q39 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                      have q41 := Oom.fuse_pos _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q38)
                                      have q42 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                      have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                      have q45 := Oom.fuse_neg _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q41
                                      have q46 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q28 q45)
                                      have q47 := Oom.fuse_cancel _ _ _ _ _ _ q21 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                      have q49 := Oom.fuse_pos _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q46
                                      have q50 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + E.w + E.b))
                                      have q51 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) (Oom.L E.b) Oom.dotZ))) (And.right q50)
                                      have q52 := Oom.fuse_pos _ _ _ _ _ _ q25 rfl rfl rfl true _ q49 q51
                                      have q53 := Oom.fuse_neg _ _ _ _ _ _ q20 rfl rfl rfl false false q52
                                      have q54 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 521)
                                      have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.negSucc 0) (Int.negSucc 519) (Int.negSucc 0) rfl
                                      have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q46
                                      let q58 := Oom.dot (Int.negSucc 519) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) (Oom.L E.b) Oom.dotZ))
                                      have q59 := Oom.FM.Forward.constImp (Oom.Miss false q58) _ q57
                                      have q60 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.L E.b) (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                      have q64 := Oom.fuse_right _ _ _ _ _ _ q21 (Oom.L E.b) (Int.negSucc 0) (Int.negSucc 0) rfl
                                      have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                      have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                      have q71 := fun (q1 : Nat.lt q2 E.b) => have q62 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q63 := (Oom.fuse_pos _ _ _ _ _ _ q61 rfl rfl rfl false _
                                        (Oom.miss_neg false (Int.negSucc 0) rfl) q62 :); have q67 := (Oom.fuse_pos _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q63 q51 :);
                                        have q68 := (Oom.FM.Forward.constImp (Oom.Miss false q58) _ q67 :); have q69 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q14 q53 q59 q68) :);
                                        have q70 := (Oom.fuse_pos _ _ _ _ _ _ q7 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q69 :); (And.left (Oom.Laws.L_ltRow _ _ q1) q70 :)
                                      exact Nat.le_of_not_gt q71)

lemma cost_hw : E.X * E.Y ^ 40 ≤ hardware E.w E.b (E.toJob.fuel ^ 100) := by
  unfold Y X
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Job.fuel E.toJob
   let q3 := q2 ^ 100
   let q4 := hardware E.w E.b q3
   let q5 := 1 + E.w
   let q6 := q5 + E.b
   let q7 := q2 * q6
   let q8 := Nat.clog 2 q7
   let q9 := max q2 q8
   let q10 := q9 ^ 40
   let q11 := q7 * q10
   let q13 := Oom.L q2
   let q14 := Oom.dot (Int.ofNat 1) q13 Oom.dotZ
   let q15 := Oom.dot (Int.negSucc 519) Oom.dotU q14
   let q17 := Oom.dot (Int.negSucc 99) q13 Oom.dotZ
   let q18 := Oom.dot (Int.negSucc 0) Oom.dotU q17
   let q19 := Oom.dot (Int.negSucc 98) q13 Oom.dotZ
   let q20 := Oom.dot (Int.ofNat 104) Oom.dotU q19
   let q21 := Oom.dot (Int.negSucc 58) q13 Oom.dotZ
   let q22 := Oom.dot (Int.ofNat 40) Oom.dotU q21
   let q23 := Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 32) q13 Oom.dotZ)
   let q24 := Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 4098) q13 Oom.dotZ)
   let q25 := Oom.dot (Int.negSucc 494) q13 Oom.dotZ
   let q26 := Oom.dot (Int.ofNat 598) Oom.dotU q25
   let q27 := Oom.dot (Int.negSucc 13998) q13 Oom.dotZ
   let q28 := Oom.dot (Int.ofNat 12080) Oom.dotU q27
   let q29 := Oom.dot (Int.negSucc 692) q13 Oom.dotZ
   let q30 := Oom.dot (Int.ofNat 760) Oom.dotU q29
   let q31 := Oom.dot (Int.negSucc 612) q13 Oom.dotZ
   let q32 := Oom.dot (Int.ofNat 680) Oom.dotU q31
   let q33 := Oom.dot (Int.ofNat 680) Oom.dotU (Oom.dot (Int.negSucc 8692) q13 Oom.dotZ)
   let q34 := Oom.dot (Int.ofNat 24680) Oom.dotU (Oom.dot (Int.negSucc 28492) q13 Oom.dotZ)
   let q35 := Oom.dot (Int.ofNat 3796) Oom.dotU (Oom.dot (Int.negSucc 3464) q13 Oom.dotZ)
   let q36 := Oom.dot (Int.ofNat 76680) Oom.dotU (Oom.dot (Int.negSucc 77992) q13 Oom.dotZ)
   let q37 := Oom.dot (Int.ofNat 292) Oom.dotU (Oom.dot (Int.negSucc 296) q13 Oom.dotZ)
   let q38 := Oom.dot (Int.ofNat 3960) Oom.dotU (Oom.dot (Int.negSucc 3700) q13 Oom.dotZ)
   have q41 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 52001)
   have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q13 (Int.negSucc 99) (Int.ofNat 1) rfl
   have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.negSucc 0) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q45 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 99) (Int.ofNat 51376)
   have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q13 (Int.negSucc 98) (Int.ofNat 1) rfl
   have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 104) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q49 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 59) (Int.ofNat 30640)
   have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q13 (Int.negSucc 58) (Int.ofNat 1) rfl
   have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 40) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q53 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 33) (Int.ofNat 17120)
   have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q13 (Int.negSucc 32) (Int.ofNat 1) rfl
   have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 40) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q57 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4099) (Int.ofNat 2131400)
   have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q13 (Int.negSucc 4098) (Int.ofNat 1) rfl
   have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 80) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q61 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 495) (Int.ofNat 256802)
   have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q13 (Int.negSucc 494) (Int.ofNat 1) rfl
   have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 598) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q65 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13999) (Int.ofNat 7267400)
   have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q13 (Int.negSucc 13998) (Int.ofNat 1) rfl
   have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 12080) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q69 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 693) (Int.ofNat 359600)
   have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 q13 (Int.negSucc 692) (Int.ofNat 1) rfl
   have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 760) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q73 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 613) (Int.ofNat 318080)
   have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 q13 (Int.negSucc 612) (Int.ofNat 1) rfl
   have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 680) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q77 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8693) (Int.ofNat 4519680)
   have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 q13 (Int.negSucc 8692) (Int.ofNat 1) rfl
   have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 680) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q81 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 28493) (Int.ofNat 14791680)
   have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q13 (Int.negSucc 28492) (Int.ofNat 1) rfl
   have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 24680) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q85 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3465) (Int.ofNat 1798004)
   have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q13 (Int.negSucc 3464) (Int.ofNat 1) rfl
   have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 3796) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q89 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 77993) (Int.ofNat 40479680)
   have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 q13 (Int.negSucc 77992) (Int.ofNat 1) rfl
   have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 76680) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q93 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 297) (Int.ofNat 154148)
   have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 q13 (Int.negSucc 296) (Int.ofNat 1) rfl
   have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 292) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q97 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3701) (Int.ofNat 1920560)
   have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q13 (Int.negSucc 3700) (Int.ofNat 1) rfl
   have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 3960) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q101 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3861) (Int.ofNat 2003440)
   have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 q13 (Int.negSucc 3860) (Int.ofNat 1) rfl
   have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 4280) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q108 := fun (q12 : Oom.Miss false q15 → False)
     (q16 : Oom.Miss true q18 → Oom.Miss true q20 → Oom.Miss true q22 → Oom.Miss true q23 → Oom.Miss true q24 → Oom.Miss true q26 → Oom.Miss true q28 → Oom.Miss true q30 → Oom.Miss true q32 → Oom.Miss true q33 → Oom.Miss true q34 → Oom.Miss true q35 → Oom.Miss true q36 → Oom.Miss true q37 → Oom.Miss true q38 → Oom.Miss true
     (Oom.dot (Int.ofNat 4280) Oom.dotU (Oom.dot (Int.negSucc 3860) q13 Oom.dotZ)) → False) => have q106 := (fun (q40 : Oom.Holds false q15) => have q44 := (Oom.fuse_pos _ _ _ _ _ _ q43 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q40 :); have q48 := (Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q40 :); have q52 := (Oom.fuse_pos _ _ _ _ _ _ q51 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q40 :); have q56 := (Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q40 :); have q60 := (Oom.fuse_pos _ _ _ _ _ _ q59
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q40 :); have q64 := (Oom.fuse_pos _ _ _ _ _ _ q63 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q40 :);
     have q68 := (Oom.fuse_pos _ _ _ _ _ _ q67 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q40 :); have q72 := (Oom.fuse_pos _ _ _ _ _ _ q71 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q40 :);
     have q76 := (Oom.fuse_pos _ _ _ _ _ _ q75 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q40 :); have q80 := (Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q40 :); have q84 := (Oom.fuse_pos _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q40 :);
     have q88 := (Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q40 :); have q92 := (Oom.fuse_pos _ _ _ _ _ _ q91 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q40 :); have q96 := (Oom.fuse_pos _ _ _ _ _ _ q95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q40 :); have q100 := (Oom.fuse_pos _ _ _ _ _ _ q99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q40 :); have q104 := (Oom.fuse_pos _ _ _ _ _ _ q103
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q40 :); (q16 q44 q48 q52 q56 q60 q64 q68 q72 q76 q80 q84 q88 q92 q96 q100 q104 :) :);
     (Oom.pivot _ _ (fun (q39 : Oom.Miss false q15) => q12 q39) q106 :)
   have q111 := fun (q109 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 520)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Job.fuel_large E.toJob)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q13 _ _ rfl) q109)
   have q112 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q113 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
   have q116 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 520 :))
   have q117 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 519) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 520)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 520)))
   have q118 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.V (shield 520)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
   have q121 := Oom.fuse_pos _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q117
   have q122 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.V (shield 520)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 (Oom.L (2 ^ shield 520) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
   have q125 := Oom.fuse_neg _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q121
   have q126 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 520)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 520)) Oom.dotZ))) :) _ q116 q125
   have q127 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
   have q129 := Oom.fuse_pos _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q126)
   have q130 := Oom.fuse_neg _ _ _ _ _ _ q115 rfl rfl rfl false false q129
   let q133 := Oom.dot (Int.ofNat 40) (Oom.L 1) q19
   let q134 := Oom.dot (Int.ofNat 120) Oom.dotU q133
   let q135 := Oom.dot (Int.ofNat 80) (Oom.L 1) q29
   let q136 := Oom.dot (Int.ofNat 840) Oom.dotU q135
   let q137 := Oom.dot (Int.ofNat 4280) Oom.dotU (Oom.dot (Int.ofNat 160) (Oom.L 1) (Oom.dot (Int.negSucc 3860) q13 Oom.dotZ))
   have q157 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 40) (Int.ofNat 3)
   have q158 := Oom.fuse_left _ _ _ _ _ _ q157 q13 (Int.negSucc 98) (Int.negSucc 32) rfl
   have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 (Oom.L 1) (Int.ofNat 40) (Int.negSucc 0) rfl
   have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 120))
   have q162 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 80) (Int.ofNat 21)
   have q163 := Oom.fuse_left _ _ _ _ _ _ q162 q13 (Int.negSucc 692) (Int.negSucc 32) rfl
   have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 (Oom.L 1) (Int.ofNat 80) (Int.negSucc 0) rfl
   have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 840) (Int.ofNat 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 840))
   have q167 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 160) (Int.ofNat 1)
   have q168 := Oom.fuse_left _ _ _ _ _ _ q167 q13 (Int.negSucc 3860) (Int.negSucc 3860) rfl
   have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 (Oom.L 1) (Int.ofNat 160) (Int.negSucc 0) rfl
   have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 4280) (Int.ofNat 0) (Int.ofNat 4280) (@Eq.refl ℤ (Int.ofNat 4280))
   have q174 := fun (q131 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False)
     (q132 : Oom.Miss true q18 → Oom.Miss true q20 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q24 → Oom.Miss true q26 → Oom.Miss true q28 → Oom.Miss true q30 → Oom.Miss true q32 → Oom.Miss true q136 → Oom.Miss true q23 → Oom.Miss true q33 → Oom.Miss true q34 → Oom.Miss true q35 → Oom.Miss true q36 → Oom.Miss true q37 → Oom.Miss true q38 → Oom.Miss true q137 → False)
     (q138 : Oom.Miss true q18) (q139 : Oom.Miss true q20) (q140 : Oom.Miss true q22) (q141 : Oom.Miss true q23) (q142 : Oom.Miss true q24) (q143 : Oom.Miss true q26) (q144 : Oom.Miss true q28) (q145 : Oom.Miss true q30)
     (q146 : Oom.Miss true q32) (q147 : Oom.Miss true q33) (q148 : Oom.Miss true q34) (q149 : Oom.Miss true q35) (q150 : Oom.Miss true q36) (q151 : Oom.Miss true q37) (q152 : Oom.Miss true q38) (q153 : Oom.Miss true (Oom.dot
     (Int.ofNat 4280) Oom.dotU (Oom.dot (Int.negSucc 3860) q13 Oom.dotZ))) => have q155 := (fun (q154 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q131 q154 :); have q173 := (fun
     (q156 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q161 := (Oom.fuse_pos _ _ _ _ _ _ q160 rfl rfl rfl true _ q141 q156 :);
     have q166 := (Oom.fuse_pos _ _ _ _ _ _ q165 rfl rfl rfl true _ q141 q156 :); have q171 := (Oom.fuse_pos _ _ _ _ _ _ q170 rfl rfl rfl true _ q153 q156 :);
     (q132 q138 q139 q140 q161 q142 q143 q144 q145 q146 q166 q141 q147 q148 q149 q150 q151 q152 q171 :) :); (Oom.pivot _ _ q155 q173 :)
   have q175 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   let q177 := Oom.dot (Int.ofNat 80) Oom.dotU q19
   let q178 := Oom.L E.w
   let q179 := Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.ofNat 40) q178 q19)
   let q180 := Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 4098) q13 Oom.dotZ)
   let q181 := Oom.dot (Int.ofNat 398) Oom.dotU q25
   let q182 := Oom.dot (Int.ofNat 8040) Oom.dotU q27
   let q183 := Oom.dot (Int.ofNat 398) Oom.dotU q29
   let q184 := Oom.dot (Int.ofNat 480) Oom.dotU q31
   let q185 := Oom.dot (Int.ofNat 640) Oom.dotU q135
   let q186 := Oom.dot (Int.ofNat 640) Oom.dotU (Oom.dot (Int.ofNat 80) q178 q29)
   let q188 := Oom.dot (Int.negSucc 694) q13 Oom.dotZ
   let q189 := Oom.dot (Int.ofNat 12040) Oom.dotU q27
   have q215 := Oom.fuse_nil (Int.ofNat 40) (Int.negSucc 79) (Int.ofNat 200)
   have q216 := Oom.fuse_both _ _ _ _ _ _ q215 q13 (Int.negSucc 692) (Int.negSucc 98) (Int.negSucc 98) rfl
   have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 q178 (Int.ofNat 80) (Int.ofNat 40) rfl
   have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 640) (Int.ofNat 120) (Int.ofNat 80) rfl
   have q224 := Oom.fuse_nil (Int.ofNat 40) (Int.ofNat 1) (Int.ofNat 1)
   have q225 := Oom.fuse_both _ _ _ _ _ _ q224 q13 (Int.negSucc 99) (Int.negSucc 98) (Int.negSucc 4098) rfl
   have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q178 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.negSucc 0) (Int.ofNat 120) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q229 := Oom.fuse_nil (Int.ofNat 40) (Int.ofNat 2) (Int.ofNat 2)
   have q230 := Oom.fuse_both _ _ _ _ _ _ q229 q13 (Int.negSucc 694) (Int.negSucc 98) (Int.negSucc 13998) rfl
   have q231 := Oom.fuse_cancel _ _ _ _ _ _ q230 q178 (Int.negSucc 1) (Int.ofNat 40) rfl
   have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.ofNat 598) (Int.ofNat 120) (Int.ofNat 12080) rfl
   have q237 := fun (q176 : Oom.Miss true q18 → Oom.Miss true q177 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q179 → Oom.Miss true q180 → Oom.Miss true q181 → Oom.Miss true q182 → Oom.Miss true q183 → Oom.Miss true q184 → Oom.Miss true q185 → Oom.Miss true q186 → False)
     (q187 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q178 q17)) → Oom.Miss true q20 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q26 → Oom.Miss true (Oom.dot (Int.ofNat 598) Oom.dotU (Oom.dot
     (Int.negSucc 1) q178 q188)) → Oom.Miss true q30 → Oom.Miss true q32 → Oom.Miss true q136 → Oom.Miss true q23 → Oom.Miss true q180 → Oom.Miss true q189 → Oom.Miss true q33 → Oom.Miss true q34 → Oom.Miss true q35 → Oom.Miss true q36 → Oom.Miss true q37 → Oom.Miss true q38 → Oom.Miss true q137 → False)
     (q190 : Oom.Miss true q18) (q191 : Oom.Miss true q20) (q192 : Oom.Miss true q22) (q193 : Oom.Miss true q134) (q194 : Oom.Miss true q24) (q195 : Oom.Miss true q26) (q196 : Oom.Miss true q28) (q197 : Oom.Miss true q30)
     (q198 : Oom.Miss true q32) (q199 : Oom.Miss true q136) (q200 : Oom.Miss true q23) (q201 : Oom.Miss true q33) (q202 : Oom.Miss true q34) (q203 : Oom.Miss true q35) (q204 : Oom.Miss true q36) (q205 : Oom.Miss true q37)
     (q206 : Oom.Miss true q38) (q207 : Oom.Miss true q137) => have q209 := (Oom.weaken true true (Int.ofNat 80) (Int.ofNat 104) q19 rfl q191 :); have q210 := (Oom.weaken true true (Int.ofNat 398) (Int.ofNat 598) q25 rfl q195 :);
     have q211 := (Oom.weaken true true (Int.ofNat 8040) (Int.ofNat 12080) q27 rfl q196 :); have q212 := (Oom.weaken true true (Int.ofNat 398) (Int.ofNat 760) q29 rfl q197 :); have q213 := (Oom.weaken true true (Int.ofNat 480)
     (Int.ofNat 680) q31 rfl q198 :); have q214 := (Oom.weaken true true (Int.ofNat 640) (Int.ofNat 840) q135 rfl q199 :); have q220 := (Oom.weaken true true (Int.ofNat 40) (Int.ofNat 80) (Oom.dot
     (Int.negSucc 4098) q13 Oom.dotZ) rfl q194 :); have q222 := (fun (q208 : Oom.Miss true q179) => have q219 := (Oom.fuse_neg _ _ _ _ _ _ q218 rfl rfl rfl true _ q209 q208 :);
     (q176 q190 q209 q192 q193 q208 q220 q210 q211 q212 q213 q214 q219 :) :); have q234 := (Oom.weaken true true (Int.ofNat 12040) (Int.ofNat 12080) q27 rfl q196 :); have q236 := (fun (q223 : Oom.Holds true q179) =>
     have q228 := (Oom.fuse_pos _ _ _ _ _ _ q227 rfl rfl rfl false _ q194 q223 :); have q233 := (Oom.fuse_pos _ _ _ _ _ _ q232 rfl rfl rfl true _ q196 q223 :);
     (q187 q228 q191 q192 q193 q195 q233 q197 q198 q199 q200 q220 q234 q201 q202 q203 q204 q205 q206 q207 :) :); (Oom.pivot _ _ q222 q236 :)
   let q239 := Oom.L q5
   let q240 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q239 Oom.dotZ)
   let q242 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q239 q17)
   have q257 := Oom.fuse_left _ _ _ _ _ _ q118 q13 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 q239 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q264 := fun (q238 : Oom.Miss false q240 → False)
     (q241 : Oom.Miss true q242 → Oom.Miss true q177 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q179 → Oom.Miss true q180 → Oom.Miss true q181 → Oom.Miss true q182 → Oom.Miss true q183 → Oom.Miss true q184 → Oom.Miss true q185 → Oom.Miss true q186 → False)
     (q243 : Oom.Miss true q18) (q244 : Oom.Miss true q177) (q245 : Oom.Miss true q22) (q246 : Oom.Miss true q134) (q247 : Oom.Miss true q179) (q248 : Oom.Miss true q180) (q249 : Oom.Miss true q181) (q250 : Oom.Miss true q182)
     (q251 : Oom.Miss true q183) (q252 : Oom.Miss true q184) (q253 : Oom.Miss true q185) (q254 : Oom.Miss true q186) => have q262 := (fun (q256 : Oom.Holds false q240) => have q260 := (Oom.fuse_pos _ _ _ _ _ _ q259 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q243 q256 :); (q241 q260 q244 q245 q246 q247 q248 q249 q250 q251 q252 q253 q254 :) :); (Oom.pivot _ _ (fun (q255 : Oom.Miss false q240) => q238 q255) q262 :)
   have q265 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q5))
   have q266 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q267 := Oom.fuse_cancel _ _ _ _ _ _ q266 q239 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q269 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q271 := Oom.fuse_pos _ _ _ _ _ _ q270 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)))
   have q272 := Oom.fuse_neg _ _ _ _ _ _ q268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q271
   have q273 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q239 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q265 q272
   let q275 := Oom.dot (Int.negSucc 0) Oom.dotU q19
   let q276 := Oom.L E.b
   let q277 := Oom.dot (Int.ofNat 40) q276 q19
   let q278 := Oom.dot (Int.ofNat 80) Oom.dotU q277
   let q280 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q276 q17)
   let q281 := Oom.dot (Int.negSucc 1) q276 q188
   have q298 := Oom.fuse_cancel _ _ _ _ _ _ q225 q276 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.negSucc 0) (Int.ofNat 80) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 40))
   have q303 := fun (q274 : Oom.Miss true q242 → Oom.Miss true q275 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q278 → Oom.Miss true q179 → False)
     (q279 : Oom.Miss false q280 → Oom.Miss true q177 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q179 → Oom.Miss true q181 → Oom.Miss true (Oom.dot
     (Int.ofNat 398) Oom.dotU q281) → Oom.Miss true q183 → Oom.Miss true q184 → Oom.Miss true q185 → Oom.Miss true q186 → False) (q282 : Oom.Miss true q242) (q283 : Oom.Miss true q177) (q284 : Oom.Miss true q22) (q285 : Oom.Miss true q134)
     (q286 : Oom.Miss true q179) (q287 : Oom.Miss true q180) (q288 : Oom.Miss true q181) (q289 : Oom.Miss true q182) (q290 : Oom.Miss true q183) (q291 : Oom.Miss true q184) (q292 : Oom.Miss true q185) (q293 : Oom.Miss true q186) =>
     have q295 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 80) q19 rfl q283 :); have q296 := (fun (q294 : Oom.Miss true q278) => q274 q282 q295 q284 q285 q294 q286 :); have q302 := (fun (q297 : Oom.Holds true q278) =>
     have q300 := (Oom.fuse_pos _ _ _ _ _ _ q299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q287 q297 :); (q279 q300 q283 q284 q285 q286 q288 (@Oom.fuse_pos _ _ _ _ q278 q182 (@Oom.fuse_both _ _ _ q281 q277 q27
     (@Oom.fuse_cancel _ _ _ q188 q19 q27 q230 q276 _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q289 q297) q290 q291 q292 q293 :) :); (Oom.pivot _ _ q296 q302 :)
   let q305 := Oom.L q6
   let q306 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q305 (Oom.dot (Int.negSucc 0) q239 Oom.dotZ))
   let q308 := Oom.dot (Int.negSucc 0) q305 q17
   let q309 := Oom.dot (Int.negSucc 0) Oom.dotU q308
   have q318 := Oom.fuse_right _ _ _ _ _ _ q257 q239 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q319 := Oom.fuse_cancel _ _ _ _ _ _ q318 q305 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q324 := fun (q304 : Oom.Miss false q306 → False) (q307 : Oom.Miss true q309 → Oom.Miss true q275 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q278 → Oom.Miss true q179 → False) (q310 : Oom.Miss true q242)
     (q311 : Oom.Miss true q275) (q312 : Oom.Miss true q22) (q313 : Oom.Miss true q134) (q314 : Oom.Miss true q278) (q315 : Oom.Miss true q179) => have q322 := (fun (q317 : Oom.Holds false q306) =>
     have q321 := (Oom.fuse_pos _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q310 q317 :); (q307 q321 q311 q312 q313 q314 q315 :) :);
     (Oom.pivot _ _ (fun (q316 : Oom.Miss false q306) => q304 q316) q322 :)
   have q325 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q6))
   let q327 := Oom.L (Nat.clog 2 E.w)
   let q328 := Oom.dot (Int.ofNat 40) q327 q19
   let q329 := Oom.dot (Int.ofNat 120) Oom.dotU q328
   let q331 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q327 (Oom.dot (Int.ofNat 1) q178 Oom.dotZ))
   have q341 := Oom.fuse_right _ _ _ _ _ _ q224 q13 (Int.negSucc 98) (Int.negSucc 98) rfl
   have q342 := Oom.fuse_left _ _ _ _ _ _ q341 q178 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 q327 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 0) (Int.ofNat 120) (Int.ofNat 120) (@Eq.refl ℤ (Int.ofNat 120))
   have q347 := fun (q326 : Oom.Miss true q309 → Oom.Miss true q275 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q329 → Oom.Miss true q278 → False) (q330 : Oom.Miss false q331 → False) (q332 : Oom.Miss true q309)
     (q333 : Oom.Miss true q275) (q334 : Oom.Miss true q22) (q335 : Oom.Miss true q134) (q336 : Oom.Miss true q278) (q337 : Oom.Miss true q179) => have q339 := (fun (q338 : Oom.Miss true q329) => q326 q332 q333 q334 q335 q338 q336 :);
     have q346 := (fun (q340 : Oom.Holds true q329) => have q345 := (Oom.fuse_pos _ _ _ _ _ _ q344 rfl rfl rfl false _ q337 q340 :); (q330 q345 :) :); (Oom.pivot _ _ q339 q346 :)
   let q349 := Oom.L (Nat.clog 2 E.b)
   let q350 := Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.ofNat 40) q349 q19)
   have q361 := Oom.fuse_left _ _ _ _ _ _ q341 q276 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q362 := Oom.fuse_cancel _ _ _ _ _ _ q361 q349 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q363 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.ofNat 0) (Int.ofNat 80) (Int.ofNat 80) rfl
   have q366 := fun (q348 : Oom.Miss true q309 → Oom.Miss true q275 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q350 → Oom.Miss true q329 → False) (q351 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q349 (Oom.dot (Int.ofNat 1) q276 Oom.dotZ))) → False) (q352 : Oom.Miss true q309) (q353 : Oom.Miss true q275) (q354 : Oom.Miss true q22) (q355 : Oom.Miss true q134) (q356 : Oom.Miss true q329)
     (q357 : Oom.Miss true q278) => have q359 := (fun (q358 : Oom.Miss true q350) => q348 q352 q353 q354 q355 q358 q356 :); have q365 := (fun (q360 : Oom.Holds true q350) => have q364 := (Oom.fuse_pos _ _ _ _ _ _ q363 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q357 q360 :); (q351 q364 :) :); (Oom.pivot _ _ q359 q365 :)
   let q368 := Oom.L q7
   let q369 := Oom.dot (Int.ofNat 1) q305 q14
   let q370 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q368 q369)
   let q372 := Oom.dot (Int.ofNat 1) q368 q308
   let q373 := Oom.dot (Int.negSucc 0) Oom.dotU q372
   let q374 := Oom.dot (Int.ofNat 1) q368 (Oom.dot (Int.negSucc 0) q305 (Oom.dot (Int.negSucc 59) q13 Oom.dotZ))
   let q375 := Oom.dot (Int.ofNat 1) q368 (Oom.dot (Int.negSucc 0) q305 (Oom.dot (Int.ofNat 40) (Oom.L 1) q17))
   let q376 := Oom.dot (Int.ofNat 120) Oom.dotU q375
   let q377 := Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.ofNat 1) q368 (Oom.dot (Int.ofNat 40) q349 q308))
   let q378 := Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.ofNat 1) q368 (Oom.dot (Int.ofNat 40) q327 q308))
   have q387 := Oom.fuse_both _ _ _ _ _ _ q118 q13 (Int.negSucc 99) (Int.ofNat 1) (Int.negSucc 98) rfl
   have q388 := Oom.fuse_cancel _ _ _ _ _ _ q387 q305 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q389 := Oom.fuse_cancel _ _ _ _ _ _ q388 q368 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q392 := Oom.fuse_both _ _ _ _ _ _ q118 q13 (Int.negSucc 59) (Int.ofNat 1) (Int.negSucc 58) rfl
   have q393 := Oom.fuse_cancel _ _ _ _ _ _ q392 q305 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q394 := Oom.fuse_cancel _ _ _ _ _ _ q393 q368 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q395 := Oom.fuse_both _ _ _ _ _ _ q394 Oom.dotU (Int.ofNat 40) (Int.ofNat 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 40))
   have q397 := Oom.fuse_left _ _ _ _ _ _ q387 (Oom.L 1) (Int.ofNat 40) (Int.ofNat 40) rfl
   have q398 := Oom.fuse_cancel _ _ _ _ _ _ q397 q305 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q399 := Oom.fuse_cancel _ _ _ _ _ _ q398 q368 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q400 := Oom.fuse_both _ _ _ _ _ _ q399 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) (@Eq.refl ℤ (Int.ofNat 120))
   have q402 := Oom.fuse_left _ _ _ _ _ _ q388 q349 (Int.ofNat 40) (Int.ofNat 40) rfl
   have q403 := Oom.fuse_cancel _ _ _ _ _ _ q402 q368 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.ofNat 80) (Int.ofNat 0) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q406 := Oom.fuse_left _ _ _ _ _ _ q388 q327 (Int.ofNat 40) (Int.ofNat 40) rfl
   have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 q368 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) (@Eq.refl ℤ (Int.ofNat 120))
   have q412 := fun (q367 : Oom.Miss false q370 → False) (q371 : Oom.Miss true q309 → Oom.Miss true q373 → Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU q374) → Oom.Miss true q376 → Oom.Miss true q377 → Oom.Miss true q378 → False)
     (q379 : Oom.Miss true q309) (q380 : Oom.Miss true q275) (q381 : Oom.Miss true q22) (q382 : Oom.Miss true q134) (q383 : Oom.Miss true q350) (q384 : Oom.Miss true q329) => have q410 := (fun (q386 : Oom.Holds false q370) =>
     have q391 := (Oom.fuse_pos _ _ _ _ _ _ q390 rfl rfl rfl true _ q380 q386 :); have q396 := (Oom.fuse_pos _ _ _ _ _ _ q395 rfl rfl rfl true _ q381 q386 :); have q401 := (Oom.fuse_pos _ _ _ _ _ _ q400 rfl rfl rfl true _ q382 q386 :);
     have q405 := (Oom.fuse_pos _ _ _ _ _ _ q404 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q383 q386 :); have q409 := (Oom.fuse_pos _ _ _ _ _ _ q408 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q384 q386 :); (q371 q379 q391 q396 q401 q405 q409 :) :); (Oom.pivot _ _ (fun (q385 : Oom.Miss false q370) => q367 q385) q410 :)
   have q416 := fun (q413 : Oom.Miss false q370) (q414 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q368 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q7)) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.ins _ q368 _ q369 _ (@Oom.Order.step _ _ q13 q305 _ q14 rfl) rfl) q413) q414
   have q417 := Oom.fuse_right _ _ _ _ _ _ q112 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q418 := Oom.fuse_right _ _ _ _ _ _ q417 q305 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q368 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q421 := Oom.fuse_left _ _ _ _ _ _ q118 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q422 := Oom.fuse_right _ _ _ _ _ _ q421 q239 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q305 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q425 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q111 q130)
   have q426 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 521)
   have q427 := Oom.fuse_cancel _ _ _ _ _ _ q426 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q428 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.negSucc 0) (Int.negSucc 519) (Int.negSucc 0) rfl
   have q429 := Oom.fuse_pos _ _ _ _ _ _ q428 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q425
   have q430 := Oom.fuse_cancel _ _ _ _ _ _ q421 q239 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q432 := Oom.fuse_pos _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q429 (Oom.FM.Forward.toHolds _ _ q273)
   have q433 := Oom.fuse_pos _ _ _ _ _ _ q424 rfl rfl rfl true _ q432 (Oom.FM.Forward.toHolds _ q306 q325)
   have q434 := Oom.fuse_neg _ _ _ _ _ _ q420 rfl rfl rfl false false q433
   have q435 := Oom.FM.Forward.lift2 _ _ _ q416 (@Oom.FM.Forward.trivialImp _) q434
   let q437 := Oom.L (Nat.clog 2 q2)
   let q438 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q437 q14)
   let q440 := Oom.dot (Int.ofNat 0) Oom.dotU q374
   let q441 := Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.ofNat 40) q437 q372)
   have q451 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 40) (Int.ofNat 1)
   have q452 := Oom.fuse_both _ _ _ _ _ _ q451 q13 (Int.negSucc 99) (Int.ofNat 1) (Int.negSucc 59) rfl
   have q453 := Oom.fuse_left _ _ _ _ _ _ q452 q305 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q454 := Oom.fuse_left _ _ _ _ _ _ q453 q368 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q455 := Oom.fuse_cancel _ _ _ _ _ _ q454 q437 (Int.ofNat 40) (Int.negSucc 0) rfl
   have q456 := Oom.fuse_both _ _ _ _ _ _ q455 Oom.dotU (Int.ofNat 40) (Int.ofNat 0) (Int.ofNat 40) rfl
   have q460 := fun (q436 : Oom.Miss false q438 → False) (q439 : Oom.Miss true q309 → Oom.Miss true q373 → Oom.Miss true q440 → Oom.Miss true q441 → Oom.Miss true q376 → Oom.Miss true q377 → Oom.Miss true q378 → False)
     (q442 : Oom.Miss true q309) (q443 : Oom.Miss true q373) (q444 : Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU q374)) (q445 : Oom.Miss true q376) (q446 : Oom.Miss true q377) (q447 : Oom.Miss true q378) =>
     have q450 := (Oom.weaken true true (Int.ofNat 0) (Int.ofNat 40) q374 rfl q444 :); have q458 := (fun (q449 : Oom.Holds false q438) => have q457 := (Oom.fuse_pos _ _ _ _ _ _ q456 rfl rfl rfl true _ q444 q449 :);
     (q439 q442 q443 q450 q457 q445 q446 q447 :) :); (Oom.pivot _ _ (fun (q448 : Oom.Miss false q438) => q436 q448) q458 :)
   let q462 := max (Nat.clog 2 1) (Nat.clog 2 E.w)
   let q463 := Oom.L q462
   let q464 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q463 (Oom.dot (Int.ofNat 1) q327 Oom.dotZ))
   have q475 := Oom.fuse_left _ _ _ _ _ _ q451 q13 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q476 := Oom.fuse_left _ _ _ _ _ _ q475 q305 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q477 := Oom.fuse_right _ _ _ _ _ _ q476 q327 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q478 := Oom.fuse_left _ _ _ _ _ _ q477 q368 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q479 := Oom.fuse_cancel _ _ _ _ _ _ q478 q463 (Int.ofNat 40) (Int.negSucc 0) rfl
   have q480 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) rfl
   have q484 := fun (q461 : Oom.Miss false q464 → False) (q465 : Oom.Miss true q309 → Oom.Miss true q373 → Oom.Miss true q440 → Oom.Miss true q441 → Oom.Miss true q376 → Oom.Miss true q377 → Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU
     (Oom.dot (Int.ofNat 40) q463 q372)) → False) (q466 : Oom.Miss true q309) (q467 : Oom.Miss true q373) (q468 : Oom.Miss true q440) (q469 : Oom.Miss true q441) (q470 : Oom.Miss true q376) (q471 : Oom.Miss true q377)
     (q472 : Oom.Miss true q378) => have q482 := (fun (q474 : Oom.Holds false q464) => have q481 := (Oom.fuse_pos _ _ _ _ _ _ q480 rfl rfl rfl true _ q472 q474 :); (q465 q466 q467 q468 q469 q470 q471 q481 :) :);
     (Oom.pivot _ _ (fun (q473 : Oom.Miss false q464) => q461 q473) q482 :)
   have q485 := Oom.fuse_right _ _ _ _ _ _ q112 q327 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q486 := Oom.fuse_left _ _ _ _ _ _ q485 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q487 := Oom.fuse_cancel _ _ _ _ _ _ q486 q463 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q489 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q490 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q491 := Oom.fuse_cancel _ _ _ _ _ _ q490 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q492 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q493 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q494 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q495 := Oom.fuse_pos _ _ _ _ _ _ q494 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q496 := Oom.fuse_neg _ _ _ _ _ _ q492 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q495
   have q497 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q489)) q496
   have q498 := Oom.fuse_left _ _ _ _ _ _ q118 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q499 := Oom.fuse_cancel _ _ _ _ _ _ q498 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q500 := Oom.fuse_both _ _ _ _ _ _ q499 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q501 := Oom.fuse_cancel _ _ _ _ _ _ q118 q327 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q502 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q503 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (Nat.clog 2 E.w))
   have q504 := Oom.fuse_pos _ _ _ _ _ _ q502 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q503
   have q505 := Oom.fuse_pos _ _ _ _ _ _ q500 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q504 (Oom.FM.Forward.toHolds _ _ q497)
   have q506 := Oom.fuse_neg _ _ _ _ _ _ q488 rfl rfl rfl false false q505
   have q507 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q463 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) (Oom.Miss false q464) _ (Oom.Laws.L_max_up _ _ _
     (@Eq.refl ℕ q462)) q506 (@Oom.FM.Forward.trivialImp _)
   let q509 := Oom.dot (Int.ofNat 80) Oom.dotU q375
   let q510 := Oom.L (q462 + 1)
   let q511 := Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.ofNat 40) q510 q372)
   have q524 := Oom.fuse_right _ _ _ _ _ _ q224 q13 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q525 := Oom.fuse_right _ _ _ _ _ _ q524 q305 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q526 := Oom.fuse_right _ _ _ _ _ _ q525 q368 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q527 := Oom.fuse_left _ _ _ _ _ _ q526 q463 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q528 := Oom.fuse_cancel _ _ _ _ _ _ q527 q510 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.ofNat 1) (Int.ofNat 80) (Int.ofNat 120) rfl
   have q531 := Oom.fuse_left _ _ _ _ _ _ q524 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 40) rfl
   have q532 := Oom.fuse_right _ _ _ _ _ _ q531 q305 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q533 := Oom.fuse_right _ _ _ _ _ _ q532 q368 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q534 := Oom.fuse_cancel _ _ _ _ _ _ q533 q510 (Int.negSucc 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 0))
   have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.ofNat 1) (Int.ofNat 80) (Int.ofNat 120) rfl
   have q538 := fun (q508 : Oom.Miss true q309 → Oom.Miss true q373 → Oom.Miss true q440 → Oom.Miss true q441 → Oom.Miss true q509 → Oom.Miss true q511 → Oom.Miss true q377 → False) (q512 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.ofNat 1) q463 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q513 : Oom.Miss true q309)
     (q514 : Oom.Miss true q373) (q515 : Oom.Miss true q440) (q516 : Oom.Miss true q441) (q517 : Oom.Miss true q376) (q518 : Oom.Miss true q377) (q519 : Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.ofNat 40) q463 q372))) =>
     have q521 := (Oom.weaken true true (Int.ofNat 80) (Int.ofNat 120) q375 rfl q517 :); have q522 := (fun (q520 : Oom.Miss true q511) => q508 q513 q514 q515 q516 q521 q520 q518 :); have q537 := (fun (q523 : Oom.Holds true q511) =>
     have q530 := (Oom.fuse_pos _ _ _ _ _ _ q529 rfl rfl rfl false _ q519 q523 :); have q536 := (Oom.fuse_pos _ _ _ _ _ _ q535 rfl rfl rfl false _ q517 q523 :); (q512 q530 q536 :) :); (Oom.pivot _ _ q522 q537 :)
   let q540 := Oom.L (Nat.clog 2 q5)
   let q541 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q540 (Oom.dot (Int.ofNat 1) q510 Oom.dotZ))
   have q552 := Oom.fuse_left _ _ _ _ _ _ q476 q368 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q553 := Oom.fuse_right _ _ _ _ _ _ q552 q510 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q554 := Oom.fuse_cancel _ _ _ _ _ _ q553 q540 (Int.ofNat 40) (Int.negSucc 0) rfl
   have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.ofNat 80) (Int.ofNat 0) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q559 := fun (q539 : Oom.Miss false q541 → False) (q542 : Oom.Miss true q309 → Oom.Miss true q373 → Oom.Miss true q440 → Oom.Miss true q441 → Oom.Miss true q509 → Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot
     (Int.ofNat 40) q540 q372)) → Oom.Miss true q377 → False) (q543 : Oom.Miss true q309) (q544 : Oom.Miss true q373) (q545 : Oom.Miss true q440) (q546 : Oom.Miss true q441) (q547 : Oom.Miss true q509) (q548 : Oom.Miss true q511)
     (q549 : Oom.Miss true q377) => have q557 := (fun (q551 : Oom.Holds false q541) => have q556 := (Oom.fuse_pos _ _ _ _ _ _ q555 rfl rfl rfl true _ q548 q551 :); (q542 q543 q544 q545 q546 q547 q556 q549 :) :);
     (Oom.pivot _ _ (fun (q550 : Oom.Miss false q541) => q539 q550) q557 :)
   let q561 := max (Nat.clog 2 q5) (Nat.clog 2 E.b)
   let q562 := Oom.L q561
   let q563 := Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.ofNat 40) q562 q372)
   have q575 := Oom.fuse_left _ _ _ _ _ _ q526 q540 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q576 := Oom.fuse_cancel _ _ _ _ _ _ q575 q562 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q577 := Oom.fuse_both _ _ _ _ _ _ q576 Oom.dotU (Int.ofNat 0) (Int.ofNat 80) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q579 := Oom.fuse_left _ _ _ _ _ _ q525 q349 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q580 := Oom.fuse_right _ _ _ _ _ _ q579 q368 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q581 := Oom.fuse_cancel _ _ _ _ _ _ q580 q562 (Int.negSucc 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 0))
   have q582 := Oom.fuse_both _ _ _ _ _ _ q581 Oom.dotU (Int.ofNat 0) (Int.ofNat 80) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q585 := fun (q560 : Oom.Miss true q309 → Oom.Miss true q373 → Oom.Miss true q440 → Oom.Miss true q441 → Oom.Miss true q563 → Oom.Miss true q509 → False) (q564 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q562 (Oom.dot (Int.ofNat 1) q540 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q562 (Oom.dot (Int.ofNat 1) q349 Oom.dotZ))) → False) (q565 : Oom.Miss true q309)
     (q566 : Oom.Miss true q373) (q567 : Oom.Miss true q440) (q568 : Oom.Miss true q441) (q569 : Oom.Miss true q509) (q570 : Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.ofNat 40) q540 q372))) (q571 : Oom.Miss true q377) =>
     have q573 := (fun (q572 : Oom.Miss true q563) => q560 q565 q566 q567 q568 q572 q569 :); have q584 := (fun (q574 : Oom.Holds true q563) => have q578 := (Oom.fuse_pos _ _ _ _ _ _ q577 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q570 q574 :); have q583 := (Oom.fuse_pos _ _ _ _ _ _ q582 rfl rfl rfl false _ q571 q574 :); (q564 q578 q583 :) :); (Oom.pivot _ _ q573 q584 :)
   let q587 := Oom.L (q561 + 1)
   let q588 := Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.ofNat 40) q587 q372)
   have q599 := Oom.fuse_left _ _ _ _ _ _ q526 q562 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q600 := Oom.fuse_cancel _ _ _ _ _ _ q599 q587 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q601 := Oom.fuse_both _ _ _ _ _ _ q600 Oom.dotU (Int.ofNat 1) (Int.ofNat 40) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q605 := fun (q586 : Oom.Miss true q309 → Oom.Miss true q373 → Oom.Miss true q440 → Oom.Miss true q441 → Oom.Miss true q588 → False) (q589 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q587 (Oom.dot
     (Int.ofNat 1) q562 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q587 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q590 : Oom.Miss true q309) (q591 : Oom.Miss true q373)
     (q592 : Oom.Miss true q440) (q593 : Oom.Miss true q441) (q594 : Oom.Miss true q563) (q595 : Oom.Miss true q509) => have q597 := (fun (q596 : Oom.Miss true q588) => q586 q590 q591 q592 q593 q596 :); have q604 := (fun
     (q598 : Oom.Holds true q588) => have q602 := (Oom.fuse_pos _ _ _ _ _ _ q601 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q594 q598 :); (q589 q602 (@Oom.fuse_pos _ _ _ _ q588 q509 (@Oom.fuse_both _ _ _ _ _ q375
     (@Oom.fuse_cancel _ _ _ _ q372 q375 q533 q587 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 80))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q595 q598) :) :); (Oom.pivot _ _ q597 q604 :)
   let q607 := Nat.clog 2 q6
   let q608 := Oom.L q607
   let q609 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q608 (Oom.dot (Int.ofNat 1) q587 Oom.dotZ))
   have q618 := Oom.fuse_right _ _ _ _ _ _ q552 q587 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q619 := Oom.fuse_cancel _ _ _ _ _ _ q618 q608 (Int.ofNat 40) (Int.negSucc 0) rfl
   have q620 := Oom.fuse_both _ _ _ _ _ _ q619 Oom.dotU (Int.ofNat 40) (Int.ofNat 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 40))
   have q624 := fun (q606 : Oom.Miss false q609 → False) (q610 : Oom.Miss true q309 → Oom.Miss true q373 → Oom.Miss true q440 → Oom.Miss true q441 → Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.ofNat 40) q608 q372)) → False)
     (q611 : Oom.Miss true q309) (q612 : Oom.Miss true q373) (q613 : Oom.Miss true q440) (q614 : Oom.Miss true q441) (q615 : Oom.Miss true q588) => have q622 := (fun (q617 : Oom.Holds false q609) =>
     have q621 := (Oom.fuse_pos _ _ _ _ _ _ q620 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q615 q617 :); (q610 q611 q612 q613 q614 q621 :) :);
     (Oom.pivot _ _ (fun (q616 : Oom.Miss false q609) => q606 q616) q622 :)
   let q626 := Oom.L (Nat.clog 2 q2 + q607)
   let q627 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 40) q626 q372)
   have q637 := Oom.fuse_left _ _ _ _ _ _ q526 q437 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q638 := Oom.fuse_cancel _ _ _ _ _ _ q637 q626 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q639 := Oom.fuse_both _ _ _ _ _ _ q638 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 40))
   have q641 := Oom.fuse_left _ _ _ _ _ _ q526 q608 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q642 := Oom.fuse_cancel _ _ _ _ _ _ q641 q626 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q643 := Oom.fuse_both _ _ _ _ _ _ q642 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 40))
   have q646 := fun (q625 : Oom.Miss true q309 → Oom.Miss true q373 → Oom.Miss true q440 → Oom.Miss true q627 → False) (q628 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q626 (Oom.dot
     (Int.ofNat 1) q437 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q626 (Oom.dot (Int.ofNat 1) q608 Oom.dotZ))) → False) (q629 : Oom.Miss true q309) (q630 : Oom.Miss true q373)
     (q631 : Oom.Miss true q440) (q632 : Oom.Miss true q441) (q633 : Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.ofNat 40) q608 q372))) => have q635 := (fun (q634 : Oom.Miss true q627) => q625 q629 q630 q631 q634 :);
     have q645 := (fun (q636 : Oom.Holds true q627) => have q640 := (Oom.fuse_pos _ _ _ _ _ _ q639 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q632 q636 :); have q644 := (Oom.fuse_pos _ _ _ _ _ _ q643
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q633 q636 :); (q628 q640 q644 :) :); (Oom.pivot _ _ q635 q645 :)
   let q648 := Oom.L q8
   let q649 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q648 (Oom.dot (Int.ofNat 1) q626 Oom.dotZ))
   have q657 := Oom.fuse_right _ _ _ _ _ _ q552 q626 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q658 := Oom.fuse_cancel _ _ _ _ _ _ q657 q648 (Int.ofNat 40) (Int.negSucc 0) rfl
   have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q663 := fun (q647 : Oom.Miss false q649 → False) (q650 : Oom.Miss true q309 → Oom.Miss true q373 → Oom.Miss true q440 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 40) q648 q372)) → False)
     (q651 : Oom.Miss true q309) (q652 : Oom.Miss true q373) (q653 : Oom.Miss true q440) (q654 : Oom.Miss true q627) => have q661 := (fun (q656 : Oom.Holds false q649) => have q660 := (Oom.fuse_pos _ _ _ _ _ _ q659 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q654 q656 :); (q650 q651 q652 q653 q660 :) :); (Oom.pivot _ _ (fun (q655 : Oom.Miss false q649) => q647 q655) q661 :)
   let q665 := Oom.L q9
   let q666 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 40) q665 q372)
   have q675 := Oom.fuse_both _ _ _ _ _ _ q224 q13 (Int.ofNat 1) (Int.negSucc 99) (Int.negSucc 59) rfl
   have q676 := Oom.fuse_right _ _ _ _ _ _ q675 q305 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q677 := Oom.fuse_right _ _ _ _ _ _ q676 q368 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q678 := Oom.fuse_cancel _ _ _ _ _ _ q677 q665 (Int.negSucc 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 0))
   have q679 := Oom.fuse_both _ _ _ _ _ _ q678 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q681 := Oom.fuse_left _ _ _ _ _ _ q526 q648 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q682 := Oom.fuse_cancel _ _ _ _ _ _ q681 q665 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q683 := Oom.fuse_both _ _ _ _ _ _ q682 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q686 := fun (q664 : Oom.Miss true q309 → Oom.Miss true q666 → Oom.Miss true q373 → False) (q667 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q665 q14)) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q665 (Oom.dot (Int.ofNat 1) q648 Oom.dotZ))) → False) (q668 : Oom.Miss true q309) (q669 : Oom.Miss true q373) (q670 : Oom.Miss true q440) (q671 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.ofNat 40) q648 q372))) => have q673 := (fun (q672 : Oom.Miss true q666) => q664 q668 q672 q669 :); have q685 := (fun (q674 : Oom.Holds true q666) => have q680 := (Oom.fuse_pos _ _ _ _ _ _ q679 rfl rfl rfl false _ q670 q674 :);
     have q684 := (Oom.fuse_pos _ _ _ _ _ _ q683 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q671 q674 :); (q667 q680 q684 :) :); (Oom.pivot _ _ q673 q685 :)
   let q688 := Oom.L q10
   let q689 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q688 q372)
   have q697 := Oom.fuse_right _ _ _ _ _ _ q118 q13 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q698 := Oom.fuse_right _ _ _ _ _ _ q697 q305 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q699 := Oom.fuse_right _ _ _ _ _ _ q698 q368 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q700 := Oom.fuse_left _ _ _ _ _ _ q699 q665 (Int.ofNat 40) (Int.ofNat 40) rfl
   have q701 := Oom.fuse_cancel _ _ _ _ _ _ q700 q688 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q702 := Oom.fuse_both _ _ _ _ _ _ q701 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q706 := fun (q687 : Oom.Miss true q689 → Oom.Miss true q309 → False) (q690 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q688 (Oom.dot (Int.ofNat 40) q665 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q688 Oom.dotZ)) → False) (q691 : Oom.Miss true q309) (q692 : Oom.Miss true q666) (q693 : Oom.Miss true q373) => have q695 := (fun (q694 : Oom.Miss true q689) => q687 q694 q691 :);
     have q705 := (fun (q696 : Oom.Holds true q689) => have q703 := (Oom.fuse_pos _ _ _ _ _ _ q702 rfl rfl rfl false _ q692 q696 :); (q690 q703 (@Oom.fuse_pos _ _ _ _ q689 q373 (@Oom.fuse_both _ _ _ _ _ q372
     (@Oom.fuse_cancel _ _ _ _ q372 q372 q699 q688 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q693 q696) :) :); (Oom.pivot _ _ q695 q705 :)
   let q708 := Oom.L q11
   let q709 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q708 q308)
   have q715 := Oom.fuse_left _ _ _ _ _ _ q698 q368 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q716 := Oom.fuse_left _ _ _ _ _ _ q715 q688 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q717 := Oom.fuse_cancel _ _ _ _ _ _ q716 q708 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q718 := Oom.fuse_both _ _ _ _ _ _ q717 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q723 := fun (q707 : Oom.Miss true q709 → False) (q710 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q708 (Oom.dot (Int.ofNat 1) q688 (Oom.dot (Int.ofNat 1) q368 Oom.dotZ)))) → Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q708 Oom.dotZ)) → False) (q711 : Oom.Miss true q689) (q712 : Oom.Miss true q309) => have q721 := (fun (q714 : Oom.Holds true q709) =>
     have q719 := (Oom.fuse_pos _ _ _ _ _ _ q718 rfl rfl rfl false _ q711 q714 :); (q710 q719 (@Oom.fuse_pos _ _ _ _ q709 q309 (@Oom.fuse_both _ _ _ _ _ q308 (@Oom.fuse_cancel _ _ _ _ q308 q308 q698 q708 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q712 q714) :) :); (Oom.pivot _ _ (fun (q713 : Oom.Miss true q709) => q707 q713) q721 :)
   let q725 := Oom.L q4
   let q726 := Oom.dot (Int.negSucc 0) q725 Oom.dotZ
   let q727 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q708 q726)
   have q730 := Oom.fuse_right _ _ _ _ _ _ q112 q13 (Int.negSucc 99) (Int.ofNat 100) rfl
   have q731 := Oom.fuse_right _ _ _ _ _ _ q730 q305 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q732 := Oom.fuse_left _ _ _ _ _ _ q731 q725 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q733 := Oom.fuse_cancel _ _ _ _ _ _ q732 q708 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q734 := Oom.fuse_both _ _ _ _ _ _ q733 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q735 := Oom.fuse_cancel _ _ _ _ _ _ q118 q13 (Int.ofNat 100) (Int.negSucc 99) rfl
   have q736 := Oom.fuse_cancel _ _ _ _ _ _ q735 q305 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q737 := Oom.fuse_cancel _ _ _ _ _ _ q736 q725 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q738 := Oom.fuse_both _ _ _ _ _ _ q737 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q740 := q3 * q6
   let q741 := 1 + Nat.clog 2 (E.w + E.b)
   let q742 := q741 ^ shield 100
   let q743 := Oom.L (q740 * q742)
   let q744 := Oom.dot (Int.negSucc 0) q743 Oom.dotZ
   let q745 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q725 q744)
   have q747 := fun (q739 : Oom.Miss false q745) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q4 rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q743 q725 _ q744 rfl) q739)
   let q749 := Oom.L q742
   let q750 := Oom.L q740
   let q751 := Oom.dot (Int.negSucc 0) q750 Oom.dotZ
   let q752 := Oom.dot (Int.negSucc 0) q749 q751
   let q753 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q743 q752)
   let q755 := Oom.dot (Int.negSucc 0) Oom.dotU q751
   let q757 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q749 Oom.dotZ)
   have q759 := fun (q748 : Oom.Miss false q753) (q754 : Oom.Miss false q755) (q756 : Oom.Miss false q757) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q743 _ q752 _
     (@Oom.Order.step _ _ q750 q749 _ q751 rfl) rfl) q748) q754 q756
   have q760 := Oom.fuse_left _ _ _ _ _ _ q731 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q761 := Oom.fuse_left _ _ _ _ _ _ q760 q749 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q762 := Oom.fuse_cancel _ _ _ _ _ _ q761 q743 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q763 := Oom.fuse_both _ _ _ _ _ _ q762 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q764 := Oom.fuse_left _ _ _ _ _ _ q118 q13 (Int.ofNat 100) (Int.ofNat 100) rfl
   have q765 := Oom.fuse_left _ _ _ _ _ _ q764 q305 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q766 := Oom.fuse_left _ _ _ _ _ _ q765 q750 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q767 := Oom.fuse_cancel _ _ _ _ _ _ q766 q749 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q768 := Oom.fuse_both _ _ _ _ _ _ q767 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q769 := Oom.fuse_cancel _ _ _ _ _ _ q730 q305 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q770 := Oom.fuse_left _ _ _ _ _ _ q769 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q771 := Oom.fuse_cancel _ _ _ _ _ _ q770 q750 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q772 := Oom.fuse_both _ _ _ _ _ _ q771 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q773 := Oom.fuse_neg _ _ _ _ _ _ q772 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q17 _ q735 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo q2 _ q3 rfl 100 rfl (@Eq.refl Bool true))))
   let q774 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q750 q308)
   have q775 := Oom.fuse_pos _ _ _ _ _ _ q43 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q425
   have q776 := Oom.fuse_cancel _ _ _ _ _ _ q697 (Oom.L q3) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q777 := Oom.fuse_both _ _ _ _ _ _ q776 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q778 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q3) _ (@Eq.refl ℕ 100) (@Eq.refl Bool true)
   have q779 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) q17)) q778
   have q780 := Oom.fuse_pos _ _ _ _ _ _ q777 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q775 q779
   have q781 := Oom.FM.Forward.constImp (Oom.Miss false q774) _ q780
   have q782 := Oom.fuse_right _ _ _ _ _ _ q118 q239 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q783 := Oom.fuse_cancel _ _ _ _ _ _ q782 q305 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q784 := Oom.fuse_both _ _ _ _ _ _ q783 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q785 := Oom.fuse_cancel _ _ _ _ _ _ q118 q239 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q786 := Oom.fuse_both _ _ _ _ _ _ q785 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q787 := Oom.fuse_pos _ _ _ _ _ _ q786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q273)
   have q788 := Oom.fuse_pos _ _ _ _ _ _ q784 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q787 (Oom.FM.Forward.toHolds _ q306 q325)
   have q789 := Oom.FM.Forward.constImp (Oom.Miss false q774) _ q788
   let q790 := Oom.dot (Int.negSucc 0) q305 Oom.dotZ
   have q791 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q750 (Oom.dot (Int.negSucc 0) (Oom.L q3) q790)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L q3) Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q790)) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q740)) q773 q781 q789
   have q792 := Oom.fuse_cancel _ _ _ _ _ _ q736 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q793 := Oom.fuse_both _ _ _ _ _ _ q792 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q794 := Oom.fuse_pos _ _ _ _ _ _ q793 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q791)
   have q795 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q742) _ (shield_eq 100) (@Eq.refl Bool true)
   have q796 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 100)
   let q797 := Oom.L q741
   have q798 := Oom.fuse_left _ _ _ _ _ _ q796 q797 (Int.negSucc 99) (Int.negSucc 0) rfl
   have q799 := Oom.fuse_cancel _ _ _ _ _ _ q798 q749 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q800 := Oom.fuse_both _ _ _ _ _ _ q799 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q801 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q741))
   have q802 := Oom.fuse_cancel _ _ _ _ _ _ q266 q797 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q803 := Oom.fuse_both _ _ _ _ _ _ q802 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q804 := Oom.fuse_neg _ _ _ _ _ _ q803 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q271
   have q805 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q797 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q801 q804
   have q806 := Oom.fuse_cancel _ _ _ _ _ _ q118 q797 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q807 := Oom.fuse_both _ _ _ _ _ _ q806 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q808 := Oom.fuse_pos _ _ _ _ _ _ q807 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q805)
   have q809 := Oom.fuse_neg _ _ _ _ _ _ q800 rfl rfl rfl false false q808
   let q810 := Oom.dot (Int.negSucc 99) q797 Oom.dotZ
   let q811 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q749 q810)
   have q812 := Oom.FM.Forward.lift1 (Oom.Miss false q811) _ q795 q809
   have q813 := Oom.fuse_pos _ _ _ _ _ _ q768 rfl rfl rfl true _ q794 (Oom.FM.Forward.toHolds _ _ q812)
   have q814 := Oom.fuse_neg _ _ _ _ _ _ q763 rfl rfl rfl false false q813
   have q815 := Oom.fuse_pos _ _ _ _ _ _ q259 rfl rfl rfl false _ q775 (Oom.FM.Forward.toHolds _ _ q273)
   have q816 := Oom.fuse_pos _ _ _ _ _ _ q320 rfl rfl rfl false _ q815 (Oom.FM.Forward.toHolds _ q306 q325)
   have q817 := Oom.fuse_cancel _ _ _ _ _ _ q698 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q818 := Oom.fuse_both _ _ _ _ _ _ q817 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q819 := Oom.fuse_pos _ _ _ _ _ _ q818 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q816 (Oom.FM.Forward.toHolds _ _ q791)
   let q820 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q743 q308)
   have q821 := Oom.FM.Forward.constImp (Oom.Miss false q820) _ q819
   have q822 := Oom.fuse_cancel _ _ _ _ _ _ q118 q749 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q823 := Oom.fuse_both _ _ _ _ _ _ q822 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q824 := Oom.fuse_pos _ _ _ _ _ _ q823 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q812)
   have q825 := Oom.FM.Forward.constImp (Oom.Miss false q820) _ q824
   have q826 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q759 q814 q821 q825)
   have q827 := Oom.fuse_cancel _ _ _ _ _ _ q736 q743 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q828 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q829 := Oom.fuse_pos _ _ _ _ _ _ q828 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q826
   have q830 := Oom.fuse_left _ _ _ _ _ _ q731 q743 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q831 := Oom.fuse_cancel _ _ _ _ _ _ q830 q725 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q832 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q833 := Oom.fuse_neg _ _ _ _ _ _ q832 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q829
   have q834 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q747 q833)
   have q835 := Oom.fuse_pos _ _ _ _ _ _ q738 rfl rfl rfl true _ Oom.miss_zero q834
   have q836 := Oom.fuse_neg _ _ _ _ _ _ q734 rfl rfl rfl true true q835
   have q840 := fun (q837 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q708 (Oom.dot (Int.ofNat 1) q688 (Oom.dot (Int.ofNat 1) q368 Oom.dotZ))))) (q838 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q708 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q11)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q708 _ _ _ (@Oom.Order.step _ _ q368 q688 _ _ rfl) rfl) q837) q838
   have q842 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q10) _ (@Eq.refl ℕ 40) (@Eq.refl Bool true)
   have q845 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 q2 + q607))
   have q847 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q561 + 1)))
   have q850 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q462 + 1)))
   let q856 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q305 (Oom.dot (Int.negSucc 0) q276 Oom.dotZ))
   let q858 := Oom.dot (Int.negSucc 1) q305 q188
   let q859 := Oom.dot (Int.ofNat 398) Oom.dotU q858
   have q873 := Oom.fuse_right _ _ _ _ _ _ q257 q276 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q874 := Oom.fuse_cancel _ _ _ _ _ _ q873 q305 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q875 := Oom.fuse_both _ _ _ _ _ _ q874 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q877 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
   have q878 := Oom.fuse_left _ _ _ _ _ _ q877 q13 (Int.negSucc 694) (Int.negSucc 694) rfl
   have q879 := Oom.fuse_right _ _ _ _ _ _ q878 q276 (Int.negSucc 0) (Int.negSucc 1) rfl
   have q880 := Oom.fuse_cancel _ _ _ _ _ _ q879 q305 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q881 := Oom.fuse_both _ _ _ _ _ _ q880 Oom.dotU (Int.ofNat 398) (Int.ofNat 0) (Int.ofNat 398) rfl
   have q886 := fun (q855 : Oom.Miss false q856 → False)
     (q857 : Oom.Miss false q309 → Oom.Miss true q177 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q179 → Oom.Miss true q181 → Oom.Miss true q859 → Oom.Miss true q183 → Oom.Miss true q184 → Oom.Miss true q185 → Oom.Miss true q186 → False)
     (q860 : Oom.Miss false q280) (q861 : Oom.Miss true q177) (q862 : Oom.Miss true q22) (q863 : Oom.Miss true q134) (q864 : Oom.Miss true q179) (q865 : Oom.Miss true q181) (q866 : Oom.Miss true (Oom.dot (Int.ofNat 398) Oom.dotU q281))
     (q867 : Oom.Miss true q183) (q868 : Oom.Miss true q184) (q869 : Oom.Miss true q185) (q870 : Oom.Miss true q186) => have q884 := (fun (q872 : Oom.Holds false q856) => have q876 := (Oom.fuse_pos _ _ _ _ _ _ q875 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q860 q872 :); have q882 := (Oom.fuse_pos _ _ _ _ _ _ q881 rfl rfl rfl true _ q866 q872 :); (q857 q876 q861 q862 q863 q864 q865 q882 q867 q868 q869 q870 :) :);
     (Oom.pivot _ _ (fun (q871 : Oom.Miss false q856) => q855 q871) q884 :)
   have q887 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q6))
   have q903 := Oom.fuse_left _ _ _ _ _ _ q451 q13 (Int.negSucc 98) (Int.negSucc 98) rfl
   have q904 := Oom.fuse_right _ _ _ _ _ _ q903 q178 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q905 := Oom.fuse_cancel _ _ _ _ _ _ q904 q327 (Int.ofNat 40) (Int.negSucc 0) rfl
   have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) (@Eq.refl ℤ (Int.ofNat 120))
   have q908 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 80) (Int.ofNat 1)
   have q909 := Oom.fuse_left _ _ _ _ _ _ q908 q13 (Int.negSucc 692) (Int.negSucc 692) rfl
   have q910 := Oom.fuse_right _ _ _ _ _ _ q909 q178 (Int.ofNat 1) (Int.ofNat 80) rfl
   have q911 := Oom.fuse_cancel _ _ _ _ _ _ q910 q327 (Int.ofNat 80) (Int.negSucc 0) rfl
   have q912 := Oom.fuse_both _ _ _ _ _ _ q911 Oom.dotU (Int.ofNat 640) (Int.ofNat 0) (Int.ofNat 640) rfl
   have q917 := fun (q888 : Oom.Miss false q331 → False)
     (q889 : Oom.Miss false q309 → Oom.Miss true q177 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q329 → Oom.Miss true q181 → Oom.Miss true q859 → Oom.Miss true q183 → Oom.Miss true q184 → Oom.Miss true q185 → Oom.Miss true
     (Oom.dot (Int.ofNat 640) Oom.dotU (Oom.dot (Int.ofNat 80) q327 q29)) → False) (q890 : Oom.Miss false q309) (q891 : Oom.Miss true q177) (q892 : Oom.Miss true q22) (q893 : Oom.Miss true q134) (q894 : Oom.Miss true q179)
     (q895 : Oom.Miss true q181) (q896 : Oom.Miss true q859) (q897 : Oom.Miss true q183) (q898 : Oom.Miss true q184) (q899 : Oom.Miss true q185) (q900 : Oom.Miss true q186) => have q915 := (fun (q902 : Oom.Holds false q331) =>
     have q907 := (Oom.fuse_pos _ _ _ _ _ _ q906 rfl rfl rfl true _ q894 q902 :); have q913 := (Oom.fuse_pos _ _ _ _ _ _ q912 rfl rfl rfl true _ q900 q902 :); (q889 q890 q891 q892 q893 q907 q895 q896 q897 q898 q899 q913 :) :);
     (Oom.pivot _ _ (fun (q901 : Oom.Miss false q331) => q888 q901) q915 :)
   let q920 := Oom.dot (Int.negSucc 99) q349 Oom.dotZ
   let q921 := Oom.dot (Int.negSucc 0) Oom.dotU q920
   have q938 := Oom.fuse_nil (Int.ofNat 40) (Int.ofNat 100) (Int.ofNat 20)
   have q939 := Oom.fuse_right _ _ _ _ _ _ q938 q13 (Int.negSucc 98) (Int.negSucc 494) rfl
   have q940 := Oom.fuse_cancel _ _ _ _ _ _ q939 q349 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q941 := Oom.fuse_both _ _ _ _ _ _ q940 Oom.dotU (Int.negSucc 0) (Int.ofNat 80) (Int.ofNat 398) rfl
   have q943 := Oom.fuse_both _ _ _ _ _ _ q938 q13 (Int.negSucc 99) (Int.negSucc 98) (Int.negSucc 694) rfl
   have q944 := Oom.fuse_left _ _ _ _ _ _ q943 q305 (Int.negSucc 0) (Int.negSucc 1) rfl
   have q945 := Oom.fuse_cancel _ _ _ _ _ _ q944 q349 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q946 := Oom.fuse_both _ _ _ _ _ _ q945 Oom.dotU (Int.negSucc 0) (Int.ofNat 80) (Int.ofNat 398) rfl
   have q948 := Oom.fuse_both _ _ _ _ _ _ q938 q13 (Int.negSucc 98) (Int.negSucc 98) (Int.negSucc 692) rfl
   have q949 := Oom.fuse_cancel _ _ _ _ _ _ q948 q349 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q950 := Oom.fuse_both _ _ _ _ _ _ q949 Oom.dotU (Int.negSucc 0) (Int.ofNat 80) (Int.ofNat 398) rfl
   have q952 := Oom.fuse_both _ _ _ _ _ _ q938 q13 (Int.negSucc 58) (Int.negSucc 98) (Int.negSucc 612) rfl
   have q953 := Oom.fuse_cancel _ _ _ _ _ _ q952 q349 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q954 := Oom.fuse_both _ _ _ _ _ _ q953 Oom.dotU (Int.ofNat 40) (Int.ofNat 80) (Int.ofNat 480) rfl
   have q956 := Oom.fuse_left _ _ _ _ _ _ q948 (Oom.L 1) (Int.ofNat 40) (Int.ofNat 80) rfl
   have q957 := Oom.fuse_cancel _ _ _ _ _ _ q956 q349 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q958 := Oom.fuse_both _ _ _ _ _ _ q957 Oom.dotU (Int.ofNat 120) (Int.ofNat 80) (Int.ofNat 640) rfl
   have q960 := Oom.fuse_nil (Int.ofNat 40) (Int.ofNat 60) (Int.ofNat 100)
   have q961 := Oom.fuse_both _ _ _ _ _ _ q960 q13 (Int.negSucc 98) (Int.negSucc 98) (Int.negSucc 98) rfl
   have q962 := Oom.fuse_cancel _ _ _ _ _ _ q961 q349 (Int.negSucc 59) (Int.ofNat 40) rfl
   have q963 := Oom.fuse_both _ _ _ _ _ _ q962 Oom.dotU (Int.ofNat 80) (Int.ofNat 80) (Int.ofNat 80) rfl
   have q965 := Oom.fuse_left _ _ _ _ _ _ q948 q327 (Int.ofNat 40) (Int.ofNat 80) rfl
   have q966 := Oom.fuse_cancel _ _ _ _ _ _ q965 q349 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q967 := Oom.fuse_both _ _ _ _ _ _ q966 Oom.dotU (Int.ofNat 120) (Int.ofNat 80) (Int.ofNat 640) (@Eq.refl ℤ (Int.ofNat 12800))
   have q970 := fun (q918 : Oom.Miss true q309 → Oom.Miss true q275 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q350 → Oom.Miss true q329 → False) (q919 : Oom.Miss false q309 → Oom.Miss false q921 → Oom.Miss true (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) q349 q308)) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) q349 q19)) → Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot
     (Int.negSucc 99) q349 q21)) → Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 99) q349 q133)) → Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 59) q349 q19)) → Oom.Miss true (Oom.dot
     (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 99) q349 q328)) → False) (q922 : Oom.Miss false q309) (q923 : Oom.Miss true q177) (q924 : Oom.Miss true q22) (q925 : Oom.Miss true q134) (q926 : Oom.Miss true q329)
     (q927 : Oom.Miss true q181) (q928 : Oom.Miss true q859) (q929 : Oom.Miss true q183) (q930 : Oom.Miss true q184) (q931 : Oom.Miss true q185) (q932 : Oom.Miss true (Oom.dot (Int.ofNat 640) Oom.dotU (Oom.dot (Int.ofNat 80) q327 q29))) =>
     have q934 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q308 rfl q922 :); have q935 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 80) q19 rfl q923 :); have q936 := (fun (q933 : Oom.Miss true q350) =>
     q918 q934 q935 q924 q925 q933 q926 :); have q969 := (fun (q937 : Oom.Holds true q350) => have q942 := (Oom.fuse_pos _ _ _ _ _ _ q941 rfl rfl rfl false _ q927 q937 :);
     have q947 := (Oom.fuse_pos _ _ _ _ _ _ q946 rfl rfl rfl true _ q928 q937 :); have q951 := (Oom.fuse_pos _ _ _ _ _ _ q950 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q929 q937 :);
     have q955 := (Oom.fuse_pos _ _ _ _ _ _ q954 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q930 q937 :); have q959 := (Oom.fuse_pos _ _ _ _ _ _ q958 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q931 q937 :); have q964 := (Oom.fuse_pos _ _ _ _ _ _ q963 rfl rfl rfl true _ q923 q937 :); have q968 := (Oom.fuse_pos _ _ _ _ _ _ q967 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q932 q937 :); (q919 q922 q942 q947 q951 q955 q959 q964 q968 :) :); (Oom.pivot _ _ q936 q969 :)
   let q973 := Oom.dot (Int.ofNat 1) q305 (Oom.dot (Int.ofNat 41) q13 Oom.dotZ)
   let q974 := Oom.dot (Int.ofNat 1) q305 (Oom.dot (Int.ofNat 40) (Oom.L 1) q14)
   let q975 := Oom.dot (Int.ofNat 40) q327 q369
   have q987 := Oom.fuse_left _ _ _ _ _ _ q698 q349 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q988 := Oom.fuse_cancel _ _ _ _ _ _ q987 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q989 := Oom.fuse_both _ _ _ _ _ _ q988 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q991 := Oom.fuse_both _ _ _ _ _ _ q118 q13 (Int.ofNat 1) (Int.negSucc 99) (Int.negSucc 98) rfl
   have q992 := Oom.fuse_cancel _ _ _ _ _ _ q991 q305 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q993 := Oom.fuse_left _ _ _ _ _ _ q992 q349 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q994 := Oom.fuse_cancel _ _ _ _ _ _ q993 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q995 := Oom.fuse_both _ _ _ _ _ _ q994 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q997 := Oom.fuse_both _ _ _ _ _ _ q118 q13 (Int.ofNat 41) (Int.negSucc 99) (Int.negSucc 58) rfl
   have q998 := Oom.fuse_cancel _ _ _ _ _ _ q997 q305 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q999 := Oom.fuse_left _ _ _ _ _ _ q998 q349 (Int.negSucc 99) (Int.negSucc 99) (@Eq.refl ℤ (Int.negSucc 99))
   have q1000 := Oom.fuse_cancel _ _ _ _ _ _ q999 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1001 := Oom.fuse_both _ _ _ _ _ _ q1000 Oom.dotU (Int.ofNat 40) (Int.ofNat 0) (Int.ofNat 40) rfl
   have q1003 := Oom.fuse_left _ _ _ _ _ _ q991 (Oom.L 1) (Int.ofNat 40) (Int.ofNat 40) rfl
   have q1004 := Oom.fuse_cancel _ _ _ _ _ _ q1003 q305 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1005 := Oom.fuse_left _ _ _ _ _ _ q1004 q349 (Int.negSucc 99) (Int.negSucc 99) (@Eq.refl ℤ (Int.negSucc 99))
   have q1006 := Oom.fuse_cancel _ _ _ _ _ _ q1005 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1007 := Oom.fuse_both _ _ _ _ _ _ q1006 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) rfl
   have q1009 := Oom.fuse_left _ _ _ _ _ _ q992 q349 (Int.negSucc 59) (Int.negSucc 59) rfl
   have q1010 := Oom.fuse_cancel _ _ _ _ _ _ q1009 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1011 := Oom.fuse_both _ _ _ _ _ _ q1010 Oom.dotU (Int.ofNat 80) (Int.ofNat 0) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q1013 := Oom.fuse_left _ _ _ _ _ _ q992 q327 (Int.ofNat 40) (Int.ofNat 40) rfl
   have q1014 := Oom.fuse_left _ _ _ _ _ _ q1013 q349 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q1015 := Oom.fuse_cancel _ _ _ _ _ _ q1014 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1016 := Oom.fuse_both _ _ _ _ _ _ q1015 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) (@Eq.refl ℤ (Int.ofNat 120))
   have q1020 := fun (q971 : Oom.Miss false q774 → False) (q972 : Oom.Miss false q755 → Oom.Miss false q921 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q750 q920)) → Oom.Miss true (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.negSucc 99) q349 q369))) → Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.negSucc 99) q349 q973))) → Oom.Miss true
     (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.negSucc 99) q349 q974))) → Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot
     (Int.negSucc 59) q349 q369))) → Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.negSucc 99) q349 q975))) → False) (q976 : Oom.Miss false q309) (q977 : Oom.Miss false q921)
     (q978 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) q349 q308))) (q979 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) q349 q19))) (q980 : Oom.Miss true (Oom.dot
     (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 99) q349 q21))) (q981 : Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 99) q349 q133))) (q982 : Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot
     (Int.negSucc 59) q349 q19))) (q983 : Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 99) q349 q328))) => have q1018 := (fun (q985 : Oom.Holds false q774) =>
     have q986 := (Oom.fuse_pos _ _ _ _ _ _ q818 rfl rfl rfl false _ q976 q985 :); have q990 := (Oom.fuse_pos _ _ _ _ _ _ q989 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q978 q985 :);
     have q996 := (Oom.fuse_pos _ _ _ _ _ _ q995 rfl rfl rfl true _ q979 q985 :); have q1002 := (Oom.fuse_pos _ _ _ _ _ _ q1001 rfl rfl rfl true _ q980 q985 :); have q1008 := (Oom.fuse_pos _ _ _ _ _ _ q1007 rfl rfl rfl true _ q981 q985 :);
     have q1012 := (Oom.fuse_pos _ _ _ _ _ _ q1011 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q982 q985 :); have q1017 := (Oom.fuse_pos _ _ _ _ _ _ q1016 rfl rfl rfl true _ q983 q985 :);
     (q972 q986 q977 q990 q996 q1002 q1008 q1012 q1017 :) :); (Oom.pivot _ _ (fun (q984 : Oom.Miss false q774) => q971 q984) q1018 :)
   let q1022 := Oom.L (Nat.clog 2 (E.w + E.b))
   let q1023 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1022 (Oom.dot (Int.negSucc 0) q349 Oom.dotZ))
   let q1025 := Oom.dot (Int.negSucc 0) q750 q369
   let q1026 := Oom.dot (Int.negSucc 0) q750 q973
   let q1027 := Oom.dot (Int.negSucc 0) q750 q974
   let q1028 := Oom.dot (Int.ofNat 40) q349 q369
   let q1029 := Oom.dot (Int.negSucc 0) q750 q1028
   let q1030 := Oom.dot (Int.negSucc 0) q750 q975
   have q1042 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1)
   have q1043 := Oom.fuse_right _ _ _ _ _ _ q1042 q349 (Int.negSucc 0) (Int.negSucc 99) rfl
   have q1044 := Oom.fuse_cancel _ _ _ _ _ _ q1043 q1022 (Int.negSucc 99) (Int.ofNat 1) rfl
   have q1045 := Oom.fuse_both _ _ _ _ _ _ q1044 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1047 := Oom.fuse_left _ _ _ _ _ _ q1043 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q1047 q1022 (Int.negSucc 99) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1049 := Oom.fuse_both _ _ _ _ _ _ q1048 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1051 := Oom.fuse_left _ _ _ _ _ _ q1042 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1052 := Oom.fuse_left _ _ _ _ _ _ q1051 q305 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1053 := Oom.fuse_right _ _ _ _ _ _ q1052 q349 (Int.negSucc 0) (Int.negSucc 99) rfl
   have q1054 := Oom.fuse_left _ _ _ _ _ _ q1053 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1055 := Oom.fuse_cancel _ _ _ _ _ _ q1054 q1022 (Int.negSucc 99) (Int.ofNat 1) rfl
   have q1056 := Oom.fuse_both _ _ _ _ _ _ q1055 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1058 := Oom.fuse_left _ _ _ _ _ _ q1042 q13 (Int.ofNat 41) (Int.ofNat 41) rfl
   have q1059 := Oom.fuse_left _ _ _ _ _ _ q1058 q305 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1060 := Oom.fuse_right _ _ _ _ _ _ q1059 q349 (Int.negSucc 0) (Int.negSucc 99) (@Eq.refl ℤ (Int.negSucc 99))
   have q1061 := Oom.fuse_left _ _ _ _ _ _ q1060 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q1061 q1022 (Int.negSucc 99) (Int.ofNat 1) rfl
   have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.ofNat 40) (Int.ofNat 0) (Int.ofNat 40) rfl
   have q1065 := Oom.fuse_left _ _ _ _ _ _ q1051 (Oom.L 1) (Int.ofNat 40) (Int.ofNat 40) rfl
   have q1066 := Oom.fuse_left _ _ _ _ _ _ q1065 q305 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1067 := Oom.fuse_right _ _ _ _ _ _ q1066 q349 (Int.negSucc 0) (Int.negSucc 99) (@Eq.refl ℤ (Int.negSucc 99))
   have q1068 := Oom.fuse_left _ _ _ _ _ _ q1067 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1069 := Oom.fuse_cancel _ _ _ _ _ _ q1068 q1022 (Int.negSucc 99) (Int.ofNat 1) rfl
   have q1070 := Oom.fuse_both _ _ _ _ _ _ q1069 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) rfl
   have q1072 := Oom.fuse_both _ _ _ _ _ _ q1052 q349 (Int.ofNat 40) (Int.negSucc 0) (Int.negSucc 59) rfl
   have q1073 := Oom.fuse_left _ _ _ _ _ _ q1072 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1074 := Oom.fuse_cancel _ _ _ _ _ _ q1073 q1022 (Int.negSucc 99) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1075 := Oom.fuse_both _ _ _ _ _ _ q1074 Oom.dotU (Int.ofNat 80) (Int.ofNat 0) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q1077 := Oom.fuse_left _ _ _ _ _ _ q1052 q327 (Int.ofNat 40) (Int.ofNat 40) rfl
   have q1078 := Oom.fuse_right _ _ _ _ _ _ q1077 q349 (Int.negSucc 0) (Int.negSucc 99) rfl
   have q1079 := Oom.fuse_left _ _ _ _ _ _ q1078 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1080 := Oom.fuse_cancel _ _ _ _ _ _ q1079 q1022 (Int.negSucc 99) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1081 := Oom.fuse_both _ _ _ _ _ _ q1080 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) rfl
   have q1085 := fun (q1021 : Oom.Miss false q1023 → False) (q1024 : Oom.Miss false q755 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 99) q1022 q751)) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 q1025)) → Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 q1026)) → Oom.Miss true
     (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 q1027)) → Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 q1029)) → Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot
     (Int.negSucc 99) q1022 q1030)) → False) (q1031 : Oom.Miss false q755) (q1032 : Oom.Miss false q921) (q1033 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q750 q920))) (q1034 : Oom.Miss true (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.negSucc 99) q349 q369)))) (q1035 : Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.negSucc 99) q349 q973))))
     (q1036 : Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.negSucc 99) q349 q974)))) (q1037 : Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot
     (Int.negSucc 59) q349 q369)))) (q1038 : Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.negSucc 99) q349 q975)))) => have q1040 := (fun (q1039 : Oom.Miss false q1023) => q1021 q1039 :);
     have q1084 := (fun (q1041 : Oom.Holds false q1023) => have q1046 := (Oom.fuse_pos _ _ _ _ _ _ q1045 rfl rfl rfl false _ q1032 q1041 :); have q1050 := (Oom.fuse_pos _ _ _ _ _ _ q1049 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1033 q1041 :); have q1057 := (Oom.fuse_pos _ _ _ _ _ _ q1056 rfl rfl rfl true _ q1034 q1041 :); have q1064 := (Oom.fuse_pos _ _ _ _ _ _ q1063 rfl rfl rfl true _ q1035 q1041 :);
     have q1071 := (Oom.fuse_pos _ _ _ _ _ _ q1070 rfl rfl rfl true _ q1036 q1041 :); have q1076 := (Oom.fuse_pos _ _ _ _ _ _ q1075 rfl rfl rfl true _ q1037 q1041 :);
     have q1082 := (Oom.fuse_pos _ _ _ _ _ _ q1081 rfl rfl rfl true _ q1038 q1041 :); (q1024 q1031 q1046 q1050 q1057 q1064 q1071 q1076 q1082 :) :); (Oom.pivot _ _ q1040 q1084 :)
   have q1088 := fun (q1086 : Oom.Miss false q1023) => Oom.Laws.L_leRow _ _ (Oom.C.addR E.w E.b) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q349 q1022 _ _ rfl) q1086)
   let q1090 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q797 (Oom.dot (Int.negSucc 0) q1022 Oom.dotZ))
   have q1103 := Oom.fuse_right _ _ _ _ _ _ q1042 q1022 (Int.negSucc 0) (Int.negSucc 99) rfl
   have q1104 := Oom.fuse_cancel _ _ _ _ _ _ q1103 q797 (Int.negSucc 99) (Int.ofNat 1) rfl
   have q1105 := Oom.fuse_both _ _ _ _ _ _ q1104 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1107 := Oom.fuse_left _ _ _ _ _ _ q1042 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1108 := Oom.fuse_right _ _ _ _ _ _ q1107 q1022 (Int.negSucc 0) (Int.negSucc 99) rfl
   have q1109 := Oom.fuse_cancel _ _ _ _ _ _ q1108 q797 (Int.negSucc 99) (Int.ofNat 1) rfl
   have q1110 := Oom.fuse_both _ _ _ _ _ _ q1109 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1112 := Oom.fuse_left _ _ _ _ _ _ q1052 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1113 := Oom.fuse_right _ _ _ _ _ _ q1112 q1022 (Int.negSucc 0) (Int.negSucc 99) rfl
   have q1114 := Oom.fuse_cancel _ _ _ _ _ _ q1113 q797 (Int.negSucc 99) (Int.ofNat 1) rfl
   have q1115 := Oom.fuse_both _ _ _ _ _ _ q1114 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1117 := Oom.fuse_left _ _ _ _ _ _ q1059 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1118 := Oom.fuse_right _ _ _ _ _ _ q1117 q1022 (Int.negSucc 0) (Int.negSucc 99) rfl
   have q1119 := Oom.fuse_cancel _ _ _ _ _ _ q1118 q797 (Int.negSucc 99) (Int.ofNat 1) rfl
   have q1120 := Oom.fuse_both _ _ _ _ _ _ q1119 Oom.dotU (Int.ofNat 40) (Int.ofNat 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 40))
   have q1122 := Oom.fuse_left _ _ _ _ _ _ q1066 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1123 := Oom.fuse_right _ _ _ _ _ _ q1122 q1022 (Int.negSucc 0) (Int.negSucc 99) rfl
   have q1124 := Oom.fuse_cancel _ _ _ _ _ _ q1123 q797 (Int.negSucc 99) (Int.ofNat 1) rfl
   have q1125 := Oom.fuse_both _ _ _ _ _ _ q1124 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) (@Eq.refl ℤ (Int.ofNat 120))
   have q1127 := Oom.fuse_left _ _ _ _ _ _ q1052 q349 (Int.ofNat 40) (Int.ofNat 40) rfl
   have q1128 := Oom.fuse_left _ _ _ _ _ _ q1127 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1129 := Oom.fuse_right _ _ _ _ _ _ q1128 q1022 (Int.negSucc 0) (Int.negSucc 99) rfl
   have q1130 := Oom.fuse_cancel _ _ _ _ _ _ q1129 q797 (Int.negSucc 99) (Int.ofNat 1) rfl
   have q1131 := Oom.fuse_both _ _ _ _ _ _ q1130 Oom.dotU (Int.ofNat 80) (Int.ofNat 0) (Int.ofNat 80) rfl
   have q1133 := Oom.fuse_left _ _ _ _ _ _ q1077 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1134 := Oom.fuse_right _ _ _ _ _ _ q1133 q1022 (Int.negSucc 0) (Int.negSucc 99) rfl
   have q1135 := Oom.fuse_cancel _ _ _ _ _ _ q1134 q797 (Int.negSucc 99) (Int.ofNat 1) rfl
   have q1136 := Oom.fuse_both _ _ _ _ _ _ q1135 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) (@Eq.refl ℤ (Int.ofNat 120))
   have q1140 := fun (q1089 : Oom.Miss false q1090 → False) (q1091 : Oom.Miss false q755 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q810) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 99) q797 q751)) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) q797 q1025)) → Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 99) q797 q1026)) → Oom.Miss true (Oom.dot
     (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 99) q797 q1027)) → Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 99) q797 q1029)) → Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot
     (Int.negSucc 99) q797 q1030)) → False) (q1092 : Oom.Miss false q755) (q1093 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 Oom.dotZ))) (q1094 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 99) q1022 q751))) (q1095 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 q1025))) (q1096 : Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 q1026)))
     (q1097 : Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 q1027))) (q1098 : Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 q1029))) (q1099 : Oom.Miss true (Oom.dot
     (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 q1030))) => have q1101 := (fun (q1100 : Oom.Miss false q1090) => q1089 q1100 :); have q1139 := (fun (q1102 : Oom.Holds false q1090) =>
     have q1106 := (Oom.fuse_pos _ _ _ _ _ _ q1105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1093 q1102 :); have q1111 := (Oom.fuse_pos _ _ _ _ _ _ q1110 rfl rfl rfl true _ q1094 q1102 :);
     have q1116 := (Oom.fuse_pos _ _ _ _ _ _ q1115 rfl rfl rfl true _ q1095 q1102 :); have q1121 := (Oom.fuse_pos _ _ _ _ _ _ q1120 rfl rfl rfl true _ q1096 q1102 :);
     have q1126 := (Oom.fuse_pos _ _ _ _ _ _ q1125 rfl rfl rfl true _ q1097 q1102 :); have q1132 := (Oom.fuse_pos _ _ _ _ _ _ q1131 rfl rfl rfl true _ q1098 q1102 :);
     have q1137 := (Oom.fuse_pos _ _ _ _ _ _ q1136 rfl rfl rfl true _ q1099 q1102 :); (q1091 q1092 q1106 q1111 q1116 q1121 q1126 q1132 q1137 :) :); (Oom.pivot _ _ q1101 q1139 :)
   have q1141 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q741))
   have q1154 := Oom.fuse_right _ _ _ _ _ _ q118 q797 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q1155 := Oom.fuse_cancel _ _ _ _ _ _ q1154 q749 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1156 := Oom.fuse_both _ _ _ _ _ _ q1155 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1158 := Oom.fuse_left _ _ _ _ _ _ q118 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1159 := Oom.fuse_right _ _ _ _ _ _ q1158 q797 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q1160 := Oom.fuse_cancel _ _ _ _ _ _ q1159 q749 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1161 := Oom.fuse_both _ _ _ _ _ _ q1160 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1163 := Oom.fuse_left _ _ _ _ _ _ q118 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1164 := Oom.fuse_left _ _ _ _ _ _ q1163 q305 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1165 := Oom.fuse_left _ _ _ _ _ _ q1164 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1166 := Oom.fuse_right _ _ _ _ _ _ q1165 q797 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q1167 := Oom.fuse_cancel _ _ _ _ _ _ q1166 q749 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1168 := Oom.fuse_both _ _ _ _ _ _ q1167 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1170 := Oom.fuse_left _ _ _ _ _ _ q118 q13 (Int.ofNat 41) (Int.ofNat 41) rfl
   have q1171 := Oom.fuse_left _ _ _ _ _ _ q1170 q305 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1172 := Oom.fuse_left _ _ _ _ _ _ q1171 q750 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1173 := Oom.fuse_right _ _ _ _ _ _ q1172 q797 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q1174 := Oom.fuse_cancel _ _ _ _ _ _ q1173 q749 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1175 := Oom.fuse_both _ _ _ _ _ _ q1174 Oom.dotU (Int.ofNat 40) (Int.ofNat 0) (Int.ofNat 40) rfl
   have q1177 := Oom.fuse_left _ _ _ _ _ _ q1163 (Oom.L 1) (Int.ofNat 40) (Int.ofNat 40) rfl
   have q1178 := Oom.fuse_left _ _ _ _ _ _ q1177 q305 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1179 := Oom.fuse_left _ _ _ _ _ _ q1178 q750 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1180 := Oom.fuse_right _ _ _ _ _ _ q1179 q797 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q1181 := Oom.fuse_cancel _ _ _ _ _ _ q1180 q749 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1182 := Oom.fuse_both _ _ _ _ _ _ q1181 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) rfl
   have q1184 := Oom.fuse_left _ _ _ _ _ _ q1164 q349 (Int.ofNat 40) (Int.ofNat 40) rfl
   have q1185 := Oom.fuse_left _ _ _ _ _ _ q1184 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1186 := Oom.fuse_right _ _ _ _ _ _ q1185 q797 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q1187 := Oom.fuse_cancel _ _ _ _ _ _ q1186 q749 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1188 := Oom.fuse_both _ _ _ _ _ _ q1187 Oom.dotU (Int.ofNat 80) (Int.ofNat 0) (Int.ofNat 80) rfl
   have q1190 := Oom.fuse_left _ _ _ _ _ _ q1164 q327 (Int.ofNat 40) (Int.ofNat 40) rfl
   have q1191 := Oom.fuse_left _ _ _ _ _ _ q1190 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1192 := Oom.fuse_right _ _ _ _ _ _ q1191 q797 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q1193 := Oom.fuse_cancel _ _ _ _ _ _ q1192 q749 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1194 := Oom.fuse_both _ _ _ _ _ _ q1193 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) rfl
   have q1199 := fun (q1142 : Oom.Miss false q811 → False) (q1143 : Oom.Miss false q755 → Oom.Miss false q757 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q752) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q749 q1025)) → Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 0) q749 q1026)) → Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q749 q1027)) → Oom.Miss true (Oom.dot
     (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 0) q749 q1029)) → Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q749 q1030)) → False) (q1144 : Oom.Miss false q755) (q1145 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q810)) (q1146 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) q797 q751))) (q1147 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) q797 q1025)))
     (q1148 : Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 99) q797 q1026))) (q1149 : Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 99) q797 q1027))) (q1150 : Oom.Miss true (Oom.dot
     (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 99) q797 q1029))) (q1151 : Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 99) q797 q1030))) => have q1197 := (fun (q1153 : Oom.Holds false q811) =>
     have q1157 := (Oom.fuse_pos _ _ _ _ _ _ q1156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1145 q1153 :); have q1162 := (Oom.fuse_pos _ _ _ _ _ _ q1161 rfl rfl rfl true _ q1146 q1153 :);
     have q1169 := (Oom.fuse_pos _ _ _ _ _ _ q1168 rfl rfl rfl true _ q1147 q1153 :); have q1176 := (Oom.fuse_pos _ _ _ _ _ _ q1175 rfl rfl rfl true _ q1148 q1153 :);
     have q1183 := (Oom.fuse_pos _ _ _ _ _ _ q1182 rfl rfl rfl true _ q1149 q1153 :); have q1189 := (Oom.fuse_pos _ _ _ _ _ _ q1188 rfl rfl rfl true _ q1150 q1153 :);
     have q1195 := (Oom.fuse_pos _ _ _ _ _ _ q1194 rfl rfl rfl true _ q1151 q1153 :); (q1143 q1144 q1157 q1162 q1169 q1176 q1183 q1189 q1195 :) :); (Oom.pivot _ _ (fun (q1152 : Oom.Miss false q811) => q1142 q1152) q1197 :)
   have q1213 := Oom.fuse_right _ _ _ _ _ _ q118 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1214 := Oom.fuse_right _ _ _ _ _ _ q1213 q749 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1215 := Oom.fuse_cancel _ _ _ _ _ _ q1214 q743 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1216 := Oom.fuse_both _ _ _ _ _ _ q1215 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1218 := Oom.fuse_right _ _ _ _ _ _ q1164 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1219 := Oom.fuse_right _ _ _ _ _ _ q1218 q749 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1220 := Oom.fuse_cancel _ _ _ _ _ _ q1219 q743 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1221 := Oom.fuse_both _ _ _ _ _ _ q1220 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1223 := Oom.fuse_right _ _ _ _ _ _ q1171 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1224 := Oom.fuse_right _ _ _ _ _ _ q1223 q749 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1225 := Oom.fuse_cancel _ _ _ _ _ _ q1224 q743 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1226 := Oom.fuse_both _ _ _ _ _ _ q1225 Oom.dotU (Int.ofNat 40) (Int.ofNat 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 40))
   have q1228 := Oom.fuse_right _ _ _ _ _ _ q1178 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1229 := Oom.fuse_right _ _ _ _ _ _ q1228 q749 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1230 := Oom.fuse_cancel _ _ _ _ _ _ q1229 q743 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1231 := Oom.fuse_both _ _ _ _ _ _ q1230 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) (@Eq.refl ℤ (Int.ofNat 120))
   have q1233 := Oom.fuse_right _ _ _ _ _ _ q1184 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1234 := Oom.fuse_right _ _ _ _ _ _ q1233 q749 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1235 := Oom.fuse_cancel _ _ _ _ _ _ q1234 q743 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1236 := Oom.fuse_both _ _ _ _ _ _ q1235 Oom.dotU (Int.ofNat 80) (Int.ofNat 0) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q1238 := Oom.fuse_right _ _ _ _ _ _ q1190 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1239 := Oom.fuse_right _ _ _ _ _ _ q1238 q749 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1240 := Oom.fuse_cancel _ _ _ _ _ _ q1239 q743 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1241 := Oom.fuse_both _ _ _ _ _ _ q1240 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) (@Eq.refl ℤ (Int.ofNat 120))
   have q1244 := fun (q1200 : Oom.Miss false q753 → Oom.Miss false q755 → Oom.Miss false q757 → False) (q1201 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q744) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q743 q369)) → Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 0) q743 q973)) → Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q743 q974)) → Oom.Miss true (Oom.dot
     (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 0) q743 q1028)) → Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q743 q975)) → False) (q1202 : Oom.Miss false q755) (q1203 : Oom.Miss false q757)
     (q1204 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q752)) (q1205 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q749 q1025))) (q1206 : Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot
     (Int.negSucc 0) q749 q1026))) (q1207 : Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q749 q1027))) (q1208 : Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 0) q749 q1029)))
     (q1209 : Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q749 q1030))) => have q1211 := (fun (q1210 : Oom.Miss false q753) => q1200 q1210 q1202 q1203 :); have q1243 := (fun (q1212 : Oom.Holds false q753) =>
     have q1217 := (Oom.fuse_pos _ _ _ _ _ _ q1216 rfl rfl rfl true _ q1204 q1212 :); have q1222 := (Oom.fuse_pos _ _ _ _ _ _ q1221 rfl rfl rfl true _ q1205 q1212 :);
     have q1227 := (Oom.fuse_pos _ _ _ _ _ _ q1226 rfl rfl rfl true _ q1206 q1212 :); have q1232 := (Oom.fuse_pos _ _ _ _ _ _ q1231 rfl rfl rfl true _ q1207 q1212 :);
     have q1237 := (Oom.fuse_pos _ _ _ _ _ _ q1236 rfl rfl rfl true _ q1208 q1212 :); have q1242 := (Oom.fuse_pos _ _ _ _ _ _ q1241 rfl rfl rfl true _ q1209 q1212 :); (q1201 q1217 q1222 q1227 q1232 q1237 q1242 :) :);
     (Oom.pivot _ _ q1211 q1243 :)
   let q1247 := Oom.dot (Int.negSucc 0) Oom.dotU q726
   have q1256 := Oom.fuse_right _ _ _ _ _ _ q118 q743 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1257 := Oom.fuse_cancel _ _ _ _ _ _ q1256 q725 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1258 := Oom.fuse_both _ _ _ _ _ _ q1257 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1260 := Oom.fuse_right _ _ _ _ _ _ q1164 q743 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1261 := Oom.fuse_cancel _ _ _ _ _ _ q1260 q725 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1262 := Oom.fuse_both _ _ _ _ _ _ q1261 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1264 := Oom.fuse_right _ _ _ _ _ _ q1171 q743 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1265 := Oom.fuse_cancel _ _ _ _ _ _ q1264 q725 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1266 := Oom.fuse_both _ _ _ _ _ _ q1265 Oom.dotU (Int.ofNat 40) (Int.ofNat 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 40))
   have q1268 := Oom.fuse_right _ _ _ _ _ _ q1178 q743 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1269 := Oom.fuse_cancel _ _ _ _ _ _ q1268 q725 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1270 := Oom.fuse_both _ _ _ _ _ _ q1269 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) (@Eq.refl ℤ (Int.ofNat 120))
   have q1272 := Oom.fuse_right _ _ _ _ _ _ q1184 q743 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1273 := Oom.fuse_cancel _ _ _ _ _ _ q1272 q725 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1274 := Oom.fuse_both _ _ _ _ _ _ q1273 Oom.dotU (Int.ofNat 80) (Int.ofNat 0) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q1276 := Oom.fuse_right _ _ _ _ _ _ q1190 q743 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1277 := Oom.fuse_cancel _ _ _ _ _ _ q1276 q725 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1278 := Oom.fuse_both _ _ _ _ _ _ q1277 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) (@Eq.refl ℤ (Int.ofNat 120))
   have q1282 := fun (q1245 : Oom.Miss false q745 → False) (q1246 : Oom.Miss true q1247 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q725 q369)) → Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot
     (Int.negSucc 0) q725 q973)) → Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q725 q974)) → Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 0) q725 q1028)) → Oom.Miss true (Oom.dot
     (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q725 q975)) → False) (q1248 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU q744)) (q1249 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q743 q369)))
     (q1250 : Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 0) q743 q973))) (q1251 : Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q743 q974))) (q1252 : Oom.Miss true (Oom.dot
     (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 0) q743 q1028))) (q1253 : Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q743 q975))) => have q1280 := (fun (q1255 : Oom.Holds false q745) =>
     have q1259 := (Oom.fuse_pos _ _ _ _ _ _ q1258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1248 q1255 :); have q1263 := (Oom.fuse_pos _ _ _ _ _ _ q1262 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1249 q1255 :); have q1267 := (Oom.fuse_pos _ _ _ _ _ _ q1266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1250 q1255 :); have q1271 := (Oom.fuse_pos _ _ _ _ _ _ q1270
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1251 q1255 :); have q1275 := (Oom.fuse_pos _ _ _ _ _ _ q1274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1252 q1255 :);
     have q1279 := (Oom.fuse_pos _ _ _ _ _ _ q1278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1253 q1255 :); (q1246 q1259 q1263 q1267 q1271 q1275 q1279 :) :);
     (Oom.pivot _ _ (fun (q1254 : Oom.Miss false q745) => q1245 q1254) q1280 :)
   let q1285 := Oom.dot (Int.ofNat 1) q368 q726
   let q1286 := Oom.dot (Int.negSucc 0) Oom.dotU q1285
   let q1287 := Oom.dot (Int.ofNat 1) q368 (Oom.dot (Int.negSucc 0) q725 (Oom.dot (Int.ofNat 40) q13 Oom.dotZ))
   let q1288 := Oom.dot (Int.ofNat 1) q368 (Oom.dot (Int.negSucc 0) q725 (Oom.dot (Int.ofNat 40) (Oom.L 1) Oom.dotZ))
   let q1289 := Oom.dot (Int.ofNat 120) Oom.dotU q1288
   let q1290 := Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.ofNat 1) q368 (Oom.dot (Int.negSucc 0) q725 (Oom.dot (Int.ofNat 40) q349 Oom.dotZ)))
   let q1291 := Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.ofNat 1) q368 (Oom.dot (Int.negSucc 0) q725 (Oom.dot (Int.ofNat 40) q327 Oom.dotZ)))
   have q1300 := Oom.fuse_right _ _ _ _ _ _ q118 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1301 := Oom.fuse_right _ _ _ _ _ _ q1300 q305 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1302 := Oom.fuse_left _ _ _ _ _ _ q1301 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1303 := Oom.fuse_cancel _ _ _ _ _ _ q1302 q368 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1304 := Oom.fuse_both _ _ _ _ _ _ q1303 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1306 := Oom.fuse_both _ _ _ _ _ _ q118 q13 (Int.ofNat 40) (Int.ofNat 1) (Int.ofNat 41) rfl
   have q1307 := Oom.fuse_right _ _ _ _ _ _ q1306 q305 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1308 := Oom.fuse_left _ _ _ _ _ _ q1307 q725 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1309 := Oom.fuse_cancel _ _ _ _ _ _ q1308 q368 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1310 := Oom.fuse_both _ _ _ _ _ _ q1309 Oom.dotU (Int.ofNat 40) (Int.ofNat 0) (Int.ofNat 40) rfl
   have q1312 := Oom.fuse_left _ _ _ _ _ _ q1300 (Oom.L 1) (Int.ofNat 40) (Int.ofNat 40) rfl
   have q1313 := Oom.fuse_right _ _ _ _ _ _ q1312 q305 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1314 := Oom.fuse_left _ _ _ _ _ _ q1313 q725 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1315 := Oom.fuse_cancel _ _ _ _ _ _ q1314 q368 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1316 := Oom.fuse_both _ _ _ _ _ _ q1315 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) rfl
   have q1318 := Oom.fuse_left _ _ _ _ _ _ q1301 q349 (Int.ofNat 40) (Int.ofNat 40) rfl
   have q1319 := Oom.fuse_left _ _ _ _ _ _ q1318 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1320 := Oom.fuse_cancel _ _ _ _ _ _ q1319 q368 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1321 := Oom.fuse_both _ _ _ _ _ _ q1320 Oom.dotU (Int.ofNat 80) (Int.ofNat 0) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q1323 := Oom.fuse_left _ _ _ _ _ _ q1301 q327 (Int.ofNat 40) (Int.ofNat 40) rfl
   have q1324 := Oom.fuse_left _ _ _ _ _ _ q1323 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1325 := Oom.fuse_cancel _ _ _ _ _ _ q1324 q368 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1326 := Oom.fuse_both _ _ _ _ _ _ q1325 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) (@Eq.refl ℤ (Int.ofNat 120))
   have q1330 := fun (q1283 : Oom.Miss false q370 → False) (q1284 : Oom.Miss true q1247 → Oom.Miss true q1286 → Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU q1287) → Oom.Miss true q1289 → Oom.Miss true q1290 → Oom.Miss true q1291 → False)
     (q1292 : Oom.Miss true q1247) (q1293 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q725 q369))) (q1294 : Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 0) q725 q973)))
     (q1295 : Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q725 q974))) (q1296 : Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 0) q725 q1028))) (q1297 : Oom.Miss true (Oom.dot
     (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q725 q975))) => have q1328 := (fun (q1299 : Oom.Holds false q370) => have q1305 := (Oom.fuse_pos _ _ _ _ _ _ q1304 rfl rfl rfl true _ q1293 q1299 :);
     have q1311 := (Oom.fuse_pos _ _ _ _ _ _ q1310 rfl rfl rfl true _ q1294 q1299 :); have q1317 := (Oom.fuse_pos _ _ _ _ _ _ q1316 rfl rfl rfl true _ q1295 q1299 :);
     have q1322 := (Oom.fuse_pos _ _ _ _ _ _ q1321 rfl rfl rfl true _ q1296 q1299 :); have q1327 := (Oom.fuse_pos _ _ _ _ _ _ q1326 rfl rfl rfl true _ q1297 q1299 :); (q1284 q1292 q1305 q1311 q1317 q1322 q1327 :) :);
     (Oom.pivot _ _ (fun (q1298 : Oom.Miss false q370) => q1283 q1298) q1328 :)
   let q1333 := Oom.dot (Int.ofNat 0) Oom.dotU q1287
   let q1334 := Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.ofNat 40) q437 q1285)
   have q1344 := Oom.fuse_right _ _ _ _ _ _ q451 q13 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q1345 := Oom.fuse_left _ _ _ _ _ _ q1344 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1346 := Oom.fuse_left _ _ _ _ _ _ q1345 q368 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1347 := Oom.fuse_cancel _ _ _ _ _ _ q1346 q437 (Int.ofNat 40) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1348 := Oom.fuse_both _ _ _ _ _ _ q1347 Oom.dotU (Int.ofNat 40) (Int.ofNat 0) (Int.ofNat 40) rfl
   have q1352 := fun (q1331 : Oom.Miss false q438 → False) (q1332 : Oom.Miss true q1247 → Oom.Miss true q1286 → Oom.Miss true q1333 → Oom.Miss true q1334 → Oom.Miss true q1289 → Oom.Miss true q1290 → Oom.Miss true q1291 → False)
     (q1335 : Oom.Miss true q1247) (q1336 : Oom.Miss true q1286) (q1337 : Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU q1287)) (q1338 : Oom.Miss true q1289) (q1339 : Oom.Miss true q1290) (q1340 : Oom.Miss true q1291) =>
     have q1343 := (Oom.weaken true true (Int.ofNat 0) (Int.ofNat 40) q1287 rfl q1337 :); have q1350 := (fun (q1342 : Oom.Holds false q438) => have q1349 := (Oom.fuse_pos _ _ _ _ _ _ q1348 rfl rfl rfl true _ q1337 q1342 :);
     (q1332 q1335 q1336 q1343 q1349 q1338 q1339 q1340 :) :); (Oom.pivot _ _ (fun (q1341 : Oom.Miss false q438) => q1331 q1341) q1350 :)
   have q1364 := Oom.fuse_right _ _ _ _ _ _ q451 q327 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q1365 := Oom.fuse_left _ _ _ _ _ _ q1364 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1366 := Oom.fuse_left _ _ _ _ _ _ q1365 q368 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1367 := Oom.fuse_cancel _ _ _ _ _ _ q1366 q463 (Int.ofNat 40) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1368 := Oom.fuse_both _ _ _ _ _ _ q1367 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) rfl
   have q1372 := fun (q1353 : Oom.Miss false q464 → False) (q1354 : Oom.Miss true q1247 → Oom.Miss true q1286 → Oom.Miss true q1333 → Oom.Miss true q1334 → Oom.Miss true q1289 → Oom.Miss true q1290 → Oom.Miss true (Oom.dot
     (Int.ofNat 120) Oom.dotU (Oom.dot (Int.ofNat 40) q463 q1285)) → False) (q1355 : Oom.Miss true q1247) (q1356 : Oom.Miss true q1286) (q1357 : Oom.Miss true q1333) (q1358 : Oom.Miss true q1334) (q1359 : Oom.Miss true q1289)
     (q1360 : Oom.Miss true q1290) (q1361 : Oom.Miss true q1291) => have q1370 := (fun (q1363 : Oom.Holds false q464) => have q1369 := (Oom.fuse_pos _ _ _ _ _ _ q1368 rfl rfl rfl true _ q1361 q1363 :);
     (q1354 q1355 q1356 q1357 q1358 q1359 q1360 q1369 :) :); (Oom.pivot _ _ (fun (q1362 : Oom.Miss false q464) => q1353 q1362) q1370 :)
   let q1374 := Oom.dot (Int.ofNat 80) Oom.dotU q1288
   let q1375 := Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.ofNat 40) q510 q1285)
   have q1388 := Oom.fuse_right _ _ _ _ _ _ q224 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1389 := Oom.fuse_right _ _ _ _ _ _ q1388 q368 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1390 := Oom.fuse_left _ _ _ _ _ _ q1389 q463 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q1391 := Oom.fuse_cancel _ _ _ _ _ _ q1390 q510 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q1392 := Oom.fuse_both _ _ _ _ _ _ q1391 Oom.dotU (Int.ofNat 1) (Int.ofNat 80) (Int.ofNat 120) rfl
   have q1394 := Oom.fuse_left _ _ _ _ _ _ q224 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 40) rfl
   have q1395 := Oom.fuse_right _ _ _ _ _ _ q1394 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1396 := Oom.fuse_right _ _ _ _ _ _ q1395 q368 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1397 := Oom.fuse_cancel _ _ _ _ _ _ q1396 q510 (Int.negSucc 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 0))
   have q1398 := Oom.fuse_both _ _ _ _ _ _ q1397 Oom.dotU (Int.ofNat 1) (Int.ofNat 80) (Int.ofNat 120) rfl
   have q1401 := fun (q1373 : Oom.Miss true q1247 → Oom.Miss true q1286 → Oom.Miss true q1333 → Oom.Miss true q1334 → Oom.Miss true q1374 → Oom.Miss true q1375 → Oom.Miss true q1290 → False) (q1376 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.ofNat 1) q463 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
     (q1377 : Oom.Miss true q1247) (q1378 : Oom.Miss true q1286) (q1379 : Oom.Miss true q1333) (q1380 : Oom.Miss true q1334) (q1381 : Oom.Miss true q1289) (q1382 : Oom.Miss true q1290) (q1383 : Oom.Miss true (Oom.dot
     (Int.ofNat 120) Oom.dotU (Oom.dot (Int.ofNat 40) q463 q1285))) => have q1385 := (Oom.weaken true true (Int.ofNat 80) (Int.ofNat 120) q1288 rfl q1381 :); have q1386 := (fun (q1384 : Oom.Miss true q1375) =>
     q1373 q1377 q1378 q1379 q1380 q1385 q1384 q1382 :); have q1400 := (fun (q1387 : Oom.Holds true q1375) => have q1393 := (Oom.fuse_pos _ _ _ _ _ _ q1392 rfl rfl rfl false _ q1383 q1387 :);
     have q1399 := (Oom.fuse_pos _ _ _ _ _ _ q1398 rfl rfl rfl false _ q1381 q1387 :); (q1376 q1393 q1399 :) :); (Oom.pivot _ _ q1386 q1400 :)
   have q1413 := Oom.fuse_left _ _ _ _ _ _ q451 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1414 := Oom.fuse_left _ _ _ _ _ _ q1413 q368 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1415 := Oom.fuse_right _ _ _ _ _ _ q1414 q510 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q1416 := Oom.fuse_cancel _ _ _ _ _ _ q1415 q540 (Int.ofNat 40) (Int.negSucc 0) rfl
   have q1417 := Oom.fuse_both _ _ _ _ _ _ q1416 Oom.dotU (Int.ofNat 80) (Int.ofNat 0) (Int.ofNat 80) rfl
   have q1421 := fun (q1402 : Oom.Miss false q541 → False) (q1403 : Oom.Miss true q1247 → Oom.Miss true q1286 → Oom.Miss true q1333 → Oom.Miss true q1334 → Oom.Miss true q1374 → Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot
     (Int.ofNat 40) q540 q1285)) → Oom.Miss true q1290 → False) (q1404 : Oom.Miss true q1247) (q1405 : Oom.Miss true q1286) (q1406 : Oom.Miss true q1333) (q1407 : Oom.Miss true q1334) (q1408 : Oom.Miss true q1374)
     (q1409 : Oom.Miss true q1375) (q1410 : Oom.Miss true q1290) => have q1419 := (fun (q1412 : Oom.Holds false q541) => have q1418 := (Oom.fuse_pos _ _ _ _ _ _ q1417 rfl rfl rfl true _ q1409 q1412 :);
     (q1403 q1404 q1405 q1406 q1407 q1408 q1418 q1410 :) :); (Oom.pivot _ _ (fun (q1411 : Oom.Miss false q541) => q1402 q1411) q1419 :)
   let q1423 := Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.ofNat 40) q562 q1285)
   have q1435 := Oom.fuse_left _ _ _ _ _ _ q1389 q540 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q1436 := Oom.fuse_cancel _ _ _ _ _ _ q1435 q562 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q1437 := Oom.fuse_both _ _ _ _ _ _ q1436 Oom.dotU (Int.ofNat 0) (Int.ofNat 80) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q1439 := Oom.fuse_left _ _ _ _ _ _ q224 q349 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q1440 := Oom.fuse_right _ _ _ _ _ _ q1439 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1441 := Oom.fuse_right _ _ _ _ _ _ q1440 q368 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1442 := Oom.fuse_cancel _ _ _ _ _ _ q1441 q562 (Int.negSucc 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 0))
   have q1443 := Oom.fuse_both _ _ _ _ _ _ q1442 Oom.dotU (Int.ofNat 0) (Int.ofNat 80) (Int.ofNat 80) rfl
   have q1446 := fun (q1422 : Oom.Miss true q1247 → Oom.Miss true q1286 → Oom.Miss true q1333 → Oom.Miss true q1334 → Oom.Miss true q1423 → Oom.Miss true q1374 → False) (q1424 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q562 (Oom.dot (Int.ofNat 1) q540 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q562 (Oom.dot (Int.ofNat 1) q349 Oom.dotZ))) → False) (q1425 : Oom.Miss true q1247)
     (q1426 : Oom.Miss true q1286) (q1427 : Oom.Miss true q1333) (q1428 : Oom.Miss true q1334) (q1429 : Oom.Miss true q1374) (q1430 : Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.ofNat 40) q540 q1285)))
     (q1431 : Oom.Miss true q1290) => have q1433 := (fun (q1432 : Oom.Miss true q1423) => q1422 q1425 q1426 q1427 q1428 q1432 q1429 :); have q1445 := (fun (q1434 : Oom.Holds true q1423) => have q1438 := (Oom.fuse_pos _ _ _ _ _ _ q1437
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1430 q1434 :); have q1444 := (Oom.fuse_pos _ _ _ _ _ _ q1443 rfl rfl rfl false _ q1431 q1434 :); (q1424 q1438 q1444 :) :); (Oom.pivot _ _ q1433 q1445 :)
   let q1448 := Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.ofNat 40) q587 q1285)
   have q1459 := Oom.fuse_left _ _ _ _ _ _ q1389 q562 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q1460 := Oom.fuse_cancel _ _ _ _ _ _ q1459 q587 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q1461 := Oom.fuse_both _ _ _ _ _ _ q1460 Oom.dotU (Int.ofNat 1) (Int.ofNat 40) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q1465 := fun (q1447 : Oom.Miss true q1247 → Oom.Miss true q1286 → Oom.Miss true q1333 → Oom.Miss true q1334 → Oom.Miss true q1448 → False) (q1449 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q587
     (Oom.dot (Int.ofNat 1) q562 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q587 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q1450 : Oom.Miss true q1247) (q1451 : Oom.Miss true q1286)
     (q1452 : Oom.Miss true q1333) (q1453 : Oom.Miss true q1334) (q1454 : Oom.Miss true q1423) (q1455 : Oom.Miss true q1374) => have q1457 := (fun (q1456 : Oom.Miss true q1448) => q1447 q1450 q1451 q1452 q1453 q1456 :); have q1464 := (fun
     (q1458 : Oom.Holds true q1448) => have q1462 := (Oom.fuse_pos _ _ _ _ _ _ q1461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1454 q1458 :); (q1449 q1462 (@Oom.fuse_pos _ _ _ _ q1448 q1374
     (@Oom.fuse_both _ _ _ _ _ q1288 (@Oom.fuse_cancel _ _ _ _ q1285 q1288 q1396 q587 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 80))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q1455 q1458) :) :); (Oom.pivot _ _ q1457 q1464 :)
   have q1475 := Oom.fuse_right _ _ _ _ _ _ q1414 q587 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q1476 := Oom.fuse_cancel _ _ _ _ _ _ q1475 q608 (Int.ofNat 40) (Int.negSucc 0) rfl
   have q1477 := Oom.fuse_both _ _ _ _ _ _ q1476 Oom.dotU (Int.ofNat 40) (Int.ofNat 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 40))
   have q1481 := fun (q1466 : Oom.Miss false q609 → False) (q1467 : Oom.Miss true q1247 → Oom.Miss true q1286 → Oom.Miss true q1333 → Oom.Miss true q1334 → Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot
     (Int.ofNat 40) q608 q1285)) → False) (q1468 : Oom.Miss true q1247) (q1469 : Oom.Miss true q1286) (q1470 : Oom.Miss true q1333) (q1471 : Oom.Miss true q1334) (q1472 : Oom.Miss true q1448) => have q1479 := (fun
     (q1474 : Oom.Holds false q609) => have q1478 := (Oom.fuse_pos _ _ _ _ _ _ q1477 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1472 q1474 :); (q1467 q1468 q1469 q1470 q1471 q1478 :) :);
     (Oom.pivot _ _ (fun (q1473 : Oom.Miss false q609) => q1466 q1473) q1479 :)
   let q1483 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 40) q626 q1285)
   have q1493 := Oom.fuse_left _ _ _ _ _ _ q1389 q437 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q1494 := Oom.fuse_cancel _ _ _ _ _ _ q1493 q626 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q1495 := Oom.fuse_both _ _ _ _ _ _ q1494 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 40))
   have q1497 := Oom.fuse_left _ _ _ _ _ _ q1389 q608 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q1498 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q626 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q1499 := Oom.fuse_both _ _ _ _ _ _ q1498 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 40))
   have q1502 := fun (q1482 : Oom.Miss true q1247 → Oom.Miss true q1286 → Oom.Miss true q1333 → Oom.Miss true q1483 → False) (q1484 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q626 (Oom.dot
     (Int.ofNat 1) q437 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q626 (Oom.dot (Int.ofNat 1) q608 Oom.dotZ))) → False) (q1485 : Oom.Miss true q1247) (q1486 : Oom.Miss true q1286)
     (q1487 : Oom.Miss true q1333) (q1488 : Oom.Miss true q1334) (q1489 : Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.ofNat 40) q608 q1285))) => have q1491 := (fun (q1490 : Oom.Miss true q1483) =>
     q1482 q1485 q1486 q1487 q1490 :); have q1501 := (fun (q1492 : Oom.Holds true q1483) => have q1496 := (Oom.fuse_pos _ _ _ _ _ _ q1495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1488 q1492 :);
     have q1500 := (Oom.fuse_pos _ _ _ _ _ _ q1499 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1489 q1492 :); (q1484 q1496 q1500 :) :); (Oom.pivot _ _ q1491 q1501 :)
   have q1511 := Oom.fuse_right _ _ _ _ _ _ q1414 q626 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q1512 := Oom.fuse_cancel _ _ _ _ _ _ q1511 q648 (Int.ofNat 40) (Int.negSucc 0) rfl
   have q1513 := Oom.fuse_both _ _ _ _ _ _ q1512 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1517 := fun (q1503 : Oom.Miss false q649 → False) (q1504 : Oom.Miss true q1247 → Oom.Miss true q1286 → Oom.Miss true q1333 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 40) q648 q1285)) → False)
     (q1505 : Oom.Miss true q1247) (q1506 : Oom.Miss true q1286) (q1507 : Oom.Miss true q1333) (q1508 : Oom.Miss true q1483) => have q1515 := (fun (q1510 : Oom.Holds false q649) => have q1514 := (Oom.fuse_pos _ _ _ _ _ _ q1513
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1508 q1510 :); (q1504 q1505 q1506 q1507 q1514 :) :); (Oom.pivot _ _ (fun (q1509 : Oom.Miss false q649) => q1503 q1509) q1515 :)
   let q1519 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 40) q665 q1285)
   have q1528 := Oom.fuse_left _ _ _ _ _ _ q224 q13 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q1529 := Oom.fuse_right _ _ _ _ _ _ q1528 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1530 := Oom.fuse_right _ _ _ _ _ _ q1529 q368 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1531 := Oom.fuse_cancel _ _ _ _ _ _ q1530 q665 (Int.negSucc 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 0))
   have q1532 := Oom.fuse_both _ _ _ _ _ _ q1531 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1534 := Oom.fuse_left _ _ _ _ _ _ q1389 q648 (Int.ofNat 1) (Int.ofNat 40) rfl
   have q1535 := Oom.fuse_cancel _ _ _ _ _ _ q1534 q665 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q1536 := Oom.fuse_both _ _ _ _ _ _ q1535 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1539 := fun (q1518 : Oom.Miss true q1247 → Oom.Miss true q1519 → Oom.Miss true q1286 → False) (q1520 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q665 q14)) → Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q665 (Oom.dot (Int.ofNat 1) q648 Oom.dotZ))) → False) (q1521 : Oom.Miss true q1247) (q1522 : Oom.Miss true q1286) (q1523 : Oom.Miss true q1333) (q1524 : Oom.Miss true (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 40) q648 q1285))) => have q1526 := (fun (q1525 : Oom.Miss true q1519) => q1518 q1521 q1525 q1522 :); have q1538 := (fun (q1527 : Oom.Holds true q1519) =>
     have q1533 := (Oom.fuse_pos _ _ _ _ _ _ q1532 rfl rfl rfl false _ q1523 q1527 :); have q1537 := (Oom.fuse_pos _ _ _ _ _ _ q1536 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1524 q1527 :);
     (q1520 q1533 q1537 :) :); (Oom.pivot _ _ q1526 q1538 :)
   let q1541 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q688 q1285)
   have q1549 := Oom.fuse_right _ _ _ _ _ _ q118 q725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1550 := Oom.fuse_right _ _ _ _ _ _ q1549 q368 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1551 := Oom.fuse_left _ _ _ _ _ _ q1550 q665 (Int.ofNat 40) (Int.ofNat 40) rfl
   have q1552 := Oom.fuse_cancel _ _ _ _ _ _ q1551 q688 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1553 := Oom.fuse_both _ _ _ _ _ _ q1552 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1557 := fun (q1540 : Oom.Miss true q1541 → Oom.Miss true q1247 → False) (q1542 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q688 (Oom.dot (Int.ofNat 40) q665 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q688 Oom.dotZ)) → False) (q1543 : Oom.Miss true q1247) (q1544 : Oom.Miss true q1519) (q1545 : Oom.Miss true q1286) => have q1547 := (fun (q1546 : Oom.Miss true q1541) =>
     q1540 q1546 q1543 :); have q1556 := (fun (q1548 : Oom.Holds true q1541) => have q1554 := (Oom.fuse_pos _ _ _ _ _ _ q1553 rfl rfl rfl false _ q1544 q1548 :); (q1542 q1554 (@Oom.fuse_pos _ _ _ _ q1541 q1286
     (@Oom.fuse_both _ _ _ _ _ q1285 (@Oom.fuse_cancel _ _ _ _ q1285 q1285 q1550 q688 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q1545 q1548) :) :); (Oom.pivot _ _ q1547 q1556 :)
   have q1564 := Oom.fuse_left _ _ _ _ _ _ q1549 q368 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1565 := Oom.fuse_left _ _ _ _ _ _ q1564 q688 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1566 := Oom.fuse_cancel _ _ _ _ _ _ q1565 q708 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1567 := Oom.fuse_both _ _ _ _ _ _ q1566 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1572 := fun (q1558 : Oom.Miss true q727 → False) (q1559 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q708 (Oom.dot (Int.ofNat 1) q688 (Oom.dot (Int.ofNat 1) q368 Oom.dotZ)))) → Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q708 Oom.dotZ)) → False) (q1560 : Oom.Miss true q1541) (q1561 : Oom.Miss true q1247) => have q1570 := (fun (q1563 : Oom.Holds true q727) =>
     have q1568 := (Oom.fuse_pos _ _ _ _ _ _ q1567 rfl rfl rfl false _ q1560 q1563 :); (q1559 q1568 (@Oom.fuse_pos _ _ _ _ q727 q1247 (@Oom.fuse_both _ _ _ _ _ q726 (@Oom.fuse_cancel _ _ _ _ q726 q726 q1549 q708 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1561 q1563) :) :); (Oom.pivot _ _ (fun (q1562 : Oom.Miss true q727) => q1558 q1562) q1570 :)
   let q1588 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q239 (Oom.dot (Int.negSucc 0) q178 Oom.dotZ))
   let q1590 := Oom.dot (Int.ofNat 598) Oom.dotU (Oom.dot (Int.negSucc 1) q239 q188)
   have q1613 := Oom.fuse_right _ _ _ _ _ _ q257 q178 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1614 := Oom.fuse_cancel _ _ _ _ _ _ q1613 q239 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1615 := Oom.fuse_both _ _ _ _ _ _ q1614 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1617 := Oom.fuse_right _ _ _ _ _ _ q878 q178 (Int.negSucc 0) (Int.negSucc 1) rfl
   have q1618 := Oom.fuse_cancel _ _ _ _ _ _ q1617 q239 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q1619 := Oom.fuse_both _ _ _ _ _ _ q1618 Oom.dotU (Int.ofNat 598) (Int.ofNat 0) (Int.ofNat 598) (@Eq.refl ℤ (Int.ofNat 598))
   have q1623 := fun (q1587 : Oom.Miss false q1588 → False)
     (q1589 : Oom.Miss false q242 → Oom.Miss true q20 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q26 → Oom.Miss true q1590 → Oom.Miss true q30 → Oom.Miss true q32 → Oom.Miss true q136 → Oom.Miss true q23 → Oom.Miss true q180 → Oom.Miss true q189 → Oom.Miss true q33 → Oom.Miss true q34 → Oom.Miss true q35 → Oom.Miss true q36 → Oom.Miss true q37 → Oom.Miss true q38 → Oom.Miss true q137 → False)
     (q1591 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q178 q17))) (q1592 : Oom.Miss true q20) (q1593 : Oom.Miss true q22) (q1594 : Oom.Miss true q134) (q1595 : Oom.Miss true q26) (q1596 : Oom.Miss true
     (Oom.dot (Int.ofNat 598) Oom.dotU (Oom.dot (Int.negSucc 1) q178 q188))) (q1597 : Oom.Miss true q30) (q1598 : Oom.Miss true q32) (q1599 : Oom.Miss true q136) (q1600 : Oom.Miss true q23) (q1601 : Oom.Miss true q180)
     (q1602 : Oom.Miss true q189) (q1603 : Oom.Miss true q33) (q1604 : Oom.Miss true q34) (q1605 : Oom.Miss true q35) (q1606 : Oom.Miss true q36) (q1607 : Oom.Miss true q37) (q1608 : Oom.Miss true q38) (q1609 : Oom.Miss true q137) =>
     have q1611 := (fun (q1610 : Oom.Miss false q1588) => q1587 q1610 :); have q1622 := (fun (q1612 : Oom.Holds false q1588) => have q1616 := (Oom.fuse_pos _ _ _ _ _ _ q1615 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1591 q1612 :); have q1620 := (Oom.fuse_pos _ _ _ _ _ _ q1619 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1596 q1612 :);
     (q1589 q1616 q1592 q1593 q1594 q1595 q1620 q1597 q1598 q1599 q1600 q1601 q1602 q1603 q1604 q1605 q1606 q1607 q1608 q1609 :) :); (Oom.pivot _ _ q1611 q1622 :)
   have q1624 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q5))
   let q1626 := Oom.dot (Int.ofNat 598) Oom.dotU q29
   let q1627 := Oom.dot (Int.ofNat 760) Oom.dotU (Oom.dot (Int.ofNat 80) q276 q29)
   let q1629 := Oom.dot (Int.ofNat 598) Oom.dotU q281
   have q1655 := Oom.fuse_nil (Int.ofNat 80) (Int.ofNat 1) (Int.ofNat 1)
   have q1656 := Oom.fuse_both _ _ _ _ _ _ q1655 q13 (Int.negSucc 99) (Int.negSucc 692) (Int.negSucc 8692) rfl
   have q1657 := Oom.fuse_cancel _ _ _ _ _ _ q1656 q276 (Int.negSucc 0) (Int.ofNat 80) rfl
   have q1658 := Oom.fuse_both _ _ _ _ _ _ q1657 Oom.dotU (Int.negSucc 0) (Int.ofNat 760) (Int.ofNat 680) (@Eq.refl ℤ (Int.ofNat 680))
   have q1660 := Oom.fuse_nil (Int.ofNat 80) (Int.ofNat 2) (Int.ofNat 2)
   have q1661 := Oom.fuse_both _ _ _ _ _ _ q1660 q13 (Int.negSucc 694) (Int.negSucc 692) (Int.negSucc 28492) rfl
   have q1662 := Oom.fuse_cancel _ _ _ _ _ _ q1661 q276 (Int.negSucc 1) (Int.ofNat 80) rfl
   have q1663 := Oom.fuse_both _ _ _ _ _ _ q1662 Oom.dotU (Int.ofNat 598) (Int.ofNat 760) (Int.ofNat 24680) (@Eq.refl ℤ (Int.ofNat 49360))
   have q1665 := Oom.fuse_nil (Int.ofNat 80) (Int.ofNat 4) (Int.ofNat 4)
   have q1666 := Oom.fuse_both _ _ _ _ _ _ q1665 q13 (Int.negSucc 3864) (Int.negSucc 692) (Int.negSucc 77992) rfl
   have q1667 := Oom.fuse_cancel _ _ _ _ _ _ q1666 q276 (Int.negSucc 3) (Int.ofNat 80) rfl
   have q1668 := Oom.fuse_both _ _ _ _ _ _ q1667 Oom.dotU (Int.ofNat 3796) (Int.ofNat 760) (Int.ofNat 76680) (@Eq.refl ℤ (Int.ofNat 306720))
   have q1672 := fun (q1625 : Oom.Miss false q242 → Oom.Miss true q177 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q26 → Oom.Miss true q1590 → Oom.Miss true q1626 → Oom.Miss true q32 → Oom.Miss true q136 → Oom.Miss true q23 → Oom.Miss true q180 → Oom.Miss true q189 → Oom.Miss true q1627 → False)
     (q1628 : Oom.Miss false q280 → Oom.Miss true q20 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q26 → Oom.Miss true q1629 → Oom.Miss true q30 → Oom.Miss true q32 → Oom.Miss true q136 → Oom.Miss true q23 → Oom.Miss true q35 → Oom.Miss true
     (Oom.dot (Int.ofNat 3796) Oom.dotU (Oom.dot (Int.negSucc 3) q276 (Oom.dot (Int.negSucc 3864) q13 Oom.dotZ))) → Oom.Miss true q37 → Oom.Miss true q38 → Oom.Miss true q137 → False) (q1630 : Oom.Miss false q242)
     (q1631 : Oom.Miss true q20) (q1632 : Oom.Miss true q22) (q1633 : Oom.Miss true q134) (q1634 : Oom.Miss true q26) (q1635 : Oom.Miss true q1590) (q1636 : Oom.Miss true q30) (q1637 : Oom.Miss true q32) (q1638 : Oom.Miss true q136)
     (q1639 : Oom.Miss true q23) (q1640 : Oom.Miss true q180) (q1641 : Oom.Miss true q189) (q1642 : Oom.Miss true q33) (q1643 : Oom.Miss true q34) (q1644 : Oom.Miss true q35) (q1645 : Oom.Miss true q36) (q1646 : Oom.Miss true q37)
     (q1647 : Oom.Miss true q38) (q1648 : Oom.Miss true q137) => have q1650 := (Oom.weaken true true (Int.ofNat 80) (Int.ofNat 104) q19 rfl q1631 :); have q1651 := (Oom.weaken true true (Int.ofNat 598) (Int.ofNat 760) q29 rfl q1636 :);
     have q1653 := (fun (q1649 : Oom.Miss true q1627) => q1625 q1630 q1650 q1632 q1633 q1634 q1635 q1651 q1637 q1638 q1639 q1640 q1641 q1649 :); have q1671 := (fun (q1654 : Oom.Holds true q1627) =>
     have q1659 := (Oom.fuse_pos _ _ _ _ _ _ q1658 rfl rfl rfl false _ q1642 q1654 :); have q1664 := (Oom.fuse_pos _ _ _ _ _ _ q1663 rfl rfl rfl true _ q1643 q1654 :);
     have q1669 := (Oom.fuse_pos _ _ _ _ _ _ q1668 rfl rfl rfl true _ q1645 q1654 :); (q1628 q1659 q1631 q1632 q1633 q1634 q1664 q1636 q1637 q1638 q1639 q1644 q1669 q1646 q1647 q1648 :) :); (Oom.pivot _ _ q1653 q1671 :)
   have q1690 := Oom.fuse_nil (Int.ofNat 40) (Int.negSucc 79) (Int.ofNat 600)
   have q1691 := Oom.fuse_both _ _ _ _ _ _ q1690 q13 (Int.negSucc 692) (Int.negSucc 98) (Int.negSucc 32) rfl
   have q1692 := Oom.fuse_cancel _ _ _ _ _ _ q1691 q276 (Int.ofNat 80) (Int.ofNat 40) rfl
   have q1693 := Oom.fuse_both _ _ _ _ _ _ q1692 Oom.dotU (Int.ofNat 760) (Int.ofNat 80) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 24000))
   have q1699 := Oom.fuse_cancel _ _ _ _ _ _ q230 q276 (Int.negSucc 1) (Int.ofNat 40) rfl
   have q1700 := Oom.fuse_both _ _ _ _ _ _ q1699 Oom.dotU (Int.ofNat 598) (Int.ofNat 80) (Int.ofNat 12040) rfl
   have q1704 := fun (q1673 : Oom.Miss false q242 → Oom.Miss true q275 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q278 → Oom.Miss true q26 → Oom.Miss true q1590 → Oom.Miss true q1626 → Oom.Miss true q32 → Oom.Miss true q136 → Oom.Miss true q23 → Oom.Miss true q1627 → False)
     (q1674 : Oom.Miss false q280 → Oom.Miss true q177 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q26 → Oom.Miss true q1629 → Oom.Miss true q1626 → Oom.Miss true q32 → Oom.Miss true q136 → Oom.Miss true q23 → Oom.Miss true q1627 → False)
     (q1675 : Oom.Miss false q242) (q1676 : Oom.Miss true q177) (q1677 : Oom.Miss true q22) (q1678 : Oom.Miss true q134) (q1679 : Oom.Miss true q26) (q1680 : Oom.Miss true q1590) (q1681 : Oom.Miss true q1626) (q1682 : Oom.Miss true q32)
     (q1683 : Oom.Miss true q136) (q1684 : Oom.Miss true q23) (q1685 : Oom.Miss true q180) (q1686 : Oom.Miss true q189) (q1687 : Oom.Miss true q1627) => have q1689 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 80) q19 rfl q1676 :);
     have q1696 := (fun (q1688 : Oom.Miss true q278) => have q1694 := (Oom.fuse_neg _ _ _ _ _ _ q1693 rfl rfl rfl true _ q1684 q1688 :); (q1673 q1675 q1689 q1677 q1678 q1688 q1679 q1680 q1681 q1682 q1683 q1684 q1694 :) :);
     have q1703 := (fun (q1697 : Oom.Holds true q278) => have q1698 := (Oom.fuse_pos _ _ _ _ _ _ q299 rfl rfl rfl false _ q1685 q1697 :); have q1701 := (Oom.fuse_pos _ _ _ _ _ _ q1700 rfl rfl rfl true _ q1686 q1697 :);
     (q1674 q1698 q1676 q1677 q1678 q1679 q1701 q1681 q1682 q1683 q1684 q1687 :) :); (Oom.pivot _ _ q1696 q1703 :)
   let q1707 := Oom.dot (Int.ofNat 598) Oom.dotU q858
   have q1723 := Oom.fuse_right _ _ _ _ _ _ q878 q239 (Int.negSucc 0) (Int.negSucc 1) rfl
   have q1724 := Oom.fuse_cancel _ _ _ _ _ _ q1723 q305 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q1725 := Oom.fuse_both _ _ _ _ _ _ q1724 Oom.dotU (Int.ofNat 598) (Int.ofNat 0) (Int.ofNat 598) (@Eq.refl ℤ (Int.ofNat 598))
   have q1730 := fun (q1705 : Oom.Miss false q306 → False)
     (q1706 : Oom.Miss false q309 → Oom.Miss true q275 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q278 → Oom.Miss true q26 → Oom.Miss true q1707 → Oom.Miss true q1626 → Oom.Miss true q32 → Oom.Miss true q136 → Oom.Miss true q23 → Oom.Miss true q1627 → False)
     (q1708 : Oom.Miss false q242) (q1709 : Oom.Miss true q275) (q1710 : Oom.Miss true q22) (q1711 : Oom.Miss true q134) (q1712 : Oom.Miss true q278) (q1713 : Oom.Miss true q26) (q1714 : Oom.Miss true q1590) (q1715 : Oom.Miss true q1626)
     (q1716 : Oom.Miss true q32) (q1717 : Oom.Miss true q136) (q1718 : Oom.Miss true q23) (q1719 : Oom.Miss true q1627) => have q1728 := (fun (q1721 : Oom.Holds false q306) =>
     have q1722 := (Oom.fuse_pos _ _ _ _ _ _ q320 rfl rfl rfl false _ q1708 q1721 :); have q1726 := (Oom.fuse_pos _ _ _ _ _ _ q1725 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1714 q1721 :);
     (q1706 q1722 q1709 q1710 q1711 q1712 q1713 q1726 q1715 q1716 q1717 q1718 q1719 :) :); (Oom.pivot _ _ (fun (q1720 : Oom.Miss false q306) => q1705 q1720) q1728 :)
   let q1733 := Oom.dot (Int.negSucc 99) q327 Oom.dotZ
   let q1734 := Oom.dot (Int.negSucc 0) Oom.dotU q1733
   let q1735 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) q327 q308)
   let q1736 := Oom.dot (Int.negSucc 99) q327 q19
   let q1737 := Oom.dot (Int.negSucc 0) Oom.dotU q1736
   let q1738 := Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 99) q327 q21)
   let q1739 := Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 99) q327 q133)
   let q1740 := Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 19) q327 (Oom.dot (Int.negSucc 32) q13 Oom.dotZ))
   have q1757 := Oom.fuse_cancel _ _ _ _ _ _ q939 q327 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q1758 := Oom.fuse_both _ _ _ _ _ _ q1757 Oom.dotU (Int.negSucc 0) (Int.ofNat 120) (Int.ofNat 598) rfl
   have q1760 := Oom.fuse_cancel _ _ _ _ _ _ q944 q327 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q1761 := Oom.fuse_both _ _ _ _ _ _ q1760 Oom.dotU (Int.negSucc 0) (Int.ofNat 120) (Int.ofNat 598) rfl
   have q1763 := Oom.fuse_cancel _ _ _ _ _ _ q948 q327 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q1764 := Oom.fuse_both _ _ _ _ _ _ q1763 Oom.dotU (Int.negSucc 0) (Int.ofNat 120) (Int.ofNat 598) rfl
   have q1766 := Oom.fuse_cancel _ _ _ _ _ _ q952 q327 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q1767 := Oom.fuse_both _ _ _ _ _ _ q1766 Oom.dotU (Int.ofNat 40) (Int.ofNat 120) (Int.ofNat 680) rfl
   have q1769 := Oom.fuse_cancel _ _ _ _ _ _ q956 q327 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q1770 := Oom.fuse_both _ _ _ _ _ _ q1769 Oom.dotU (Int.ofNat 120) (Int.ofNat 120) (Int.ofNat 840) rfl
   have q1772 := Oom.fuse_nil (Int.ofNat 40) (Int.ofNat 20) (Int.ofNat 100)
   have q1773 := Oom.fuse_both _ _ _ _ _ _ q1772 q13 (Int.negSucc 32) (Int.negSucc 98) (Int.negSucc 32) rfl
   have q1774 := Oom.fuse_cancel _ _ _ _ _ _ q1773 q327 (Int.negSucc 19) (Int.ofNat 40) rfl
   have q1775 := Oom.fuse_both _ _ _ _ _ _ q1774 Oom.dotU (Int.ofNat 40) (Int.ofNat 120) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 4000))
   have q1777 := Oom.fuse_left _ _ _ _ _ _ q948 q276 (Int.ofNat 40) (Int.ofNat 80) rfl
   have q1778 := Oom.fuse_cancel _ _ _ _ _ _ q1777 q327 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q1779 := Oom.fuse_both _ _ _ _ _ _ q1778 Oom.dotU (Int.ofNat 80) (Int.ofNat 120) (Int.ofNat 760) (@Eq.refl ℤ (Int.ofNat 15200))
   have q1783 := fun (q1731 : Oom.Miss true q309 → Oom.Miss true q275 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q329 → Oom.Miss true q278 → False)
     (q1732 : Oom.Miss false q309 → Oom.Miss false q1734 → Oom.Miss true q1735 → Oom.Miss true q1737 → Oom.Miss true q1738 → Oom.Miss true q1739 → Oom.Miss true q1740 → Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot
     (Int.negSucc 99) q327 q277)) → False) (q1741 : Oom.Miss false q309) (q1742 : Oom.Miss true q275) (q1743 : Oom.Miss true q22) (q1744 : Oom.Miss true q134) (q1745 : Oom.Miss true q278) (q1746 : Oom.Miss true q26)
     (q1747 : Oom.Miss true q1707) (q1748 : Oom.Miss true q1626) (q1749 : Oom.Miss true q32) (q1750 : Oom.Miss true q136) (q1751 : Oom.Miss true q23) (q1752 : Oom.Miss true q1627) => have q1754 := (Oom.weaken true false (Int.negSucc 0)
     (Int.negSucc 0) q308 rfl q1741 :); have q1755 := (fun (q1753 : Oom.Miss true q329) => q1731 q1754 q1742 q1743 q1744 q1753 q1745 :); have q1782 := (fun (q1756 : Oom.Holds true q329) =>
     have q1759 := (Oom.fuse_pos _ _ _ _ _ _ q1758 rfl rfl rfl false _ q1746 q1756 :); have q1762 := (Oom.fuse_pos _ _ _ _ _ _ q1761 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1747 q1756 :);
     have q1765 := (Oom.fuse_pos _ _ _ _ _ _ q1764 rfl rfl rfl true _ q1748 q1756 :); have q1768 := (Oom.fuse_pos _ _ _ _ _ _ q1767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1749 q1756 :);
     have q1771 := (Oom.fuse_pos _ _ _ _ _ _ q1770 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1750 q1756 :); have q1776 := (Oom.fuse_pos _ _ _ _ _ _ q1775 rfl rfl rfl true _ q1751 q1756 :);
     have q1780 := (Oom.fuse_pos _ _ _ _ _ _ q1779 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1752 q1756 :); (q1732 q1741 q1759 q1762 q1765 q1768 q1771 q1776 q1780 :) :); (Oom.pivot _ _ q1755 q1782 :)
   let q1785 := Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.ofNat 40) q349 q1736)
   have q1799 := Oom.fuse_right _ _ _ _ _ _ q361 q327 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q1800 := Oom.fuse_cancel _ _ _ _ _ _ q1799 q349 (Int.negSucc 0) (Int.ofNat 40) rfl
   have q1801 := Oom.fuse_both _ _ _ _ _ _ q1800 Oom.dotU (Int.ofNat 0) (Int.ofNat 80) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q1804 := fun (q1784 : Oom.Miss false q309 → Oom.Miss false q1734 → Oom.Miss true q1735 → Oom.Miss true q1737 → Oom.Miss true q1738 → Oom.Miss true q1739 → Oom.Miss true q1785 → Oom.Miss true q1740 → False) (q1786 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q349 (Oom.dot (Int.ofNat 1) q276 Oom.dotZ))) → False) (q1787 : Oom.Miss false q309) (q1788 : Oom.Miss false q1734) (q1789 : Oom.Miss true q1735) (q1790 : Oom.Miss true q1737)
     (q1791 : Oom.Miss true q1738) (q1792 : Oom.Miss true q1739) (q1793 : Oom.Miss true q1740) (q1794 : Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 99) q327 q277))) => have q1797 := (fun
     (q1795 : Oom.Miss true q1785) => q1784 q1787 q1788 q1789 q1790 q1791 q1792 q1795 q1793 :); have q1803 := (fun (q1798 : Oom.Holds true q1785) => have q1802 := (Oom.fuse_pos _ _ _ _ _ _ q1801 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1794 q1798 :); (q1786 q1802 :) :); (Oom.pivot _ _ q1797 q1803 :)
   let q1807 := Oom.dot (Int.negSucc 99) q327 q369
   have q1819 := Oom.fuse_left _ _ _ _ _ _ q698 q327 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q1820 := Oom.fuse_cancel _ _ _ _ _ _ q1819 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1821 := Oom.fuse_both _ _ _ _ _ _ q1820 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1823 := Oom.fuse_left _ _ _ _ _ _ q992 q327 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q1824 := Oom.fuse_cancel _ _ _ _ _ _ q1823 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1825 := Oom.fuse_both _ _ _ _ _ _ q1824 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1827 := Oom.fuse_left _ _ _ _ _ _ q998 q327 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q1828 := Oom.fuse_cancel _ _ _ _ _ _ q1827 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1829 := Oom.fuse_both _ _ _ _ _ _ q1828 Oom.dotU (Int.ofNat 40) (Int.ofNat 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 40))
   have q1831 := Oom.fuse_left _ _ _ _ _ _ q1004 q327 (Int.negSucc 99) (Int.negSucc 99) rfl
   have q1832 := Oom.fuse_cancel _ _ _ _ _ _ q1831 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1833 := Oom.fuse_both _ _ _ _ _ _ q1832 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) (@Eq.refl ℤ (Int.ofNat 120))
   have q1835 := Oom.fuse_left _ _ _ _ _ _ q1823 q349 (Int.ofNat 40) (Int.ofNat 40) rfl
   have q1836 := Oom.fuse_cancel _ _ _ _ _ _ q1835 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1837 := Oom.fuse_both _ _ _ _ _ _ q1836 Oom.dotU (Int.ofNat 80) (Int.ofNat 0) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q1839 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
   have q1840 := Oom.fuse_both _ _ _ _ _ _ q1839 q13 (Int.ofNat 1) (Int.negSucc 99) (Int.negSucc 32) rfl
   have q1841 := Oom.fuse_cancel _ _ _ _ _ _ q1840 q305 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1842 := Oom.fuse_left _ _ _ _ _ _ q1841 q327 (Int.negSucc 59) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 59))
   have q1843 := Oom.fuse_cancel _ _ _ _ _ _ q1842 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1844 := Oom.fuse_both _ _ _ _ _ _ q1843 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 40) rfl
   have q1849 := fun (q1805 : Oom.Miss false q774 → False) (q1806 : Oom.Miss false q755 → Oom.Miss false q1734 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q750 q1733)) → Oom.Miss true (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q750 q1807)) → Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.negSucc 99) q327 q973))) → Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU
     (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.negSucc 99) q327 q974))) → Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.ofNat 40) q349 q1807))) → Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU
     (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.negSucc 59) q327 q369))) → False) (q1808 : Oom.Miss false q309) (q1809 : Oom.Miss false q1734) (q1810 : Oom.Miss true q1735) (q1811 : Oom.Miss true q1737) (q1812 : Oom.Miss true q1738)
     (q1813 : Oom.Miss true q1739) (q1814 : Oom.Miss true q1785) (q1815 : Oom.Miss true q1740) => have q1847 := (fun (q1817 : Oom.Holds false q774) => have q1818 := (Oom.fuse_pos _ _ _ _ _ _ q818 rfl rfl rfl false _ q1808 q1817 :);
     have q1822 := (Oom.fuse_pos _ _ _ _ _ _ q1821 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1810 q1817 :); have q1826 := (Oom.fuse_pos _ _ _ _ _ _ q1825 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1811 q1817 :); have q1830 := (Oom.fuse_pos _ _ _ _ _ _ q1829 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1812 q1817 :); have q1834 := (Oom.fuse_pos _ _ _ _ _ _ q1833
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1813 q1817 :); have q1838 := (Oom.fuse_pos _ _ _ _ _ _ q1837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1814 q1817 :);
     have q1845 := (Oom.fuse_pos _ _ _ _ _ _ q1844 rfl rfl rfl true _ q1815 q1817 :); (q1806 q1818 q1809 q1822 q1826 q1830 q1834 q1838 q1845 :) :); (Oom.pivot _ _ (fun (q1816 : Oom.Miss false q774) => q1805 q1816) q1847 :)
   let q1851 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1022 (Oom.dot (Int.negSucc 0) q327 Oom.dotZ))
   have q1864 := Oom.fuse_right _ _ _ _ _ _ q1042 q327 (Int.negSucc 0) (Int.negSucc 99) rfl
   have q1865 := Oom.fuse_cancel _ _ _ _ _ _ q1864 q1022 (Int.negSucc 99) (Int.ofNat 1) rfl
   have q1866 := Oom.fuse_both _ _ _ _ _ _ q1865 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1868 := Oom.fuse_left _ _ _ _ _ _ q1864 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1869 := Oom.fuse_cancel _ _ _ _ _ _ q1868 q1022 (Int.negSucc 99) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1870 := Oom.fuse_both _ _ _ _ _ _ q1869 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1872 := Oom.fuse_right _ _ _ _ _ _ q1052 q327 (Int.negSucc 0) (Int.negSucc 99) rfl
   have q1873 := Oom.fuse_left _ _ _ _ _ _ q1872 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1874 := Oom.fuse_cancel _ _ _ _ _ _ q1873 q1022 (Int.negSucc 99) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1875 := Oom.fuse_both _ _ _ _ _ _ q1874 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1877 := Oom.fuse_right _ _ _ _ _ _ q1059 q327 (Int.negSucc 0) (Int.negSucc 99) rfl
   have q1878 := Oom.fuse_left _ _ _ _ _ _ q1877 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1879 := Oom.fuse_cancel _ _ _ _ _ _ q1878 q1022 (Int.negSucc 99) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1880 := Oom.fuse_both _ _ _ _ _ _ q1879 Oom.dotU (Int.ofNat 40) (Int.ofNat 0) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 40))
   have q1882 := Oom.fuse_right _ _ _ _ _ _ q1066 q327 (Int.negSucc 0) (Int.negSucc 99) rfl
   have q1883 := Oom.fuse_left _ _ _ _ _ _ q1882 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1884 := Oom.fuse_cancel _ _ _ _ _ _ q1883 q1022 (Int.negSucc 99) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1885 := Oom.fuse_both _ _ _ _ _ _ q1884 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) (@Eq.refl ℤ (Int.ofNat 120))
   have q1887 := Oom.fuse_left _ _ _ _ _ _ q1872 q349 (Int.ofNat 40) (Int.ofNat 40) rfl
   have q1888 := Oom.fuse_left _ _ _ _ _ _ q1887 q750 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1889 := Oom.fuse_cancel _ _ _ _ _ _ q1888 q1022 (Int.negSucc 99) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1890 := Oom.fuse_both _ _ _ _ _ _ q1889 Oom.dotU (Int.ofNat 80) (Int.ofNat 0) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
   have q1892 := Oom.fuse_both _ _ _ _ _ _ q1052 q327 (Int.ofNat 40) (Int.negSucc 0) (Int.negSucc 59) rfl
   have q1893 := Oom.fuse_left _ _ _ _ _ _ q1892 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1894 := Oom.fuse_cancel _ _ _ _ _ _ q1893 q1022 (Int.negSucc 99) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1895 := Oom.fuse_both _ _ _ _ _ _ q1894 Oom.dotU (Int.ofNat 120) (Int.ofNat 0) (Int.ofNat 120) (@Eq.refl ℤ (Int.ofNat 120))
   have q1899 := fun (q1850 : Oom.Miss false q1851 → False) (q1852 : Oom.Miss false q755 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 99) q1022 q751)) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 q1025)) → Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 q1026)) → Oom.Miss true
     (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 q1027)) → Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 99) q1022 q1029)) → Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot
     (Int.negSucc 99) q1022 q1030)) → False) (q1853 : Oom.Miss false q755) (q1854 : Oom.Miss false q1734) (q1855 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q750 q1733))) (q1856 : Oom.Miss true (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q750 q1807))) (q1857 : Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.negSucc 99) q327 q973)))) (q1858 : Oom.Miss true (Oom.dot
     (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.negSucc 99) q327 q974)))) (q1859 : Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.ofNat 40) q349 q1807))))
     (q1860 : Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.negSucc 59) q327 q369)))) => have q1862 := (fun (q1861 : Oom.Miss false q1851) => q1850 q1861 :); have q1898 := (fun
     (q1863 : Oom.Holds false q1851) => have q1867 := (Oom.fuse_pos _ _ _ _ _ _ q1866 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1854 q1863 :); have q1871 := (Oom.fuse_pos _ _ _ _ _ _ q1870 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1855 q1863 :); have q1876 := (Oom.fuse_pos _ _ _ _ _ _ q1875 rfl rfl rfl true _ q1856 q1863 :); have q1881 := (Oom.fuse_pos _ _ _ _ _ _ q1880 rfl rfl rfl true _ q1857 q1863 :);
     have q1886 := (Oom.fuse_pos _ _ _ _ _ _ q1885 rfl rfl rfl true _ q1858 q1863 :); have q1891 := (Oom.fuse_pos _ _ _ _ _ _ q1890 rfl rfl rfl true _ q1859 q1863 :);
     have q1896 := (Oom.fuse_pos _ _ _ _ _ _ q1895 rfl rfl rfl true _ q1860 q1863 :); (q1852 q1853 q1867 q1871 q1876 q1881 q1886 q1891 q1896 :) :); (Oom.pivot _ _ q1862 q1898 :)
   have q1902 := fun (q1900 : Oom.Miss false q1851) => Oom.Laws.L_leRow _ _ (Oom.C.addL E.w E.b) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q327 q1022 _ _ rfl) q1900)
   have q1922 := Oom.fuse_both _ _ _ _ _ _ q880 Oom.dotU (Int.ofNat 598) (Int.ofNat 0) (Int.ofNat 598) rfl
   have q1927 := fun (q1906 : Oom.Miss false q856 → False)
     (q1907 : Oom.Miss false q309 → Oom.Miss true q177 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q26 → Oom.Miss true q1707 → Oom.Miss true q1626 → Oom.Miss true q32 → Oom.Miss true q136 → Oom.Miss true q23 → Oom.Miss true q1627 → False)
     (q1908 : Oom.Miss false q280) (q1909 : Oom.Miss true q177) (q1910 : Oom.Miss true q22) (q1911 : Oom.Miss true q134) (q1912 : Oom.Miss true q26) (q1913 : Oom.Miss true q1629) (q1914 : Oom.Miss true q1626) (q1915 : Oom.Miss true q32)
     (q1916 : Oom.Miss true q136) (q1917 : Oom.Miss true q23) (q1918 : Oom.Miss true q1627) => have q1925 := (fun (q1920 : Oom.Holds false q856) => have q1921 := (Oom.fuse_pos _ _ _ _ _ _ q875 rfl rfl rfl false _ q1908 q1920 :);
     have q1923 := (Oom.fuse_pos _ _ _ _ _ _ q1922 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1913 q1920 :); (q1907 q1921 q1909 q1910 q1911 q1912 q1923 q1914 q1915 q1916 q1917 q1918 :) :);
     (Oom.pivot _ _ (fun (q1919 : Oom.Miss false q856) => q1906 q1919) q1925 :)
   have q1958 := fun (q1928 : Oom.Miss false q309 → Oom.Miss true q177 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q329 → Oom.Miss true q181 → Oom.Miss true q859 → Oom.Miss true q183 → Oom.Miss true q184 → Oom.Miss true q185 → Oom.Miss true
     (Oom.dot (Int.ofNat 640) Oom.dotU (Oom.dot (Int.ofNat 80) q327 q29)) → False)
     (q1929 : Oom.Miss false q309 → Oom.Miss false q1734 → Oom.Miss true q1735 → Oom.Miss true q1737 → Oom.Miss true q1738 → Oom.Miss true q1739 → Oom.Miss true q1740 → Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot
     (Int.negSucc 99) q327 q277)) → False) (q1930 : Oom.Miss false q309) (q1931 : Oom.Miss true q177) (q1932 : Oom.Miss true q22) (q1933 : Oom.Miss true q134) (q1934 : Oom.Miss true q26) (q1935 : Oom.Miss true q1707)
     (q1936 : Oom.Miss true q1626) (q1937 : Oom.Miss true q32) (q1938 : Oom.Miss true q136) (q1939 : Oom.Miss true q23) (q1940 : Oom.Miss true q1627) => have q1942 := (Oom.weaken true true (Int.ofNat 398) (Int.ofNat 598) q25 rfl q1934 :);
     have q1943 := (Oom.weaken true true (Int.ofNat 398) (Int.ofNat 598) q858 rfl q1935 :); have q1944 := (Oom.weaken true true (Int.ofNat 398) (Int.ofNat 598) q29 rfl q1936 :); have q1945 := (Oom.weaken true true (Int.ofNat 480)
     (Int.ofNat 680) q31 rfl q1937 :); have q1946 := (Oom.weaken true true (Int.ofNat 640) (Int.ofNat 840) q135 rfl q1938 :); have q1948 := (fun (q1941 : Oom.Miss true q329) =>
     q1928 q1930 q1931 q1932 q1933 q1941 q1942 q1943 q1944 q1945 q1946 (@Oom.fuse_neg _ _ _ _ q329 q177 (@Oom.fuse_both _ _ _ _ q328 q19 (@Oom.fuse_cancel _ _ _ q29 q19 q19 q216 q327 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl)
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1931 q1941) :); have q1957 := (fun (q1949 : Oom.Holds true q329) => have q1950 := (Oom.fuse_pos _ _ _ _ _ _ q1758 rfl rfl rfl false _ q1934 q1949 :);
     have q1951 := (Oom.fuse_pos _ _ _ _ _ _ q1761 rfl rfl rfl true _ q1935 q1949 :); have q1952 := (Oom.fuse_pos _ _ _ _ _ _ q1764 rfl rfl rfl true _ q1936 q1949 :);
     have q1953 := (Oom.fuse_pos _ _ _ _ _ _ q1767 rfl rfl rfl true _ q1937 q1949 :); have q1954 := (Oom.fuse_pos _ _ _ _ _ _ q1770 rfl rfl rfl true _ q1938 q1949 :);
     have q1955 := (Oom.fuse_pos _ _ _ _ _ _ q1775 rfl rfl rfl true _ q1939 q1949 :); (q1929 q1930 q1950 q1951 q1952 q1953 q1954 q1955 (@Oom.fuse_pos _ _ _ _ q329 q1627 q1779 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q1940 q1949) :) :); (Oom.pivot _ _ q1948 q1957 :)
   have q1981 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
   have q1982 := Oom.fuse_left _ _ _ _ _ _ q1981 q13 (Int.negSucc 3864) (Int.negSucc 3864) rfl
   have q1983 := Oom.fuse_right _ _ _ _ _ _ q1982 q276 (Int.negSucc 0) (Int.negSucc 3) rfl
   have q1984 := Oom.fuse_cancel _ _ _ _ _ _ q1983 q305 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1985 := Oom.fuse_both _ _ _ _ _ _ q1984 Oom.dotU (Int.ofNat 3796) (Int.ofNat 0) (Int.ofNat 3796) rfl
   have q1990 := fun (q1960 : Oom.Miss false q856 → False)
     (q1961 : Oom.Miss false q309 → Oom.Miss true q20 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q26 → Oom.Miss true q1707 → Oom.Miss true q30 → Oom.Miss true q32 → Oom.Miss true q136 → Oom.Miss true q23 → Oom.Miss true q35 → Oom.Miss true
     (Oom.dot (Int.ofNat 3796) Oom.dotU (Oom.dot (Int.negSucc 3) q305 (Oom.dot (Int.negSucc 3864) q13 Oom.dotZ))) → Oom.Miss true q37 → Oom.Miss true q38 → Oom.Miss true q137 → False) (q1962 : Oom.Miss false q280)
     (q1963 : Oom.Miss true q20) (q1964 : Oom.Miss true q22) (q1965 : Oom.Miss true q134) (q1966 : Oom.Miss true q26) (q1967 : Oom.Miss true q1629) (q1968 : Oom.Miss true q30) (q1969 : Oom.Miss true q32) (q1970 : Oom.Miss true q136)
     (q1971 : Oom.Miss true q23) (q1972 : Oom.Miss true q35) (q1973 : Oom.Miss true (Oom.dot (Int.ofNat 3796) Oom.dotU (Oom.dot (Int.negSucc 3) q276 (Oom.dot (Int.negSucc 3864) q13 Oom.dotZ)))) (q1974 : Oom.Miss true q37)
     (q1975 : Oom.Miss true q38) (q1976 : Oom.Miss true q137) => have q1988 := (fun (q1978 : Oom.Holds false q856) => have q1979 := (Oom.fuse_pos _ _ _ _ _ _ q875 rfl rfl rfl false _ q1962 q1978 :);
     have q1980 := (Oom.fuse_pos _ _ _ _ _ _ q1922 rfl rfl rfl true _ q1967 q1978 :); have q1986 := (Oom.fuse_pos _ _ _ _ _ _ q1985 rfl rfl rfl true _ q1973 q1978 :);
     (q1961 q1979 q1963 q1964 q1965 q1966 q1980 q1968 q1969 q1970 q1971 q1972 q1986 q1974 q1975 q1976 :) :); (Oom.pivot _ _ (fun (q1977 : Oom.Miss false q856) => q1960 q1977) q1988 :)
   have q2025 := Oom.fuse_nil (Int.ofNat 40) (Int.ofNat 500) (Int.ofNat 20)
   have q2026 := Oom.fuse_both _ _ _ _ _ _ q2025 q13 (Int.negSucc 494) (Int.negSucc 98) (Int.negSucc 3464) rfl
   have q2027 := Oom.fuse_cancel _ _ _ _ _ _ q2026 q327 (Int.negSucc 499) (Int.ofNat 40) rfl
   have q2028 := Oom.fuse_both _ _ _ _ _ _ q2027 Oom.dotU (Int.ofNat 398) (Int.ofNat 120) (Int.ofNat 3796) (@Eq.refl ℤ (Int.ofNat 75920))
   have q2030 := Oom.fuse_both _ _ _ _ _ _ q2025 q13 (Int.negSucc 694) (Int.negSucc 98) (Int.negSucc 3864) rfl
   have q2031 := Oom.fuse_left _ _ _ _ _ _ q2030 q305 (Int.negSucc 1) (Int.negSucc 3) rfl
   have q2032 := Oom.fuse_cancel _ _ _ _ _ _ q2031 q327 (Int.negSucc 499) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 0))
   have q2033 := Oom.fuse_both _ _ _ _ _ _ q2032 Oom.dotU (Int.ofNat 398) (Int.ofNat 120) (Int.ofNat 3796) (@Eq.refl ℤ (Int.ofNat 75920))
   have q2035 := Oom.fuse_nil (Int.ofNat 40) (Int.ofNat 500) (Int.ofNat 260)
   have q2036 := Oom.fuse_both _ _ _ _ _ _ q2035 q13 (Int.negSucc 692) (Int.negSucc 98) (Int.negSucc 296) rfl
   have q2037 := Oom.fuse_cancel _ _ _ _ _ _ q2036 q327 (Int.negSucc 499) (Int.ofNat 40) rfl
   have q2038 := Oom.fuse_both _ _ _ _ _ _ q2037 Oom.dotU (Int.ofNat 398) (Int.ofNat 120) (Int.ofNat 292) (@Eq.refl ℤ (Int.ofNat 75920))
   have q2040 := Oom.fuse_both _ _ _ _ _ _ q2025 q13 (Int.negSucc 612) (Int.negSucc 98) (Int.negSucc 3700) rfl
   have q2041 := Oom.fuse_cancel _ _ _ _ _ _ q2040 q327 (Int.negSucc 499) (Int.ofNat 40) rfl
   have q2042 := Oom.fuse_both _ _ _ _ _ _ q2041 Oom.dotU (Int.ofNat 480) (Int.ofNat 120) (Int.ofNat 3960) (@Eq.refl ℤ (Int.ofNat 79200))
   have q2044 := Oom.fuse_both _ _ _ _ _ _ q2025 q13 (Int.negSucc 692) (Int.negSucc 98) (Int.negSucc 3860) rfl
   have q2045 := Oom.fuse_left _ _ _ _ _ _ q2044 (Oom.L 1) (Int.ofNat 80) (Int.ofNat 160) rfl
   have q2046 := Oom.fuse_cancel _ _ _ _ _ _ q2045 q327 (Int.negSucc 499) (Int.ofNat 40) (@Eq.refl ℤ (Int.ofNat 0))
   have q2047 := Oom.fuse_both _ _ _ _ _ _ q2046 Oom.dotU (Int.ofNat 640) (Int.ofNat 120) (Int.ofNat 4280) (@Eq.refl ℤ (Int.ofNat 85600))
   have q2049 := Oom.fuse_nil (Int.ofNat 40) (Int.ofNat 420) (Int.ofNat 100)
   have q2050 := Oom.fuse_both _ _ _ _ _ _ q2049 q13 (Int.negSucc 692) (Int.negSucc 98) (Int.negSucc 692) rfl
   have q2051 := Oom.fuse_cancel _ _ _ _ _ _ q2050 q327 (Int.negSucc 419) (Int.ofNat 40) rfl
   have q2052 := Oom.fuse_both _ _ _ _ _ _ q2051 Oom.dotU (Int.ofNat 640) (Int.ofNat 120) (Int.ofNat 760) rfl
   have q2056 := fun (q1991 : Oom.Miss false q309 → Oom.Miss true q177 → Oom.Miss true q22 → Oom.Miss true q134 → Oom.Miss true q329 → Oom.Miss true q181 → Oom.Miss true q859 → Oom.Miss true q183 → Oom.Miss true q184 → Oom.Miss true q185 → Oom.Miss true
     (Oom.dot (Int.ofNat 640) Oom.dotU (Oom.dot (Int.ofNat 80) q327 q29)) → False)
     (q1992 : Oom.Miss false q309 → Oom.Miss false q1734 → Oom.Miss true q1735 → Oom.Miss true q1737 → Oom.Miss true q1738 → Oom.Miss true q1739 → Oom.Miss true q1740 → Oom.Miss true (Oom.dot (Int.ofNat 398) Oom.dotU (Oom.dot
     (Int.negSucc 499) q327 q25)) → Oom.Miss true (Oom.dot (Int.ofNat 398) Oom.dotU (Oom.dot (Int.negSucc 499) q327 q858)) → Oom.Miss true (Oom.dot (Int.ofNat 398) Oom.dotU (Oom.dot (Int.negSucc 499) q327 q29)) → Oom.Miss true (Oom.dot
     (Int.ofNat 480) Oom.dotU (Oom.dot (Int.negSucc 499) q327 q31)) → Oom.Miss true (Oom.dot (Int.ofNat 640) Oom.dotU (Oom.dot (Int.negSucc 499) q327 q135)) → Oom.Miss true (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot
     (Int.negSucc 59) q327 q19)) → Oom.Miss true (Oom.dot (Int.ofNat 640) Oom.dotU (Oom.dot (Int.negSucc 419) q327 q29)) → False) (q1993 : Oom.Miss false q309) (q1994 : Oom.Miss true q20) (q1995 : Oom.Miss true q22)
     (q1996 : Oom.Miss true q134) (q1997 : Oom.Miss true q26) (q1998 : Oom.Miss true q1707) (q1999 : Oom.Miss true q30) (q2000 : Oom.Miss true q32) (q2001 : Oom.Miss true q136) (q2002 : Oom.Miss true q23) (q2003 : Oom.Miss true q35)
     (q2004 : Oom.Miss true (Oom.dot (Int.ofNat 3796) Oom.dotU (Oom.dot (Int.negSucc 3) q305 (Oom.dot (Int.negSucc 3864) q13 Oom.dotZ)))) (q2005 : Oom.Miss true q37) (q2006 : Oom.Miss true q38) (q2007 : Oom.Miss true q137) =>
     have q2009 := (Oom.weaken true true (Int.ofNat 80) (Int.ofNat 104) q19 rfl q1994 :); have q2010 := (Oom.weaken true true (Int.ofNat 398) (Int.ofNat 598) q25 rfl q1997 :); have q2011 := (Oom.weaken true true (Int.ofNat 398)
     (Int.ofNat 598) q858 rfl q1998 :); have q2012 := (Oom.weaken true true (Int.ofNat 398) (Int.ofNat 760) q29 rfl q1999 :); have q2013 := (Oom.weaken true true (Int.ofNat 480) (Int.ofNat 680) q31 rfl q2000 :);
     have q2014 := (Oom.weaken true true (Int.ofNat 640) (Int.ofNat 840) q135 rfl q2001 :); have q2016 := (fun (q2008 : Oom.Miss true q329) => q1991 q1993 q2009 q1995 q1996 q2008 q2010 q2011 q2012 q2013 q2014
     (@Oom.fuse_neg _ _ _ _ q329 q177 (@Oom.fuse_both _ _ _ _ q328 q19 (@Oom.fuse_cancel _ _ _ q29 q19 q19 q216 q327 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q2009 q2008) :); have q2020 := (Oom.weaken true true (Int.ofNat 598) (Int.ofNat 760) q29 rfl q1999 :); have q2055 := (fun (q2017 : Oom.Holds true q329) =>
     have q2018 := (Oom.fuse_pos _ _ _ _ _ _ q1758 rfl rfl rfl false _ q1997 q2017 :); have q2019 := (Oom.fuse_pos _ _ _ _ _ _ q1761 rfl rfl rfl true _ q1998 q2017 :);
     have q2021 := (Oom.fuse_pos _ _ _ _ _ _ q1764 rfl rfl rfl true _ q2020 q2017 :); have q2022 := (Oom.fuse_pos _ _ _ _ _ _ q1767 rfl rfl rfl true _ q2000 q2017 :);
     have q2023 := (Oom.fuse_pos _ _ _ _ _ _ q1770 rfl rfl rfl true _ q2001 q2017 :); have q2024 := (Oom.fuse_pos _ _ _ _ _ _ q1775 rfl rfl rfl true _ q2002 q2017 :);
     have q2029 := (Oom.fuse_pos _ _ _ _ _ _ q2028 rfl rfl rfl true _ q2003 q2017 :); have q2034 := (Oom.fuse_pos _ _ _ _ _ _ q2033 rfl rfl rfl true _ q2004 q2017 :);
     have q2039 := (Oom.fuse_pos _ _ _ _ _ _ q2038 rfl rfl rfl true _ q2005 q2017 :); have q2043 := (Oom.fuse_pos _ _ _ _ _ _ q2042 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2006 q2017 :);
     have q2048 := (Oom.fuse_pos _ _ _ _ _ _ q2047 rfl rfl rfl true _ q2007 q2017 :); have q2053 := (Oom.fuse_pos _ _ _ _ _ _ q2052 rfl rfl rfl true _ q1999 q2017 :);
     (q1992 q1993 q2018 q2019 q2021 q2022 q2023 q2024 q2029 q2034 q2039 q2043 q2048 (@Oom.fuse_pos _ _ _ _ q329 q20 (@Oom.fuse_both _ _ _ _ q328 q19 (@Oom.fuse_cancel _ _ _ q19 q19 q19 q961 q327 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl)
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1994 q2017) q2053 :) :); (Oom.pivot _ _ q2016 q2055 :)
   have q2077 := Oom.fuse_right _ _ _ _ _ _ q939 q327 (Int.negSucc 99) (Int.negSucc 499) rfl
   have q2078 := Oom.fuse_cancel _ _ _ _ _ _ q2077 q349 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q2079 := Oom.fuse_both _ _ _ _ _ _ q2078 Oom.dotU (Int.negSucc 0) (Int.ofNat 80) (Int.ofNat 398) (@Eq.refl ℤ (Int.ofNat 7960))
   have q2081 := Oom.fuse_right _ _ _ _ _ _ q944 q327 (Int.negSucc 99) (Int.negSucc 499) rfl
   have q2082 := Oom.fuse_cancel _ _ _ _ _ _ q2081 q349 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q2083 := Oom.fuse_both _ _ _ _ _ _ q2082 Oom.dotU (Int.negSucc 0) (Int.ofNat 80) (Int.ofNat 398) (@Eq.refl ℤ (Int.ofNat 7960))
   have q2085 := Oom.fuse_right _ _ _ _ _ _ q948 q327 (Int.negSucc 99) (Int.negSucc 499) rfl
   have q2086 := Oom.fuse_cancel _ _ _ _ _ _ q2085 q349 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q2087 := Oom.fuse_both _ _ _ _ _ _ q2086 Oom.dotU (Int.negSucc 0) (Int.ofNat 80) (Int.ofNat 398) (@Eq.refl ℤ (Int.ofNat 7960))
   have q2089 := Oom.fuse_right _ _ _ _ _ _ q952 q327 (Int.negSucc 99) (Int.negSucc 499) rfl
   have q2090 := Oom.fuse_cancel _ _ _ _ _ _ q2089 q349 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q2091 := Oom.fuse_both _ _ _ _ _ _ q2090 Oom.dotU (Int.ofNat 40) (Int.ofNat 80) (Int.ofNat 480) (@Eq.refl ℤ (Int.ofNat 9600))
   have q2093 := Oom.fuse_right _ _ _ _ _ _ q956 q327 (Int.negSucc 99) (Int.negSucc 499) rfl
   have q2094 := Oom.fuse_cancel _ _ _ _ _ _ q2093 q349 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q2095 := Oom.fuse_both _ _ _ _ _ _ q2094 Oom.dotU (Int.ofNat 120) (Int.ofNat 80) (Int.ofNat 640) (@Eq.refl ℤ (Int.ofNat 12800))
   have q2097 := Oom.fuse_right _ _ _ _ _ _ q961 q327 (Int.negSucc 99) (Int.negSucc 59) rfl
   have q2098 := Oom.fuse_cancel _ _ _ _ _ _ q2097 q349 (Int.negSucc 59) (Int.ofNat 40) rfl
   have q2099 := Oom.fuse_both _ _ _ _ _ _ q2098 Oom.dotU (Int.ofNat 80) (Int.ofNat 80) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 8000))
   have q2101 := Oom.fuse_both _ _ _ _ _ _ q948 q327 (Int.ofNat 40) (Int.negSucc 99) (Int.negSucc 419) rfl
   have q2102 := Oom.fuse_cancel _ _ _ _ _ _ q2101 q349 (Int.negSucc 99) (Int.ofNat 40) rfl
   have q2103 := Oom.fuse_both _ _ _ _ _ _ q2102 Oom.dotU (Int.ofNat 120) (Int.ofNat 80) (Int.ofNat 640) (@Eq.refl ℤ (Int.ofNat 12800))
   have q2107 := fun (q2057 : Oom.Miss false q309 → Oom.Miss false q1734 → Oom.Miss true q1735 → Oom.Miss true q1737 → Oom.Miss true q1738 → Oom.Miss true q1739 → Oom.Miss true q1785 → Oom.Miss true q1740 → False)
     (q2058 : Oom.Miss false q309 → Oom.Miss false q921 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 99) q349 q308)) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 99) q349 q19)) → Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 99) q349 q21)) → Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 99) q349 q133)) → Oom.Miss true (Oom.dot
     (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 59) q349 q19)) → Oom.Miss true (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 99) q349 q328)) → False) (q2059 : Oom.Miss false q309) (q2060 : Oom.Miss false q1734)
     (q2061 : Oom.Miss true q1735) (q2062 : Oom.Miss true q1737) (q2063 : Oom.Miss true q1738) (q2064 : Oom.Miss true q1739) (q2065 : Oom.Miss true q1740) (q2066 : Oom.Miss true (Oom.dot (Int.ofNat 398) Oom.dotU (Oom.dot
     (Int.negSucc 499) q327 q25))) (q2067 : Oom.Miss true (Oom.dot (Int.ofNat 398) Oom.dotU (Oom.dot (Int.negSucc 499) q327 q858))) (q2068 : Oom.Miss true (Oom.dot (Int.ofNat 398) Oom.dotU (Oom.dot (Int.negSucc 499) q327 q29)))
     (q2069 : Oom.Miss true (Oom.dot (Int.ofNat 480) Oom.dotU (Oom.dot (Int.negSucc 499) q327 q31))) (q2070 : Oom.Miss true (Oom.dot (Int.ofNat 640) Oom.dotU (Oom.dot (Int.negSucc 499) q327 q135))) (q2071 : Oom.Miss true (Oom.dot
     (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 59) q327 q19))) (q2072 : Oom.Miss true (Oom.dot (Int.ofNat 640) Oom.dotU (Oom.dot (Int.negSucc 419) q327 q29))) => have q2075 := (fun (q2073 : Oom.Miss true q1785) =>
     q2057 q2059 q2060 q2061 q2062 q2063 q2064 q2073 q2065 :); have q2106 := (fun (q2076 : Oom.Holds true q1785) => have q2080 := (Oom.fuse_pos _ _ _ _ _ _ q2079 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2066 q2076 :); have q2084 := (Oom.fuse_pos _ _ _ _ _ _ q2083 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2067 q2076 :); have q2088 := (Oom.fuse_pos _ _ _ _ _ _ q2087
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2068 q2076 :); have q2092 := (Oom.fuse_pos _ _ _ _ _ _ q2091 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2069 q2076 :);
     have q2096 := (Oom.fuse_pos _ _ _ _ _ _ q2095 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2070 q2076 :); have q2100 := (Oom.fuse_pos _ _ _ _ _ _ q2099 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2071 q2076 :); have q2104 := (Oom.fuse_pos _ _ _ _ _ _ q2103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2072 q2076 :);
     (q2058 q2059 q2080 q2084 q2088 q2092 q2096 q2100 q2104 :) :); (Oom.pivot _ _ q2075 q2106 :)
   have q2113 := fun (q1 : Nat.lt q4 q11) => have q729 := (fun (q724 : Oom.Miss true q727) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q725 q708 _ q726 rfl) q724) :);
     have q841 := (Oom.combine _ _ _ q723 (Oom.FM.Forward.lift1 _ _ q729 q836) q840 :); have q843 := (Oom.combine _ _ _ q686 (Oom.combine _ _ _ q706 q841 q842) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q9)) :);
     have q844 := (Oom.combine _ _ _ q663 (@Oom.Laws.L_leRow q8 _ (@Oom.C.mul q2 q6)) q843 :); have q846 := (Oom.combine _ _ _ q624 (@Oom.Laws.L_leRow q607 _ (@Oom.C.add q5 _)) (Oom.combine _ _ _ q646 q844 (And.left q845)) :);
     have q848 := (Oom.combine _ _ _ q585 (Oom.combine _ _ _ q605 q846 q847) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q561)) :); have q849 := (Oom.combine _ _ _ q559 (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q848 :);
     have q851 := (Oom.combine _ _ _ q484 q507 (Oom.combine _ _ _ q538 q849 q850) :); have q852 := (Oom.combine _ _ _ q460 (Oom.Laws.L_leRow _ _ (Oom.C.self q2)) q851 :); have q853 := (Oom.combine _ _ _ q366
     (Oom.combine _ _ _ q412 q435 q852) (Oom.Laws.L_leRow _ _ (Oom.C.self E.b)) :); have q854 := (Oom.combine _ _ _ q347 q853 (Oom.Laws.L_leRow _ _ (Oom.C.self E.w)) :); have q1573 := (Oom.combine _ _ _ q1557
     (Oom.combine _ _ _ q1572 q729 q840) q842 :); have q1574 := (Oom.combine _ _ _ q1539 q1573 (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q9)) :); have q1575 := (Oom.combine _ _ _ q1517 (@Oom.Laws.L_leRow q8 _ (@Oom.C.mul q2 q6)) q1574 :);
     have q1576 := (Oom.combine _ _ _ q1481 (@Oom.Laws.L_leRow q607 _ (@Oom.C.add q5 _)) (Oom.combine _ _ _ q1502 q1575 (And.left q845)) :); have q1577 := (Oom.combine _ _ _ q1446 (Oom.combine _ _ _ q1465 q1576 q847)
     (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q561)) :); have q1578 := (Oom.combine _ _ _ q1421 (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q1577 :); have q1579 := (Oom.combine _ _ _ q1372 q507 (Oom.combine _ _ _ q1401 q1578 q850) :);
     have q1580 := (Oom.combine _ _ _ q1352 (Oom.Laws.L_leRow _ _ (Oom.C.self q2)) q1579 :); have q1581 := (Oom.combine _ _ _ q1282 q747 (Oom.combine _ _ _ q1330 q435 q1580) :); have q1582 := (Oom.combine _ _ _ q1199 q795
     (Oom.combine _ _ _ q1244 q759 q1581) :); have q1583 := (Oom.combine _ _ _ q1085 q1088 (Oom.combine _ _ _ q1140 q1141 q1582) :); have q1584 := (Oom.combine _ _ _ q970 (Oom.combine _ _ _ q412 q435 q852)
     (Oom.combine _ _ _ q1020 q791 q1583) :); have q1585 := (Oom.combine _ _ _ q917 (Oom.Laws.L_leRow _ _ (Oom.C.self E.w)) q1584 :); have q1586 := (Oom.combine _ _ _ q303 (Oom.combine _ _ _ q324 q325 q854)
     (Oom.combine _ _ _ q886 q887 q1585) :); have q1903 := (Oom.combine _ _ _ q1899 q1902 (Oom.combine _ _ _ q1140 q1141 q1582) :); have q1904 := (Oom.combine _ _ _ q1804 (Oom.combine _ _ _ q1849 q791 q1903) (Oom.Laws.L_leRow _ _
     (Oom.C.self E.b)) :); have q1905 := (Oom.combine _ _ _ q1730 q325 (Oom.combine _ _ _ q1783 q853 q1904) :); have q1959 := (Oom.combine _ _ _ q1927 q887 (Oom.combine _ _ _ q1958 q1584 q1904) :); have q2108 := (Oom.combine _ _ _ q2107
     (Oom.combine _ _ _ q1849 q791 q1903) (Oom.combine _ _ _ q1020 q791 q1583) :); have q2109 := (Oom.combine _ _ _ q1990 q887 (Oom.combine _ _ _ q2056 q1584 q2108) :); have q2110 := (Oom.combine _ _ _ q1672
     (Oom.combine _ _ _ q1704 q1905 q1959) q2109 :); have q2111 := (Oom.combine _ _ _ q237 (Oom.combine _ _ _ q264 q273 q1586) (Oom.combine _ _ _ q1623 q1624 q2110) :);
     (Oom.combine _ _ _ q108 (Oom.FM.Forward.lift1 _ _ q111 q130) (Oom.combine _ _ _ q174 q175 q2111) :)
   exact Nat.le_of_not_gt q2113)

lemma higher : E.X ≥ E.Y :=
  max_le (by unfold X; (set_option backward.isDefEq.respectTransparency false in
                        let q2 := Job.fuel E.toJob * (1 + E.w + E.b)
                        have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                        have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L (Job.fuel E.toJob)) (Int.ofNat 1) (Int.negSucc 0) rfl
                        let q5 := Oom.L q2
                        have q6 := Oom.fuse_cancel _ _ _ _ _ _ q4 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q7 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                        let q9 := Oom.L (1 + E.w + E.b)
                        let q10 := Oom.dot (Int.negSucc 0) (Oom.L (Job.fuel E.toJob)) Oom.dotZ
                        have q14 := fun (q8 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q9 q10)))) (q11 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q10)) (q12 : Oom.Miss false
                          (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q9 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q5 _ _ _
                          (@Oom.Order.step _ _ _ q9 _ q10 rfl) rfl) q8) q11 q12
                        have q15 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                        have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (Job.fuel E.toJob)) (Int.negSucc 0) (Int.negSucc 0) rfl
                        have q17 := Oom.fuse_left _ _ _ _ _ _ q16 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                        have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                        have q20 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + E.w + E.b))
                        have q21 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + E.w)))
                        have q22 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                        let q23 := Oom.L (1 + E.w)
                        have q24 := Oom.fuse_cancel _ _ _ _ _ _ q22 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                        have q26 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                        have q28 := Oom.fuse_pos _ _ _ _ _ _ q27 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                        have q29 := Oom.fuse_neg _ _ _ _ _ _ q25 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q28
                        have q30 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q21 q29
                        have q31 := Oom.fuse_cancel _ _ _ _ _ _ q3 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                        have q33 := Oom.fuse_pos _ _ _ _ _ _ q32 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q30)
                        have q34 := Oom.fuse_left _ _ _ _ _ _ q15 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
                        have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                        have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                        have q37 := Oom.fuse_neg _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q33
                        have q38 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) q23 Oom.dotZ)))) _ (And.left q20) q37
                        have q39 := Oom.fuse_cancel _ _ _ _ _ _ q3 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                        have q41 := Oom.fuse_pos _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q38)
                        have q42 := Oom.fuse_neg _ _ _ _ _ _ q19 rfl rfl rfl false false q41
                        have q43 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L (Job.fuel E.toJob)) (Int.negSucc 0) (Int.ofNat 1) rfl
                        have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                        let q47 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 q10)
                        have q51 := fun (q1 : Nat.lt q2 (Job.fuel E.toJob)) => have q45 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q46 := (Oom.fuse_pos _ _ _ _ _ _ q44 rfl rfl rfl false _
                          (Oom.miss_neg false (Int.negSucc 0) rfl) q45 :); have q48 := (Oom.FM.Forward.constImp (Oom.Miss false q47) _ q46 :); have q49 := (Oom.FM.Forward.lift3 _ _ _ _ q14 q42 q48 (@Oom.FM.Forward.constImp _ _
                          (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q39 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                          (Oom.FM.Forward.toHolds _ _ q38))) :); have q50 := (Oom.fuse_pos _ _ _ _ _ _ q7 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q49) :); (And.left (Oom.Laws.L_ltRow _ _ q1) q50 :)
                        exact Nat.le_of_not_gt q51)) (by (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                          have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L (X E)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L (Nat.clog 2 (X E))) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q5 := Oom.fuse_both _ _ _ _ _ _ q4 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q10 := fun (q1 : Nat.lt (X E) (Nat.clog 2 (X E))) => have q8 := (fun (q6 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (X E)))
                                                            (Oom.dot (Int.negSucc 0) (Oom.L (X E)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q6) :);
                                                            have q9 := (Oom.fuse_pos _ _ _ _ _ _ q5 rfl rfl rfl false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q8) :); (Oom.Laws.L_leRow _ _ (Oom.C.self (X E)) q9 :)
                                                          exact Nat.le_of_not_gt q10))

lemma logX : Nat.clog 2 E.X ≤ E.Y := le_max_right ..

lemma power : E.Y ≥ 2 ^ shield 500 := by unfold Y; (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := max (Job.fuel E.toJob) (Nat.clog 2 (X E))
                                                    have q3 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 500 :))
                                                    have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                    have q5 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.V (shield 500)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q6 := Oom.fuse_cancel _ _ _ _ _ _ q5 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q7 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.ofNat 500) (Int.negSucc 499) (@Eq.refl ℤ (Int.negSucc 499))
                                                    have q8 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 500) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 500)) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (shield_eq 500)))
                                                    have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                    have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.V (shield 500)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.negSucc 499) (Int.ofNat 500) (Int.ofNat 0) rfl
                                                    have q12 := Oom.fuse_pos _ _ _ _ _ _ q11 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q8
                                                    have q13 := Oom.fuse_neg _ _ _ _ _ _ q7 rfl rfl rfl false false q12
                                                    let q15 := Oom.L q2
                                                    have q18 := And.left (Oom.Laws.L_max_lo _ _ _ (@Eq.refl ℕ q2))
                                                    have q21 := fun (q19 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Job.fuel E.toJob)) (Oom.dot (Int.negSucc 0) (Oom.L
                                                      (2 ^ shield 520)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Job.fuel_large E.toJob) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q19)
                                                    have q22 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 520 :))
                                                    have q23 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 519) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 520)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 520)))
                                                    have q24 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.V (shield 520)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                    have q26 := Oom.fuse_pos _ _ _ _ _ _ q25 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q23
                                                    have q27 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.V (shield 520)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L (2 ^ shield 520) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                                    have q30 := Oom.fuse_neg _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q26
                                                    have q31 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 520)) (Oom.dot (Int.negSucc 0) (Oom.V
                                                      (shield 520)) Oom.dotZ))) :) _ q22 q30
                                                    have q32 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                    have q34 := Oom.fuse_pos _ _ _ _ _ _ q33 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q31)
                                                    have q35 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 (Oom.L (Job.fuel E.toJob)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                                    have q38 := Oom.fuse_neg _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q34
                                                    have q39 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q21 q38)
                                                    have q40 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L (Job.fuel E.toJob)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                    have q42 := Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q39
                                                    have q43 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L (Job.fuel E.toJob)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                                    have q46 := Oom.fuse_neg _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q42
                                                    have q47 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q15 (Oom.dot (Int.negSucc 0) (Oom.L (Job.fuel E.toJob)) Oom.dotZ)))) _ q18 q46
                                                    have q48 := Oom.fuse_cancel _ _ _ _ _ _ q9 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                                                    have q50 := Oom.fuse_pos _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q47)
                                                    have q51 := Oom.fuse_left _ _ _ _ _ _ q4 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L (2 ^ shield 500) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                                                    have q54 := Oom.fuse_neg _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q50
                                                    have q56 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
                                                    have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 500) (Int.negSucc 519) (Int.negSucc 0) rfl
                                                    have q61 := fun (q1 : (Nat.lt q2 (2 ^ shield 500) :)) => have q17 := (fun (q14 : (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 500)) (Oom.dot
                                                      (Int.negSucc 0) q15 Oom.dotZ))) :)) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q15 _ _ _ rfl) q14) :); have q55 := (Oom.FM.Forward.toHolds _ _
                                                      (Oom.FM.Forward.lift1 _ _ q17 q54) :); have q59 := (Oom.fuse_pos _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true
                                                      (Int.negSucc 0) rfl) q55 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 500)) (Oom.dot (Int.ofNat 1) (Oom.V
                                                                                      (shield 500)) Oom.dotZ))) :) _ q3 q13 q59 :)
                                                    exact Nat.le_of_not_gt q61)

lemma cover : E.toJob.base ≤ E.Y := E.toJob.base_fuel.trans (le_max_left ..)

lemma bases : E.s ≤ E.toJob.base := by unfold Job.base; (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := E.toJob
                                                         let q3 := 2 ^ shield 520 + q2.s
                                                         let q4 := q3 + Nat.card q2.D
                                                         let q5 := q4 + Nat.card q2.M.A
                                                         let q6 := q5 + q2.N
                                                         let q7 := q6 + Market.denom q2.M
                                                         let q8 := q7 + ∑ a, Int.natAbs (Market.coin q2.M a)
                                                         let q10 := Oom.L q3
                                                         let q11 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) (Oom.L q2.s) Oom.dotZ))
                                                         let q13 := Oom.dot (Int.ofNat 1) (Oom.L q2.s) Oom.dotZ
                                                         have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                         have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L q2.s) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q23 := fun (q9 : Oom.Miss false q11 → False) (q12 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 q13)) → False) => have q21 := (fun
                                                           (q15 : Oom.Holds false q11) => have q20 := (Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl true _ Oom.miss_zero q15 :); (q12 q20 :) :);
                                                           (Oom.pivot _ _ (fun (q14 : Oom.Miss false q11) => q9 q14) q21 :)
                                                         have q24 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q3))
                                                         let q26 := Oom.L q4
                                                         let q27 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.negSucc 0) q10 Oom.dotZ))
                                                         have q32 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.L q2.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q33 := Oom.fuse_right _ _ _ _ _ _ q32 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q39 := fun (q25 : Oom.Miss false q27 → False) (q28 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q26 q13)) → False) (q29 : Oom.Miss true (Oom.dot
                                                           (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 q13))) => have q37 := (fun (q31 : Oom.Holds false q27) =>
                                                           have q36 := (Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ q29 q31 :); (q28 q36 :) :); (Oom.pivot _ _ (fun (q30 : Oom.Miss false q27) => q25 q30) q37 :)
                                                         have q40 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q4))
                                                         let q42 := Oom.L q5
                                                         let q43 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q42 (Oom.dot (Int.negSucc 0) q26 Oom.dotZ))
                                                         have q48 := Oom.fuse_right _ _ _ _ _ _ q32 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q42 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q54 := fun (q41 : Oom.Miss false q43 → False) (q44 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 q13)) → False) (q45 : Oom.Miss true (Oom.dot
                                                           (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q26 q13))) => have q52 := (fun (q47 : Oom.Holds false q43) => have q51 := (Oom.fuse_pos _ _ _ _ _ _ q50 (@Eq.refl Bool true)
                                                           (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q45 q47 :); (q44 q51 :) :); (Oom.pivot _ _ (fun (q46 : Oom.Miss false q43) => q41 q46) q52 :)
                                                         have q55 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q5))
                                                         let q57 := Oom.L q6
                                                         let q58 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q57 (Oom.dot (Int.negSucc 0) q42 Oom.dotZ))
                                                         have q63 := Oom.fuse_right _ _ _ _ _ _ q32 q42 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 q57 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q69 := fun (q56 : Oom.Miss false q58 → False) (q59 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q57 q13)) → False) (q60 : Oom.Miss true (Oom.dot
                                                           (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 q13))) => have q67 := (fun (q62 : Oom.Holds false q58) => have q66 := (Oom.fuse_pos _ _ _ _ _ _ q65 (@Eq.refl Bool true)
                                                           (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q60 q62 :); (q59 q66 :) :); (Oom.pivot _ _ (fun (q61 : Oom.Miss false q58) => q56 q61) q67 :)
                                                         have q70 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q6))
                                                         let q72 := Oom.L q7
                                                         let q73 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q72 (Oom.dot (Int.negSucc 0) q57 Oom.dotZ))
                                                         have q78 := Oom.fuse_right _ _ _ _ _ _ q32 q57 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q72 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q84 := fun (q71 : Oom.Miss false q73 → False) (q74 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q72 q13)) → False) (q75 : Oom.Miss true (Oom.dot
                                                           (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q57 q13))) => have q82 := (fun (q77 : Oom.Holds false q73) => have q81 := (Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true)
                                                           (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q75 q77 :); (q74 q81 :) :); (Oom.pivot _ _ (fun (q76 : Oom.Miss false q73) => q71 q76) q82 :)
                                                         have q85 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q7))
                                                         let q87 := Oom.L q8
                                                         let q88 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q87 (Oom.dot (Int.negSucc 0) q72 Oom.dotZ))
                                                         have q93 := Oom.fuse_right _ _ _ _ _ _ q32 q72 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q99 := fun (q86 : Oom.Miss false q88 → False) (q89 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q87 q13)) → False) (q90 : Oom.Miss true (Oom.dot
                                                           (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q72 q13))) => have q97 := (fun (q92 : Oom.Holds false q88) => have q96 := (Oom.fuse_pos _ _ _ _ _ _ q95 (@Eq.refl Bool true)
                                                           (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q90 q92 :); (q89 q96 :) :); (Oom.pivot _ _ (fun (q91 : Oom.Miss false q88) => q86 q91) q97 :)
                                                         have q103 := fun (q1 : Nat.lt q8 q2.s) => have q100 := (Oom.combine _ _ _ q99 (And.left (@Oom.Laws.L_add_lo q7 _ q8 rfl)) (And.left (Oom.Laws.L_ltRow _ _ q1)) :);
                                                           have q101 := (Oom.combine _ _ _ q69 q70 (Oom.combine _ _ _ q84 q85 q100) :); have q102 := (Oom.combine _ _ _ q39 q40 (Oom.combine _ _ _ q54 q55 q101) :);
                                                           (Oom.combine _ _ _ q23 q24 q102 :)
                                                         exact Nat.le_of_not_gt q103)

lemma baseD : Nat.card E.D ≤ E.toJob.base := by unfold Job.base; (set_option backward.isDefEq.respectTransparency false in
                                                                  let q2 := Nat.card E.D
                                                                  let q3 := 2 ^ shield 520 + E.s + q2
                                                                  let q4 := q3 + Nat.card E.M.A
                                                                  let q5 := q4 + E.N
                                                                  let q6 := q5 + Market.denom E.M
                                                                  let q7 := q6 + ∑ a, Int.natAbs (Market.coin E.M a)
                                                                  let q9 := Oom.L q3
                                                                  let q10 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))
                                                                  let q12 := Oom.dot (Int.ofNat 1) (Oom.L q2) Oom.dotZ
                                                                  have q15 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                  have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                  have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q22 := fun (q8 : Oom.Miss false q10 → False) (q11 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q9 q12)) → False) => have q20 := (fun
                                                                    (q14 : Oom.Holds false q10) => have q19 := (Oom.fuse_pos _ _ _ _ _ _ q18 rfl rfl rfl true _ Oom.miss_zero q14 :); (q11 q19 :) :);
                                                                    (Oom.pivot _ _ (fun (q13 : Oom.Miss false q10) => q8 q13) q20 :)
                                                                  let q24 := Oom.L q4
                                                                  let q25 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q24 (Oom.dot (Int.negSucc 0) q9 Oom.dotZ))
                                                                  have q30 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                  have q31 := Oom.fuse_right _ _ _ _ _ _ q30 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                  have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q37 := fun (q23 : Oom.Miss false q25 → False) (q26 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q24 q12)) → False) (q27 : Oom.Miss true
                                                                    (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q9 q12))) => have q35 := (fun (q29 : Oom.Holds false q25) =>
                                                                    have q34 := (Oom.fuse_pos _ _ _ _ _ _ q33 rfl rfl rfl true _ q27 q29 :); (q26 q34 :) :); (Oom.pivot _ _ (fun (q28 : Oom.Miss false q25) => q23 q28) q35 :)
                                                                  have q38 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q4))
                                                                  let q40 := Oom.L q5
                                                                  let q41 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q40 (Oom.dot (Int.negSucc 0) q24 Oom.dotZ))
                                                                  have q46 := Oom.fuse_right _ _ _ _ _ _ q30 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                  have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q40 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q52 := fun (q39 : Oom.Miss false q41 → False) (q42 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q40 q12)) → False) (q43 : Oom.Miss true
                                                                    (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q24 q12))) => have q50 := (fun (q45 : Oom.Holds false q41) => have q49 := (Oom.fuse_pos _ _ _ _ _ _ q48
                                                                    (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q43 q45 :); (q42 q49 :) :); (Oom.pivot _ _ (fun (q44 : Oom.Miss false q41) => q39 q44) q50 :)
                                                                  have q53 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q5))
                                                                  let q55 := Oom.L q6
                                                                  let q56 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q55 (Oom.dot (Int.negSucc 0) q40 Oom.dotZ))
                                                                  have q61 := Oom.fuse_right _ _ _ _ _ _ q30 q40 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                  have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q55 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q67 := fun (q54 : Oom.Miss false q56 → False) (q57 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q55 q12)) → False) (q58 : Oom.Miss true
                                                                    (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q40 q12))) => have q65 := (fun (q60 : Oom.Holds false q56) => have q64 := (Oom.fuse_pos _ _ _ _ _ _ q63
                                                                    (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q58 q60 :); (q57 q64 :) :); (Oom.pivot _ _ (fun (q59 : Oom.Miss false q56) => q54 q59) q65 :)
                                                                  have q68 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q6))
                                                                  let q70 := Oom.L q7
                                                                  let q71 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q70 (Oom.dot (Int.negSucc 0) q55 Oom.dotZ))
                                                                  have q76 := Oom.fuse_right _ _ _ _ _ _ q30 q55 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                  have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q82 := fun (q69 : Oom.Miss false q71 → False) (q72 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q70 q12)) → False) (q73 : Oom.Miss true
                                                                    (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q55 q12))) => have q80 := (fun (q75 : Oom.Holds false q71) => have q79 := (Oom.fuse_pos _ _ _ _ _ _ q78
                                                                    (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q73 q75 :); (q72 q79 :) :); (Oom.pivot _ _ (fun (q74 : Oom.Miss false q71) => q69 q74) q80 :)
                                                                  have q86 := fun (q1 : Nat.lt q7 q2) => have q83 := (Oom.combine _ _ _ q82 (And.left (@Oom.Laws.L_add_lo q6 _ q7 rfl)) (And.left (Oom.Laws.L_ltRow _ _ q1)) :);
                                                                    have q84 := (Oom.combine _ _ _ q52 q53 (Oom.combine _ _ _ q67 q68 q83) :);
                                                                    (Oom.combine _ _ _ q22 (And.right (@Oom.Laws.L_add_lo _ q2 q3 rfl)) (Oom.combine _ _ _ q37 q38 q84) :)
                                                                  exact Nat.le_of_not_gt q86)

lemma baseA : Nat.card E.M.A ≤ E.toJob.base := by unfold Job.base; (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := Nat.card E.M.A
                                                                    let q3 := 2 ^ shield 520 + E.s + Nat.card E.D + q2
                                                                    let q4 := q3 + E.N
                                                                    let q5 := q4 + Market.denom E.M
                                                                    let q6 := q5 + ∑ a, Int.natAbs (Market.coin E.M a)
                                                                    let q8 := Oom.L q3
                                                                    let q9 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))
                                                                    let q11 := Oom.dot (Int.ofNat 1) (Oom.L q2) Oom.dotZ
                                                                    have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                    have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q21 := fun (q7 : Oom.Miss false q9 → False) (q10 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 q11)) → False) => have q19 := (fun
                                                                      (q13 : Oom.Holds false q9) => have q18 := (Oom.fuse_pos _ _ _ _ _ _ q17 rfl rfl rfl true _ Oom.miss_zero q13 :); (q10 q18 :) :);
                                                                      (Oom.pivot _ _ (fun (q12 : Oom.Miss false q9) => q7 q12) q19 :)
                                                                    let q23 := Oom.L q4
                                                                    let q24 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.negSucc 0) q8 Oom.dotZ))
                                                                    have q29 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q30 := Oom.fuse_right _ _ _ _ _ _ q29 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q36 := fun (q22 : Oom.Miss false q24 → False) (q25 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 q11)) → False) (q26 : Oom.Miss true
                                                                      (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 q11))) => have q34 := (fun (q28 : Oom.Holds false q24) =>
                                                                      have q33 := (Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ q26 q28 :); (q25 q33 :) :); (Oom.pivot _ _ (fun (q27 : Oom.Miss false q24) => q22 q27) q34 :)
                                                                    have q37 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q4))
                                                                    let q39 := Oom.L q5
                                                                    let q40 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q39 (Oom.dot (Int.negSucc 0) q23 Oom.dotZ))
                                                                    have q45 := Oom.fuse_right _ _ _ _ _ _ q29 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q39 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q51 := fun (q38 : Oom.Miss false q40 → False) (q41 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q39 q11)) → False) (q42 : Oom.Miss true
                                                                      (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 q11))) => have q49 := (fun (q44 : Oom.Holds false q40) => have q48 := (Oom.fuse_pos _ _ _ _ _ _ q47
                                                                      (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q42 q44 :); (q41 q48 :) :); (Oom.pivot _ _ (fun (q43 : Oom.Miss false q40) => q38 q43) q49 :)
                                                                    have q52 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q5))
                                                                    let q54 := Oom.L q6
                                                                    let q55 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q54 (Oom.dot (Int.negSucc 0) q39 Oom.dotZ))
                                                                    have q60 := Oom.fuse_right _ _ _ _ _ _ q29 q39 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q66 := fun (q53 : Oom.Miss false q55 → False) (q56 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 q11)) → False) (q57 : Oom.Miss true
                                                                      (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q39 q11))) => have q64 := (fun (q59 : Oom.Holds false q55) => have q63 := (Oom.fuse_pos _ _ _ _ _ _ q62
                                                                      (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q57 q59 :); (q56 q63 :) :); (Oom.pivot _ _ (fun (q58 : Oom.Miss false q55) => q53 q58) q64 :)
                                                                    have q70 := fun (q1 : Nat.lt q6 q2) => have q67 := (Oom.combine _ _ _ q66 (And.left (@Oom.Laws.L_add_lo q5 _ q6 rfl)) (And.left (Oom.Laws.L_ltRow _ _ q1)) :);
                                                                      have q68 := (Oom.combine _ _ _ q36 q37 (Oom.combine _ _ _ q51 q52 q67) :); (Oom.combine _ _ _ q21 (And.right (@Oom.Laws.L_add_lo _ q2 q3 rfl)) q68 :)
                                                                    exact Nat.le_of_not_gt q70)

lemma baseN : E.N ≤ E.toJob.base := by unfold Job.base; (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := E.N
                                                         let q3 := 2 ^ shield 520 + E.s + Nat.card E.D + Nat.card E.M.A + q2
                                                         let q4 := q3 + Market.denom E.M
                                                         let q5 := q4 + ∑ a, Int.natAbs (Market.coin E.M a)
                                                         let q7 := Oom.L q3
                                                         let q8 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))
                                                         have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                         have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q19 := fun (q6 : Oom.Miss false q8 → False) (q9 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 (Oom.dot (Int.ofNat 1)
                                                           (Oom.L q2) Oom.dotZ))) → False) => have q17 := (fun (q11 : Oom.Holds false q8) => have q16 := (Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl true _ Oom.miss_zero q11 :); (q9 q16 :) :);
                                                           (Oom.pivot _ _ (fun (q10 : Oom.Miss false q8) => q6 q10) q17 :)
                                                         let q21 := Oom.L q4
                                                         let q22 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.negSucc 0) q7 Oom.dotZ))
                                                         have q27 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q28 := Oom.fuse_right _ _ _ _ _ _ q27 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q34 := fun (q20 : Oom.Miss false q22 → False) (q23 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 (Oom.dot (Int.ofNat 1)
                                                           (Oom.L q2) Oom.dotZ))) → False) (q24 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 (Oom.dot (Int.ofNat 1) (Oom.L q2) Oom.dotZ)))) => have q32 := (fun
                                                           (q26 : Oom.Holds false q22) => have q31 := (Oom.fuse_pos _ _ _ _ _ _ q30 rfl rfl rfl true _ q24 q26 :); (q23 q31 :) :);
                                                           (Oom.pivot _ _ (fun (q25 : Oom.Miss false q22) => q20 q25) q32 :)
                                                         have q35 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q4))
                                                         let q37 := Oom.L q5
                                                         let q38 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.negSucc 0) q21 Oom.dotZ))
                                                         have q43 := Oom.fuse_right _ _ _ _ _ _ q27 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q49 := fun (q36 : Oom.Miss false q38 → False) (q39 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q37 (Oom.dot (Int.ofNat 1)
                                                           (Oom.L q2) Oom.dotZ))) → False) (q40 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 (Oom.dot (Int.ofNat 1) (Oom.L q2) Oom.dotZ)))) => have q47 := (fun
                                                           (q42 : Oom.Holds false q38) => have q46 := (Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q40 q42 :); (q39 q46 :) :);
                                                           (Oom.pivot _ _ (fun (q41 : Oom.Miss false q38) => q36 q41) q47 :)
                                                         have q52 := fun (q1 : Nat.lt q5 q2) => have q50 := (Oom.combine _ _ _ q49 (And.left (@Oom.Laws.L_add_lo q4 _ q5 rfl)) (And.left (Oom.Laws.L_ltRow _ _ q1)) :);
                                                           (Oom.combine _ _ _ q19 (And.right (@Oom.Laws.L_add_lo _ q2 q3 rfl)) (Oom.combine _ _ _ q34 q35 q50) :)
                                                         exact Nat.le_of_not_gt q52)

lemma basedenom : E.M.denom ≤ E.toJob.base := by unfold Job.base; (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := Market.denom E.M
                                                                   let q3 := 2 ^ shield 520 + E.s + Nat.card E.D + Nat.card E.M.A + E.N + q2
                                                                   let q4 := q3 + ∑ a, Int.natAbs (Market.coin E.M a)
                                                                   let q6 := Oom.L q3
                                                                   let q7 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))
                                                                   have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                   have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                   have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                   have q18 := fun (q5 : Oom.Miss false q7 → False) (q8 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1)
                                                                     (Oom.L q2) Oom.dotZ))) → False) => have q16 := (fun (q10 : Oom.Holds false q7) => have q15 := (Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ Oom.miss_zero q10 :);
                                                                     (q8 q15 :) :); (Oom.pivot _ _ (fun (q9 : Oom.Miss false q7) => q5 q9) q16 :)
                                                                   let q20 := Oom.L q4
                                                                   let q21 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))
                                                                   have q26 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q27 := Oom.fuse_right _ _ _ _ _ _ q26 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                   have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q20 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                   have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                   have q33 := fun (q19 : Oom.Miss false q21 → False) (q22 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.ofNat 1)
                                                                     (Oom.L q2) Oom.dotZ))) → False) (q23 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) (Oom.L q2) Oom.dotZ)))) =>
                                                                     have q31 := (fun (q25 : Oom.Holds false q21) => have q30 := (Oom.fuse_pos _ _ _ _ _ _ q29 rfl rfl rfl true _ q23 q25 :); (q22 q30 :) :);
                                                                     (Oom.pivot _ _ (fun (q24 : Oom.Miss false q21) => q19 q24) q31 :)
                                                                   have q36 := fun (q1 : Nat.lt q4 q2) => have q34 := (Oom.combine _ _ _ q33 (And.left (@Oom.Laws.L_add_lo q3 _ q4 rfl)) (And.left (Oom.Laws.L_ltRow _ _ q1)) :);
                                                                     (Oom.combine _ _ _ q18 (And.right (@Oom.Laws.L_add_lo _ q2 q3 rfl)) q34 :)
                                                                   exact Nat.le_of_not_gt q36)

lemma baseCoin (a) : (E.M.coin a).natAbs ≤ E.toJob.base :=
  (le_qty (fun i => (E.M.coin i).natAbs) a).trans (Nat.le_add_left ..)

lemma cellWidth (i j) : (E.T.req i).width j ≤ E.s :=
  ((E.T.req i).width_le _).trans (E.runs.fits i).mass

lemma mark : E.r.mark ≤ E.w := E.r.mark_le.trans E.mass

lemma oracle {A B : Type} [Bus A] [Finite A] [Finite (Pin A)] [Bus B] [Finite (Pin B)]
    (f : A → B) (hx : width A ≤ E.toJob.base ^ 6) (hy : width B ≤ E.toJob.base ^ 6) :
    Gates f (E.Y ^ 4) := by
  have p : E.toJob.base ^ 6 ≤ E.Y := Nat.lt_two_pow_self.le.trans (le_max_left ..)
  have a : Nat.card A ≤ E.Y :=
    (Bus.card A).trans ((Nat.pow_le_pow_right (by decide) hx).trans (le_max_left ..))
  have x := hx.trans p
  have y := hy.trans p
  exact (Gates.truth f).le (by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 _ _ qi2 _
                                let q2 := 64 * (1 + Nat.card A) * (width B + width A)
                                let q4 := Oom.L (width A)
                                let q5 := Oom.dot (Int.ofNat 1) q4 Oom.dotZ
                                let q6 := Oom.dot (Int.negSucc 1491) Oom.dotU q5
                                let q8 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 3) q4 Oom.dotZ)
                                let q9 := Oom.dot (Int.negSucc 0) q4 Oom.dotZ
                                let q10 := Oom.dot (Int.ofNat 4) Oom.dotU q9
                                let q11 := Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 2) q4 Oom.dotZ)
                                have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5969)
                                have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q4 (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.negSucc 0) (Int.negSucc 1491) (Int.negSucc 0) rfl
                                have q18 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1488)
                                have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 4) (Int.negSucc 1491) (Int.negSucc 0) rfl
                                have q22 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4468)
                                have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q4 (Int.negSucc 2) (Int.ofNat 1) rfl
                                have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 8) (Int.negSucc 1491) (Int.negSucc 0) rfl
                                have q26 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 12) (Int.ofNat 17873)
                                have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q4 (Int.negSucc 11) (Int.ofNat 1) rfl
                                have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 31) (Int.negSucc 1491) (Int.negSucc 0) rfl
                                have q30 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 13396)
                                have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q4 (Int.negSucc 8) (Int.ofNat 1) rfl
                                have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 32) (Int.negSucc 1491) (Int.negSucc 0) rfl
                                have q34 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 11) (Int.ofNat 16372)
                                have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q4 (Int.negSucc 10) (Int.ofNat 1) rfl
                                have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 40) (Int.negSucc 1491) (Int.negSucc 0) rfl
                                have q40 := fun (q3 : Oom.Miss true q6 → False) (q7 : Oom.Miss true q8 → Oom.Miss true q10 → Oom.Miss true q11 → Oom.Miss true (Oom.dot (Int.ofNat 31) Oom.dotU (Oom.dot
                                  (Int.negSucc 11) q4 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 32) Oom.dotU (Oom.dot (Int.negSucc 8) q4 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot
                                  (Int.negSucc 10) q4 Oom.dotZ)) → False) => have q38 := (fun (q13 : Oom.Holds true q6) => have q17 := (Oom.fuse_pos _ _ _ _ _ _ q16 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q13 :);
                                  have q21 := (Oom.fuse_pos _ _ _ _ _ _ q20 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q13 :); have q25 := (Oom.fuse_pos _ _ _ _ _ _ q24 rfl rfl rfl true _ (Oom.miss_neg true
                                  (Int.negSucc 0) rfl) q13 :); have q29 := (Oom.fuse_pos _ _ _ _ _ _ q28 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q13 :); have q33 := (Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _
                                  (Oom.miss_neg true (Int.negSucc 0) rfl) q13 :); have q37 := (Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q13 :); (q7 q17 q21 q25 q29 q33 q37 :) :);
                                  (Oom.pivot _ _ (fun (q12 : Oom.Miss true q6) => q3 q12) q38 :)
                                let q42 := Oom.L (width B)
                                let q43 := Oom.dot (Int.ofNat 1) q42 Oom.dotZ
                                let q44 := Oom.dot (Int.negSucc 1491) Oom.dotU q43
                                have q49 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                                have q50 := Oom.fuse_left _ _ _ _ _ _ q49 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q42 (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 8) (Int.negSucc 1491) (Int.negSucc 5959) rfl
                                have q55 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1)
                                have q56 := Oom.fuse_left _ _ _ _ _ _ q55 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 q42 (Int.negSucc 2) (Int.ofNat 1) rfl
                                have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 8) (Int.negSucc 1491) (Int.negSucc 4467) rfl
                                have q64 := fun (q41 : Oom.Miss true q44 → Oom.Miss true q6 → False) (q45 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 3) q42 Oom.dotZ)) → Oom.Miss true (Oom.dot
                                  (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 2) q42 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 3) q42 q5)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
                                  (Int.negSucc 0) q42 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 2) q42 q5)) → False) (q46 : Oom.Miss true q6) => have q53 := (Oom.weaken true true (Int.negSucc 5959)
                                  (Int.negSucc 1491) q5 rfl q46 :); have q59 := (Oom.weaken true true (Int.negSucc 4467) (Int.negSucc 1491) q5 rfl q46 :); have q62 := (fun (q48 : Oom.Holds true q44) =>
                                  have q54 := (Oom.fuse_pos _ _ _ _ _ _ q52 rfl rfl rfl true _ q53 q48 :); have q60 := (Oom.fuse_pos _ _ _ _ _ _ q58 rfl rfl rfl true _ q59 q48 :); (q45 (@Oom.fuse_pos _ _ _ _ q44 _
                                  (@Oom.fuse_both _ _ _ _ q43 _ (@Oom.fuse_cancel _ _ _ _ _ _ q14 q42 _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48) (@Oom.fuse_pos _ _ _ _ q44 _
                                  (@Oom.fuse_both _ _ _ _ q43 _ (@Oom.fuse_cancel _ _ _ _ _ _ q22 q42 _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48) q54 (@Oom.fuse_pos _ _ _ _ q44 _
                                  (@Oom.fuse_both _ _ _ _ q43 _ (@Oom.fuse_cancel _ _ _ _ _ _ q18 q42 _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q48) q60 :) :);
                                  (Oom.pivot _ _ (fun (q47 : Oom.Miss true q44) => q41 q47 q46) q62 :)
                                have q72 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 2001)
                                have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (2 ^ shield 500) :) (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                have q77 := Oom.fuse_left _ _ _ _ _ _ q49 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 (Oom.L (2 ^ shield 500) :) (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 8) (Int.negSucc 499) (Int.negSucc 1991) rfl
                                have q81 := Oom.fuse_left _ _ _ _ _ _ q55 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 (Oom.L (2 ^ shield 500) :) (Int.negSucc 2) (Int.ofNat 1) rfl
                                have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 8) (Int.negSucc 499) (Int.negSucc 1491) rfl
                                have q86 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L (2 ^ shield 500) :) (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 8) (Int.negSucc 499) (Int.negSucc 1991) rfl
                                have q89 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.L (2 ^ shield 500) :) (Int.negSucc 2) (Int.ofNat 1) rfl
                                have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 8) (Int.negSucc 499) (Int.negSucc 1491) rfl
                                have q93 := fun (q65 : (Oom.Miss false (Oom.dot (Int.negSucc 499) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 500)) Oom.dotZ)) → False :)) (q66 : (Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU
                                  (Oom.dot (Int.negSucc 3) (Oom.L (2 ^ shield 500)) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 3) (Oom.L (2 ^ shield 500)) q43)) → Oom.Miss true (Oom.dot
                                  (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 3) (Oom.L (2 ^ shield 500)) q5)) → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 2) (Oom.L (2 ^ shield 500)) q43)) → Oom.Miss true (Oom.dot
                                  (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 2) (Oom.L (2 ^ shield 500)) q5)) → False :)) (q67 : Oom.Miss true q44) (q68 : Oom.Miss true q6) => have q70 := (fun (q69 : (Oom.Miss false (Oom.dot
                                  (Int.negSucc 499) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 500)) Oom.dotZ)) :)) => q65 q69 :); have q76 := (Oom.weaken true true (Int.negSucc 1991) (Int.negSucc 1491) q43 rfl q67 :);
                                  have q85 := (Oom.weaken true true (Int.negSucc 1991) (Int.negSucc 1491) q5 rfl q68 :); have q92 := (fun (q71 : (Oom.Holds false (Oom.dot (Int.negSucc 499) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                  (2 ^ shield 500)) Oom.dotZ)) :)) => have q75 := (Oom.fuse_pos _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q71 :);
                                  have q80 := (Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q76 q71 :); have q84 := (Oom.fuse_pos _ _ _ _ _ _ q83 (@Eq.refl Bool true)
                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q67 q71 :); have q88 := (Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q85 q71 :);
                                  have q91 := (Oom.fuse_pos _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q68 q71 :); (q66 q75 q80 q88 q84 q91 :) :); (Oom.pivot _ _ q70 q92 :)
                                have q94 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 500 :))
                                have q95 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                have q96 := Oom.fuse_left _ _ _ _ _ _ q95 (Oom.V (shield 500)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 (Oom.L (2 ^ shield 500) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                                have q99 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 499) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 500)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 500)))
                                have q100 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 (Oom.V (shield 500)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
                                have q103 := Oom.fuse_pos _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q99
                                have q104 := Oom.fuse_neg _ _ _ _ _ _ q98 rfl rfl rfl false false q103
                                have q105 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 500)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 500)) Oom.dotZ))) :) _ q94 q104
                                let q107 := Oom.L (Y E)
                                let q108 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q107 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 500)) Oom.dotZ))
                                let q110 := Oom.dot (Int.negSucc 3) q107 Oom.dotZ
                                let q111 := Oom.dot (Int.negSucc 0) Oom.dotU q110
                                let q112 := Oom.dot (Int.negSucc 3) q107 q43
                                let q113 := Oom.dot (Int.ofNat 8) Oom.dotU q112
                                let q114 := Oom.dot (Int.negSucc 3) q107 q5
                                let q115 := Oom.dot (Int.ofNat 8) Oom.dotU q114
                                have q123 := Oom.fuse_right _ _ _ _ _ _ q49 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 3) rfl
                                have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q107 (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                have q127 := Oom.fuse_right _ _ _ _ _ _ q77 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 3) rfl
                                have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 q107 (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                have q131 := Oom.fuse_right _ _ _ _ _ _ q50 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 3) rfl
                                have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 q107 (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                have q135 := Oom.fuse_right _ _ _ _ _ _ q81 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 2) rfl
                                have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 q107 (Int.negSucc 2) (Int.ofNat 1) rfl
                                have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                have q139 := Oom.fuse_right _ _ _ _ _ _ q56 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 2) rfl
                                have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q107 (Int.negSucc 2) (Int.ofNat 1) rfl
                                have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                have q145 := fun (q106 : Oom.Miss false q108 → False) (q109 : Oom.Miss true q111 → Oom.Miss true q113 → Oom.Miss true q115 → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot
                                  (Int.negSucc 2) q107 q43)) → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 2) q107 q5)) → False) (q116 : (Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 3)
                                  (Oom.L (2 ^ shield 500)) Oom.dotZ)) :)) (q117 : (Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 3) (Oom.L (2 ^ shield 500)) q43)) :)) (q118 : (Oom.Miss true (Oom.dot
                                  (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 3) (Oom.L (2 ^ shield 500)) q5)) :)) (q119 : (Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 2) (Oom.L (2 ^ shield 500)) q43)) :))
                                  (q120 : (Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 2) (Oom.L (2 ^ shield 500)) q5)) :)) => have q143 := (fun (q122 : Oom.Holds false q108) =>
                                  have q126 := (Oom.fuse_pos _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q116 q122 :); have q130 := (Oom.fuse_pos _ _ _ _ _ _ q129 (@Eq.refl Bool true)
                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q117 q122 :); have q134 := (Oom.fuse_pos _ _ _ _ _ _ q133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q118 q122 :);
                                  have q138 := (Oom.fuse_pos _ _ _ _ _ _ q137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q119 q122 :); have q142 := (Oom.fuse_pos _ _ _ _ _ _ q141 (@Eq.refl Bool true)
                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q120 q122 :); (q109 q126 q130 q134 q138 q142 :) :); (Oom.pivot _ _ (fun (q121 : Oom.Miss false q108) => q106 q121) q143 :)
                                have q148 := fun (q146 : Oom.Miss false q108) => Oom.Laws.L_leRow _ _ (power E) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q107 _ _ rfl) q146)
                                let q150 := Oom.L (Nat.card A)
                                let q151 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q150 (Oom.dot (Int.ofNat 1) q107 Oom.dotZ))
                                let q153 := Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q150 q112)
                                let q154 := Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q150 q114)
                                have q162 := Oom.fuse_left _ _ _ _ _ _ q100 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q163 := Oom.fuse_both _ _ _ _ _ _ q162 q107 (Int.negSucc 3) (Int.ofNat 1) (Int.negSucc 2) rfl
                                have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 q150 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                have q167 := Oom.fuse_left _ _ _ _ _ _ q100 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q168 := Oom.fuse_both _ _ _ _ _ _ q167 q107 (Int.negSucc 3) (Int.ofNat 1) (Int.negSucc 2) rfl
                                have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 q150 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                have q174 := fun (q149 : Oom.Miss false q151 → False) (q152 : Oom.Miss true q111 → Oom.Miss true q113 → Oom.Miss true q115 → Oom.Miss true q153 → Oom.Miss true q154 → False) (q155 : Oom.Miss true q111)
                                  (q156 : Oom.Miss true q113) (q157 : Oom.Miss true q115) (q158 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 2) q107 q43))) (q159 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU
                                  (Oom.dot (Int.negSucc 2) q107 q5))) => have q172 := (fun (q161 : Oom.Holds false q151) => have q166 := (Oom.fuse_pos _ _ _ _ _ _ q165 rfl rfl rfl true _ q158 q161 :);
                                  have q171 := (Oom.fuse_pos _ _ _ _ _ _ q170 rfl rfl rfl true _ q159 q161 :); (q152 q155 q156 q157 q166 q171 :) :); (Oom.pivot _ _ (fun (q160 : Oom.Miss false q151) => q149 q160) q172 :)
                                let q176 := Oom.dot (Int.ofNat 1) q150 Oom.dotZ
                                let q177 := Oom.dot (Int.ofNat 0) Oom.dotU q176
                                let q179 := Oom.dot (Int.negSucc 0) q150 Oom.dotZ
                                have q190 := fun (q175 : Oom.Miss true q111 → Oom.Miss true q113 → Oom.Miss true q115 → Oom.Miss true q177 → False) (q178 : Oom.Miss true (Oom.dot
                                  (Int.ofNat 0) Oom.dotU q179) → Oom.Miss true q111 → Oom.Miss true q153 → Oom.Miss true q154 → False) (q180 : Oom.Miss true q111) (q181 : Oom.Miss true q113) (q182 : Oom.Miss true q115)
                                  (q183 : Oom.Miss true q153) (q184 : Oom.Miss true q154) => have q186 := (fun (q185 : Oom.Miss true q177) => q175 q180 q181 q182 q185 :); have q189 := (fun (q187 : Oom.Holds true q177) => q178
                                  (@Oom.fuse_pos _ _ _ _ q177 _ (@Oom.fuse_both _ _ _ q179 q176 _ (@Oom.fuse_cancel _ _ _ _ _ _ q100 q150 _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                  (@Eq.refl Bool true) _ _ Oom.miss_zero q187) q180 q183 q184 :); (Oom.pivot _ _ q186 q189 :)
                                let q193 := Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 64) q176)
                                have q201 := Oom.fuse_left _ _ _ _ _ _ q100 q150 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 (Oom.L 64) (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                                have q207 := fun (q191 : Oom.Miss false (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 64) Oom.dotZ)) → False)
                                  (q192 : Oom.Miss true q111 → Oom.Miss true q113 → Oom.Miss true q115 → Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 64) Oom.dotZ)) → Oom.Miss true q193 → False)
                                  (q194 : Oom.Miss true q111) (q195 : Oom.Miss true q113) (q196 : Oom.Miss true q115) (q197 : Oom.Miss true q177) => have q199 := (fun (q198 : Oom.Miss false (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
                                  (Int.negSucc 0) (Oom.L 64) Oom.dotZ))) => q191 q198 :); have q206 := (fun (q200 : Oom.Holds false (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 64) Oom.dotZ))) =>
                                  have q204 := (Oom.fuse_pos _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q197 q200 :); (q192 q194 q195 q196 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                  (@Oom.fuse_cancel _ _ _ _ _ _ q100 _ _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero q200) q204 :) :); (Oom.pivot _ _ q199 q206 :)
                                have q208 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 64) 6 (@Eq.refl Bool true)
                                have q219 := Oom.fuse_left _ _ _ _ _ _ q100 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q220 := Oom.fuse_cancel _ _ _ _ _ _ q219 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
                                have q224 := fun (q209 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False)
                                  (q210 : Oom.Miss true q111 → Oom.Miss true q113 → Oom.Miss true q115 → Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) (Oom.dot (Int.ofNat 1)
                                  (Oom.L 64) Oom.dotZ))) → Oom.Miss true q193 → False) (q211 : Oom.Miss true q111) (q212 : Oom.Miss true q113) (q213 : Oom.Miss true q115) (q214 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot
                                  (Int.ofNat 1) (Oom.L 64) Oom.dotZ))) (q215 : Oom.Miss true q193) => have q217 := (fun (q216 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q209 q216 :);
                                  have q223 := (fun (q218 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q222 := (Oom.fuse_pos _ _ _ _ _ _ q221 (@Eq.refl Bool true)
                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q214 q218 :); (q210 q211 q212 q213 q222 q215 :) :); (Oom.pivot _ _ q217 q223 :)
                                have q225 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                let q227 := Oom.L (1 + Nat.card A)
                                let q228 := Oom.dot (Int.ofNat 1) q227 (Oom.dot (Int.ofNat 1) (Oom.L 64) Oom.dotZ)
                                let q229 := Oom.dot (Int.negSucc 6) Oom.dotU q228
                                have q239 := Oom.fuse_right _ _ _ _ _ _ q100 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q240 := Oom.fuse_left _ _ _ _ _ _ q239 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q241 := Oom.fuse_cancel _ _ _ _ _ _ q240 q227 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 1) (Int.negSucc 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                have q244 := Oom.fuse_right _ _ _ _ _ _ q201 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 q227 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 1) (Int.negSucc 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                have q249 := fun (q226 : Oom.Miss true q229 → Oom.Miss true q111 → Oom.Miss true q113 → Oom.Miss true q115 → False) (q230 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q227
                                  (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q227 q176)) → False) (q231 : Oom.Miss true q111) (q232 : Oom.Miss true q113)
                                  (q233 : Oom.Miss true q115) (q234 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) (Oom.dot (Int.ofNat 1) (Oom.L 64) Oom.dotZ)))) (q235 : Oom.Miss true q193) =>
                                  have q237 := (fun (q236 : Oom.Miss true q229) => q226 q236 q231 q232 q233 :); have q248 := (fun (q238 : Oom.Holds true q229) => have q243 := (Oom.fuse_pos _ _ _ _ _ _ q242 rfl rfl rfl false _ q234 q238 :);
                                  have q247 := (Oom.fuse_pos _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q235 q238 :); (q230 q243 q247 :) :); (Oom.pivot _ _ q237 q248 :)
                                let q251 := Oom.L (64 * (1 + Nat.card A))
                                let q252 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q251 q228)
                                let q253 := Oom.dot (Int.negSucc 0) q251 Oom.dotZ
                                let q254 := Oom.dot (Int.negSucc 0) Oom.dotU q253
                                let q261 := Oom.dot (Int.ofNat 7) Oom.dotU q253
                                have q262 := Oom.fuse_left _ _ _ _ _ _ q95 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q263 := Oom.fuse_left _ _ _ _ _ _ q262 q227 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q264 := Oom.fuse_cancel _ _ _ _ _ _ q263 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) rfl
                                have q267 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 8)
                                have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 0) rfl
                                have q273 := Oom.fuse_left _ _ _ _ _ _ q162 q107 (Int.negSucc 3) (Int.negSucc 3) rfl
                                have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 q251 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.ofNat 8) rfl
                                have q277 := Oom.fuse_left _ _ _ _ _ _ q167 q107 (Int.negSucc 3) (Int.negSucc 3) rfl
                                have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 q251 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.ofNat 8) rfl
                                have q282 := fun (q250 : Oom.Miss false q252 → Oom.Miss false q254 → False) (q255 : Oom.Miss true q111 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q251 q112)) → Oom.Miss true
                                  (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q251 q114)) → False) (q256 : Oom.Miss true q229) (q257 : Oom.Miss true q111) (q258 : Oom.Miss true q113) (q259 : Oom.Miss true q115) =>
                                  have q271 := (fun (q260 : Oom.Miss false q261) => have q266 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) q252 q261 q229 q265 rfl rfl rfl false false q256 q260 :); have q270 := (Oom.fuse_neg
                                  (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 8) q254 q261 (Oom.dot (Int.negSucc 0) Oom.dotU Oom.dotZ) q269 rfl rfl rfl false false (Oom.miss_neg true (Int.negSucc 0) rfl) q260 :); (q250 q266 q270 :) :);
                                  have q281 := (fun (q272 : Oom.Holds false q261) => have q276 := (Oom.fuse_pos _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q258 q272 :);
                                  have q280 := (Oom.fuse_pos _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q259 q272 :); (q255 q257 q276 q280 :) :); (Oom.pivot _ _ q271 q281 :)
                                have q286 := fun (q283 : Oom.Miss false q252) (q284 : Oom.Miss false q254) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q251 _ q228 _
                                  (@Oom.Order.step _ _ _ q227 _ _ rfl) rfl) q283) q284
                                let q288 := Oom.L (width B + width A)
                                let q289 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q288 (Oom.dot (Int.ofNat 1) q251 q110))
                                have q297 := Oom.fuse_right _ _ _ _ _ _ q162 q107 (Int.negSucc 3) (Int.negSucc 3) rfl
                                have q298 := Oom.fuse_right _ _ _ _ _ _ q297 q251 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q288 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                have q302 := Oom.fuse_right _ _ _ _ _ _ q167 q107 (Int.negSucc 3) (Int.negSucc 3) rfl
                                have q303 := Oom.fuse_right _ _ _ _ _ _ q302 q251 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q288 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                have q308 := fun (q287 : Oom.Miss true q289 → Oom.Miss true q111 → False) (q290 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q288 q43)) → Oom.Miss false (Oom.dot
                                  (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q288 q5)) → False) (q291 : Oom.Miss true q111) (q292 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q251 q112))) (q293 : Oom.Miss true
                                  (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q251 q114))) => have q295 := (fun (q294 : Oom.Miss true q289) => q287 q294 q291 :); have q307 := (fun (q296 : Oom.Holds true q289) =>
                                  have q301 := (Oom.fuse_pos _ _ _ _ _ _ q300 rfl rfl rfl false _ q292 q296 :); have q306 := (Oom.fuse_pos _ _ _ _ _ _ q305 rfl rfl rfl false _ q293 q296 :); (q290 q301 q306 :) :); (Oom.pivot _ _ q295 q307 :)
                                let q310 := Oom.L q2
                                let q311 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q310 q110)
                                have q317 := Oom.fuse_right _ _ _ _ _ _ q100 q107 (Int.negSucc 3) (Int.negSucc 3) rfl
                                have q318 := Oom.fuse_left _ _ _ _ _ _ q317 q251 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q319 := Oom.fuse_left _ _ _ _ _ _ q318 q288 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 q310 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q326 := fun (q309 : Oom.Miss true q311 → False) (q312 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q310 (Oom.dot (Int.ofNat 1) q288 (Oom.dot
                                  (Int.ofNat 1) q251 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q310 Oom.dotZ)) → False) (q313 : Oom.Miss true q289) (q314 : Oom.Miss true q111) =>
                                  have q324 := (fun (q316 : Oom.Holds true q311) => have q322 := (Oom.fuse_pos _ _ _ _ _ _ q321 rfl rfl rfl false _ q313 q316 :); (q312 q322 (@Oom.fuse_pos _ _ _ _ q311 q111 (@Oom.fuse_both _ _ _ _ _ q110
                                  (@Oom.fuse_cancel _ _ _ _ q110 q110 q317 q310 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q314 q316) :) :);
                                  (Oom.pivot _ _ (fun (q315 : Oom.Miss true q311) => q309 q315) q324 :)
                                have q330 := Oom.fuse_right _ _ _ _ _ _ q95 q107 (Int.negSucc 3) (Int.ofNat 4) rfl
                                have q331 := Oom.fuse_left _ _ _ _ _ _ q330 (Oom.L (Y E ^ 4) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q332 := Oom.fuse_cancel _ _ _ _ _ _ q331 q310 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q334 := Oom.fuse_cancel _ _ _ _ _ _ q100 q107 (Int.ofNat 4) (Int.negSucc 3) rfl
                                have q335 := Oom.fuse_cancel _ _ _ _ _ _ q334 (Oom.L (Y E ^ 4) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q337 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (Y E ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                have q338 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Y E ^ 4)) q110) :) q337
                                have q339 := Oom.fuse_pos _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q338
                                have q340 := Oom.fuse_neg _ _ _ _ _ _ q333 rfl rfl rfl true true q339
                                have q344 := fun (q341 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q310 (Oom.dot (Int.ofNat 1) q288 (Oom.dot (Int.ofNat 1) q251 Oom.dotZ))))) (q342 : Oom.Miss false (Oom.dot
                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q310 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ q2 rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q310 _ _ _
                                  (@Oom.Order.step _ _ q251 q288 _ _ rfl) rfl) q341) q342
                                have q346 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width B + width A))
                                have q348 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + Nat.card A))
                                let q352 := Oom.dot (Int.negSucc 7) Oom.dotU q179
                                let q353 := Oom.dot (Int.ofNat 1) (Oom.L 64) q179
                                have q362 := Oom.fuse_left _ _ _ _ _ _ q100 q150 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 (Oom.L 64) (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                                have q368 := fun (q350 : Oom.Miss false (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 64) Oom.dotZ)) → False)
                                  (q351 : Oom.Miss true q352 → Oom.Miss true q111 → Oom.Miss true q153 → Oom.Miss true q154 → Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU q353) → Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot
                                  (Int.ofNat 1) (Oom.L 64) Oom.dotZ)) → False) (q354 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q179)) (q355 : Oom.Miss true q111) (q356 : Oom.Miss true q153) (q357 : Oom.Miss true q154) =>
                                  have q359 := (fun (q358 : Oom.Miss false (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 64) Oom.dotZ))) => q350 q358 :); have q361 := (Oom.weaken true true (Int.negSucc 7)
                                  (Int.ofNat 0) q179 rfl q354 :); have q367 := (fun (q360 : Oom.Holds false (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 64) Oom.dotZ))) =>
                                  have q365 := (Oom.fuse_pos _ _ _ _ _ _ q364 rfl rfl rfl true _ q354 q360 :); (q351 q361 q355 q356 q357 q365 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q100 _ _ _
                                  (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero q360) :) :); (Oom.pivot _ _ q359 q367 :)
                                have q380 := Oom.fuse_left _ _ _ _ _ _ q362 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
                                have q385 := fun (q369 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False)
                                  (q370 : Oom.Miss true q352 → Oom.Miss true q111 → Oom.Miss true q153 → Oom.Miss true q154 → Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) q353)) → Oom.Miss true (Oom.dot
                                  (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 64) Oom.dotZ)) → False) (q371 : Oom.Miss true q352) (q372 : Oom.Miss true q111) (q373 : Oom.Miss true q153) (q374 : Oom.Miss true q154)
                                  (q375 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU q353)) (q376 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 64) Oom.dotZ))) => have q378 := (fun
                                  (q377 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q369 q377 :); have q384 := (fun (q379 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                  (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q383 := (Oom.fuse_pos _ _ _ _ _ _ q382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q375 q379 :);
                                  (q370 q371 q372 q373 q374 q383 q376 :) :); (Oom.pivot _ _ q378 q384 :)
                                let q387 := Oom.dot (Int.negSucc 6) Oom.dotU (Oom.dot (Int.ofNat 1) q227 q353)
                                have q398 := Oom.fuse_right _ _ _ _ _ _ q100 q150 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q399 := Oom.fuse_right _ _ _ _ _ _ q398 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q400 := Oom.fuse_left _ _ _ _ _ _ q399 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q401 := Oom.fuse_cancel _ _ _ _ _ _ q400 q227 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q402 := Oom.fuse_both _ _ _ _ _ _ q401 Oom.dotU (Int.ofNat 1) (Int.negSucc 6) (Int.negSucc 5) rfl
                                have q404 := Oom.fuse_cancel _ _ _ _ _ _ q100 q150 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q405 := Oom.fuse_right _ _ _ _ _ _ q404 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q406 := Oom.fuse_cancel _ _ _ _ _ _ q405 q227 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.ofNat 1) (Int.negSucc 6) (Int.negSucc 5) rfl
                                have q410 := fun (q386 : Oom.Miss true q387 → Oom.Miss true q352 → Oom.Miss true q111 → Oom.Miss true q153 → Oom.Miss true q154 → False) (q388 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                  (Int.negSucc 0) q227 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q227 q176)) → False) (q389 : Oom.Miss true q352)
                                  (q390 : Oom.Miss true q111) (q391 : Oom.Miss true q153) (q392 : Oom.Miss true q154) (q393 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) q353))) (q394 : Oom.Miss true
                                  (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 64) Oom.dotZ))) => have q396 := (fun (q395 : Oom.Miss true q387) => q386 q395 q389 q390 q391 q392 :); have q409 := (fun
                                  (q397 : Oom.Holds true q387) => have q403 := (Oom.fuse_pos _ _ _ _ _ _ q402 rfl rfl rfl false _ q393 q397 :); have q408 := (Oom.fuse_pos _ _ _ _ _ _ q407 rfl rfl rfl false _ q394 q397 :);
                                  (q388 q403 q408 :) :); (Oom.pivot _ _ q396 q409 :)
                                let q419 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q251 q176)
                                have q420 := Oom.fuse_right _ _ _ _ _ _ q95 q150 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q421 := Oom.fuse_left _ _ _ _ _ _ q420 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q422 := Oom.fuse_left _ _ _ _ _ _ q421 q227 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) rfl
                                have q429 := Oom.fuse_right _ _ _ _ _ _ q273 q150 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q430 := Oom.fuse_cancel _ _ _ _ _ _ q429 q251 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                have q433 := Oom.fuse_right _ _ _ _ _ _ q277 q150 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q434 := Oom.fuse_cancel _ _ _ _ _ _ q433 q251 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                have q438 := fun (q411 : Oom.Miss false q252 → Oom.Miss false q254 → False) (q412 : Oom.Miss true q111 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q251 q112)) → Oom.Miss true
                                  (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q251 q114)) → False) (q413 : Oom.Miss true q387) (q414 : Oom.Miss true q352) (q415 : Oom.Miss true q111) (q416 : Oom.Miss true q153)
                                  (q417 : Oom.Miss true q154) => have q427 := (fun (q418 : Oom.Miss false q419) => have q425 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0)
                                  (Int.ofNat 1) q252 q419 q387 q424 rfl rfl rfl false false q413 q418 :); have q426 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) q254 q419 q352 (@Oom.fuse_both _ _ _ q253 _ q179
                                  (@Oom.fuse_cancel _ _ _ _ q176 q179 q420 q251 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) rfl rfl rfl false false q414 q418 :); (q411 q425 q426 :) :); have q437 := (fun (q428 : Oom.Holds false q419) =>
                                  have q432 := (Oom.fuse_pos _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q416 q428 :); have q436 := (Oom.fuse_pos _ _ _ _ _ _ q435 (@Eq.refl Bool true)
                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q417 q428 :); (q412 q415 q432 q436 :) :); (Oom.pivot _ _ q427 q437 :)
                                let q445 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q107 (Oom.dot (Int.negSucc 0) q42 Oom.dotZ))
                                have q454 := Oom.fuse_right _ _ _ _ _ _ q49 q42 (Int.negSucc 0) (Int.negSucc 3) rfl
                                have q455 := Oom.fuse_cancel _ _ _ _ _ _ q454 q107 (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q456 := Oom.fuse_both _ _ _ _ _ _ q455 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                have q458 := Oom.fuse_both _ _ _ _ _ _ q49 q42 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 2) rfl
                                have q459 := Oom.fuse_cancel _ _ _ _ _ _ q458 q107 (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q460 := Oom.fuse_both _ _ _ _ _ _ q459 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) rfl
                                have q462 := Oom.fuse_right _ _ _ _ _ _ q50 q42 (Int.negSucc 0) (Int.negSucc 3) rfl
                                have q463 := Oom.fuse_cancel _ _ _ _ _ _ q462 q107 (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q464 := Oom.fuse_both _ _ _ _ _ _ q463 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                have q466 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 2)
                                have q467 := Oom.fuse_both _ _ _ _ _ _ q466 q42 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q468 := Oom.fuse_cancel _ _ _ _ _ _ q467 q107 (Int.negSucc 2) (Int.ofNat 1) rfl
                                have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 4) rfl
                                have q471 := Oom.fuse_right _ _ _ _ _ _ q56 q42 (Int.negSucc 0) (Int.negSucc 2) rfl
                                have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 q107 (Int.negSucc 2) (Int.ofNat 1) rfl
                                have q473 := Oom.fuse_both _ _ _ _ _ _ q472 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                have q477 := fun (q444 : Oom.Miss false q445 → False) (q446 : Oom.Miss true q111 → Oom.Miss true q113 → Oom.Miss true q115 → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot
                                  (Int.negSucc 2) q107 q43)) → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 2) q107 q5)) → False) (q447 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                  (Int.negSucc 3) q42 Oom.dotZ))) (q448 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 2) q42 Oom.dotZ))) (q449 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot
                                  (Int.negSucc 3) q42 q5))) (q450 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q42 Oom.dotZ))) (q451 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot
                                  (Int.negSucc 2) q42 q5))) => have q475 := (fun (q453 : Oom.Holds false q445) => have q457 := (Oom.fuse_pos _ _ _ _ _ _ q456 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                  (@Eq.refl Bool true) true _ q447 q453 :); have q461 := (Oom.fuse_pos _ _ _ _ _ _ q460 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q448 q453 :);
                                  have q465 := (Oom.fuse_pos _ _ _ _ _ _ q464 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q449 q453 :); have q470 := (Oom.fuse_pos _ _ _ _ _ _ q469 rfl rfl rfl true _ q450 q453 :);
                                  have q474 := (Oom.fuse_pos _ _ _ _ _ _ q473 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q451 q453 :); (q446 q457 q461 q465 q470 q474 :) :);
                                  (Oom.pivot _ _ (fun (q452 : Oom.Miss false q445) => q444 q452) q475 :)
                                have q480 := fun (q478 : Oom.Miss false q445) => Oom.Laws.L_leRow _ _ y (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q42 q107 _ _ rfl) q478)
                                let q483 := Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q42 (Oom.dot (Int.negSucc 2) q4 Oom.dotZ))
                                have q493 := Oom.fuse_both _ _ _ _ _ _ q95 q4 (Int.negSucc 3) (Int.negSucc 2) (Int.negSucc 0) rfl
                                have q494 := Oom.fuse_cancel _ _ _ _ _ _ q493 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.ofNat 8) (Int.ofNat 8) (Int.ofNat 0) rfl
                                have q499 := Oom.fuse_right _ _ _ _ _ _ q49 q4 (Int.negSucc 2) (Int.negSucc 11) rfl
                                have q500 := Oom.fuse_cancel _ _ _ _ _ _ q499 q42 (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.negSucc 0) (Int.ofNat 8) (Int.ofNat 31) rfl
                                have q503 := Oom.fuse_right _ _ _ _ _ _ q55 q4 (Int.negSucc 2) (Int.negSucc 8) rfl
                                have q504 := Oom.fuse_cancel _ _ _ _ _ _ q503 q42 (Int.negSucc 2) (Int.ofNat 1) rfl
                                have q505 := Oom.fuse_both _ _ _ _ _ _ q504 Oom.dotU (Int.ofNat 8) (Int.ofNat 8) (Int.ofNat 32) rfl
                                have q507 := Oom.fuse_both _ _ _ _ _ _ q49 q4 (Int.ofNat 1) (Int.negSucc 2) (Int.negSucc 10) rfl
                                have q508 := Oom.fuse_cancel _ _ _ _ _ _ q507 q42 (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.ofNat 8) (Int.ofNat 8) (Int.ofNat 40) rfl
                                have q511 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
                                have q512 := Oom.fuse_right _ _ _ _ _ _ q511 q4 (Int.negSucc 2) (Int.negSucc 0) rfl
                                have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 q42 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.ofNat 4) (Int.ofNat 8) (Int.ofNat 4) rfl
                                have q516 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 8)
                                have q517 := Oom.fuse_both _ _ _ _ _ _ q516 q4 (Int.ofNat 1) (Int.negSucc 2) (Int.negSucc 0) rfl
                                have q518 := Oom.fuse_cancel _ _ _ _ _ _ q517 q42 (Int.negSucc 2) (Int.ofNat 1) rfl
                                have q519 := Oom.fuse_both _ _ _ _ _ _ q518 Oom.dotU (Int.ofNat 8) (Int.ofNat 8) (Int.ofNat 4) rfl
                                have q522 := fun (q482 : Oom.Miss true q8 → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q42 (Oom.dot
                                  (Int.negSucc 3) q4 Oom.dotZ))) → Oom.Miss true q11 → Oom.Miss true q483 → Oom.Miss true q10 → False) (q484 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                  (Int.negSucc 3) q42 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 2) q42 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot
                                  (Int.negSucc 3) q42 q5)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q42 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 2) q42 q5)) → False)
                                  (q485 : Oom.Miss true q8) (q486 : Oom.Miss true q10) (q487 : Oom.Miss true q11) (q488 : Oom.Miss true (Oom.dot (Int.ofNat 31) Oom.dotU (Oom.dot (Int.negSucc 11) q4 Oom.dotZ))) (q489 : Oom.Miss true (Oom.dot
                                  (Int.ofNat 32) Oom.dotU (Oom.dot (Int.negSucc 8) q4 Oom.dotZ))) (q490 : Oom.Miss true (Oom.dot (Int.ofNat 40) Oom.dotU (Oom.dot (Int.negSucc 10) q4 Oom.dotZ))) => have q492 := (Oom.weaken true true
                                  (Int.ofNat 0) (Int.ofNat 4) q9 rfl q486 :); have q497 := (fun (q491 : Oom.Miss true q483) => have q496 := (Oom.fuse_neg _ _ _ _ _ _ q495 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                  (@Eq.refl Bool true) true _ q492 q491 :); (q482 q485 q496 q487 q491 q486 :) :); have q521 := (fun (q498 : Oom.Holds true q483) => have q502 := (Oom.fuse_pos _ _ _ _ _ _ q501 (@Eq.refl Bool true)
                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q488 q498 :); have q506 := (Oom.fuse_pos _ _ _ _ _ _ q505 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q489 q498 :);
                                  have q510 := (Oom.fuse_pos _ _ _ _ _ _ q509 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q490 q498 :); have q515 := (Oom.fuse_pos _ _ _ _ _ _ q514 rfl rfl rfl true _ q486 q498 :);
                                  have q520 := (Oom.fuse_pos _ _ _ _ _ _ q519 rfl rfl rfl true _ q486 q498 :); (q484 q502 q506 q510 q515 q520 :) :); (Oom.pivot _ _ q497 q521 :)
                                let q524 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q107 q9)
                                have q533 := Oom.fuse_right _ _ _ _ _ _ q49 q4 (Int.negSucc 0) (Int.negSucc 3) rfl
                                have q534 := Oom.fuse_cancel _ _ _ _ _ _ q533 q107 (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                have q537 := Oom.fuse_left _ _ _ _ _ _ q533 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q538 := Oom.fuse_cancel _ _ _ _ _ _ q537 q107 (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                have q541 := Oom.fuse_both _ _ _ _ _ _ q49 q4 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 2) rfl
                                have q542 := Oom.fuse_cancel _ _ _ _ _ _ q541 q107 (Int.negSucc 3) (Int.ofNat 1) rfl
                                have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) rfl
                                have q545 := Oom.fuse_right _ _ _ _ _ _ q55 q4 (Int.negSucc 0) (Int.negSucc 2) rfl
                                have q546 := Oom.fuse_left _ _ _ _ _ _ q545 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q547 := Oom.fuse_cancel _ _ _ _ _ _ q546 q107 (Int.negSucc 2) (Int.ofNat 1) rfl
                                have q548 := Oom.fuse_both _ _ _ _ _ _ q547 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                have q550 := Oom.fuse_both _ _ _ _ _ _ q466 q4 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q551 := Oom.fuse_cancel _ _ _ _ _ _ q550 q107 (Int.negSucc 2) (Int.ofNat 1) rfl
                                have q552 := Oom.fuse_both _ _ _ _ _ _ q551 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 4) rfl
                                have q556 := fun (q523 : Oom.Miss false q524 → False) (q525 : Oom.Miss true q111 → Oom.Miss true q113 → Oom.Miss true q115 → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot
                                  (Int.negSucc 2) q107 q43)) → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 2) q107 q5)) → False) (q526 : Oom.Miss true q8) (q527 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU
                                  (Oom.dot (Int.ofNat 1) q42 (Oom.dot (Int.negSucc 3) q4 Oom.dotZ)))) (q528 : Oom.Miss true q11) (q529 : Oom.Miss true q483) (q530 : Oom.Miss true q10) => have q554 := (fun (q532 : Oom.Holds false q524) =>
                                  have q536 := (Oom.fuse_pos _ _ _ _ _ _ q535 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q526 q532 :); have q540 := (Oom.fuse_pos _ _ _ _ _ _ q539 (@Eq.refl Bool true)
                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q527 q532 :); have q544 := (Oom.fuse_pos _ _ _ _ _ _ q543 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q528 q532 :);
                                  have q549 := (Oom.fuse_pos _ _ _ _ _ _ q548 rfl rfl rfl true _ q529 q532 :); have q553 := (Oom.fuse_pos _ _ _ _ _ _ q552 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q530 q532 :);
                                  (q525 q536 q540 q544 q549 q553 :) :); (Oom.pivot _ _ (fun (q531 : Oom.Miss false q524) => q523 q531) q554 :)
                                have q559 := fun (q557 : Oom.Miss false q524) => Oom.Laws.L_leRow _ _ x (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q4 q107 _ q9 rfl) q557)
                                have q561 := fun (q1 : (Nat.lt (Y E ^ 4) q2 :)) => have q329 := (fun (q327 : (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q310 (Oom.dot (Int.negSucc 0) (Oom.L
                                  (Y E ^ 4)) Oom.dotZ))) :)) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q310 _ _ rfl) q327) :); have q345 := (Oom.combine _ _ _ q326
                                  (Oom.FM.Forward.lift1 _ _ q329 q340) q344 :); have q347 := (Oom.combine _ _ _ q282 q286 (Oom.combine _ _ _ q308 q345 (And.left q346)) :); have q349 := (Oom.combine _ _ _ q224 q225
                                  (Oom.combine _ _ _ q249 q347 (And.left q348)) :); have q439 := (Oom.combine _ _ _ q438 q286 (Oom.combine _ _ _ q308 q345 (And.left q346)) :); have q440 := (Oom.combine _ _ _ q385 q225
                                  (Oom.combine _ _ _ q410 q439 (And.left q348)) :); have q441 := (Oom.combine _ _ _ q190 (Oom.combine _ _ _ q207 q208 q349) (Oom.combine _ _ _ q368 q208 q440) :); have q442 := (Oom.combine _ _ _ q174
                                  (Oom.Laws.L_leRow _ _ a) q441 :); have q443 := (Oom.combine _ _ _ q93 q105 (Oom.combine _ _ _ q145 q148 q442) :); have q481 := (Oom.combine _ _ _ q64 q443 (Oom.combine _ _ _ q477 q480 q442) :);
                                  have q560 := (Oom.combine _ _ _ q522 (Oom.combine _ _ _ q556 q559 q442) (Oom.combine _ _ _ q477 q480 q442) :); (Oom.combine _ _ _ q40 q481 q560 :)
                                exact Nat.le_of_not_gt q561))

end Engine

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
