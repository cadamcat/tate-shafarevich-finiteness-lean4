-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Coeff

/-!
# Balance of the public coefficients

To give the two-phase certificate:

* To test the first two logs, sum out all second-phase keys.
* To test the other two logs, freeze the first book and its
  supply endpoints. Pay also for possible first-phase exponents,
  within the looser budget allowed here (`boost`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

-- Large nested data types
set_option synthInstance.maxSize 2048

private lemma scalar {L H m : ℕ} {I : Type} [Fintype I]
    {l h : I → ℕ} {u : I → ℚ}
    (b : Balance L H m l h u)
    (z : ℤ) (s : SignType) (lp : 1 ≤ L) :
    Balance L H (z.natAbs + m) l h (fun i => (2 ^ z * (s : ℚ)) * u i) := by
  apply b.scalar
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ z)]
    apply (mul_le_mul_of_nonneg_left (Coeff.sign s).bound (by positivity)).trans
    rw [pow_zero, mul_one, ← zpow_natCast]
    exact pow2_zmono (by omega)
  · apply (Ent.power.mul (Ent.whole (Coeff.sign s).whole)).mono
    have : z.natAbs ≤ L * z.natAbs := by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                          have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L (Int.natAbs z)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                          let q4 := Oom.L (L * Int.natAbs z)
                                          have q5 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                          have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                          have q7 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (L * Int.natAbs z))
                                          have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                          have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (Int.natAbs z)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                          have q10 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L L) (Int.negSucc 0) (Int.negSucc 0) rfl
                                          have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                                          have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                          have q13 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L L) (Int.negSucc 0) (Int.ofNat 1) rfl
                                          have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                          have q17 := fun (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L L) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ lp
                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q15)
                                          have q18 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                          have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L L) (Int.ofNat 1) (Int.ofNat 1) rfl
                                          have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                          have q21 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                          have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                          have q23 := Oom.fuse_pos _ _ _ _ _ _ q22 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                                          have q24 := Oom.fuse_neg _ _ _ _ _ _ q20 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q23
                                          have q25 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q17 q24)
                                          have q26 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ Oom.miss_zero q25
                                          have q27 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q26
                                          have q28 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L (Int.natAbs z)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                          have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                          let q32 := Oom.dot (Int.negSucc 0) (Oom.L (Int.natAbs z)) Oom.dotZ
                                          have q34 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                          have q35 := Oom.fuse_pos _ _ _ _ _ _ q34 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q25
                                          have q36 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 q32))) _ q35
                                          have q39 := fun (q1 : Nat.lt (L * Int.natAbs z) (Int.natAbs z)) => have q30 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :);
                                            have q31 := (Oom.fuse_pos _ _ _ _ _ _ q29 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q30 :); have q33 := (Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                            (Oom.dot (Int.ofNat 1) q4 q32))) _ q31 :); have q37 := (Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) (Oom.L L) q32))))
                                            (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L L) Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q32)) _ q7 q27 q36 q33 :);
                                            have q38 := (Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q37) :); (And.left (Oom.Laws.L_ltRow _ _ q1) q38 :)
                                          exact Nat.le_of_not_gt q39)
    omega

namespace Data
variable {c : Scale} (g : Data c) (f : Focus c)
variable [PairAPI]
variable (x : g.Input f) (π : Perm f)

private lemma first (matchP : g.Matches f x π) :
    Balance (L1 c) (H1 c) (boxGuess f)
      (fun s => s.meter false false) (fun s => s.meter false true)
      (fun s => 2 ^ s.exp.val * g.coeff f s x) := by
  have b := (g.outer f).balance (g.pins₁ f x π) (fun _ => g.sound₁ f)
  have b' := scalar b 0 (check (g.Paired₂ f x)) (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000)
                                                     have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q4 := Oom.fuse_both _ _ _ _ _ _ q3 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                                     have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                     have q9 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (L1 c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000) rfl
                                                     have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                     have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (L1 c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                     have q16 := Oom.eq_le _ (L1 c) (@Eq.refl ℕ (c.r0 ^ shield 1000000000 :))
                                                     have q18 := fun (q15 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (L1 c)) (Oom.dot (Int.negSucc 0) (Oom.L (c.r0 ^ shield 1000000000)) Oom.dotZ))) :)) =>
                                                       Oom.Laws.L_leRow _ _ q16 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q15)
                                                     have q19 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 1000000000 :)) _ (shield_eq 1000000000) (@Eq.refl Bool true)
                                                     have q20 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000)
                                                     have q21 := Oom.fuse_left _ _ _ _ _ _ q20 (Oom.L c.r0) (Int.negSucc 999999999) (Int.negSucc 0) rfl
                                                     have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.L (c.r0 ^ shield 1000000000) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q23 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000)
                                                     have q24 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q23
                                                     have q25 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L c.r0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                     have q29 := fun (q27 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r0) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) Oom.dotZ))) :)) =>
                                                       Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r0_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q27)
                                                     have q30 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
                                                     have q31 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                     let q34 := Oom.V (shield 1000000000000000000 * c.M)
                                                     have q36 := fun (q33 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q34 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q34 _ _ _ rfl) q33)
                                                     have q37 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                     have q38 := Oom.fuse_left _ _ _ _ _ _ q37 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                     have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 q34 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q40 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                     have q41 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q40
                                                     have q42 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                     have q46 := fun (q44 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                       Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q44)
                                                     have q47 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                     have q48 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q47)
                                                     have q49 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                     have q51 := Oom.fuse_pos _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q48
                                                     have q52 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                     have q55 := Oom.fuse_neg _ _ _ _ _ _ q54 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q51
                                                     have q56 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q46 q55)
                                                     have q57 := Oom.fuse_pos _ _ _ _ _ _ q43 rfl rfl rfl true _ Oom.miss_zero q56
                                                     have q58 := Oom.fuse_neg _ _ _ _ _ _ q41 rfl rfl rfl false false q57
                                                     have q59 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q34 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q58
                                                     have q60 := Oom.fuse_cancel _ _ _ _ _ _ q12 q34 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                     have q62 := Oom.fuse_pos _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q59)
                                                     have q63 := Oom.fuse_left _ _ _ _ _ _ q8 q34 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q40
                                                     have q66 := Oom.fuse_neg _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q62
                                                     have q67 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q36 q66)
                                                     have q68 := Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ Oom.miss_zero q67
                                                     have q69 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V c.R0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                     have q72 := Oom.fuse_neg _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q68
                                                     have q73 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R0)) (Oom.dot (Int.negSucc 0) (Oom.V c.R0) Oom.dotZ))) :) _ q30 q72
                                                     have q74 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (2 ^ c.R0) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                     have q76 := Oom.fuse_pos _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q73)
                                                     have q77 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (2 ^ c.R0) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                     have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q40
                                                     have q80 := Oom.fuse_neg _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q76
                                                     have q81 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q29 q80)
                                                     have q82 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ Oom.miss_zero q81
                                                     have q83 := Oom.fuse_neg _ _ _ _ _ _ q24 rfl rfl rfl false false q82
                                                     have q84 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (c.r0 ^ shield 1000000000)) (Oom.dot (Int.negSucc 999999999)
                                                       (Oom.L c.r0) Oom.dotZ))) :) _ q19 q83
                                                     have q85 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (c.r0 ^ shield 1000000000) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                     have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999) (Int.ofNat 0)
                                                       (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q87 := Oom.fuse_pos _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q84)
                                                     have q88 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (c.r0 ^ shield 1000000000) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                     have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L (L1 c)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                     have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000) q23
                                                     have q91 := Oom.fuse_neg _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q87
                                                     have q92 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q18 q91)
                                                     have q93 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ Oom.miss_zero q92
                                                     have q94 := Oom.fuse_neg _ _ _ _ _ _ q11 rfl rfl rfl true true q93
                                                     have q97 := fun (q1 : Nat.lt (L1 c) 1) => have q7 := (fun (q5 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) (Oom.dot (Int.negSucc 0) (Oom.L
                                                       (L1 c)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q5) :); have q95 := (Oom.FM.Forward.toHolds _ _
                                                       (Oom.FM.Forward.lift1 _ _ q7 q94) :); have q96 := (Oom.fuse_pos _ _ _ _ _ _ q4 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q95 :);
                                                       (Oom.Laws.L_num_up 1 1 rfl 0 rfl q96 :)
                                                     exact Nat.le_of_not_gt q97))
  rw [zpow_zero, one_mul] at b'
  apply (b'.mono (n := boxGuess f) (by simp only [Int.natAbs_zero]; (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := ∑ x : Fin f.b, g.N * Request.mass (order₁ g f)
                                                                     let q3 := 0 + q2
                                                                     have q4 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                                                                     have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                     let q6 := Oom.V c.R0
                                                                     have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 701) (Int.negSucc 700) rfl
                                                                     let q8 := 2 ^ f.bits
                                                                     let q9 := Oom.V q8
                                                                     have q10 := Oom.fuse_right _ _ _ _ _ _ q7 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     let q11 := Oom.V c.S
                                                                     have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                     let q13 := Oom.V f.bits
                                                                     have q14 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     let q15 := Oom.L q2
                                                                     have q16 := Oom.fuse_left _ _ _ _ _ _ q14 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     let q17 := Oom.L q3
                                                                     have q18 := Oom.fuse_cancel _ _ _ _ _ _ q16 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q20 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                     have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.negSucc 700) (Int.ofNat 701) rfl
                                                                     have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q11 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                                     have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     let q28 := peak fun (x : Fin f.b) => g.N * Request.mass (order₁ g f)
                                                                     let q29 := Oom.L (Nat.card (Fin f.b) * q28)
                                                                     let q30 := Oom.L q28
                                                                     have q33 := fun (q27 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q29 (Oom.dot (Int.ofNat 1) q30 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card
                                                                       (Fin f.b))) Oom.dotZ))))) (q31 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q29 Oom.dotZ))) => And.left
                                                                       (@Oom.Laws.L_mulRow_up _ q28 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q29 _ _ _ (@Oom.Order.step _ _ _ q30 _ _ rfl) rfl) q27) q31
                                                                     have q34 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.L (Nat.card (Fin f.b))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q35 := Oom.fuse_left _ _ _ _ _ _ q34 q30 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                     have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q29 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q38 := Oom.fuse_left _ _ _ _ _ _ q21 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 q11 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                                     have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q41 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.L (Nat.card (Fin f.b))) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                     have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q44 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin f.b))
                                                                     have q45 := Oom.fuse_right _ _ _ _ _ _ q5 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q46 := Oom.fuse_left _ _ _ _ _ _ q45 (Oom.L f.b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.L (Nat.card (Fin f.b))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q49 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.b_eq c f))
                                                                     have q50 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.d :))
                                                                     have q51 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (@Focus.binary c f))
                                                                     have q52 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.d) (Oom.dot (Int.ofNat 1) q9 Oom.dotZ))) q51
                                                                     have q53 := Oom.fuse_cancel _ _ _ _ _ _ q20 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 (Oom.V f.d) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q52
                                                                     let q57 := Oom.L (2 ^ f.d)
                                                                     have q58 := Oom.fuse_left _ _ _ _ _ _ q45 (Oom.V f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q57 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q61 := Oom.fuse_neg _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q56
                                                                     have q62 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q57 (Oom.dot (Int.ofNat 1) (Oom.V f.d) Oom.dotZ)))) _ q50 q61
                                                                     have q63 := Oom.fuse_cancel _ _ _ _ _ _ q53 q57 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q65 := Oom.fuse_pos _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q62)
                                                                     have q66 := Oom.fuse_left _ _ _ _ _ _ q45 q57 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 (Oom.L f.b) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q69 := Oom.fuse_neg _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q65
                                                                     have q70 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.b) (Oom.dot (Int.ofNat 1) q57 Oom.dotZ)))) _ q49 q69
                                                                     have q71 := Oom.fuse_cancel _ _ _ _ _ _ q53 (Oom.L f.b) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q73 := Oom.fuse_pos _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q70)
                                                                     have q74 := Oom.fuse_neg _ _ _ _ _ _ q48 rfl rfl rfl false false q73
                                                                     have q75 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin f.b))) (Oom.dot (Int.ofNat 1)
                                                                       (Oom.L f.b) Oom.dotZ)))) _ q44 q74
                                                                     have q76 := Oom.fuse_cancel _ _ _ _ _ _ q53 (Oom.L (Nat.card (Fin f.b))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q78 := Oom.fuse_pos _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q75)
                                                                     have q80 := fun (q79 : Fin f.b) => Nat.le_refl (g.N * Request.mass (order₁ g f))
                                                                     let q81 := Oom.L (g.N * Request.mass (order₁ g f))
                                                                     have q82 := Oom.fuse_right _ _ _ _ _ _ q7 q11 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                     have q83 := Oom.fuse_right _ _ _ _ _ _ q82 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q84 := Oom.fuse_left _ _ _ _ _ _ q83 q81 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                     have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q30 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q87 := Oom.fuse_cancel _ _ _ _ _ _ q21 q11 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                                     have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 q81 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     let q92 := Oom.L (Request.mass (order₁ g f))
                                                                     have q94 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (g.N * Request.mass (order₁ g f)))
                                                                     have q96 := fun (q91 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q81 (Oom.dot (Int.ofNat 1) q92 (Oom.dot (Int.ofNat 1)
                                                                       (Oom.L g.N) Oom.dotZ))))) (q93 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q81 Oom.dotZ))) => And.left q94 (@Oom.Order.restore _ _ _ _
                                                                       (@Oom.Order.ins _ q81 _ _ _ (@Oom.Order.step _ _ _ q92 _ _ rfl) rfl) q91) q93
                                                                     have q97 := Oom.fuse_left _ _ _ _ _ _ q83 (Oom.L g.N) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q98 := Oom.fuse_left _ _ _ _ _ _ q97 q92 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                     have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 q81 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q101 := Oom.fuse_both _ _ _ _ _ _ q20 q6 (Int.negSucc 700) (Int.ofNat 700) (Int.negSucc 0) rfl
                                                                     have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 q11 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                                     have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q104 := Oom.fuse_left _ _ _ _ _ _ q103 (Oom.L g.N) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                     have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q92 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q107 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     let q108 := Oom.L c.r0
                                                                     have q109 := Oom.fuse_left _ _ _ _ _ _ q107 q108 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 (Oom.L g.N) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q112 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
                                                                     have q113 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q116 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
                                                                     have q117 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) (Oom.dot (Int.ofNat 1) q6 Oom.dotZ)) :) q116
                                                                     have q118 := Oom.fuse_pos _ _ _ _ _ _ q115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q117
                                                                     have q119 := Oom.fuse_left _ _ _ _ _ _ q107 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 q108 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q122 := Oom.fuse_neg _ _ _ _ _ _ q121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q118
                                                                     have q123 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q108 (Oom.dot (Int.ofNat 1) (Oom.L
                                                                       (2 ^ c.R0)) Oom.dotZ))) :) _ q112 q122
                                                                     have q124 := Oom.fuse_cancel _ _ _ _ _ _ q113 q108 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q126 := Oom.fuse_pos _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q123)
                                                                     have q127 := Oom.fuse_neg _ _ _ _ _ _ q111 rfl rfl rfl false false q126
                                                                     have q128 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L g.N) (Oom.dot (Int.ofNat 1) q108 Oom.dotZ)))) _
                                                                       (Oom.Laws.L_leRow _ _ (@N_small c g)) q127
                                                                     have q129 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L g.N) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q131 := Oom.fuse_pos _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q128)
                                                                     let q132 := g.P
                                                                     let q133 := Oom.L (f.w * q132 ^ shield 700)
                                                                     have q134 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 700) (Int.negSucc 699) rfl
                                                                     have q135 := Oom.fuse_right _ _ _ _ _ _ q134 q11 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                     have q136 := Oom.fuse_right _ _ _ _ _ _ q135 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q137 := Oom.fuse_left _ _ _ _ _ _ q136 q133 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                     have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q92 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q140 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.negSucc 699) (Int.ofNat 700) rfl
                                                                     have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 q11 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                                     have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q133 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     let q146 := Oom.L (q132 ^ shield 700)
                                                                     let q147 := Oom.L f.w
                                                                     have q150 := fun (q145 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q133 (Oom.dot (Int.ofNat 1) q146 (Oom.dot (Int.ofNat 1) q147 Oom.dotZ)))))
                                                                       (q148 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q133 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl)
                                                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q133 _ _ _ (@Oom.Order.step _ _ q147 q146 _ _ rfl) rfl) q145) q148
                                                                     have q151 := Oom.fuse_left _ _ _ _ _ _ q136 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q152 := Oom.fuse_left _ _ _ _ _ _ q151 q146 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                     have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 q133 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q155 := Oom.fuse_left _ _ _ _ _ _ q140 q11 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                                     have q156 := Oom.fuse_left _ _ _ _ _ _ q155 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q157 := Oom.fuse_left _ _ _ _ _ _ q156 q147 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                     have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 q146 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q160 := Oom.fuse_cancel _ _ _ _ _ _ q20 q11 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                                     have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q162 := Oom.fuse_cancel _ _ _ _ _ _ q161 q147 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q164 := Oom.fuse_right _ _ _ _ _ _ q5 q11 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                     have q165 := Oom.fuse_right _ _ _ _ _ _ q164 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     let q166 := Oom.L (f.d * c.s ^ shield 104)
                                                                     have q167 := Oom.fuse_left _ _ _ _ _ _ q165 q166 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q147 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     let q171 := Oom.L (c.s ^ shield 104)
                                                                     let q173 := Oom.dot (Int.negSucc 0) q166 Oom.dotZ
                                                                     have q175 := fun (q170 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q166 (Oom.dot (Int.ofNat 1) q171 (Oom.dot (Int.ofNat 1)
                                                                       (Oom.L f.d) Oom.dotZ))))) (q172 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q173)) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                                       (@Oom.Order.ins _ q166 _ _ _ (@Oom.Order.step _ _ _ q171 _ _ rfl) rfl) q170) q172
                                                                     have q176 := Oom.fuse_left _ _ _ _ _ _ q165 (Oom.L f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q177 := Oom.fuse_left _ _ _ _ _ _ q176 q171 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                     have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 q166 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q180 := Oom.fuse_left _ _ _ _ _ _ q160 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q181 := Oom.fuse_left _ _ _ _ _ _ q180 (Oom.L f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 q171 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q184 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
                                                                     have q185 := Oom.fuse_right _ _ _ _ _ _ q5 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q186 := Oom.fuse_left _ _ _ _ _ _ q185 (Oom.L q8) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 (Oom.L f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q189 := Oom.fuse_cancel _ _ _ _ _ _ q20 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 (Oom.L q8) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q192 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q8) (Oom.dot (Int.ofNat 1) q13 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                                       (@Eq.refl ℕ q8))
                                                                     have q193 := Oom.fuse_pos _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q192
                                                                     have q194 := Oom.fuse_neg _ _ _ _ _ _ q188 rfl rfl rfl false false q193
                                                                     have q195 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.d) (Oom.dot (Int.ofNat 1)
                                                                       (Oom.L q8) Oom.dotZ)))) _ q184 q194
                                                                     have q196 := Oom.fuse_cancel _ _ _ _ _ _ q189 (Oom.L f.d) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q198 := Oom.fuse_pos _ _ _ _ _ _ q197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q195)
                                                                     have q199 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ shield 104 :)) _ (shield_eq 104) (@Eq.refl Bool true)
                                                                     have q200 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
                                                                     have q201 := Oom.fuse_right _ _ _ _ _ _ q200 q11 (Int.ofNat 104) (Int.negSucc 0) rfl
                                                                     have q202 := Oom.fuse_left _ _ _ _ _ _ q201 (Oom.L c.s) (Int.ofNat 104) (Int.ofNat 1) rfl
                                                                     have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q171 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q205 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                                                     have q206 := Oom.fuse_right _ _ _ _ _ _ q5 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q207 := Oom.fuse_left _ _ _ _ _ _ q206 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q208 := Oom.fuse_cancel _ _ _ _ _ _ q207 (Oom.L c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q209 := Oom.fuse_both _ _ _ _ _ _ q208 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q210 := Oom.fuse_cancel _ _ _ _ _ _ q20 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q213 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                                                     have q214 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q11 Oom.dotZ)) :) q213
                                                                     have q215 := Oom.fuse_pos _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q214
                                                                     have q216 := Oom.fuse_neg _ _ _ _ _ _ q209 rfl rfl rfl false false q215
                                                                     have q217 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.s) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                       (2 ^ c.S)) Oom.dotZ))) :) _ q205 q216
                                                                     have q218 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.L c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q220 := Oom.fuse_pos _ _ _ _ _ _ q219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q217)
                                                                     have q221 := Oom.fuse_neg _ _ _ _ _ _ q204 rfl rfl rfl false false q220
                                                                     have q222 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
                                                                     have q223 := Oom.fuse_right _ _ _ _ _ _ q222 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                       (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                                                     have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 q11 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     let q227 := Oom.V (shield 1000000000000000000 * c.M)
                                                                     have q229 := fun (q226 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q227 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                       (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q227 q6 _ _ rfl) q226)
                                                                     have q230 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                                     have q231 := Oom.fuse_left _ _ _ _ _ _ q230 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                     have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 q227 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q233 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                                     have q234 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q233
                                                                     have q235 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                     have q239 := fun (q237 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                       (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q237)
                                                                     have q240 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                                     have q241 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ))
                                                                       (And.right q240)
                                                                     have q242 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                     have q244 := Oom.fuse_pos _ _ _ _ _ _ q243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q241
                                                                     have q245 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q246 := Oom.fuse_cancel _ _ _ _ _ _ q245 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ
                                                                       (Int.ofNat 1000000000000000000))
                                                                     have q248 := Oom.fuse_neg _ _ _ _ _ _ q247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q244
                                                                     have q249 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q239 q248)
                                                                     have q250 := Oom.fuse_pos _ _ _ _ _ _ q236 rfl rfl rfl true _ Oom.miss_zero q249
                                                                     have q251 := Oom.fuse_neg _ _ _ _ _ _ q234 rfl rfl rfl false false q250
                                                                     have q252 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q227 (Oom.dot (Int.negSucc 999999999999999999)
                                                                       (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q251
                                                                     have q253 := Oom.fuse_cancel _ _ _ _ _ _ q20 q227 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                     have q255 := Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q252)
                                                                     have q256 := Oom.fuse_left _ _ _ _ _ _ q5 q227 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999)
                                                                       (Int.ofNat 1000000000000000000000000000000000000) q233
                                                                     have q259 := Oom.fuse_neg _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q255
                                                                     have q260 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q229 q259)
                                                                     have q261 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000)
                                                                       (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                     have q262 := Oom.fuse_cancel _ _ _ _ _ _ q261 q6 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q263 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                     have q264 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q263
                                                                     have q265 := Oom.fuse_pos _ _ _ _ _ _ q264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q260
                                                                     let q267 := Oom.V (shield 1000000000000000000 * c.dS)
                                                                     have q269 := fun (q266 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) q267 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                       (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q267 q11 _ _ rfl) q266)
                                                                     have q270 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                                     have q271 := Oom.fuse_left _ _ _ _ _ _ q270 q267 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q272 := Oom.fuse_cancel _ _ _ _ _ _ q271 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q273 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q274 := Oom.fuse_right _ _ _ _ _ _ q230 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                                     have q275 := Oom.fuse_left _ _ _ _ _ _ q274 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                                     have q276 := Oom.fuse_cancel _ _ _ _ _ _ q275 q267 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     let q279 := Oom.V (shield 1000000000000000000 * c.R)
                                                                     have q281 := fun (q278 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q279 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                       (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q279 _ _ _ rfl) q278)
                                                                     have q282 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                                     have q283 := Oom.fuse_left _ _ _ _ _ _ q282 q279 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q285 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q286 := Oom.fuse_right _ _ _ _ _ _ q230 q6 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                     have q287 := Oom.fuse_left _ _ _ _ _ _ q286 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                     have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 q279 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q292 := fun (q290 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                       (shield 1000000000000000000 * c.R0)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q290)
                                                                     have q293 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                     have q294 := Oom.fuse_left _ _ _ _ _ _ q293 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q297 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                     have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q300 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R0)) (Oom.dot
                                                                       (Int.negSucc 999999999999999999) q6 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                     have q301 := Oom.fuse_pos _ _ _ _ _ _ q299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q300
                                                                     have q302 := Oom.fuse_neg _ _ _ _ _ _ q296 rfl rfl rfl false false q301
                                                                     have q303 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q292 q302)
                                                                     have q304 := Oom.fuse_cancel _ _ _ _ _ _ q297 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q306 := Oom.fuse_pos _ _ _ _ _ _ q305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q303
                                                                     have q307 := Oom.fuse_neg _ _ _ _ _ _ q289 rfl rfl rfl false false q306
                                                                     have q308 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q279 (Oom.dot (Int.negSucc 999999999999999999)
                                                                       (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q307
                                                                     have q309 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                                     have q310 := Oom.fuse_cancel _ _ _ _ _ _ q309 q279 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q312 := Oom.fuse_pos _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q308)
                                                                     have q313 := Oom.fuse_neg _ _ _ _ _ _ q285 rfl rfl rfl false false q312
                                                                     have q314 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q281 q313)
                                                                     have q315 := Oom.fuse_cancel _ _ _ _ _ _ q309 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q317 := Oom.fuse_pos _ _ _ _ _ _ q316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q314
                                                                     have q318 := Oom.fuse_neg _ _ _ _ _ _ q277 rfl rfl rfl false false q317
                                                                     have q319 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q267 (Oom.dot (Int.negSucc 999999999999999999)
                                                                       (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q318
                                                                     have q320 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                                     have q321 := Oom.fuse_cancel _ _ _ _ _ _ q320 q267 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q322 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q323 := Oom.fuse_pos _ _ _ _ _ _ q322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q319)
                                                                     have q324 := Oom.fuse_neg _ _ _ _ _ _ q273 rfl rfl rfl false false q323
                                                                     have q325 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q269 q324)
                                                                     have q326 := Oom.fuse_pos _ _ _ _ _ _ q225 rfl rfl rfl true _ q265 q325
                                                                     have q327 := Oom.fuse_cancel _ _ _ _ _ _ q164 q171 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                     have q329 := Oom.fuse_neg _ _ _ _ _ _ q328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q326
                                                                     let q330 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q171 Oom.dotZ)
                                                                     have q331 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q171 (Oom.dot (Int.ofNat 104) (Oom.L c.s) Oom.dotZ))))
                                                                       (Oom.Miss false q330) _ q199 q221 q329
                                                                     have q332 := Oom.fuse_pos _ _ _ _ _ _ q183 rfl rfl rfl true _ q198 (Oom.FM.Forward.toHolds _ _ q331)
                                                                     have q333 := Oom.fuse_neg _ _ _ _ _ _ q179 rfl rfl rfl false false q332
                                                                     have q334 := Oom.fuse_left _ _ _ _ _ _ q20 q11 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                                     have q335 := Oom.fuse_cancel _ _ _ _ _ _ q334 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                     have q337 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor f.bits)
                                                                     have q338 := Oom.fuse_pos _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q326 q337
                                                                     have q339 := Oom.fuse_cancel _ _ _ _ _ _ q165 q166 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q340 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q341 := Oom.fuse_neg _ _ _ _ _ _ q340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q338
                                                                     have q342 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q175 q333 q341)
                                                                     have q343 := Oom.fuse_cancel _ _ _ _ _ _ q161 q166 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q345 := Oom.fuse_pos _ _ _ _ _ _ q344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q342
                                                                     have q346 := Oom.fuse_neg _ _ _ _ _ _ q169 rfl rfl rfl false false q345
                                                                     have q347 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q147 (Oom.dot (Int.ofNat 1) q166 Oom.dotZ)))) _
                                                                       (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Focus.w_eq c f))) q346
                                                                     have q348 := Oom.fuse_pos _ _ _ _ _ _ q163 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q347)
                                                                     have q349 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 700)
                                                                     have q350 := Oom.fuse_right _ _ _ _ _ _ q349 q6 (Int.ofNat 700) (Int.negSucc 0) rfl
                                                                     have q351 := Oom.fuse_left _ _ _ _ _ _ q350 (Oom.L q132) (Int.ofNat 700) (Int.ofNat 1) rfl
                                                                     have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 q146 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q354 := Oom.fuse_cancel _ _ _ _ _ _ q109 (Oom.L q132) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q356 := Oom.fuse_neg _ _ _ _ _ _ q355 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q126
                                                                     have q357 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q132) (Oom.dot (Int.ofNat 1) q108 Oom.dotZ)))) _
                                                                       (Oom.Laws.L_leRow _ _ (@P_upper c g)) q356
                                                                     have q358 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L q132) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q360 := Oom.fuse_pos _ _ _ _ _ _ q359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q357)
                                                                     have q361 := Oom.fuse_neg _ _ _ _ _ _ q353 rfl rfl rfl false false q360
                                                                     have q362 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 700) (Int.ofNat 700000000000000000000000000000000000001)
                                                                     have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q6 (Int.negSucc 699) (Int.ofNat 1) rfl
                                                                     have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                                                     have q365 := Oom.fuse_pos _ _ _ _ _ _ q364 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q260
                                                                     have q366 := Oom.fuse_cancel _ _ _ _ _ _ q134 q146 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                     have q368 := Oom.fuse_neg _ _ _ _ _ _ q367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q365
                                                                     have q369 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q146 (Oom.dot (Int.ofNat 700) (Oom.L q132) Oom.dotZ))))
                                                                       (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q146 Oom.dotZ))) _ (@Oom.Laws.L_powRow_up q132 _ _ rfl 700 (@shield_eq _)
                                                                       (@Eq.refl Bool true)) q361 q368
                                                                     have q370 := Oom.fuse_pos _ _ _ _ _ _ q159 rfl rfl rfl true _ q348 (Oom.FM.Forward.toHolds _ _ q369)
                                                                     have q371 := Oom.fuse_neg _ _ _ _ _ _ q154 rfl rfl rfl false false q370
                                                                     have q372 := Oom.fuse_left _ _ _ _ _ _ q20 q6 (Int.negSucc 699) (Int.negSucc 699) rfl
                                                                     have q373 := Oom.fuse_left _ _ _ _ _ _ q372 q11 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                                     have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q376 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000700)
                                                                       (Int.ofNat 104000000000000000000000000000000000000000000000000000700000000000000000000000000000000000001)
                                                                     have q377 := Oom.fuse_cancel _ _ _ _ _ _ q376 q6 (Int.negSucc 104000000000000000000000000000000000000000000000000000699) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q378 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000)
                                                                     have q379 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q378
                                                                     have q380 := Oom.fuse_pos _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q260
                                                                     have q381 := Oom.fuse_both _ _ _ _ _ _ q222 q6 (Int.negSucc 699) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                       (Int.negSucc 104000000000000000000000000000000000000000000000000000699) rfl
                                                                     have q382 := Oom.fuse_cancel _ _ _ _ _ _ q381 q11 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q383 := Oom.fuse_both _ _ _ _ _ _ q382 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q384 := Oom.fuse_pos _ _ _ _ _ _ q383 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q380 q325
                                                                     have q385 := Oom.fuse_pos _ _ _ _ _ _ q375 rfl rfl rfl true _ q384 q337
                                                                     have q386 := Oom.fuse_cancel _ _ _ _ _ _ q136 q133 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q388 := Oom.fuse_neg _ _ _ _ _ _ q387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q385
                                                                     have q389 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q150 q371 q388)
                                                                     have q390 := Oom.fuse_pos _ _ _ _ _ _ q144 rfl rfl rfl true _ Oom.miss_zero q389
                                                                     have q391 := Oom.fuse_neg _ _ _ _ _ _ q139 rfl rfl rfl false false q390
                                                                     have q392 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q92 (Oom.dot (Int.ofNat 1) q133 Oom.dotZ)))) _
                                                                       (@Oom.Laws.L_leRow _ _ (@mass₁ c g f)) q391
                                                                     have q393 := Oom.fuse_pos _ _ _ _ _ _ q106 rfl rfl rfl true _ q131 (Oom.FM.Forward.toHolds _ _ q392)
                                                                     have q394 := Oom.fuse_neg _ _ _ _ _ _ q100 rfl rfl rfl false false q393
                                                                     have q395 := Oom.fuse_left _ _ _ _ _ _ q20 q6 (Int.negSucc 700) (Int.negSucc 700) rfl
                                                                     have q396 := Oom.fuse_left _ _ _ _ _ _ q395 q11 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                                     have q397 := Oom.fuse_cancel _ _ _ _ _ _ q396 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q399 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000701)
                                                                       (Int.ofNat 104000000000000000000000000000000000000000000000000000701000000000000000000000000000000000001)
                                                                     have q400 := Oom.fuse_cancel _ _ _ _ _ _ q399 q6 (Int.negSucc 104000000000000000000000000000000000000000000000000000700) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q401 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000701000000000000000000000000000000000000)
                                                                     have q402 := Oom.fuse_both _ _ _ _ _ _ q400 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q401
                                                                     have q403 := Oom.fuse_pos _ _ _ _ _ _ q402 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q260
                                                                     have q404 := Oom.fuse_both _ _ _ _ _ _ q222 q6 (Int.negSucc 700) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                       (Int.negSucc 104000000000000000000000000000000000000000000000000000700) rfl
                                                                     have q405 := Oom.fuse_cancel _ _ _ _ _ _ q404 q11 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q407 := Oom.fuse_pos _ _ _ _ _ _ q406 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q403 q325
                                                                     have q408 := Oom.fuse_pos _ _ _ _ _ _ q398 rfl rfl rfl true _ q407 q337
                                                                     have q409 := Oom.fuse_cancel _ _ _ _ _ _ q83 q81 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q411 := Oom.fuse_neg _ _ _ _ _ _ q410 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q408
                                                                     have q412 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q96 q394 q411)
                                                                     have q413 := Oom.fuse_pos _ _ _ _ _ _ q90 rfl rfl rfl true _ Oom.miss_zero q412
                                                                     have q414 := Oom.fuse_neg _ _ _ _ _ _ q86 rfl rfl rfl false false q413
                                                                     have q415 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q30 (Oom.dot (Int.ofNat 1) q81 Oom.dotZ)))) _
                                                                       (Oom.Laws.L_leRow _ _ (peak_le q80)) q414
                                                                     have q416 := Oom.fuse_pos _ _ _ _ _ _ q43 rfl rfl rfl true _ q78 (Oom.FM.Forward.toHolds _ _ q415)
                                                                     have q417 := Oom.fuse_neg _ _ _ _ _ _ q37 rfl rfl rfl false false q416
                                                                     have q418 := Oom.fuse_left _ _ _ _ _ _ q395 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q419 := Oom.fuse_left _ _ _ _ _ _ q418 q11 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                                     have q420 := Oom.fuse_cancel _ _ _ _ _ _ q419 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q421 := Oom.fuse_both _ _ _ _ _ _ q420 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q422 := Oom.fuse_left _ _ _ _ _ _ q20 q6 (Int.negSucc 104000000000000000000000000000000000000000000000000000700)
                                                                       (Int.negSucc 104000000000000000000000000000000000000000000000000000700) rfl
                                                                     have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q9 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q425 := Oom.fuse_pos _ _ _ _ _ _ q424 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q403 (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q8))
                                                                     have q426 := Oom.fuse_left _ _ _ _ _ _ q404 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q427 := Oom.fuse_cancel _ _ _ _ _ _ q426 q11 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q428 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q429 := Oom.fuse_pos _ _ _ _ _ _ q428 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q425 q325
                                                                     have q430 := Oom.fuse_pos _ _ _ _ _ _ q421 rfl rfl rfl true _ q429 q337
                                                                     have q431 := Oom.fuse_cancel _ _ _ _ _ _ q14 q29 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q433 := Oom.fuse_neg _ _ _ _ _ _ q432 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q430
                                                                     have q434 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q33 q417 q433)
                                                                     have q435 := Oom.fuse_cancel _ _ _ _ _ _ q24 q29 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q437 := Oom.fuse_pos _ _ _ _ _ _ q436 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q434
                                                                     have q438 := Oom.fuse_left _ _ _ _ _ _ q14 q29 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q439 := Oom.fuse_cancel _ _ _ _ _ _ q438 q15 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q441 := Oom.fuse_neg _ _ _ _ _ _ q440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q437
                                                                     have q442 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.ofNat 1) q29 Oom.dotZ)))) _
                                                                       (@Oom.Laws.L_leRow q2 _ (@Oom.sum_bound _ _ _)) q441
                                                                     have q443 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q442)
                                                                     have q444 := Oom.fuse_neg _ _ _ _ _ _ q19 rfl rfl rfl false false q443
                                                                     have q445 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q446 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q447 := Oom.fuse_pos _ _ _ _ _ _ q446 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                                     have q448 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q17 (Oom.dot (Int.ofNat 1) q13 (Oom.dot (Int.ofNat 104) q11
                                                                       (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.ofNat 701) q6 Oom.dotZ))))))) _ q447
                                                                     have q449 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999299)
                                                                     have q450 := Oom.fuse_both _ _ _ _ _ _ q449 q6 (Int.ofNat 701) (Int.negSucc 999999) (Int.negSucc 0) rfl
                                                                     have q451 := Oom.fuse_cancel _ _ _ _ _ _ q450 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q11 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                     have q453 := Oom.fuse_cancel _ _ _ _ _ _ q452 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q454 := Oom.fuse_cancel _ _ _ _ _ _ q453 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q455 := Oom.fuse_both _ _ _ _ _ _ q454 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q456 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000)
                                                                     have q457 := Oom.fuse_cancel _ _ _ _ _ _ q456 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                                                     have q459 := Oom.fuse_pos _ _ _ _ _ _ q458 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q260
                                                                     have q463 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999) (Int.ofNat 1000000) rfl
                                                                     have q464 := Oom.fuse_right _ _ _ _ _ _ q463 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q465 := Oom.fuse_right _ _ _ _ _ _ q464 q11 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                                     have q466 := Oom.fuse_right _ _ _ _ _ _ q465 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                     have q467 := Oom.fuse_left _ _ _ _ _ _ q466 (Oom.L (boxGuess f)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q468 := Oom.fuse_cancel _ _ _ _ _ _ q467 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q470 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.ofNat 1000000) (Int.negSucc 999999) rfl
                                                                     have q471 := Oom.fuse_cancel _ _ _ _ _ _ q470 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 q11 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                     have q473 := Oom.fuse_cancel _ _ _ _ _ _ q472 q13 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q474 := Oom.fuse_cancel _ _ _ _ _ _ q473 (Oom.L (boxGuess f)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q475 := Oom.fuse_both _ _ _ _ _ _ q474 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     let q477 := Oom.L (Focus.hop f * c.r0 ^ shield 1000000)
                                                                     have q479 := fun (q476 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (boxGuess f)) (Oom.dot (Int.negSucc 0) q477 Oom.dotZ)))) =>
                                                                       Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q477 _ _ _ rfl) q476)
                                                                     let q481 := Oom.L (c.r0 ^ shield 1000000)
                                                                     let q482 := Oom.L (Focus.hop f)
                                                                     have q486 := fun (q480 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q477 (Oom.dot (Int.negSucc 0) q481 (Oom.dot
                                                                       (Int.negSucc 0) q482 Oom.dotZ))))) (q483 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q482 Oom.dotZ))) (q484 : Oom.Miss false (Oom.dot
                                                                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q481 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q477 _ _ _
                                                                       (@Oom.Order.step _ _ q482 q481 _ _ rfl) rfl) q480) q483 q484
                                                                     have q487 := Oom.fuse_left _ _ _ _ _ _ q466 q482 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q488 := Oom.fuse_left _ _ _ _ _ _ q487 q481 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q489 := Oom.fuse_cancel _ _ _ _ _ _ q488 q477 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q491 := Oom.fuse_left _ _ _ _ _ _ q470 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q492 := Oom.fuse_left _ _ _ _ _ _ q491 q11 (Int.ofNat 104) (Int.ofNat 104) rfl
                                                                     have q493 := Oom.fuse_left _ _ _ _ _ _ q492 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                     have q494 := Oom.fuse_left _ _ _ _ _ _ q493 q482 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q495 := Oom.fuse_cancel _ _ _ _ _ _ q494 q481 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q496 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q497 := Oom.fuse_cancel _ _ _ _ _ _ q20 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q498 := Oom.fuse_cancel _ _ _ _ _ _ q497 q11 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                     have q499 := Oom.fuse_cancel _ _ _ _ _ _ q498 q13 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q500 := Oom.fuse_cancel _ _ _ _ _ _ q499 q482 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     let q503 := Oom.L (f.b * f.w)
                                                                     have q504 := Oom.eq_le _ (Focus.hop f) (@Eq.refl ℕ (f.b * f.w))
                                                                     have q506 := fun (q502 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q482 (Oom.dot (Int.negSucc 0) q503 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q504
                                                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q503 q482 _ _ rfl) q502)
                                                                     have q507 := Oom.fuse_right _ _ _ _ _ _ q5 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q508 := Oom.fuse_right _ _ _ _ _ _ q507 q11 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                                     have q509 := Oom.fuse_right _ _ _ _ _ _ q508 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                     have q510 := Oom.fuse_left _ _ _ _ _ _ q509 q503 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q511 := Oom.fuse_cancel _ _ _ _ _ _ q510 q482 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q512 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q517 := fun (q513 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q503 (Oom.dot (Int.negSucc 0) q147 (Oom.dot (Int.negSucc 0)
                                                                       (Oom.L f.b) Oom.dotZ))))) (q514 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.b) Oom.dotZ))) (q515 : Oom.Miss false (Oom.dot
                                                                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q147 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q503 _ _ _
                                                                       (@Oom.Order.step _ _ _ q147 _ _ rfl) rfl) q513) q514 q515
                                                                     have q518 := Oom.fuse_left _ _ _ _ _ _ q508 (Oom.L f.b) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q519 := Oom.fuse_right _ _ _ _ _ _ q518 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                     have q520 := Oom.fuse_left _ _ _ _ _ _ q519 q147 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q521 := Oom.fuse_cancel _ _ _ _ _ _ q520 q503 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q523 := Oom.fuse_left _ _ _ _ _ _ q20 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q524 := Oom.fuse_cancel _ _ _ _ _ _ q523 q11 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                     have q525 := Oom.fuse_left _ _ _ _ _ _ q524 (Oom.L f.b) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q526 := Oom.fuse_cancel _ _ _ _ _ _ q525 q13 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q527 := Oom.fuse_cancel _ _ _ _ _ _ q526 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q528 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q531 := fun (q529 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L f.b) (Oom.dot (Int.negSucc 0) q57 Oom.dotZ)))) =>
                                                                       Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.b_eq c f))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q57 _ _ _ rfl) q529)
                                                                     have q532 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.d :))
                                                                     let q534 := Oom.dot (Int.negSucc 0) q9 Oom.dotZ
                                                                     have q535 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
                                                                     have q537 := fun (q533 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V f.d) q534))) => Oom.Laws.V_le _ _ q535 (@Oom.Order.restore _ _ _ _
                                                                       (@Oom.Order.step _ _ q9 _ _ q534 rfl) q533)
                                                                     have q538 := Oom.fuse_cancel _ _ _ _ _ _ q497 (Oom.V f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q540 := Oom.fuse_pos _ _ _ _ _ _ q539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q537)
                                                                     have q541 := Oom.fuse_left _ _ _ _ _ _ q507 (Oom.V f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q542 := Oom.fuse_cancel _ _ _ _ _ _ q541 q57 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q544 := Oom.fuse_neg _ _ _ _ _ _ q543 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q540
                                                                     have q545 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q57 (Oom.dot (Int.negSucc 0) (Oom.V f.d) Oom.dotZ)))) _ q532 q544
                                                                     have q546 := Oom.fuse_cancel _ _ _ _ _ _ q497 q57 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q547 := Oom.fuse_both _ _ _ _ _ _ q546 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q548 := Oom.fuse_pos _ _ _ _ _ _ q547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q545)
                                                                     have q549 := Oom.fuse_left _ _ _ _ _ _ q507 q57 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q550 := Oom.fuse_cancel _ _ _ _ _ _ q549 (Oom.L f.b) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q551 := Oom.fuse_both _ _ _ _ _ _ q550 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q552 := Oom.fuse_neg _ _ _ _ _ _ q551 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q548
                                                                     have q553 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q531 q552)
                                                                     have q554 := Oom.fuse_cancel _ _ _ _ _ _ q497 (Oom.L f.b) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q556 := Oom.fuse_pos _ _ _ _ _ _ q555 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q553
                                                                     have q559 := fun (q557 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q147 q173))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _
                                                                       (@Focus.w_eq c f))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q166 q147 _ q173 rfl) q557)
                                                                     have q560 := Oom.fuse_right _ _ _ _ _ _ q5 q11 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                                     have q561 := Oom.fuse_right _ _ _ _ _ _ q560 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q562 := Oom.fuse_left _ _ _ _ _ _ q561 q166 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q563 := Oom.fuse_cancel _ _ _ _ _ _ q562 q147 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q564 := Oom.fuse_both _ _ _ _ _ _ q563 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q565 := Oom.fuse_cancel _ _ _ _ _ _ q20 q11 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                                     have q566 := Oom.fuse_cancel _ _ _ _ _ _ q565 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q567 := Oom.fuse_cancel _ _ _ _ _ _ q566 q166 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q568 := Oom.fuse_both _ _ _ _ _ _ q567 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q573 := fun (q569 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q166 (Oom.dot (Int.negSucc 0) q171 (Oom.dot (Int.negSucc 0)
                                                                       (Oom.L f.d) Oom.dotZ))))) (q570 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.d) Oom.dotZ))) (q571 : Oom.Miss false q330) =>
                                                                       Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q166 _ _ _ (@Oom.Order.step _ _ _ q171 _ _ rfl) rfl) q569) q570 q571
                                                                     have q574 := Oom.fuse_left _ _ _ _ _ _ q561 (Oom.L f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q575 := Oom.fuse_left _ _ _ _ _ _ q574 q171 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q576 := Oom.fuse_cancel _ _ _ _ _ _ q575 q166 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q577 := Oom.fuse_both _ _ _ _ _ _ q576 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q578 := Oom.fuse_left _ _ _ _ _ _ q565 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q579 := Oom.fuse_left _ _ _ _ _ _ q578 (Oom.L f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q580 := Oom.fuse_cancel _ _ _ _ _ _ q579 q171 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q581 := Oom.fuse_both _ _ _ _ _ _ q580 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q584 := fun (q582 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L f.d) (Oom.dot (Int.negSucc 0) (Oom.L q8) Oom.dotZ)))) =>
                                                                       Oom.Laws.L_leRow _ _ q535 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q582)
                                                                     have q585 := Oom.fuse_right _ _ _ _ _ _ q5 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q586 := Oom.fuse_left _ _ _ _ _ _ q585 (Oom.L q8) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q587 := Oom.fuse_cancel _ _ _ _ _ _ q586 (Oom.L f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q588 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q589 := Oom.fuse_cancel _ _ _ _ _ _ q20 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 (Oom.L q8) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q592 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q8) (Oom.dot (Int.negSucc 0) q13 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                                       (@Eq.refl ℕ q8))
                                                                     have q593 := Oom.fuse_pos _ _ _ _ _ _ q591 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q592
                                                                     have q594 := Oom.fuse_neg _ _ _ _ _ _ q588 rfl rfl rfl false false q593
                                                                     have q595 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q584 q594)
                                                                     have q596 := Oom.fuse_cancel _ _ _ _ _ _ q589 (Oom.L f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q597 := Oom.fuse_both _ _ _ _ _ _ q596 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q598 := Oom.fuse_pos _ _ _ _ _ _ q597 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q595
                                                                     have q599 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 104 :)) _ (shield_eq 104) (@Eq.refl Bool true)
                                                                     have q600 := Oom.fuse_right _ _ _ _ _ _ q200 q11 (Int.negSucc 103) (Int.ofNat 1) rfl
                                                                     have q601 := Oom.fuse_left _ _ _ _ _ _ q600 (Oom.L c.s) (Int.negSucc 103) (Int.negSucc 0) rfl
                                                                     have q602 := Oom.fuse_cancel _ _ _ _ _ _ q601 q171 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q603 := Oom.fuse_both _ _ _ _ _ _ q602 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q606 := fun (q604 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) =>
                                                                       Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q604)
                                                                     have q607 := Oom.fuse_right _ _ _ _ _ _ q5 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q608 := Oom.fuse_left _ _ _ _ _ _ q607 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q609 := Oom.fuse_cancel _ _ _ _ _ _ q608 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q611 := Oom.fuse_cancel _ _ _ _ _ _ q20 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q612 := Oom.fuse_cancel _ _ _ _ _ _ q611 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q613 := Oom.fuse_both _ _ _ _ _ _ q612 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q614 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                                                     have q615 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q11 Oom.dotZ)) :) q614
                                                                     have q616 := Oom.fuse_pos _ _ _ _ _ _ q613 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q615
                                                                     have q617 := Oom.fuse_neg _ _ _ _ _ _ q610 rfl rfl rfl false false q616
                                                                     have q618 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q606 q617)
                                                                     have q619 := Oom.fuse_cancel _ _ _ _ _ _ q611 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q620 := Oom.fuse_both _ _ _ _ _ _ q619 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q621 := Oom.fuse_pos _ _ _ _ _ _ q620 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q618
                                                                     have q622 := Oom.fuse_neg _ _ _ _ _ _ q603 rfl rfl rfl false false q621
                                                                     have q623 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q171 (Oom.dot (Int.negSucc 103)
                                                                       (Oom.L c.s) Oom.dotZ)))) _ q599 q622
                                                                     have q624 := Oom.fuse_pos _ _ _ _ _ _ q581 rfl rfl rfl true _ q598 (Oom.FM.Forward.toHolds _ _ q623)
                                                                     have q625 := Oom.fuse_neg _ _ _ _ _ _ q577 rfl rfl rfl false false q624
                                                                     have q626 := Oom.fuse_right _ _ _ _ _ _ q20 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q627 := Oom.fuse_cancel _ _ _ _ _ _ q626 (Oom.L f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q628 := Oom.fuse_both _ _ _ _ _ _ q627 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                     have q629 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                     have q630 := Oom.fuse_pos _ _ _ _ _ _ q629 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q337
                                                                     have q631 := Oom.fuse_pos _ _ _ _ _ _ q628 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q630 q595
                                                                     let q632 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q166 (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.negSucc 103) q11 Oom.dotZ)))
                                                                     have q633 := Oom.FM.Forward.constImp (Oom.Miss false q632) _ q631
                                                                     have q634 := Oom.fuse_right _ _ _ _ _ _ q20 q11 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                                     have q635 := Oom.fuse_cancel _ _ _ _ _ _ q634 q171 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q636 := Oom.fuse_both _ _ _ _ _ _ q635 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                     have q637 := Oom.fuse_pos _ _ _ _ _ _ q264 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q260
                                                                     have q638 := Oom.fuse_pos _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q637 q325
                                                                     have q639 := Oom.fuse_pos _ _ _ _ _ _ q636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q638 (Oom.FM.Forward.toHolds _ _ q623)
                                                                     have q640 := Oom.FM.Forward.constImp (Oom.Miss false q632) _ q639
                                                                     have q641 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q573 q625 q633 q640)
                                                                     have q642 := Oom.fuse_pos _ _ _ _ _ _ q568 rfl rfl rfl true _ Oom.miss_zero q641
                                                                     have q643 := Oom.fuse_neg _ _ _ _ _ _ q564 rfl rfl rfl false false q642
                                                                     have q644 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q559 q643)
                                                                     have q645 := Oom.fuse_pos _ _ _ _ _ _ q528 rfl rfl rfl true _ q556 q644
                                                                     have q646 := Oom.fuse_neg _ _ _ _ _ _ q522 rfl rfl rfl false false q645
                                                                     have q647 := Oom.fuse_right _ _ _ _ _ _ q20 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q648 := Oom.fuse_cancel _ _ _ _ _ _ q647 (Oom.L f.b) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q649 := Oom.fuse_both _ _ _ _ _ _ q648 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                     have q650 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                     have q651 := Oom.fuse_pos _ _ _ _ _ _ q650 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                       (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q8))
                                                                     have q652 := Oom.fuse_pos _ _ _ _ _ _ q649 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q651 q553
                                                                     let q653 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q503 (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.negSucc 103) q11 q534)))
                                                                     have q654 := Oom.FM.Forward.constImp (Oom.Miss false q653) _ q652
                                                                     have q655 := Oom.fuse_right _ _ _ _ _ _ q634 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q656 := Oom.fuse_cancel _ _ _ _ _ _ q655 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q657 := Oom.fuse_both _ _ _ _ _ _ q656 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q658 := Oom.fuse_pos _ _ _ _ _ _ q336 rfl rfl rfl false _ q638 q337
                                                                     have q659 := Oom.fuse_pos _ _ _ _ _ _ q657 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q658 q644
                                                                     have q660 := Oom.FM.Forward.constImp (Oom.Miss false q653) _ q659
                                                                     have q661 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q517 q646 q654 q660)
                                                                     have q662 := Oom.fuse_cancel _ _ _ _ _ _ q499 q503 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q663 := Oom.fuse_both _ _ _ _ _ _ q662 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q664 := Oom.fuse_pos _ _ _ _ _ _ q663 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q661
                                                                     have q665 := Oom.fuse_neg _ _ _ _ _ _ q512 rfl rfl rfl false false q664
                                                                     have q666 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q506 q665)
                                                                     have q667 := Oom.fuse_pos _ _ _ _ _ _ q501 rfl rfl rfl true _ Oom.miss_zero q666
                                                                     have q668 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 1000000 :)) _ (shield_eq 1000000) (@Eq.refl Bool true)
                                                                     have q669 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000)
                                                                     have q670 := Oom.fuse_right _ _ _ _ _ _ q669 q6 (Int.negSucc 999999) (Int.ofNat 1) rfl
                                                                     have q671 := Oom.fuse_left _ _ _ _ _ _ q670 q108 (Int.negSucc 999999) (Int.negSucc 0) rfl
                                                                     have q672 := Oom.fuse_cancel _ _ _ _ _ _ q671 q481 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q673 := Oom.fuse_both _ _ _ _ _ _ q672 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q676 := fun (q674 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q108 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) Oom.dotZ))) :)) =>
                                                                       Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r0_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q108 _ _ rfl) q674)
                                                                     have q677 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q678 := Oom.fuse_left _ _ _ _ _ _ q677 (Oom.L (2 ^ c.R0) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q679 := Oom.fuse_cancel _ _ _ _ _ _ q678 q108 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q680 := Oom.fuse_both _ _ _ _ _ _ q679 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q681 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q682 := Oom.fuse_cancel _ _ _ _ _ _ q681 (Oom.L (2 ^ c.R0) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q683 := Oom.fuse_both _ _ _ _ _ _ q682 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q684 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
                                                                     have q685 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R0)) (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)) :) q684
                                                                     have q686 := Oom.fuse_pos _ _ _ _ _ _ q683 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q685
                                                                     have q687 := Oom.fuse_neg _ _ _ _ _ _ q680 rfl rfl rfl false false q686
                                                                     have q688 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q676 q687)
                                                                     have q689 := Oom.fuse_cancel _ _ _ _ _ _ q681 q108 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q691 := Oom.fuse_pos _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q688
                                                                     have q692 := Oom.fuse_neg _ _ _ _ _ _ q673 rfl rfl rfl false false q691
                                                                     have q693 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q481 (Oom.dot (Int.negSucc 999999) q108 Oom.dotZ)))) _ q668 q692
                                                                     have q694 := Oom.fuse_pos _ _ _ _ _ _ q496 rfl rfl rfl true _ q667 (Oom.FM.Forward.toHolds _ _ q693)
                                                                     have q695 := Oom.fuse_neg _ _ _ _ _ _ q490 rfl rfl rfl false false q694
                                                                     have q696 := Oom.fuse_right _ _ _ _ _ _ q647 q11 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                                     have q697 := Oom.fuse_right _ _ _ _ _ _ q696 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q698 := Oom.fuse_cancel _ _ _ _ _ _ q697 q482 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q699 := Oom.fuse_both _ _ _ _ _ _ q698 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q700 := Oom.fuse_left _ _ _ _ _ _ q20 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q701 := Oom.fuse_left _ _ _ _ _ _ q700 q11 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                                     have q702 := Oom.fuse_cancel _ _ _ _ _ _ q701 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q703 := Oom.fuse_both _ _ _ _ _ _ q702 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q704 := Oom.fuse_left _ _ _ _ _ _ q20 q6 (Int.negSucc 103999999999999999999999999999999999999999999999999999999)
                                                                       (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                                                     have q705 := Oom.fuse_cancel _ _ _ _ _ _ q704 q9 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q707 := Oom.fuse_pos _ _ _ _ _ _ q706 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q637 (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q8))
                                                                     have q708 := Oom.fuse_left _ _ _ _ _ _ q223 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q709 := Oom.fuse_cancel _ _ _ _ _ _ q708 q11 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q710 := Oom.fuse_both _ _ _ _ _ _ q709 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                     have q711 := Oom.fuse_pos _ _ _ _ _ _ q710 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q707 q325
                                                                     have q712 := Oom.fuse_pos _ _ _ _ _ _ q703 rfl rfl rfl false _ q711 q337
                                                                     have q713 := Oom.fuse_pos _ _ _ _ _ _ q699 rfl rfl rfl false _ q712 q666
                                                                     let q714 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q477 (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.negSucc 103) q11 (Oom.dot (Int.negSucc 0) q9 (Oom.dot
                                                                       (Int.negSucc 999999) q6 Oom.dotZ)))))
                                                                     have q715 := Oom.FM.Forward.constImp (Oom.Miss false q714) _ q713
                                                                     have q716 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000) (Int.ofNat 1000000000000000000000000000000000000000001)
                                                                     have q717 := Oom.fuse_cancel _ _ _ _ _ _ q716 q6 (Int.negSucc 999999) (Int.ofNat 1) rfl
                                                                     have q718 := Oom.fuse_both _ _ _ _ _ _ q717 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                                                     have q719 := Oom.fuse_pos _ _ _ _ _ _ q718 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q260
                                                                     have q720 := Oom.fuse_right _ _ _ _ _ _ q20 q6 (Int.negSucc 999999) (Int.negSucc 999999) rfl
                                                                     have q721 := Oom.fuse_cancel _ _ _ _ _ _ q720 q481 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q722 := Oom.fuse_both _ _ _ _ _ _ q721 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                     have q723 := Oom.fuse_pos _ _ _ _ _ _ q722 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q719 (Oom.FM.Forward.toHolds _ _ q693)
                                                                     have q724 := Oom.FM.Forward.constImp (Oom.Miss false q714) _ q723
                                                                     have q725 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q486 q695 q715 q724)
                                                                     have q726 := Oom.fuse_cancel _ _ _ _ _ _ q473 q477 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q727 := Oom.fuse_both _ _ _ _ _ _ q726 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q728 := Oom.fuse_pos _ _ _ _ _ _ q727 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q725
                                                                     have q729 := Oom.fuse_left _ _ _ _ _ _ q466 q477 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q730 := Oom.fuse_cancel _ _ _ _ _ _ q729 (Oom.L (boxGuess f)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q731 := Oom.fuse_both _ _ _ _ _ _ q730 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q732 := Oom.fuse_neg _ _ _ _ _ _ q731 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q728
                                                                     have q733 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q479 q732)
                                                                     have q734 := Oom.fuse_pos _ _ _ _ _ _ q475 rfl rfl rfl true _ Oom.miss_zero q733
                                                                     have q735 := Oom.fuse_neg _ _ _ _ _ _ q469 rfl rfl rfl true true q734
                                                                     have q739 := fun (q1 : Nat.lt (boxGuess f) q3) => have q462 := (fun (q460 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot
                                                                       (Int.negSucc 0) (Oom.L (boxGuess f)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q17 _ _ rfl) q460) :);
                                                                       have q736 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q462 q735) :); have q737 := (Oom.fuse_pos _ _ _ _ _ _ q455 rfl rfl rfl false _ q459 q736 :);
                                                                       (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q17 (Oom.dot (Int.ofNat 1) q15 Oom.dotZ)))) _ _
                                                                          (And.right q4) q444 q448 q737 :)
                                                                     exact Nat.le_of_not_gt q739))).transfer
  intro t
  apply (g.coeff_tests f x π matchP
    (fun s => t (s.meter false false) (s.meter false true))).trans
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← g.integrate, Finset.sum_mul]
  rfl

private lemma freeze (K : g.Book₁ f) :
    Side (L2 c) (H2 c) (f.hop * c.r ^ ⌜10000⌝)
      (fun H => (g.score f K H).meter)
      (g.weighted f x π K) := by
  apply Side.fixed _ (fun j => ∑ i, if j then (K i).hi.val else (K i).lo.val)
    (fun _ => rfl)
  rw [funext (g.weighted_eq f x π K)]
  refine Balance.sum (fun Y => scalar
      ((g.inner f K).balance (g.pins₂ f x π K Y) (fun _ => g.sound₂ f _))
      (exponent K) ((g.outer f).panel (g.pins₁ f x π) K Y) (by (set_option backward.isDefEq.respectTransparency false in
                                                                have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (L2 c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999)
                                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000) rfl
                                                                have q10 := Oom.eq_le _ (L2 c) (@Eq.refl ℕ (c.r ^ shield 1000000000 :))
                                                                have q12 := fun (q9 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (L2 c)) (Oom.dot (Int.negSucc 0) (Oom.L
                                                                  (c.r ^ shield 1000000000)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q10 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q9)
                                                                have q13 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 1000000000 :)) _ (shield_eq 1000000000) (@Eq.refl Bool true)
                                                                have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000)
                                                                have q15 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.L c.r) (Int.negSucc 999999999) (Int.negSucc 0) rfl
                                                                have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (c.r ^ shield 1000000000) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q17 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000)
                                                                have q18 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999)
                                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q17
                                                                have q21 := fun (q19 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) Oom.dotZ))) :)) =>
                                                                  Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q19)
                                                                have q22 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R :))
                                                                let q24 := Oom.V (shield 1000000000000000000 * c.R0)
                                                                have q26 := fun (q23 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q24 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                  (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q24 _ _ _ rfl) q23)
                                                                have q27 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                                have q28 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q30 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                have q31 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                  (Int.ofNat 1000000000000000000000000000000000000) q30
                                                                have q32 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                let q36 := Oom.V (shield 1000000000000000000 * c.M)
                                                                have q38 := fun (q35 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q36 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                  (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q36 _ _ _ rfl) q35)
                                                                have q39 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                have q43 := fun (q41 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                  (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q41)
                                                                have q44 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                                have q45 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q44)
                                                                have q46 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                have q48 := Oom.fuse_pos _ _ _ _ _ _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q45
                                                                have q49 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                                have q52 := Oom.fuse_neg _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q48
                                                                have q53 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q43 q52)
                                                                have q54 := Oom.fuse_pos _ _ _ _ _ _ q40 rfl rfl rfl true _ Oom.miss_zero q53
                                                                have q55 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q36 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q57 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                                have q58 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q57
                                                                have q59 := Oom.fuse_neg _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q54
                                                                have q60 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q36 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                                  (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q59
                                                                have q61 := Oom.fuse_cancel _ _ _ _ _ _ q32 q36 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                have q63 := Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q60)
                                                                have q64 := Oom.fuse_left _ _ _ _ _ _ q5 q36 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q57
                                                                have q67 := Oom.fuse_neg _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q63
                                                                have q68 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q38 q67)
                                                                have q69 := Oom.fuse_pos _ _ _ _ _ _ q34 rfl rfl rfl true _ Oom.miss_zero q68
                                                                have q70 := Oom.fuse_neg _ _ _ _ _ _ q31 rfl rfl rfl false false q69
                                                                have q71 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q24 (Oom.dot (Int.negSucc 999999999999999999)
                                                                  (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q70
                                                                have q72 := Oom.fuse_cancel _ _ _ _ _ _ q32 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                  (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                have q74 := Oom.fuse_pos _ _ _ _ _ _ q73 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q71)
                                                                have q75 := Oom.fuse_left _ _ _ _ _ _ q5 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q30
                                                                have q78 := Oom.fuse_neg _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q74
                                                                have q79 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q26 q78)
                                                                have q80 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                  (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                have q82 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q79
                                                                have q83 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V c.R) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                                have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q82
                                                                have q87 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) (Oom.dot (Int.negSucc 0)
                                                                  (Oom.V c.R) Oom.dotZ))) :) _ q22 q86
                                                                have q88 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                  (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                have q90 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q87)
                                                                have q91 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.L c.r) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q30
                                                                have q94 := Oom.fuse_neg _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q90
                                                                have q95 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q21 q94)
                                                                have q96 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L c.r) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                  (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                have q98 := Oom.fuse_pos _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q95
                                                                have q99 := Oom.fuse_neg _ _ _ _ _ _ q18 rfl rfl rfl false false q98
                                                                have q100 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (c.r ^ shield 1000000000)) (Oom.dot (Int.negSucc 999999999)
                                                                  (Oom.L c.r) Oom.dotZ))) :) _ q13 q99
                                                                have q101 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L (c.r ^ shield 1000000000) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000)
                                                                  (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                have q103 := Oom.fuse_pos _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q100)
                                                                have q104 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (c.r ^ shield 1000000000) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 (Oom.L (L2 c)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999)
                                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000) q17
                                                                have q107 := Oom.fuse_neg _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q103
                                                                have q108 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q12 q107)
                                                                have q109 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.L (L2 c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000)
                                                                  (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                have q111 := Oom.fuse_pos _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q108
                                                                have q112 := Oom.fuse_neg _ _ _ _ _ _ q8 rfl rfl rfl true true q111
                                                                have q114 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000)
                                                                have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                have q116 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999)
                                                                have q117 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q116
                                                                have q119 := fun (q1 : Nat.lt (L2 c) 1) => have q4 := (fun (q2 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) (Oom.dot (Int.negSucc 0) (Oom.L
                                                                  (L2 c)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q2) :); have q113 := (Oom.FM.Forward.toHolds _ _
                                                                  (Oom.FM.Forward.lift1 _ _ q4 q112) :); have q118 := (Oom.fuse_pos _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true
                                                                  (Int.negSucc 0) rfl) q113 :); (Oom.Laws.L_num_up 1 1 rfl 0 rfl q118 :)
                                                                exact Nat.le_of_not_gt q119))) ?_
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Focus.hop f * c.r ^ shield 10000
   let q3 := g.F
   let q4 := q3.m
   let q5 := q4 + 1
   let q6 := Nat.clog 2 (Nat.card (Fin f.b → (Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool))
   let q7 := ∑ i, g.N * Request.mass (order₂ g f (color g f (K i)))
   let q8 := Int.natAbs (exponent K) + q7
   let q9 := q6 + q8
   have q10 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
   have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   let q12 := Oom.V c.R
   have q13 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.ofNat 1000) (Int.negSucc 999) rfl
   let q14 := 2 ^ f.bits
   let q15 := Oom.V q14
   have q16 := Oom.fuse_right _ _ _ _ _ _ q13 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q17 := Oom.V c.S
   have q18 := Oom.fuse_right _ _ _ _ _ _ q16 q17 (Int.ofNat 104) (Int.negSucc 103) rfl
   let q19 := Oom.V f.bits
   have q20 := Oom.fuse_right _ _ _ _ _ _ q18 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q21 := Oom.L q6
   have q22 := Oom.fuse_left _ _ _ _ _ _ q20 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q23 := Oom.L q9
   have q24 := Oom.fuse_cancel _ _ _ _ _ _ q22 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q26 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   let q27 := Oom.V c.R0
   have q28 := Oom.fuse_right _ _ _ _ _ _ q26 q27 (Int.ofNat 1003) (Int.ofNat 1003) rfl
   have q29 := Oom.fuse_left _ _ _ _ _ _ q28 q12 (Int.negSucc 999) (Int.negSucc 999) rfl
   have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.ofNat 3) rfl
   have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000) (Int.ofNat 3)
   have q36 := Oom.fuse_both _ _ _ _ _ _ q35 q27 (Int.ofNat 1003) (Int.negSucc 999999999999999999) (Int.negSucc 333333333333333332998) rfl
   have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q12 (Int.negSucc 999) (Int.ofNat 1) rfl
   have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 3))
   have q39 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 333333333333333332999) (Int.ofNat 1)
   have q40 := Oom.fuse_right _ _ _ _ _ _ q39 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 333333333333333332998999999999999999999) rfl
   have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q27 (Int.negSucc 333333333333333332998) (Int.ofNat 1) rfl
   have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q45 := fun (q43 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q43)
   have q46 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
   have q47 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q46)
   have q48 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
   have q50 := Oom.fuse_pos _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q47
   have q51 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
   have q54 := Oom.fuse_neg _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q50
   have q55 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q45 q54)
   have q56 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 333333333333333332999000000000000000000) (Int.ofNat 333333333333333332998999999999999999999999999999999999999)
   have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.M) (Int.negSucc 333333333333333332998999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q58 := @Eq.refl ℤ (Int.negSucc 333333333333333332998999999999999999999999999999999999998)
   have q59 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q58
   have q60 := Oom.fuse_pos _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q63 := fun (q61 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q27 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q27 _ _ rfl) q61)
   have q64 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q65 := Oom.fuse_left _ _ _ _ _ _ q64 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q27 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q68 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.M) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q69 := Oom.fuse_cancel _ _ _ _ _ _ q68 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q71 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q72 := Oom.fuse_pos _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q71
   have q73 := Oom.fuse_neg _ _ _ _ _ _ q67 rfl rfl rfl false false q72
   have q74 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q63 q73)
   have q75 := Oom.fuse_pos _ _ _ _ _ _ q42 rfl rfl rfl true _ q60 q74
   have q78 := fun (q76 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R0)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q12 _ _ rfl) q76)
   have q79 := Oom.fuse_right _ _ _ _ _ _ q11 q27 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q80 := Oom.fuse_left _ _ _ _ _ _ q79 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q83 := Oom.fuse_cancel _ _ _ _ _ _ q26 q27 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q86 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R0)) (Oom.dot (Int.negSucc 999999999999999999) q27 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q87 := Oom.fuse_pos _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q86
   have q88 := Oom.fuse_neg _ _ _ _ _ _ q82 rfl rfl rfl false false q87
   have q89 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q78 q88)
   have q90 := Oom.fuse_pos _ _ _ _ _ _ q38 rfl rfl rfl true _ q75 q89
   have q91 := @Nat.card_fun _ ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) (@Finite.of_fintype (Fin f.b) (Fin.fintype f.b))
   have q92 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ q91))
   have q93 := Oom.fuse_right _ _ _ _ _ _ q11 q27 (Int.ofNat 1003) (Int.negSucc 1002) rfl
   have q94 := Oom.fuse_right _ _ _ _ _ _ q93 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q95 := Oom.fuse_right _ _ _ _ _ _ q94 q17 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q96 := Oom.fuse_right _ _ _ _ _ _ q95 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   let q97 := Nat.card ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool)
   let q98 := Nat.card (Fin f.b)
   let q99 := Oom.L (Nat.clog 2 (q97 ^ q98))
   have q100 := Oom.fuse_left _ _ _ _ _ _ q96 q99 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) rfl
   have q103 := Oom.fuse_cancel _ _ _ _ _ _ q26 q27 (Int.negSucc 1002) (Int.ofNat 1003) rfl
   have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 q99 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
   let q109 := Nat.clog 2 q97
   have q110 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q109 * q98))
   let q111 := Oom.L (q109 * q98)
   let q112 := Oom.L q109
   let q113 := Oom.L q98
   have q114 := Oom.fuse_left _ _ _ _ _ _ q96 q113 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q115 := Oom.fuse_left _ _ _ _ _ _ q114 q112 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 q111 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q118 := Oom.fuse_left _ _ _ _ _ _ q103 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q121 := Oom.fuse_left _ _ _ _ _ _ q120 q113 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 q112 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
   have q124 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin f.b))
   have q125 := Oom.fuse_right _ _ _ _ _ _ q11 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q126 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.L f.b) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 q113 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q129 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.b_eq c f))
   have q130 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.d :))
   have q131 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (@Focus.binary c f))
   have q132 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.d) (Oom.dot (Int.ofNat 1) q15 Oom.dotZ))) q131
   have q133 := Oom.fuse_cancel _ _ _ _ _ _ q26 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q134 := Oom.fuse_cancel _ _ _ _ _ _ q133 (Oom.V f.d) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q136 := Oom.fuse_pos _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q132
   let q137 := Oom.L (2 ^ f.d)
   have q138 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.V f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 q137 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q141 := Oom.fuse_neg _ _ _ _ _ _ q140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q136
   have q142 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q137 (Oom.dot (Int.ofNat 1) (Oom.V f.d) Oom.dotZ)))) _ q130 q141
   have q143 := Oom.fuse_cancel _ _ _ _ _ _ q133 q137 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q142)
   have q146 := Oom.fuse_left _ _ _ _ _ _ q125 q137 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 (Oom.L f.b) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q149 := Oom.fuse_neg _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q145
   have q150 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.b) (Oom.dot (Int.ofNat 1) q137 Oom.dotZ)))) _ q129 q149
   have q151 := Oom.fuse_cancel _ _ _ _ _ _ q133 (Oom.L f.b) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q153 := Oom.fuse_pos _ _ _ _ _ _ q152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q150)
   have q154 := Oom.fuse_neg _ _ _ _ _ _ q128 rfl rfl rfl false false q153
   have q155 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q113 (Oom.dot (Int.ofNat 1) (Oom.L f.b) Oom.dotZ)))) _ q124 q154
   have q156 := Oom.fuse_cancel _ _ _ _ _ _ q133 q113 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q158 := Oom.fuse_pos _ _ _ _ _ _ q157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q155)
   have q159 := @Finite.instProd _ _ (@Euc.Frame.finite c.k q3) (@Euc.Frame.finite c.k q3)
   have q160 := @Finite.instProd _ _ (@Finite.of_fintype (Fin q5) (Fin.fintype q5)) q159
   have q161 := @Finite.instProd _ _ (@Finite.of_fintype (Fin q4) (Fin.fintype q4)) (@Euc.Frame.finite c.k q3)
   have q162 := @Finite.instSum _ _ q160 (@Finite.instProd _ _ Bool.instFinite q161)
   have q163 := @Finite.instProd _ _ Bool.instFinite (@Finite.of_fintype (Fin c.k) (Fin.fintype c.k))
   have q164 := @Nat.card_fun _ (Bool → Fin (spool f) → Bool) (@Finite.instSum _ _ q162 q163)
   have q165 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ q164))
   let q166 := Nat.card ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k)
   let q167 := Oom.L (Nat.clog 2 (Nat.card (Bool → Fin (spool f) → Bool) ^ q166))
   have q168 := Oom.fuse_right _ _ _ _ _ _ q93 q17 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q169 := Oom.fuse_right _ _ _ _ _ _ q168 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q170 := Oom.fuse_left _ _ _ _ _ _ q169 q167 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 q112 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) rfl
   have q173 := Oom.fuse_cancel _ _ _ _ _ _ q103 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q175 := Oom.fuse_cancel _ _ _ _ _ _ q174 q167 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q177 := Nat.clog 2 (Nat.card (Bool → Fin (spool f) → Bool))
   have q178 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q177 * q166))
   let q179 := Oom.L (q177 * q166)
   let q180 := Oom.L q177
   let q181 := Oom.L q166
   have q182 := Oom.fuse_left _ _ _ _ _ _ q169 q181 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q183 := Oom.fuse_left _ _ _ _ _ _ q182 q180 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q184 := Oom.fuse_cancel _ _ _ _ _ _ q183 q179 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q185 := Oom.fuse_both _ _ _ _ _ _ q184 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q186 := Oom.fuse_both _ _ _ _ _ _ q26 q27 (Int.negSucc 1002) (Int.ofNat 1000) (Int.negSucc 2) rfl
   have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q188 := Oom.fuse_cancel _ _ _ _ _ _ q187 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q189 := Oom.fuse_left _ _ _ _ _ _ q188 q181 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 q180 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.negSucc 3) (Int.ofNat 1) (Int.negSucc 2) rfl
   have q192 := Oom.fuse_right _ _ _ _ _ _ q11 q27 (Int.ofNat 3) (Int.negSucc 2) rfl
   let q193 := Nat.card (Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site)
   let q194 := Oom.L (q193 + Nat.card (Bool × Fin c.k))
   have q195 := Oom.fuse_left _ _ _ _ _ _ q192 q194 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 q181 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q198 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q193 + Nat.card (Bool × Fin c.k)))
   let q199 := Nat.card (Fin q5 × q3.Site × q3.Site)
   let q200 := Nat.card (Bool × Fin q4 × q3.Site)
   have q201 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q199 + q200))
   let q203 := Nat.card (q3.Site × q3.Site)
   let q204 := Oom.L (Nat.card (Fin q5) * q203)
   let q205 := Oom.L q203
   let q206 := Oom.L (Nat.card (Fin q5))
   have q209 := fun (q202 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q204 (Oom.dot (Int.ofNat 1) q205 (Oom.dot (Int.ofNat 1) q206 Oom.dotZ))))) (q207 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q204 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q203 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q204 _ _ _ (@Oom.Order.step _ _ q206 q205 _ _ rfl) rfl) q202) q207
   have q210 := Oom.fuse_left _ _ _ _ _ _ q192 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q211 := Oom.fuse_left _ _ _ _ _ _ q210 q205 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 q204 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q214 := Oom.fuse_both _ _ _ _ _ _ q26 q27 (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q215 := Oom.fuse_left _ _ _ _ _ _ q214 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q216 := Oom.fuse_cancel _ _ _ _ _ _ q215 q205 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q218 := Oom.fuse_right _ _ _ _ _ _ q11 q27 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q219 := Oom.L q5
   have q220 := Oom.fuse_left _ _ _ _ _ _ q218 q219 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 q206 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q223 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
   have q224 := Oom.Laws.L_leRow _ _ (@Base.P_m c.k c.M g.toBase)
   have q225 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
   have q226 := Oom.fuse_cancel _ _ _ _ _ _ q26 q27 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q229 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
   have q230 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) (Oom.dot (Int.ofNat 1) q27 Oom.dotZ)) :) q229
   have q231 := Oom.fuse_pos _ _ _ _ _ _ q228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q230
   have q232 := Oom.fuse_left _ _ _ _ _ _ q218 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q235 := Oom.fuse_neg _ _ _ _ _ _ q234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q231
   have q236 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r0) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R0)) Oom.dotZ))) :) _ q225 q235
   have q237 := Oom.fuse_cancel _ _ _ _ _ _ q226 (Oom.L c.r0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q239 := Oom.fuse_pos _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q236)
   have q240 := Oom.fuse_left _ _ _ _ _ _ q218 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q241 := Oom.L g.P
   have q242 := Oom.fuse_cancel _ _ _ _ _ _ q240 q241 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q244 := Oom.fuse_neg _ _ _ _ _ _ q243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q239
   have q245 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q241 (Oom.dot (Int.ofNat 1) (Oom.L c.r0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@P_upper c g)) q244
   have q246 := Oom.fuse_cancel _ _ _ _ _ _ q226 q241 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q248 := Oom.fuse_pos _ _ _ _ _ _ q247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q245)
   have q249 := Oom.fuse_left _ _ _ _ _ _ q218 q241 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q250 := Oom.L q4
   have q251 := Oom.fuse_cancel _ _ _ _ _ _ q249 q250 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q253 := Oom.fuse_neg _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q248
   have q254 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q250 (Oom.dot (Int.ofNat 1) q241 Oom.dotZ)))) _ q224 q253
   have q255 := Oom.fuse_cancel _ _ _ _ _ _ q226 q250 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q257 := Oom.fuse_pos _ _ _ _ _ _ q256 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q254)
   have q258 := Oom.fuse_left _ _ _ _ _ _ q218 q250 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 q219 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q261 := Oom.fuse_neg _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q257
   have q262 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
   have q263 := Oom.fuse_right _ _ _ _ _ _ q262 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q264 := Oom.fuse_cancel _ _ _ _ _ _ q263 q27 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q266 := Oom.fuse_pos _ _ _ _ _ _ q265 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q262 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55) q74
   have q267 := Oom.fuse_left _ _ _ _ _ _ q26 q27 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q270 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   have q271 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q270
   have q272 := Oom.fuse_pos _ _ _ _ _ _ q269 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q266 q271
   have q273 := Oom.fuse_left _ _ _ _ _ _ q218 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 q219 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q276 := Oom.fuse_neg _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q272
   have q277 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q219 (Oom.dot (Int.ofNat 1) q250 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q219
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q223 q261 q276
   have q278 := Oom.fuse_cancel _ _ _ _ _ _ q226 q219 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q280 := Oom.fuse_pos _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q277)
   have q281 := Oom.fuse_neg _ _ _ _ _ _ q222 rfl rfl rfl false false q280
   have q282 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q206 (Oom.dot (Int.ofNat 1) q219 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ q5 (@Oom.eq_le _ q5 (@Nat.card_fin q5))) q281
   have q283 := Oom.fuse_cancel _ _ _ _ _ _ q226 q206 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q285 := Oom.fuse_pos _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q282)
   have q286 := Oom.fuse_right _ _ _ _ _ _ q11 q27 (Int.ofNat 2) (Int.negSucc 1) rfl
   let q287 := Nat.card q3.Site
   let q288 := Oom.L (q287 * q287)
   have q289 := Oom.fuse_left _ _ _ _ _ _ q286 q288 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q290 := Oom.fuse_cancel _ _ _ _ _ _ q289 q205 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q293 := Oom.L q287
   have q296 := fun (q292 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q288 (Oom.dot (Int.ofNat 2) q293 Oom.dotZ)))) (q294 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q288 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q287 q287 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q288 _ _ _ (@Oom.Order.add _ _ _ q293 _ rfl) rfl) q292) q294
   have q297 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
   have q298 := Oom.fuse_right _ _ _ _ _ _ q297 q27 (Int.ofNat 2) (Int.negSucc 0) rfl
   have q299 := Oom.fuse_left _ _ _ _ _ _ q298 q293 (Int.ofNat 2) (Int.ofNat 1) rfl
   have q300 := Oom.fuse_cancel _ _ _ _ _ _ q299 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q302 := Oom.Laws.L_leRow _ _ (@Base.P_site c.k c.M g.toBase)
   have q303 := Oom.fuse_cancel _ _ _ _ _ _ q249 q293 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q305 := Oom.fuse_neg _ _ _ _ _ _ q304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q248
   have q306 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q293 (Oom.dot (Int.ofNat 1) q241 Oom.dotZ)))) _ q302 q305
   have q307 := Oom.fuse_cancel _ _ _ _ _ _ q226 q293 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q309 := Oom.fuse_pos _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q306)
   have q310 := Oom.fuse_neg _ _ _ _ _ _ q301 rfl rfl rfl false false q309
   have q311 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
   have q312 := Oom.fuse_right _ _ _ _ _ _ q311 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999) rfl
   have q313 := Oom.fuse_cancel _ _ _ _ _ _ q312 q27 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q314 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q315 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 2000000000000000000000000000000000001)
   have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 (Oom.V c.M) (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
   have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q318 := Oom.fuse_pos _ _ _ _ _ _ q317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q319 := Oom.fuse_pos _ _ _ _ _ _ q314 rfl rfl rfl true _ q318 q74
   have q320 := Oom.fuse_cancel _ _ _ _ _ _ q286 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q322 := Oom.fuse_neg _ _ _ _ _ _ q321 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q319
   have q323 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q296 q310 q322)
   have q324 := Oom.fuse_cancel _ _ _ _ _ _ q26 q27 (Int.negSucc 1) (Int.ofNat 2) rfl
   have q325 := Oom.fuse_cancel _ _ _ _ _ _ q324 q288 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q326 := Oom.fuse_both _ _ _ _ _ _ q325 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q327 := Oom.fuse_pos _ _ _ _ _ _ q326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q323
   have q328 := Oom.fuse_neg _ _ _ _ _ _ q291 rfl rfl rfl false false q327
   have q329 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q205 (Oom.dot (Int.ofNat 1) q288 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q203 _ (@Oom.eq_le q203 _ (@Nat.card_prod _ _))) q328
   have q330 := Oom.fuse_pos _ _ _ _ _ _ q217 rfl rfl rfl true _ q285 (Oom.FM.Forward.toHolds _ _ q329)
   have q331 := Oom.fuse_neg _ _ _ _ _ _ q213 rfl rfl rfl false false q330
   have q332 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 2)
   have q333 := Oom.fuse_right _ _ _ _ _ _ q332 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 1499999999999999999) rfl
   have q334 := Oom.fuse_cancel _ _ _ _ _ _ q333 q27 (Int.negSucc 2) (Int.ofNat 1) rfl
   have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
   have q336 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1500000000000000000) (Int.ofNat 1500000000000000000000000000000000001)
   have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 (Oom.V c.M) (Int.negSucc 1499999999999999999) (Int.ofNat 1) rfl
   have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q339 := Oom.fuse_pos _ _ _ _ _ _ q338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q340 := Oom.fuse_pos _ _ _ _ _ _ q335 rfl rfl rfl true _ q339 q74
   have q341 := Oom.fuse_cancel _ _ _ _ _ _ q192 q204 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q343 := Oom.fuse_neg _ _ _ _ _ _ q342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q340
   have q344 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q209 q331 q343)
   have q345 := Oom.fuse_cancel _ _ _ _ _ _ q26 q27 (Int.negSucc 2) (Int.ofNat 3) rfl
   have q346 := Oom.fuse_cancel _ _ _ _ _ _ q345 q204 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q348 := Oom.fuse_pos _ _ _ _ _ _ q347 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q344
   have q349 := Oom.fuse_left _ _ _ _ _ _ q192 q204 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q350 := Oom.L q199
   have q351 := Oom.fuse_cancel _ _ _ _ _ _ q349 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q353 := Oom.fuse_neg _ _ _ _ _ _ q352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q348
   have q354 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q350 (Oom.dot (Int.ofNat 1) q204 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q199 _ (@Oom.eq_le q199 _ (@Nat.card_prod _ _))) q353
   have q355 := Oom.fuse_cancel _ _ _ _ _ _ q345 q350 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q357 := Oom.fuse_pos _ _ _ _ _ _ q356 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q354)
   have q358 := Oom.fuse_left _ _ _ _ _ _ q192 q350 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q359 := Oom.L (q199 + q200)
   have q360 := Oom.fuse_cancel _ _ _ _ _ _ q358 q359 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q362 := Oom.fuse_neg _ _ _ _ _ _ q361 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q357
   let q364 := Nat.card (Fin q4 × q3.Site)
   let q365 := Oom.L (Nat.card Bool * q364)
   let q366 := Oom.L q364
   have q369 := fun (q363 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q365 (Oom.dot (Int.ofNat 1) q366 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))))) (q367 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q365 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q364 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q365 _ _ _ (@Oom.Order.step _ _ _ q366 _ _ rfl) rfl) q363) q367
   have q370 := Oom.fuse_left _ _ _ _ _ _ q286 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q371 := Oom.fuse_left _ _ _ _ _ _ q370 q366 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q372 := Oom.fuse_cancel _ _ _ _ _ _ q371 q365 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q374 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q376 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
   have q377 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q378 := Oom.fuse_cancel _ _ _ _ _ _ q377 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q380 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q382 := Oom.fuse_pos _ _ _ _ _ _ q381 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
   have q383 := Oom.fuse_neg _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q382
   have q384 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ q376 q383
   have q385 := Oom.fuse_pos _ _ _ _ _ _ q375 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q384)
   let q386 := Nat.card (Fin q4)
   have q387 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q386 * q287))
   let q388 := Oom.L (q386 * q287)
   have q389 := Oom.fuse_left _ _ _ _ _ _ q286 q293 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q390 := Oom.fuse_left _ _ _ _ _ _ q389 (Oom.L q386) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 q388 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q393 := Oom.fuse_both _ _ _ _ _ _ q26 q27 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q394 := Oom.fuse_left _ _ _ _ _ _ q393 q293 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q395 := Oom.fuse_cancel _ _ _ _ _ _ q394 (Oom.L q386) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q396 := Oom.fuse_both _ _ _ _ _ _ q395 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q397 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q4))
   have q398 := Oom.fuse_cancel _ _ _ _ _ _ q258 (Oom.L q386) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q400 := Oom.fuse_neg _ _ _ _ _ _ q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q257
   have q401 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q386) (Oom.dot (Int.ofNat 1) q250 Oom.dotZ)))) _ q397 q400
   have q402 := Oom.fuse_pos _ _ _ _ _ _ q396 rfl rfl rfl true _ q309 (Oom.FM.Forward.toHolds _ _ q401)
   have q403 := Oom.fuse_neg _ _ _ _ _ _ q392 rfl rfl rfl false false q402
   have q404 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q388 (Oom.dot (Int.ofNat 1) (Oom.L q386) (Oom.dot (Int.ofNat 1) q293 Oom.dotZ))))) (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q388 Oom.dotZ))) _ (And.left q387) q403 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q286 q388 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
     (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q319)
   have q405 := Oom.fuse_cancel _ _ _ _ _ _ q324 q388 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q407 := Oom.fuse_pos _ _ _ _ _ _ q406 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q404)
   have q408 := Oom.fuse_left _ _ _ _ _ _ q286 q388 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 q366 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q411 := Oom.fuse_neg _ _ _ _ _ _ q410 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q407
   have q412 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q366 (Oom.dot (Int.ofNat 1) q388 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q364 _ (@Oom.eq_le q364 _ (@Nat.card_prod _ _))) q411
   have q413 := Oom.fuse_left _ _ _ _ _ _ q324 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q414 := Oom.fuse_cancel _ _ _ _ _ _ q413 q366 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q415 := Oom.fuse_both _ _ _ _ _ _ q414 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q416 := Oom.fuse_pos _ _ _ _ _ _ q415 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q385 (Oom.FM.Forward.toHolds _ _ q412)
   have q417 := Oom.fuse_neg _ _ _ _ _ _ q373 rfl rfl rfl false false q416
   have q418 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1000000000000000000000000000000000001)
   have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
   have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q421 := Oom.fuse_pos _ _ _ _ _ _ q420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q422 := Oom.fuse_right _ _ _ _ _ _ q26 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
   have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q27 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q425 := Oom.fuse_pos _ _ _ _ _ _ q424 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q421 q74
   have q426 := Oom.fuse_cancel _ _ _ _ _ _ q298 q365 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q427 := Oom.fuse_both _ _ _ _ _ _ q426 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q428 := Oom.fuse_neg _ _ _ _ _ _ q427 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q425
   have q429 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q369 q417 q428)
   have q430 := Oom.fuse_cancel _ _ _ _ _ _ q324 q365 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q432 := Oom.fuse_pos _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q429
   have q433 := Oom.fuse_left _ _ _ _ _ _ q286 q365 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q434 := Oom.L q200
   have q435 := Oom.fuse_cancel _ _ _ _ _ _ q433 q434 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q437 := Oom.fuse_neg _ _ _ _ _ _ q436 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q432
   have q438 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q434 (Oom.dot (Int.ofNat 1) q365 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q200 _ (@Oom.eq_le q200 _ (@Nat.card_prod Bool _))) q437
   have q439 := Oom.fuse_cancel _ _ _ _ _ _ q214 q434 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q441 := Oom.fuse_pos _ _ _ _ _ _ q440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q266 (Oom.FM.Forward.toHolds _ _ q438)
   have q442 := Oom.fuse_left _ _ _ _ _ _ q192 q434 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q443 := Oom.fuse_cancel _ _ _ _ _ _ q442 q359 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q445 := Oom.fuse_neg _ _ _ _ _ _ q444 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q441
   have q446 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q359 (Oom.dot (Int.ofNat 1) q350 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q359
     (Oom.dot (Int.ofNat 1) q434 Oom.dotZ)))) _ (And.left q201) q362 q445
   have q447 := Oom.fuse_cancel _ _ _ _ _ _ q345 q359 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q449 := Oom.fuse_pos _ _ _ _ _ _ q448 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q446)
   have q450 := Oom.fuse_left _ _ _ _ _ _ q192 q359 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q451 := Oom.L q193
   have q452 := Oom.fuse_cancel _ _ _ _ _ _ q450 q451 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q454 := Oom.fuse_neg _ _ _ _ _ _ q453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q449
   have q455 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q451 (Oom.dot (Int.ofNat 1) q359 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q193 _ (@Oom.eq_le q193 _ (@Nat.card_sum _ _ q160
     (@Finite.instProd _ _ Bool.instFinite q161)))) q454
   have q456 := Oom.fuse_cancel _ _ _ _ _ _ q345 q451 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q457 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q458 := Oom.fuse_pos _ _ _ _ _ _ q457 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q455)
   have q459 := Oom.fuse_left _ _ _ _ _ _ q192 q451 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q194 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q462 := Oom.fuse_neg _ _ _ _ _ _ q461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q458
   have q463 := Oom.fuse_left _ _ _ _ _ _ q26 q27 (Int.negSucc 2) (Int.negSucc 2) rfl
   have q464 := Oom.fuse_right _ _ _ _ _ _ q463 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 (Oom.L (Nat.card (Bool × Fin c.k))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q467 := Oom.fuse_right _ _ _ _ _ _ q26 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q468 := Oom.fuse_left _ _ _ _ _ _ q467 q27 (Int.negSucc 2) (Int.negSucc 2) rfl
   have q469 := Oom.fuse_cancel _ _ _ _ _ _ q468 (Oom.L c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q470 := Oom.fuse_both _ _ _ _ _ _ q469 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q471 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1)
   have q472 := Oom.fuse_both _ _ _ _ _ _ q471 (Oom.V c.M) (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 2999999999999999998) rfl
   have q473 := Oom.fuse_cancel _ _ _ _ _ _ q472 q27 (Int.negSucc 2) (Int.ofNat 1) rfl
   have q474 := Oom.fuse_both _ _ _ _ _ _ q473 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q475 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2999999999999999999) (Int.ofNat 2999999999999999999000000000000000001)
   have q476 := Oom.fuse_cancel _ _ _ _ _ _ q475 (Oom.V c.M) (Int.negSucc 2999999999999999998) (Int.ofNat 1) rfl
   have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q478 := Oom.fuse_pos _ _ _ _ _ _ q477 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q479 := Oom.fuse_pos _ _ _ _ _ _ q474 rfl rfl rfl true _ q478 q74
   have q480 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.V c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q481 := Oom.fuse_left _ _ _ _ _ _ q480 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q482 := Oom.fuse_cancel _ _ _ _ _ _ q481 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q483 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q484 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q485 := Oom.fuse_cancel _ _ _ _ _ _ q484 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q487 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
   have q488 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) (Oom.dot (Int.ofNat 1) (Oom.V c.M) Oom.dotZ)) :) q487
   have q489 := Oom.fuse_pos _ _ _ _ _ _ q486 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q488
   have q490 := Oom.fuse_neg _ _ _ _ _ _ q483 rfl rfl rfl false false q489
   have q491 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q490
   have q492 := Oom.fuse_pos _ _ _ _ _ _ q470 rfl rfl rfl true _ q479 (Oom.FM.Forward.toHolds _ _ q491)
   have q493 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod Bool (Fin c.k)))
   have q494 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.L c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
   let q495 := Oom.L (Nat.card Bool * Nat.card (Fin c.k))
   have q496 := Oom.fuse_left _ _ _ _ _ _ q494 q495 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 (Oom.L (Nat.card (Bool × Fin c.k))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q501 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card Bool * Nat.card (Fin c.k)))
   have q503 := fun (q499 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q495 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin c.k))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))))) (q500 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q495 Oom.dotZ))) => And.left q501 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q495 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q499) q500
   have q504 := Oom.fuse_left _ _ _ _ _ _ q494 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q505 := Oom.fuse_left _ _ _ _ _ _ q504 (Oom.L (Nat.card (Fin c.k))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q506 := Oom.fuse_cancel _ _ _ _ _ _ q505 q495 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q508 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q509 := Oom.fuse_left _ _ _ _ _ _ q508 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q510 := Oom.fuse_cancel _ _ _ _ _ _ q509 (Oom.L (Nat.card (Fin c.k))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q511 := Oom.fuse_both _ _ _ _ _ _ q510 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q512 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin c.k))
   have q513 := Oom.fuse_cancel _ _ _ _ _ _ q508 (Oom.L c.k) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q515 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.k) (Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ))) (Oom.Laws.L_leRow _ _ (Scale.k_upper c))
   have q516 := Oom.fuse_pos _ _ _ _ _ _ q514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q515
   have q517 := Oom.fuse_left _ _ _ _ _ _ q494 (Oom.L c.k) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q518 := Oom.fuse_cancel _ _ _ _ _ _ q517 (Oom.L (Nat.card (Fin c.k))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q519 := Oom.fuse_both _ _ _ _ _ _ q518 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q520 := Oom.fuse_neg _ _ _ _ _ _ q519 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q516
   have q521 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin c.k))) (Oom.dot (Int.ofNat 1) (Oom.L c.k) Oom.dotZ)))) _ q512 q520
   have q522 := Oom.fuse_pos _ _ _ _ _ _ q511 rfl rfl rfl true _ q385 (Oom.FM.Forward.toHolds _ _ q521)
   have q523 := Oom.fuse_neg _ _ _ _ _ _ q507 rfl rfl rfl false false q522
   have q524 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 61)
   have q525 := Oom.fuse_cancel _ _ _ _ _ _ q524 (Oom.L c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q526 := Oom.fuse_both _ _ _ _ _ _ q525 Oom.dotU (Int.negSucc 1) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q529 := fun (q527 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.M) (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q527)
   have q530 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q531 := Oom.fuse_cancel _ _ _ _ _ _ q530 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q532 := Oom.fuse_both _ _ _ _ _ _ q531 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q533 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
   have q535 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
   have q536 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q535
   have q537 := Oom.fuse_pos _ _ _ _ _ _ q534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q536
   have q538 := Oom.fuse_neg _ _ _ _ _ _ q532 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q537
   have q539 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q529 q538)
   have q540 := Oom.fuse_pos _ _ _ _ _ _ q526 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q539
   have q541 := Oom.fuse_cancel _ _ _ _ _ _ q494 q495 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q542 := Oom.fuse_both _ _ _ _ _ _ q541 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q543 := Oom.fuse_neg _ _ _ _ _ _ q542 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q540
   have q544 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q503 q523 q543)
   have q545 := Oom.fuse_cancel _ _ _ _ _ _ q508 q495 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q546 := Oom.fuse_both _ _ _ _ _ _ q545 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q547 := Oom.fuse_pos _ _ _ _ _ _ q546 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q544
   have q548 := Oom.fuse_neg _ _ _ _ _ _ q498 rfl rfl rfl false false q547
   have q549 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Bool × Fin c.k))) (Oom.dot (Int.ofNat 1) q495 Oom.dotZ)))) _ q493 q548
   have q550 := Oom.fuse_pos _ _ _ _ _ _ q466 rfl rfl rfl true _ q492 (Oom.FM.Forward.toHolds _ _ q549)
   have q551 := Oom.fuse_left _ _ _ _ _ _ q192 (Oom.L (Nat.card (Bool × Fin c.k))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q552 := Oom.fuse_cancel _ _ _ _ _ _ q551 q194 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q553 := Oom.fuse_both _ _ _ _ _ _ q552 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q554 := Oom.fuse_neg _ _ _ _ _ _ q553 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q550
   have q555 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q194 (Oom.dot (Int.ofNat 1) q451 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q194
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Bool × Fin c.k))) Oom.dotZ)))) _ (And.left q198) q462 q554
   have q556 := Oom.fuse_cancel _ _ _ _ _ _ q345 q194 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q557 := Oom.fuse_both _ _ _ _ _ _ q556 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
   have q558 := Oom.fuse_pos _ _ _ _ _ _ q557 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q555)
   have q559 := Oom.fuse_neg _ _ _ _ _ _ q197 rfl rfl rfl false false q558
   have q560 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q181 (Oom.dot (Int.ofNat 1) q194 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q166 _ (@Oom.eq_le q166 _ (@Nat.card_sum _ _ q162 q163))) q559
   have q561 := Oom.fuse_cancel _ _ _ _ _ _ q345 q181 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
   have q563 := Oom.fuse_pos _ _ _ _ _ _ q562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q560)
   have q564 := @Nat.card_fun _ (Fin (spool f) → Bool) Bool.instFinite
   have q565 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ q564))
   let q566 := Nat.card (Fin (spool f) → Bool)
   let q567 := Oom.L (Nat.clog 2 (q566 ^ Nat.card Bool))
   have q568 := Oom.fuse_right _ _ _ _ _ _ q11 q27 (Int.ofNat 1000) (Int.negSucc 999) rfl
   have q569 := Oom.fuse_right _ _ _ _ _ _ q568 q17 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q570 := Oom.fuse_right _ _ _ _ _ _ q569 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q571 := Oom.fuse_left _ _ _ _ _ _ q570 q567 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q572 := Oom.fuse_cancel _ _ _ _ _ _ q571 q180 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q573 := Oom.fuse_both _ _ _ _ _ _ q572 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q574 := Oom.fuse_cancel _ _ _ _ _ _ q26 q27 (Int.negSucc 999) (Int.ofNat 1000) rfl
   have q575 := Oom.fuse_cancel _ _ _ _ _ _ q574 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q576 := Oom.fuse_cancel _ _ _ _ _ _ q575 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q577 := Oom.fuse_cancel _ _ _ _ _ _ q576 q567 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q578 := Oom.fuse_both _ _ _ _ _ _ q577 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q579 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 q566 * Nat.card Bool))
   let q580 := Oom.L (Nat.clog 2 q566 * Nat.card Bool)
   let q581 := Oom.L (Nat.clog 2 q566)
   have q582 := Oom.fuse_left _ _ _ _ _ _ q570 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q583 := Oom.fuse_left _ _ _ _ _ _ q582 q581 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q584 := Oom.fuse_cancel _ _ _ _ _ _ q583 q580 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q586 := @Finite.of_fintype (Fin (spool f)) (Fin.fintype (spool f))
   have q587 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (@Nat.card_fun _ Bool q586))
   have q588 := @Eq.refl ℕ (Nat.clog 2 (Nat.card Bool) * Nat.card (Fin (spool f)))
   let q589 := Oom.L (Nat.clog 2 (Nat.card Bool) * Nat.card (Fin (spool f)))
   let q590 := Oom.L (Nat.card (Fin (spool f)))
   have q591 := Oom.fuse_left _ _ _ _ _ _ q570 q590 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q592 := Oom.fuse_left _ _ _ _ _ _ q591 (Oom.L (Nat.clog 2 (Nat.card Bool))) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q593 := Oom.fuse_cancel _ _ _ _ _ _ q592 q589 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q594 := Oom.fuse_both _ _ _ _ _ _ q593 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q595 := Oom.fuse_left _ _ _ _ _ _ q26 q27 (Int.negSucc 999) (Int.negSucc 999) rfl
   have q596 := Oom.fuse_left _ _ _ _ _ _ q595 q17 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q597 := Oom.fuse_left _ _ _ _ _ _ q596 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q598 := Oom.fuse_left _ _ _ _ _ _ q597 q590 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q599 := Oom.fuse_cancel _ _ _ _ _ _ q598 (Oom.L (Nat.clog 2 (Nat.card Bool))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q600 := Oom.fuse_both _ _ _ _ _ _ q599 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q601 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin (spool f)))
   let q603 := Oom.L (f.w * c.r0 ^ shield 1000)
   let q604 := Oom.L (c.r0 ^ shield 1000)
   let q605 := Oom.L f.w
   let q606 := Oom.dot (Int.ofNat 1) q605 Oom.dotZ
   have q609 := fun (q602 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q603 (Oom.dot (Int.ofNat 1) q604 q606)))) (q607 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q603 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q603 _ _ _ (@Oom.Order.step _ _ q605 q604 _ q606 rfl) rfl) q602) q607
   have q610 := Oom.fuse_left _ _ _ _ _ _ q570 q605 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q611 := Oom.fuse_left _ _ _ _ _ _ q610 q604 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q612 := Oom.fuse_cancel _ _ _ _ _ _ q611 q603 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q613 := Oom.fuse_both _ _ _ _ _ _ q612 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q614 := Oom.fuse_left _ _ _ _ _ _ q574 q17 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q615 := Oom.fuse_left _ _ _ _ _ _ q614 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q616 := Oom.fuse_left _ _ _ _ _ _ q615 q605 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q617 := Oom.fuse_cancel _ _ _ _ _ _ q616 q604 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q618 := Oom.fuse_both _ _ _ _ _ _ q617 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q619 := Oom.fuse_cancel _ _ _ _ _ _ q26 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q620 := Oom.fuse_cancel _ _ _ _ _ _ q619 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q621 := Oom.fuse_cancel _ _ _ _ _ _ q620 q605 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q622 := Oom.fuse_both _ _ _ _ _ _ q621 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q623 := Oom.fuse_right _ _ _ _ _ _ q11 q17 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q624 := Oom.fuse_right _ _ _ _ _ _ q623 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q625 := Oom.L (f.d * c.s ^ shield 104)
   have q626 := Oom.fuse_left _ _ _ _ _ _ q624 q625 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q627 := Oom.fuse_cancel _ _ _ _ _ _ q626 q605 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q628 := Oom.fuse_both _ _ _ _ _ _ q627 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q630 := Oom.L (c.s ^ shield 104)
   let q632 := Oom.dot (Int.negSucc 0) q625 Oom.dotZ
   have q634 := fun (q629 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q625 (Oom.dot (Int.ofNat 1) q630 (Oom.dot (Int.ofNat 1) (Oom.L f.d) Oom.dotZ))))) (q631 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q632)) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q625 _ _ _ (@Oom.Order.step _ _ _ q630 _ _ rfl) rfl) q629) q631
   have q635 := Oom.fuse_left _ _ _ _ _ _ q624 (Oom.L f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q636 := Oom.fuse_left _ _ _ _ _ _ q635 q630 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q637 := Oom.fuse_cancel _ _ _ _ _ _ q636 q625 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q638 := Oom.fuse_both _ _ _ _ _ _ q637 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q639 := Oom.fuse_left _ _ _ _ _ _ q619 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q640 := Oom.fuse_left _ _ _ _ _ _ q639 (Oom.L f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q641 := Oom.fuse_cancel _ _ _ _ _ _ q640 q630 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q642 := Oom.fuse_both _ _ _ _ _ _ q641 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q643 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
   have q644 := Oom.fuse_right _ _ _ _ _ _ q11 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q645 := Oom.fuse_left _ _ _ _ _ _ q644 (Oom.L q14) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q646 := Oom.fuse_cancel _ _ _ _ _ _ q645 (Oom.L f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q647 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q648 := Oom.fuse_cancel _ _ _ _ _ _ q26 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q649 := Oom.fuse_cancel _ _ _ _ _ _ q648 (Oom.L q14) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q650 := Oom.fuse_both _ _ _ _ _ _ q649 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q651 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q14) (Oom.dot (Int.ofNat 1) q19 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q14))
   have q652 := Oom.fuse_pos _ _ _ _ _ _ q650 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q651
   have q653 := Oom.fuse_neg _ _ _ _ _ _ q647 rfl rfl rfl false false q652
   have q654 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.d) (Oom.dot (Int.ofNat 1) (Oom.L q14) Oom.dotZ)))) _ q643 q653
   have q655 := Oom.fuse_cancel _ _ _ _ _ _ q648 (Oom.L f.d) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q656 := Oom.fuse_both _ _ _ _ _ _ q655 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q657 := Oom.fuse_pos _ _ _ _ _ _ q656 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q654)
   have q658 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ shield 104 :)) _ (shield_eq 104) (@Eq.refl Bool true)
   have q659 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
   have q660 := Oom.fuse_right _ _ _ _ _ _ q659 q17 (Int.ofNat 104) (Int.negSucc 0) rfl
   have q661 := Oom.fuse_left _ _ _ _ _ _ q660 (Oom.L c.s) (Int.ofNat 104) (Int.ofNat 1) rfl
   have q662 := Oom.fuse_cancel _ _ _ _ _ _ q661 q630 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q663 := Oom.fuse_both _ _ _ _ _ _ q662 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q664 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
   have q665 := Oom.fuse_right _ _ _ _ _ _ q11 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q666 := Oom.fuse_left _ _ _ _ _ _ q665 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q667 := Oom.fuse_cancel _ _ _ _ _ _ q666 (Oom.L c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q668 := Oom.fuse_both _ _ _ _ _ _ q667 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q669 := Oom.fuse_cancel _ _ _ _ _ _ q26 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q670 := Oom.fuse_cancel _ _ _ _ _ _ q669 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q671 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q672 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
   have q673 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q17 Oom.dotZ)) :) q672
   have q674 := Oom.fuse_pos _ _ _ _ _ _ q671 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q673
   have q675 := Oom.fuse_neg _ _ _ _ _ _ q668 rfl rfl rfl false false q674
   have q676 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.s) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _ q664 q675
   have q677 := Oom.fuse_cancel _ _ _ _ _ _ q669 (Oom.L c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q678 := Oom.fuse_both _ _ _ _ _ _ q677 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q679 := Oom.fuse_pos _ _ _ _ _ _ q678 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q676)
   have q680 := Oom.fuse_neg _ _ _ _ _ _ q663 rfl rfl rfl false false q679
   have q681 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
   have q682 := Oom.fuse_right _ _ _ _ _ _ q681 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
   have q683 := Oom.fuse_cancel _ _ _ _ _ _ q682 q17 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q684 := Oom.fuse_both _ _ _ _ _ _ q683 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q685 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000) (Int.ofNat 1)
   have q686 := Oom.fuse_right _ _ _ _ _ _ q685 q27 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
   have q687 := Oom.fuse_cancel _ _ _ _ _ _ q686 q12 (Int.negSucc 103999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q688 := Oom.fuse_both _ _ _ _ _ _ q687 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q689 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q690 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999)
   have q691 := Oom.fuse_right _ _ _ _ _ _ q689 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) q690
   have q692 := Oom.fuse_cancel _ _ _ _ _ _ q691 q27 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q693 := Oom.fuse_both _ _ _ _ _ _ q692 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q694 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q695 := Oom.fuse_cancel _ _ _ _ _ _ q694 (Oom.V c.M) (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q696 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q697 := Oom.fuse_both _ _ _ _ _ _ q695 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q696
   have q698 := Oom.fuse_pos _ _ _ _ _ _ q697 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q699 := Oom.fuse_pos _ _ _ _ _ _ q693 rfl rfl rfl true _ q698 q74
   have q700 := Oom.fuse_pos _ _ _ _ _ _ q688 rfl rfl rfl true _ q699 q89
   let q702 := Oom.V (shield 1000000000000000000 * c.dS)
   have q704 := fun (q701 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) q702 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q702 q17 _ _ rfl) q701)
   have q705 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q706 := Oom.fuse_left _ _ _ _ _ _ q705 q702 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q707 := Oom.fuse_cancel _ _ _ _ _ _ q706 q17 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q708 := Oom.fuse_both _ _ _ _ _ _ q707 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q709 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
   have q710 := Oom.fuse_right _ _ _ _ _ _ q709 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q711 := Oom.fuse_left _ _ _ _ _ _ q710 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q712 := Oom.fuse_cancel _ _ _ _ _ _ q711 q702 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q713 := Oom.fuse_both _ _ _ _ _ _ q712 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q716 := fun (q714 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q714)
   have q717 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q718 := Oom.fuse_left _ _ _ _ _ _ q717 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q719 := Oom.fuse_cancel _ _ _ _ _ _ q718 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q720 := Oom.fuse_both _ _ _ _ _ _ q719 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q721 := Oom.fuse_cancel _ _ _ _ _ _ q26 q12 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q722 := Oom.fuse_cancel _ _ _ _ _ _ q721 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q723 := Oom.fuse_both _ _ _ _ _ _ q722 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q724 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R)) (Oom.dot (Int.negSucc 999999999999999999) q12 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q725 := Oom.fuse_pos _ _ _ _ _ _ q723 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q724
   have q726 := Oom.fuse_neg _ _ _ _ _ _ q720 rfl rfl rfl false false q725
   have q727 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q716 q726)
   have q728 := Oom.fuse_cancel _ _ _ _ _ _ q721 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q729 := Oom.fuse_both _ _ _ _ _ _ q728 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q730 := Oom.fuse_pos _ _ _ _ _ _ q729 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q727
   have q731 := Oom.fuse_neg _ _ _ _ _ _ q713 rfl rfl rfl false false q730
   have q732 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q702 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q731
   have q733 := Oom.fuse_cancel _ _ _ _ _ _ q26 q12 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q734 := Oom.fuse_cancel _ _ _ _ _ _ q733 q702 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q735 := Oom.fuse_both _ _ _ _ _ _ q734 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q736 := Oom.fuse_pos _ _ _ _ _ _ q735 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q732)
   have q737 := Oom.fuse_neg _ _ _ _ _ _ q708 rfl rfl rfl false false q736
   have q738 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q704 q737)
   have q739 := Oom.fuse_pos _ _ _ _ _ _ q684 rfl rfl rfl true _ q700 q738
   have q740 := Oom.fuse_cancel _ _ _ _ _ _ q623 q630 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q741 := Oom.fuse_both _ _ _ _ _ _ q740 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q742 := Oom.fuse_neg _ _ _ _ _ _ q741 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q739
   let q743 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q630 Oom.dotZ)
   have q744 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q630 (Oom.dot (Int.ofNat 104) (Oom.L c.s) Oom.dotZ)))) (Oom.Miss false q743) _ q658 q680 q742
   have q745 := Oom.fuse_pos _ _ _ _ _ _ q642 rfl rfl rfl true _ q657 (Oom.FM.Forward.toHolds _ _ q744)
   have q746 := Oom.fuse_neg _ _ _ _ _ _ q638 rfl rfl rfl false false q745
   have q747 := Oom.fuse_left _ _ _ _ _ _ q26 q17 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q748 := Oom.fuse_cancel _ _ _ _ _ _ q747 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q749 := Oom.fuse_both _ _ _ _ _ _ q748 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q750 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor f.bits)
   have q751 := Oom.fuse_pos _ _ _ _ _ _ q749 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q739 q750
   have q752 := Oom.fuse_cancel _ _ _ _ _ _ q624 q625 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q753 := Oom.fuse_both _ _ _ _ _ _ q752 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q754 := Oom.fuse_neg _ _ _ _ _ _ q753 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q751
   have q755 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q634 q746 q754)
   have q756 := Oom.fuse_cancel _ _ _ _ _ _ q620 q625 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q757 := Oom.fuse_both _ _ _ _ _ _ q756 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q758 := Oom.fuse_pos _ _ _ _ _ _ q757 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q755
   have q759 := Oom.fuse_neg _ _ _ _ _ _ q628 rfl rfl rfl false false q758
   have q760 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q605 (Oom.dot (Int.ofNat 1) q625 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Focus.w_eq c f))) q759
   have q761 := Oom.fuse_pos _ _ _ _ _ _ q622 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q760)
   have q762 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 1000 :)) _ (shield_eq 1000) (@Eq.refl Bool true)
   have q763 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000)
   have q764 := Oom.fuse_right _ _ _ _ _ _ q763 q27 (Int.ofNat 1000) (Int.negSucc 0) rfl
   have q765 := Oom.fuse_left _ _ _ _ _ _ q764 (Oom.L c.r0) (Int.ofNat 1000) (Int.ofNat 1) rfl
   have q766 := Oom.fuse_cancel _ _ _ _ _ _ q765 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q768 := Oom.fuse_neg _ _ _ _ _ _ q767 rfl rfl rfl false false q239
   have q769 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000) (Int.ofNat 1)
   have q770 := Oom.fuse_right _ _ _ _ _ _ q769 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999) rfl
   have q771 := Oom.fuse_cancel _ _ _ _ _ _ q770 q27 (Int.negSucc 999) (Int.ofNat 1) rfl
   have q772 := Oom.fuse_both _ _ _ _ _ _ q771 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q773 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000001)
   have q774 := Oom.fuse_cancel _ _ _ _ _ _ q773 (Oom.V c.M) (Int.negSucc 999999999999999999999) (Int.ofNat 1) rfl
   have q775 := Oom.fuse_both _ _ _ _ _ _ q774 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q776 := Oom.fuse_pos _ _ _ _ _ _ q775 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q777 := Oom.fuse_pos _ _ _ _ _ _ q772 rfl rfl rfl true _ q776 q74
   have q778 := Oom.fuse_cancel _ _ _ _ _ _ q568 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q779 := Oom.fuse_both _ _ _ _ _ _ q778 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q780 := Oom.fuse_neg _ _ _ _ _ _ q779 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q777
   have q781 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.ofNat 1000) (Oom.L c.r0) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q604 Oom.dotZ))) _ q762 q768 q780
   have q782 := Oom.fuse_pos _ _ _ _ _ _ q618 rfl rfl rfl true _ q761 (Oom.FM.Forward.toHolds _ _ q781)
   have q783 := Oom.fuse_neg _ _ _ _ _ _ q613 rfl rfl rfl false false q782
   have q784 := Oom.fuse_left _ _ _ _ _ _ q681 q27 (Int.negSucc 999) (Int.negSucc 999) rfl
   have q785 := Oom.fuse_right _ _ _ _ _ _ q784 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
   have q786 := Oom.fuse_cancel _ _ _ _ _ _ q785 q17 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q787 := Oom.fuse_both _ _ _ _ _ _ q786 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q788 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001000) (Int.ofNat 1)
   have q789 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000999999999999999999999)
   have q790 := Oom.fuse_right _ _ _ _ _ _ q788 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000999999999999999999999) q789
   have q791 := Oom.fuse_cancel _ _ _ _ _ _ q790 q27 (Int.negSucc 104000000000000000000000000000000000000000000000000000999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q792 := Oom.fuse_both _ _ _ _ _ _ q791 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q793 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001000000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001)
   have q794 := Oom.fuse_cancel _ _ _ _ _ _ q793 (Oom.V c.M) (Int.negSucc 104000000000000000000000000000000000000000000000000000999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q795 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000)
   have q796 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q795
   have q797 := Oom.fuse_pos _ _ _ _ _ _ q796 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q798 := Oom.fuse_pos _ _ _ _ _ _ q792 rfl rfl rfl true _ q797 q74
   have q799 := Oom.fuse_both _ _ _ _ _ _ q685 q27 (Int.negSucc 999) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000999) rfl
   have q800 := Oom.fuse_cancel _ _ _ _ _ _ q799 q12 (Int.negSucc 103999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q801 := Oom.fuse_both _ _ _ _ _ _ q800 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q802 := Oom.fuse_pos _ _ _ _ _ _ q801 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q798 q89
   have q803 := Oom.fuse_pos _ _ _ _ _ _ q787 rfl rfl rfl true _ q802 q738
   have q804 := Oom.fuse_cancel _ _ _ _ _ _ q596 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q805 := Oom.fuse_both _ _ _ _ _ _ q804 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q806 := Oom.fuse_pos _ _ _ _ _ _ q805 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q803 q750
   have q807 := Oom.fuse_cancel _ _ _ _ _ _ q570 q603 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q808 := Oom.fuse_both _ _ _ _ _ _ q807 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q809 := Oom.fuse_neg _ _ _ _ _ _ q808 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q806
   have q810 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q609 q783 q809)
   have q811 := Oom.fuse_cancel _ _ _ _ _ _ q576 q603 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q812 := Oom.fuse_both _ _ _ _ _ _ q811 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q813 := Oom.fuse_pos _ _ _ _ _ _ q812 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q810
   have q814 := Oom.fuse_left _ _ _ _ _ _ q570 q603 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q815 := Oom.fuse_cancel _ _ _ _ _ _ q814 (Oom.L (spool f)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q816 := Oom.fuse_both _ _ _ _ _ _ q815 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q817 := Oom.fuse_neg _ _ _ _ _ _ q816 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q813
   have q818 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (spool f)) (Oom.dot (Int.ofNat 1) q603 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q817
   have q819 := Oom.fuse_cancel _ _ _ _ _ _ q576 (Oom.L (spool f)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q820 := Oom.fuse_both _ _ _ _ _ _ q819 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q821 := Oom.fuse_pos _ _ _ _ _ _ q820 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q818)
   have q822 := Oom.fuse_left _ _ _ _ _ _ q570 (Oom.L (spool f)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q823 := Oom.fuse_cancel _ _ _ _ _ _ q822 q590 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q824 := Oom.fuse_both _ _ _ _ _ _ q823 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q825 := Oom.fuse_neg _ _ _ _ _ _ q824 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q821
   have q826 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q590 (Oom.dot (Int.ofNat 1) (Oom.L (spool f)) Oom.dotZ)))) _ q601 q825
   have q827 := Oom.fuse_cancel _ _ _ _ _ _ q576 q590 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q828 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q829 := Oom.fuse_pos _ _ _ _ _ _ q828 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q826)
   have q830 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ Oom.card_bool))
   have q831 := Oom.C.num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q832 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q833 := Oom.fuse_cancel _ _ _ _ _ _ q832 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q834 := Oom.fuse_both _ _ _ _ _ _ q833 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q835 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q836 := Oom.fuse_both _ _ _ _ _ _ q835 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q837 := Oom.fuse_pos _ _ _ _ _ _ q836 rfl rfl rfl true _ Oom.miss_zero q271
   have q838 := Oom.fuse_neg _ _ _ _ _ _ q834 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q837
   have q839 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q831)) q838
   have q840 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q841 := Oom.fuse_both _ _ _ _ _ _ q840 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q842 := Oom.fuse_pos _ _ _ _ _ _ q841 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q839)
   have q843 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q844 := Oom.fuse_cancel _ _ _ _ _ _ q843 (Oom.L (Nat.clog 2 (Nat.card Bool))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q845 := Oom.fuse_both _ _ _ _ _ _ q844 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q846 := Oom.fuse_neg _ _ _ _ _ _ q845 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q842
   have q847 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Nat.card Bool))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) Oom.dotZ)))) _ q830 q846
   have q848 := Oom.fuse_pos _ _ _ _ _ _ q600 rfl rfl rfl true _ q829 (Oom.FM.Forward.toHolds _ _ q847)
   have q849 := Oom.fuse_neg _ _ _ _ _ _ q594 rfl rfl rfl false false q848
   have q850 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q589 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (Nat.card Bool))) (Oom.dot (Int.ofNat 1) q590 Oom.dotZ))))) (Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q589 Oom.dotZ))) _ (And.left (Oom.Laws.L_mulRow_up _ _ _ q588)) q849 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q570 q589 _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q806)
   have q851 := Oom.fuse_cancel _ _ _ _ _ _ q576 q589 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q852 := Oom.fuse_both _ _ _ _ _ _ q851 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q853 := Oom.fuse_pos _ _ _ _ _ _ q852 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q850)
   let q854 := Oom.L (Nat.clog 2 (Nat.card Bool ^ Nat.card (Fin (spool f))))
   have q855 := Oom.fuse_left _ _ _ _ _ _ q570 q589 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q856 := Oom.fuse_cancel _ _ _ _ _ _ q855 q854 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q858 := Oom.fuse_neg _ _ _ _ _ _ q857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q853
   have q859 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q854 (Oom.dot (Int.ofNat 1) q589 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q858
   have q860 := Oom.fuse_cancel _ _ _ _ _ _ q576 q854 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q861 := Oom.fuse_both _ _ _ _ _ _ q860 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q862 := Oom.fuse_pos _ _ _ _ _ _ q861 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q859)
   have q863 := Oom.fuse_left _ _ _ _ _ _ q570 q854 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q864 := Oom.fuse_cancel _ _ _ _ _ _ q863 q581 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q865 := Oom.fuse_both _ _ _ _ _ _ q864 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q866 := Oom.fuse_neg _ _ _ _ _ _ q865 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q862
   have q867 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q581 (Oom.dot (Int.ofNat 1) q854 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q587) q866
   have q868 := Oom.fuse_left _ _ _ _ _ _ q576 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q869 := Oom.fuse_cancel _ _ _ _ _ _ q868 q581 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q870 := Oom.fuse_both _ _ _ _ _ _ q869 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q871 := Oom.fuse_pos _ _ _ _ _ _ q870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q385 (Oom.FM.Forward.toHolds _ _ q867)
   have q872 := Oom.fuse_neg _ _ _ _ _ _ q585 rfl rfl rfl false false q871
   have q873 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
   have q874 := Oom.fuse_left _ _ _ _ _ _ q873 q27 (Int.negSucc 999) (Int.negSucc 499) rfl
   have q875 := Oom.fuse_left _ _ _ _ _ _ q874 q17 (Int.negSucc 103) (Int.negSucc 51) rfl
   have q876 := Oom.fuse_cancel _ _ _ _ _ _ q875 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q877 := Oom.fuse_both _ _ _ _ _ _ q876 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q878 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 52) (Int.ofNat 1)
   have q879 := Oom.fuse_left _ _ _ _ _ _ q878 q27 (Int.negSucc 499) (Int.negSucc 499) rfl
   have q880 := Oom.fuse_right _ _ _ _ _ _ q879 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 51999999999999999999999999999999999999) rfl
   have q881 := Oom.fuse_cancel _ _ _ _ _ _ q880 q17 (Int.negSucc 51) (Int.ofNat 1) rfl
   have q882 := Oom.fuse_both _ _ _ _ _ _ q881 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q883 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 52000000000000000000000000000000000000) (Int.ofNat 1)
   have q884 := Oom.fuse_both _ _ _ _ _ _ q883 q27 (Int.negSucc 499) (Int.negSucc 999999999999999999) (Int.negSucc 52000000000000000000000000000000000000000000000000000499) rfl
   have q885 := Oom.fuse_cancel _ _ _ _ _ _ q884 q12 (Int.negSucc 51999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q886 := Oom.fuse_both _ _ _ _ _ _ q885 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q887 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 52000000000000000000000000000000000000000000000000000500) (Int.ofNat 1)
   have q888 := @Eq.refl ℤ (Int.negSucc 52000000000000000000000000000000000000000000000000000499999999999999999999)
   have q889 := Oom.fuse_right _ _ _ _ _ _ q887 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 52000000000000000000000000000000000000000000000000000499999999999999999999) q888
   have q890 := Oom.fuse_cancel _ _ _ _ _ _ q889 q27 (Int.negSucc 52000000000000000000000000000000000000000000000000000499) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q891 := Oom.fuse_both _ _ _ _ _ _ q890 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q892 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 52000000000000000000000000000000000000000000000000000500000000000000000000) (Int.ofNat 52000000000000000000000000000000000000000000000000000500000000000000000000000000000000000001)
   have q893 := Oom.fuse_cancel _ _ _ _ _ _ q892 (Oom.V c.M) (Int.negSucc 52000000000000000000000000000000000000000000000000000499999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q894 := @Eq.refl ℤ (Int.negSucc 52000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000)
   have q895 := Oom.fuse_both _ _ _ _ _ _ q893 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q894
   have q896 := Oom.fuse_pos _ _ _ _ _ _ q895 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q897 := Oom.fuse_pos _ _ _ _ _ _ q891 rfl rfl rfl true _ q896 q74
   have q898 := Oom.fuse_pos _ _ _ _ _ _ q886 rfl rfl rfl true _ q897 q89
   have q899 := Oom.fuse_pos _ _ _ _ _ _ q882 rfl rfl rfl true _ q898 q738
   have q900 := Oom.fuse_pos _ _ _ _ _ _ q877 rfl rfl rfl true _ q899 q750
   have q901 := Oom.fuse_cancel _ _ _ _ _ _ q570 q580 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q902 := Oom.fuse_both _ _ _ _ _ _ q901 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q903 := Oom.fuse_neg _ _ _ _ _ _ q902 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q900
   have q904 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q580 (Oom.dot (Int.ofNat 1) q581 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))))) (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q580 Oom.dotZ))) _ (And.left q579) q872 q903
   have q905 := Oom.fuse_cancel _ _ _ _ _ _ q576 q580 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q907 := Oom.fuse_pos _ _ _ _ _ _ q906 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q904)
   have q908 := Oom.fuse_left _ _ _ _ _ _ q570 q580 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q909 := Oom.fuse_cancel _ _ _ _ _ _ q908 q567 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q911 := Oom.fuse_neg _ _ _ _ _ _ q910 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q907
   have q912 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q567 (Oom.dot (Int.ofNat 1) q580 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow q566 _)) q911
   have q913 := Oom.fuse_pos _ _ _ _ _ _ q578 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q912)
   have q914 := Oom.fuse_neg _ _ _ _ _ _ q573 rfl rfl rfl false false q913
   have q915 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q180 (Oom.dot (Int.ofNat 1) q567 Oom.dotZ)))) _ q565 q914
   have q916 := Oom.fuse_pos _ _ _ _ _ _ q191 rfl rfl rfl true _ q563 (Oom.FM.Forward.toHolds _ _ q915)
   have q917 := Oom.fuse_neg _ _ _ _ _ _ q185 rfl rfl rfl false false q916
   have q918 := Oom.fuse_left _ _ _ _ _ _ q26 q27 (Int.negSucc 1002) (Int.negSucc 1002) rfl
   have q919 := Oom.fuse_left _ _ _ _ _ _ q918 q17 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q920 := Oom.fuse_cancel _ _ _ _ _ _ q919 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q921 := Oom.fuse_both _ _ _ _ _ _ q920 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q922 := Oom.fuse_left _ _ _ _ _ _ q681 q27 (Int.negSucc 1002) (Int.negSucc 1002) rfl
   have q923 := Oom.fuse_right _ _ _ _ _ _ q922 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
   have q924 := Oom.fuse_cancel _ _ _ _ _ _ q923 q17 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q925 := Oom.fuse_both _ _ _ _ _ _ q924 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q926 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001003) (Int.ofNat 5)
   have q927 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001002999999999999999999)
   have q928 := Oom.fuse_right _ _ _ _ _ _ q926 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 20800000000000000000000000000000000000000000000000000200599999999999999999) q927
   have q929 := Oom.fuse_cancel _ _ _ _ _ _ q928 q27 (Int.negSucc 104000000000000000000000000000000000000000000000000001002) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q930 := Oom.fuse_both _ _ _ _ _ _ q929 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 4))
   have q931 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20800000000000000000000000000000000000000000000000000200600000000000000000) (Int.ofNat 20800000000000000000000000000000000000000000000000000200600000000000000000000000000000000001)
   have q932 := Oom.fuse_cancel _ _ _ _ _ _ q931 (Oom.V c.M) (Int.negSucc 20800000000000000000000000000000000000000000000000000200599999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q933 := @Eq.refl ℤ (Int.negSucc 20800000000000000000000000000000000000000000000000000200600000000000000000000000000000000000)
   have q934 := Oom.fuse_both _ _ _ _ _ _ q932 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q933
   have q935 := Oom.fuse_pos _ _ _ _ _ _ q934 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q936 := Oom.fuse_pos _ _ _ _ _ _ q930 rfl rfl rfl true _ q935 q74
   have q937 := Oom.fuse_both _ _ _ _ _ _ q685 q27 (Int.negSucc 1002) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000001002) rfl
   have q938 := Oom.fuse_cancel _ _ _ _ _ _ q937 q12 (Int.negSucc 103999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q939 := Oom.fuse_both _ _ _ _ _ _ q938 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q940 := Oom.fuse_pos _ _ _ _ _ _ q939 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q936 q89
   have q941 := Oom.fuse_pos _ _ _ _ _ _ q925 rfl rfl rfl true _ q940 q738
   have q942 := Oom.fuse_pos _ _ _ _ _ _ q921 rfl rfl rfl true _ q941 q750
   have q943 := Oom.fuse_cancel _ _ _ _ _ _ q169 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q944 := Oom.fuse_both _ _ _ _ _ _ q943 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q945 := Oom.fuse_neg _ _ _ _ _ _ q944 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q942
   have q946 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q179 (Oom.dot (Int.ofNat 1) q180 (Oom.dot (Int.ofNat 1) q181 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q179 Oom.dotZ))) _ (And.left q178) q917 q945
   have q947 := Oom.fuse_cancel _ _ _ _ _ _ q174 q179 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q948 := Oom.fuse_both _ _ _ _ _ _ q947 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q949 := Oom.fuse_pos _ _ _ _ _ _ q948 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q946)
   have q950 := Oom.fuse_left _ _ _ _ _ _ q169 q179 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q951 := Oom.fuse_cancel _ _ _ _ _ _ q950 q167 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q952 := Oom.fuse_both _ _ _ _ _ _ q951 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q953 := Oom.fuse_neg _ _ _ _ _ _ q952 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q949
   have q954 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q167 (Oom.dot (Int.ofNat 1) q179 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ q166)) q953
   have q955 := Oom.fuse_pos _ _ _ _ _ _ q176 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q954)
   have q956 := Oom.fuse_neg _ _ _ _ _ _ q172 rfl rfl rfl false false q955
   have q957 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q112 (Oom.dot (Int.ofNat 1) q167 Oom.dotZ)))) _ q165 q956
   have q958 := Oom.fuse_pos _ _ _ _ _ _ q123 rfl rfl rfl true _ q158 (Oom.FM.Forward.toHolds _ _ q957)
   have q959 := Oom.fuse_neg _ _ _ _ _ _ q117 rfl rfl rfl false false q958
   have q960 := Oom.fuse_left _ _ _ _ _ _ q918 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q961 := Oom.fuse_left _ _ _ _ _ _ q960 q17 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q962 := Oom.fuse_cancel _ _ _ _ _ _ q961 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q963 := Oom.fuse_both _ _ _ _ _ _ q962 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q964 := Oom.fuse_left _ _ _ _ _ _ q918 q12 (Int.negSucc 103999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
   have q965 := Oom.fuse_cancel _ _ _ _ _ _ q964 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q966 := Oom.fuse_both _ _ _ _ _ _ q965 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q967 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q14)
   have q968 := Oom.fuse_pos _ _ _ _ _ _ q966 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q940 q967
   have q969 := Oom.fuse_left _ _ _ _ _ _ q923 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q970 := Oom.fuse_cancel _ _ _ _ _ _ q969 q17 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q971 := Oom.fuse_both _ _ _ _ _ _ q970 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q972 := Oom.fuse_pos _ _ _ _ _ _ q971 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q968 q738
   have q973 := Oom.fuse_pos _ _ _ _ _ _ q963 rfl rfl rfl true _ q972 q750
   have q974 := Oom.fuse_cancel _ _ _ _ _ _ q96 q111 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q975 := Oom.fuse_both _ _ _ _ _ _ q974 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q976 := Oom.fuse_neg _ _ _ _ _ _ q975 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q973
   let q977 := Oom.dot (Int.ofNat 1) q113 Oom.dotZ
   have q978 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q111 (Oom.dot (Int.ofNat 1) q112 q977)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q111 Oom.dotZ))) _ (And.left q110) q959 q976
   have q979 := Oom.fuse_cancel _ _ _ _ _ _ q106 q111 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q980 := Oom.fuse_both _ _ _ _ _ _ q979 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q981 := Oom.fuse_pos _ _ _ _ _ _ q980 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q978)
   have q982 := Oom.fuse_left _ _ _ _ _ _ q96 q111 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q983 := Oom.fuse_cancel _ _ _ _ _ _ q982 q99 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q984 := Oom.fuse_both _ _ _ _ _ _ q983 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q985 := Oom.fuse_neg _ _ _ _ _ _ q984 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q981
   have q986 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q99 (Oom.dot (Int.ofNat 1) q111 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow q97 q98)) q985
   have q987 := Oom.fuse_pos _ _ _ _ _ _ q108 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q986)
   have q988 := Oom.fuse_neg _ _ _ _ _ _ q102 rfl rfl rfl false false q987
   have q989 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 (Oom.dot (Int.ofNat 1) q99 Oom.dotZ)))) _ q92 q988
   have q990 := Oom.fuse_pos _ _ _ _ _ _ q34 rfl rfl rfl true _ q90 (Oom.FM.Forward.toHolds _ _ q989)
   have q991 := Oom.fuse_neg _ _ _ _ _ _ q25 rfl rfl rfl false false q990
   have q992 := Oom.fuse_cancel _ _ _ _ _ _ q26 q12 (Int.negSucc 999) (Int.ofNat 1000) rfl
   have q993 := Oom.fuse_cancel _ _ _ _ _ _ q992 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q994 := Oom.fuse_cancel _ _ _ _ _ _ q993 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q995 := Oom.fuse_cancel _ _ _ _ _ _ q994 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   let q996 := Oom.L q8
   have q997 := Oom.fuse_cancel _ _ _ _ _ _ q995 q996 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q998 := Oom.fuse_both _ _ _ _ _ _ q997 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q999 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
   let q1001 := Oom.L (q98 * book₁ f)
   have q1003 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q98 * book₁ f))
   have q1005 := fun (q1000 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1001 (Oom.dot (Int.ofNat 1) (Oom.L (book₁ f)) q977)))) (q1002 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1001 Oom.dotZ))) => And.left q1003 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1001 _ _ _ (@Oom.Order.step _ _ q113 _ _ q977 rfl) rfl) q1000) q1002
   have q1006 := Oom.fuse_left _ _ _ _ _ _ q20 q113 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1007 := Oom.fuse_left _ _ _ _ _ _ q1006 (Oom.L (book₁ f)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1008 := Oom.fuse_cancel _ _ _ _ _ _ q1007 q1001 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1009 := Oom.fuse_both _ _ _ _ _ _ q1008 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1010 := Oom.fuse_left _ _ _ _ _ _ q992 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1011 := Oom.fuse_cancel _ _ _ _ _ _ q1010 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q1011 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1013 := Oom.fuse_left _ _ _ _ _ _ q1012 q113 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1014 := Oom.fuse_cancel _ _ _ _ _ _ q1013 (Oom.L (book₁ f)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1015 := Oom.fuse_both _ _ _ _ _ _ q1014 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q1016 := Oom.L (f.w * c.r ^ shield 1000)
   have q1017 := Oom.fuse_right _ _ _ _ _ _ q13 q17 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1018 := Oom.fuse_right _ _ _ _ _ _ q1017 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1019 := Oom.fuse_left _ _ _ _ _ _ q1018 q1016 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1020 := Oom.fuse_cancel _ _ _ _ _ _ q1019 (Oom.L (book₁ f)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1021 := Oom.fuse_both _ _ _ _ _ _ q1020 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1022 := Oom.fuse_cancel _ _ _ _ _ _ q992 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1023 := Oom.fuse_cancel _ _ _ _ _ _ q1022 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1024 := Oom.fuse_cancel _ _ _ _ _ _ q1023 q1016 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1025 := Oom.fuse_both _ _ _ _ _ _ q1024 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q1027 := Oom.L (c.r ^ shield 1000)
   have q1030 := fun (q1026 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1016 (Oom.dot (Int.ofNat 1) q1027 q606)))) (q1028 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1016 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1016 _ _ _ (@Oom.Order.step _ _ q605 q1027 _ q606 rfl) rfl) q1026) q1028
   have q1031 := Oom.fuse_left _ _ _ _ _ _ q1018 q605 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1032 := Oom.fuse_left _ _ _ _ _ _ q1031 q1027 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1033 := Oom.fuse_cancel _ _ _ _ _ _ q1032 q1016 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1034 := Oom.fuse_both _ _ _ _ _ _ q1033 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1035 := Oom.fuse_left _ _ _ _ _ _ q992 q17 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1036 := Oom.fuse_left _ _ _ _ _ _ q1035 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1037 := Oom.fuse_left _ _ _ _ _ _ q1036 q605 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1038 := Oom.fuse_cancel _ _ _ _ _ _ q1037 q1027 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1039 := Oom.fuse_both _ _ _ _ _ _ q1038 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1040 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ shield 1000 :)) _ (shield_eq 1000) (@Eq.refl Bool true)
   have q1041 := Oom.fuse_right _ _ _ _ _ _ q763 q12 (Int.ofNat 1000) (Int.negSucc 0) rfl
   have q1042 := Oom.fuse_left _ _ _ _ _ _ q1041 (Oom.L c.r) (Int.ofNat 1000) (Int.ofNat 1) rfl
   have q1043 := Oom.fuse_cancel _ _ _ _ _ _ q1042 q1027 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1044 := Oom.fuse_both _ _ _ _ _ _ q1043 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1045 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r_eq c))
   have q1046 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1047 := Oom.fuse_left _ _ _ _ _ _ q1046 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q1047 (Oom.L c.r) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1049 := Oom.fuse_both _ _ _ _ _ _ q1048 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1050 := Oom.fuse_cancel _ _ _ _ _ _ q26 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1051 := Oom.fuse_cancel _ _ _ _ _ _ q1050 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1052 := Oom.fuse_both _ _ _ _ _ _ q1051 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1053 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R :))
   have q1054 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) (Oom.dot (Int.ofNat 1) q12 Oom.dotZ)) :) q1053
   have q1055 := Oom.fuse_pos _ _ _ _ _ _ q1052 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1054
   have q1056 := Oom.fuse_neg _ _ _ _ _ _ q1049 rfl rfl rfl false false q1055
   have q1057 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) Oom.dotZ))) :) _ q1045 q1056
   have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q1050 (Oom.L c.r) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1059 := Oom.fuse_both _ _ _ _ _ _ q1058 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1060 := Oom.fuse_pos _ _ _ _ _ _ q1059 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1057)
   have q1061 := Oom.fuse_neg _ _ _ _ _ _ q1044 rfl rfl rfl false false q1060
   have q1062 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000) (Int.ofNat 1)
   have q1063 := Oom.fuse_right _ _ _ _ _ _ q1062 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999) rfl
   have q1064 := Oom.fuse_cancel _ _ _ _ _ _ q1063 q27 (Int.negSucc 999999999999999999999) (Int.ofNat 1) rfl
   have q1065 := Oom.fuse_both _ _ _ _ _ _ q1064 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1066 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000000000000000000000001)
   have q1067 := Oom.fuse_cancel _ _ _ _ _ _ q1066 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1068 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000)
   have q1069 := Oom.fuse_both _ _ _ _ _ _ q1067 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1068
   have q1070 := Oom.fuse_pos _ _ _ _ _ _ q1069 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q1071 := Oom.fuse_pos _ _ _ _ _ _ q1065 rfl rfl rfl true _ q1070 q74
   have q1072 := Oom.fuse_right _ _ _ _ _ _ q769 q27 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999) rfl
   have q1073 := Oom.fuse_cancel _ _ _ _ _ _ q1072 q12 (Int.negSucc 999) (Int.ofNat 1) rfl
   have q1074 := Oom.fuse_both _ _ _ _ _ _ q1073 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1075 := Oom.fuse_pos _ _ _ _ _ _ q1074 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1071 q89
   have q1076 := Oom.fuse_cancel _ _ _ _ _ _ q13 q1027 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1077 := Oom.fuse_both _ _ _ _ _ _ q1076 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1078 := Oom.fuse_neg _ _ _ _ _ _ q1077 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1075
   have q1079 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1027 (Oom.dot (Int.ofNat 1000) (Oom.L c.r) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1027 Oom.dotZ))) _ q1040 q1061 q1078
   have q1080 := Oom.fuse_pos _ _ _ _ _ _ q1039 rfl rfl rfl true _ q761 (Oom.FM.Forward.toHolds _ _ q1079)
   have q1081 := Oom.fuse_neg _ _ _ _ _ _ q1034 rfl rfl rfl false false q1080
   have q1082 := Oom.fuse_left _ _ _ _ _ _ q26 q12 (Int.negSucc 999) (Int.negSucc 999) rfl
   have q1083 := Oom.fuse_left _ _ _ _ _ _ q1082 q17 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q1083 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1086 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000001000) (Int.ofNat 1)
   have q1087 := Oom.fuse_right _ _ _ _ _ _ q1086 q27 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000999999999999999999999) rfl
   have q1088 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q12 (Int.negSucc 104000000000000000000000000000000000999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1089 := Oom.fuse_both _ _ _ _ _ _ q1088 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1090 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000001000000000000000000000) (Int.ofNat 1)
   have q1091 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000999999999999999999999999999999999999999)
   have q1092 := Oom.fuse_right _ _ _ _ _ _ q1090 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000999999999999999999999999999999999999999) q1091
   have q1093 := Oom.fuse_cancel _ _ _ _ _ _ q1092 q27 (Int.negSucc 104000000000000000000000000000000000999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1094 := Oom.fuse_both _ _ _ _ _ _ q1093 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1095 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000001000000000000000000000000000000000000000) (Int.ofNat 104000000000000000000000000000000001000000000000000000000000000000000000000000000000000000001)
   have q1096 := Oom.fuse_cancel _ _ _ _ _ _ q1095 (Oom.V c.M) (Int.negSucc 104000000000000000000000000000000000999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1097 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000)
   have q1098 := Oom.fuse_both _ _ _ _ _ _ q1096 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1097
   have q1099 := Oom.fuse_pos _ _ _ _ _ _ q1098 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q1100 := Oom.fuse_pos _ _ _ _ _ _ q1094 rfl rfl rfl true _ q1099 q74
   have q1101 := Oom.fuse_pos _ _ _ _ _ _ q1089 rfl rfl rfl true _ q1100 q89
   have q1102 := Oom.fuse_both _ _ _ _ _ _ q681 q12 (Int.negSucc 999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000000000000000000000000999) rfl
   have q1103 := Oom.fuse_cancel _ _ _ _ _ _ q1102 q17 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q1104 := Oom.fuse_both _ _ _ _ _ _ q1103 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1105 := Oom.fuse_pos _ _ _ _ _ _ q1104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1101 q738
   have q1106 := Oom.fuse_pos _ _ _ _ _ _ q1085 rfl rfl rfl true _ q1105 q750
   have q1107 := Oom.fuse_cancel _ _ _ _ _ _ q1018 q1016 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1108 := Oom.fuse_both _ _ _ _ _ _ q1107 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1109 := Oom.fuse_neg _ _ _ _ _ _ q1108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1106
   have q1110 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1030 q1081 q1109)
   have q1111 := Oom.fuse_pos _ _ _ _ _ _ q1025 rfl rfl rfl true _ Oom.miss_zero q1110
   have q1112 := Oom.fuse_neg _ _ _ _ _ _ q1021 rfl rfl rfl false false q1111
   have q1113 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (book₁ f)) (Oom.dot (Int.ofNat 1) q1016 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1112
   have q1114 := Oom.fuse_pos _ _ _ _ _ _ q1015 rfl rfl rfl true _ q158 (Oom.FM.Forward.toHolds _ _ q1113)
   have q1115 := Oom.fuse_neg _ _ _ _ _ _ q1009 rfl rfl rfl false false q1114
   have q1116 := Oom.fuse_left _ _ _ _ _ _ q1082 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1117 := Oom.fuse_left _ _ _ _ _ _ q1116 q17 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1118 := Oom.fuse_cancel _ _ _ _ _ _ q1117 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1119 := Oom.fuse_both _ _ _ _ _ _ q1118 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1120 := Oom.fuse_left _ _ _ _ _ _ q26 q12 (Int.negSucc 104000000000000000000000000000000000999) (Int.negSucc 104000000000000000000000000000000000999) rfl
   have q1121 := Oom.fuse_cancel _ _ _ _ _ _ q1120 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1122 := Oom.fuse_both _ _ _ _ _ _ q1121 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1123 := Oom.fuse_pos _ _ _ _ _ _ q1122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1101 q967
   have q1124 := Oom.fuse_left _ _ _ _ _ _ q1102 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1125 := Oom.fuse_cancel _ _ _ _ _ _ q1124 q17 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1126 := Oom.fuse_both _ _ _ _ _ _ q1125 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1127 := Oom.fuse_pos _ _ _ _ _ _ q1126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1123 q738
   have q1128 := Oom.fuse_pos _ _ _ _ _ _ q1119 rfl rfl rfl true _ q1127 q750
   have q1129 := Oom.fuse_cancel _ _ _ _ _ _ q20 q1001 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1130 := Oom.fuse_both _ _ _ _ _ _ q1129 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1131 := Oom.fuse_neg _ _ _ _ _ _ q1130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1128
   have q1132 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1005 q1115 q1131)
   have q1133 := Oom.fuse_cancel _ _ _ _ _ _ q995 q1001 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1134 := Oom.fuse_both _ _ _ _ _ _ q1133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1135 := Oom.fuse_pos _ _ _ _ _ _ q1134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1132
   have q1136 := Oom.fuse_left _ _ _ _ _ _ q20 q1001 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1137 := Oom.fuse_cancel _ _ _ _ _ _ q1136 (Oom.L (Int.natAbs (exponent K))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1138 := Oom.fuse_both _ _ _ _ _ _ q1137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1139 := Oom.fuse_neg _ _ _ _ _ _ q1138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1135
   have q1140 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Int.natAbs (exponent K))) (Oom.dot (Int.ofNat 1) q1001 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
     (@exponent_le _ _ _ _ _ K)) q1139
   have q1141 := Oom.fuse_cancel _ _ _ _ _ _ q995 (Oom.L (Int.natAbs (exponent K))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1142 := Oom.fuse_both _ _ _ _ _ _ q1141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1143 := Oom.fuse_pos _ _ _ _ _ _ q1142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1140)
   have q1144 := Oom.fuse_left _ _ _ _ _ _ q20 (Oom.L (Int.natAbs (exponent K))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1145 := Oom.fuse_cancel _ _ _ _ _ _ q1144 q996 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1146 := Oom.fuse_both _ _ _ _ _ _ q1145 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1147 := Oom.fuse_neg _ _ _ _ _ _ q1146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1143
   have q1148 := Oom.fuse_right _ _ _ _ _ _ q26 q27 (Int.ofNat 701) (Int.ofNat 701) rfl
   have q1149 := Oom.fuse_left _ _ _ _ _ _ q1148 q12 (Int.negSucc 999) (Int.negSucc 999) rfl
   have q1150 := Oom.fuse_cancel _ _ _ _ _ _ q1149 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1151 := Oom.fuse_cancel _ _ _ _ _ _ q1150 q17 (Int.negSucc 103) (Int.ofNat 104) (@Eq.refl ℤ (Int.ofNat 0))
   have q1152 := Oom.fuse_cancel _ _ _ _ _ _ q1151 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   let q1153 := Oom.L q7
   have q1154 := Oom.fuse_cancel _ _ _ _ _ _ q1152 q1153 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1155 := Oom.fuse_both _ _ _ _ _ _ q1154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1156 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000) (Int.ofNat 999999999999999999299)
   have q1157 := Oom.fuse_both _ _ _ _ _ _ q1156 q27 (Int.ofNat 701) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q1158 := Oom.fuse_cancel _ _ _ _ _ _ q1157 q12 (Int.negSucc 999) (Int.ofNat 1) rfl
   have q1159 := Oom.fuse_both _ _ _ _ _ _ q1158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1160 := Oom.fuse_pos _ _ _ _ _ _ q1159 rfl rfl rfl true _ q266 q89
   have q1161 := Oom.fuse_right _ _ _ _ _ _ q11 q27 (Int.ofNat 701) (Int.negSucc 700) rfl
   have q1162 := Oom.fuse_right _ _ _ _ _ _ q1161 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1163 := Oom.fuse_right _ _ _ _ _ _ q1162 q17 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1164 := Oom.fuse_right _ _ _ _ _ _ q1163 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   let q1165 := peak fun i => g.N * Request.mass (order₂ g f (color g f (K i)))
   let q1166 := Oom.L (q98 * q1165)
   have q1167 := Oom.fuse_left _ _ _ _ _ _ q1164 q1166 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1168 := Oom.fuse_cancel _ _ _ _ _ _ q1167 q1153 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1169 := Oom.fuse_both _ _ _ _ _ _ q1168 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1170 := Oom.fuse_cancel _ _ _ _ _ _ q26 q27 (Int.negSucc 700) (Int.ofNat 701) rfl
   have q1171 := Oom.fuse_cancel _ _ _ _ _ _ q1170 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1172 := Oom.fuse_cancel _ _ _ _ _ _ q1171 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1173 := Oom.fuse_cancel _ _ _ _ _ _ q1172 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1174 := Oom.fuse_cancel _ _ _ _ _ _ q1173 q1166 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1175 := Oom.fuse_both _ _ _ _ _ _ q1174 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q1177 := Oom.L q1165
   have q1180 := fun (q1176 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1166 (Oom.dot (Int.ofNat 1) q1177 q977)))) (q1178 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1166 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q98 q1165 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1166 _ _ _ (@Oom.Order.step _ _ q113 q1177 _ q977 rfl) rfl) q1176) q1178
   have q1181 := Oom.fuse_left _ _ _ _ _ _ q1164 q113 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1182 := Oom.fuse_left _ _ _ _ _ _ q1181 q1177 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1183 := Oom.fuse_cancel _ _ _ _ _ _ q1182 q1166 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1184 := Oom.fuse_both _ _ _ _ _ _ q1183 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1185 := Oom.fuse_left _ _ _ _ _ _ q1170 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1186 := Oom.fuse_cancel _ _ _ _ _ _ q1185 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1187 := Oom.fuse_cancel _ _ _ _ _ _ q1186 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1188 := Oom.fuse_left _ _ _ _ _ _ q1187 q113 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1189 := Oom.fuse_cancel _ _ _ _ _ _ q1188 q1177 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1190 := Oom.fuse_both _ _ _ _ _ _ q1189 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1193 := fun (q1191 : Fin f.b) => have q1192 := (Nat.le_trans (@mass₂ c g f (color g f (K q1191))) (@Nat.le_refl _) :); (Oom.Push.mul _ _ _ _ (Nat.le_refl g.N) q1192 :)
   let q1194 := f.w * g.P ^ shield 700
   let q1195 := Oom.L (g.N * q1194)
   have q1196 := Oom.fuse_right _ _ _ _ _ _ q1161 q17 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1197 := Oom.fuse_right _ _ _ _ _ _ q1196 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1198 := Oom.fuse_left _ _ _ _ _ _ q1197 q1195 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1199 := Oom.fuse_cancel _ _ _ _ _ _ q1198 q1177 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1200 := Oom.fuse_both _ _ _ _ _ _ q1199 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1201 := Oom.fuse_cancel _ _ _ _ _ _ q1170 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1202 := Oom.fuse_cancel _ _ _ _ _ _ q1201 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1203 := Oom.fuse_cancel _ _ _ _ _ _ q1202 q1195 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1204 := Oom.fuse_both _ _ _ _ _ _ q1203 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q1206 := Oom.L q1194
   have q1209 := fun (q1205 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1195 (Oom.dot (Int.ofNat 1) q1206 (Oom.dot (Int.ofNat 1) (Oom.L g.N) Oom.dotZ))))) (q1207 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1195 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q1194 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1195 _ _ _ (@Oom.Order.step _ _ _ q1206 _ _ rfl) rfl) q1205) q1207
   have q1210 := Oom.fuse_left _ _ _ _ _ _ q1197 (Oom.L g.N) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1211 := Oom.fuse_left _ _ _ _ _ _ q1210 q1206 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1212 := Oom.fuse_cancel _ _ _ _ _ _ q1211 q1195 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1213 := Oom.fuse_both _ _ _ _ _ _ q1212 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1214 := Oom.fuse_both _ _ _ _ _ _ q26 q27 (Int.negSucc 700) (Int.ofNat 700) (Int.negSucc 0) rfl
   have q1215 := Oom.fuse_cancel _ _ _ _ _ _ q1214 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1216 := Oom.fuse_cancel _ _ _ _ _ _ q1215 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1217 := Oom.fuse_left _ _ _ _ _ _ q1216 (Oom.L g.N) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1218 := Oom.fuse_cancel _ _ _ _ _ _ q1217 q1206 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1219 := Oom.fuse_both _ _ _ _ _ _ q1218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1220 := Oom.fuse_cancel _ _ _ _ _ _ q240 (Oom.L g.N) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1221 := Oom.fuse_both _ _ _ _ _ _ q1220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1222 := Oom.fuse_neg _ _ _ _ _ _ q1221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q239
   have q1223 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L g.N) (Oom.dot (Int.ofNat 1) (Oom.L c.r0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@N_small c g)) q1222
   have q1224 := Oom.fuse_cancel _ _ _ _ _ _ q226 (Oom.L g.N) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1225 := Oom.fuse_both _ _ _ _ _ _ q1224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1226 := Oom.fuse_pos _ _ _ _ _ _ q1225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1223)
   let q1228 := Oom.L (g.P ^ shield 700)
   have q1231 := fun (q1227 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1206 (Oom.dot (Int.ofNat 1) q1228 q606)))) (q1229 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1206 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ q1194 rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1206 _ _ _ (@Oom.Order.step _ _ q605 q1228 _ q606 rfl) rfl) q1227) q1229
   have q1232 := Oom.fuse_right _ _ _ _ _ _ q11 q27 (Int.ofNat 700) (Int.negSucc 699) rfl
   have q1233 := Oom.fuse_right _ _ _ _ _ _ q1232 q17 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1234 := Oom.fuse_right _ _ _ _ _ _ q1233 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1235 := Oom.fuse_left _ _ _ _ _ _ q1234 q605 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1236 := Oom.fuse_left _ _ _ _ _ _ q1235 q1228 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1237 := Oom.fuse_cancel _ _ _ _ _ _ q1236 q1206 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1238 := Oom.fuse_both _ _ _ _ _ _ q1237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1239 := Oom.fuse_cancel _ _ _ _ _ _ q26 q27 (Int.negSucc 699) (Int.ofNat 700) rfl
   have q1240 := Oom.fuse_left _ _ _ _ _ _ q1239 q17 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1241 := Oom.fuse_left _ _ _ _ _ _ q1240 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1242 := Oom.fuse_left _ _ _ _ _ _ q1241 q605 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1243 := Oom.fuse_cancel _ _ _ _ _ _ q1242 q1228 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1244 := Oom.fuse_both _ _ _ _ _ _ q1243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1245 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 700)
   have q1246 := Oom.fuse_right _ _ _ _ _ _ q1245 q27 (Int.ofNat 700) (Int.negSucc 0) rfl
   have q1247 := Oom.fuse_left _ _ _ _ _ _ q1246 q241 (Int.ofNat 700) (Int.ofNat 1) rfl
   have q1248 := Oom.fuse_cancel _ _ _ _ _ _ q1247 q1228 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1249 := Oom.fuse_both _ _ _ _ _ _ q1248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1250 := Oom.fuse_neg _ _ _ _ _ _ q1249 rfl rfl rfl false false q248
   have q1251 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 700) (Int.ofNat 1)
   have q1252 := Oom.fuse_right _ _ _ _ _ _ q1251 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 699999999999999999999) rfl
   have q1253 := Oom.fuse_cancel _ _ _ _ _ _ q1252 q27 (Int.negSucc 699) (Int.ofNat 1) rfl
   have q1254 := Oom.fuse_both _ _ _ _ _ _ q1253 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1255 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 700000000000000000000) (Int.ofNat 700000000000000000000000000000000000001)
   have q1256 := Oom.fuse_cancel _ _ _ _ _ _ q1255 (Oom.V c.M) (Int.negSucc 699999999999999999999) (Int.ofNat 1) rfl
   have q1257 := Oom.fuse_both _ _ _ _ _ _ q1256 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q1258 := Oom.fuse_pos _ _ _ _ _ _ q1257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q1259 := Oom.fuse_pos _ _ _ _ _ _ q1254 rfl rfl rfl true _ q1258 q74
   have q1260 := Oom.fuse_cancel _ _ _ _ _ _ q1232 q1228 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1261 := Oom.fuse_both _ _ _ _ _ _ q1260 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1262 := Oom.fuse_neg _ _ _ _ _ _ q1261 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1259
   have q1263 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1228 (Oom.dot (Int.ofNat 700) q241 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1228 Oom.dotZ))) _ (@Oom.Laws.L_powRow_up _ _ _ rfl 700 (@shield_eq _) (@Eq.refl Bool true)) q1250 q1262
   have q1264 := Oom.fuse_pos _ _ _ _ _ _ q1244 rfl rfl rfl true _ q761 (Oom.FM.Forward.toHolds _ _ q1263)
   have q1265 := Oom.fuse_neg _ _ _ _ _ _ q1238 rfl rfl rfl false false q1264
   have q1266 := Oom.fuse_left _ _ _ _ _ _ q26 q27 (Int.negSucc 699) (Int.negSucc 699) rfl
   have q1267 := Oom.fuse_left _ _ _ _ _ _ q1266 q17 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1268 := Oom.fuse_cancel _ _ _ _ _ _ q1267 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1269 := Oom.fuse_both _ _ _ _ _ _ q1268 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1270 := Oom.fuse_left _ _ _ _ _ _ q681 q27 (Int.negSucc 699) (Int.negSucc 699) rfl
   have q1271 := Oom.fuse_right _ _ _ _ _ _ q1270 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
   have q1272 := Oom.fuse_cancel _ _ _ _ _ _ q1271 q17 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q1273 := Oom.fuse_both _ _ _ _ _ _ q1272 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1274 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000700) (Int.ofNat 1)
   have q1275 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000699999999999999999999)
   have q1276 := Oom.fuse_right _ _ _ _ _ _ q1274 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000699999999999999999999) q1275
   have q1277 := Oom.fuse_cancel _ _ _ _ _ _ q1276 q27 (Int.negSucc 104000000000000000000000000000000000000000000000000000699) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1278 := Oom.fuse_both _ _ _ _ _ _ q1277 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1279 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000700000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000000700000000000000000000000000000000000001)
   have q1280 := Oom.fuse_cancel _ _ _ _ _ _ q1279 (Oom.V c.M) (Int.negSucc 104000000000000000000000000000000000000000000000000000699999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1281 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000)
   have q1282 := Oom.fuse_both _ _ _ _ _ _ q1280 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1281
   have q1283 := Oom.fuse_pos _ _ _ _ _ _ q1282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q1284 := Oom.fuse_pos _ _ _ _ _ _ q1278 rfl rfl rfl true _ q1283 q74
   have q1285 := Oom.fuse_both _ _ _ _ _ _ q685 q27 (Int.negSucc 699) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000699) rfl
   have q1286 := Oom.fuse_cancel _ _ _ _ _ _ q1285 q12 (Int.negSucc 103999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1287 := Oom.fuse_both _ _ _ _ _ _ q1286 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1288 := Oom.fuse_pos _ _ _ _ _ _ q1287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1284 q89
   have q1289 := Oom.fuse_pos _ _ _ _ _ _ q1273 rfl rfl rfl true _ q1288 q738
   have q1290 := Oom.fuse_pos _ _ _ _ _ _ q1269 rfl rfl rfl true _ q1289 q750
   have q1291 := Oom.fuse_cancel _ _ _ _ _ _ q1234 q1206 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1292 := Oom.fuse_both _ _ _ _ _ _ q1291 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1293 := Oom.fuse_neg _ _ _ _ _ _ q1292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1290
   have q1294 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1231 q1265 q1293)
   have q1295 := Oom.fuse_pos _ _ _ _ _ _ q1219 rfl rfl rfl true _ q1226 q1294
   have q1296 := Oom.fuse_neg _ _ _ _ _ _ q1213 rfl rfl rfl false false q1295
   have q1297 := Oom.fuse_left _ _ _ _ _ _ q26 q27 (Int.negSucc 700) (Int.negSucc 700) rfl
   have q1298 := Oom.fuse_left _ _ _ _ _ _ q1297 q17 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1299 := Oom.fuse_cancel _ _ _ _ _ _ q1298 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1300 := Oom.fuse_both _ _ _ _ _ _ q1299 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1301 := Oom.fuse_left _ _ _ _ _ _ q681 q27 (Int.negSucc 700) (Int.negSucc 700) rfl
   have q1302 := Oom.fuse_right _ _ _ _ _ _ q1301 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
   have q1303 := Oom.fuse_cancel _ _ _ _ _ _ q1302 q17 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q1304 := Oom.fuse_both _ _ _ _ _ _ q1303 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1305 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000701) (Int.ofNat 1)
   have q1306 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000700999999999999999999)
   have q1307 := Oom.fuse_right _ _ _ _ _ _ q1305 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000700999999999999999999) q1306
   have q1308 := Oom.fuse_cancel _ _ _ _ _ _ q1307 q27 (Int.negSucc 104000000000000000000000000000000000000000000000000000700) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1309 := Oom.fuse_both _ _ _ _ _ _ q1308 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1310 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000701000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000000701000000000000000000000000000000000001)
   have q1311 := Oom.fuse_cancel _ _ _ _ _ _ q1310 (Oom.V c.M) (Int.negSucc 104000000000000000000000000000000000000000000000000000700999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1312 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000701000000000000000000000000000000000000)
   have q1313 := Oom.fuse_both _ _ _ _ _ _ q1311 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1312
   have q1314 := Oom.fuse_pos _ _ _ _ _ _ q1313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q1315 := Oom.fuse_pos _ _ _ _ _ _ q1309 rfl rfl rfl true _ q1314 q74
   have q1316 := Oom.fuse_both _ _ _ _ _ _ q685 q27 (Int.negSucc 700) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000700) rfl
   have q1317 := Oom.fuse_cancel _ _ _ _ _ _ q1316 q12 (Int.negSucc 103999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1318 := Oom.fuse_both _ _ _ _ _ _ q1317 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1319 := Oom.fuse_pos _ _ _ _ _ _ q1318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1315 q89
   have q1320 := Oom.fuse_pos _ _ _ _ _ _ q1304 rfl rfl rfl true _ q1319 q738
   have q1321 := Oom.fuse_pos _ _ _ _ _ _ q1300 rfl rfl rfl true _ q1320 q750
   have q1322 := Oom.fuse_cancel _ _ _ _ _ _ q1197 q1195 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1323 := Oom.fuse_both _ _ _ _ _ _ q1322 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1324 := Oom.fuse_neg _ _ _ _ _ _ q1323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1321
   have q1325 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1209 q1296 q1324)
   have q1326 := Oom.fuse_pos _ _ _ _ _ _ q1204 rfl rfl rfl true _ Oom.miss_zero q1325
   have q1327 := Oom.fuse_neg _ _ _ _ _ _ q1200 rfl rfl rfl false false q1326
   have q1328 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1177 (Oom.dot (Int.ofNat 1) q1195 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q1193)) q1327
   have q1329 := Oom.fuse_pos _ _ _ _ _ _ q1190 rfl rfl rfl true _ q158 (Oom.FM.Forward.toHolds _ _ q1328)
   have q1330 := Oom.fuse_neg _ _ _ _ _ _ q1184 rfl rfl rfl false false q1329
   have q1331 := Oom.fuse_left _ _ _ _ _ _ q1297 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1332 := Oom.fuse_left _ _ _ _ _ _ q1331 q17 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1333 := Oom.fuse_cancel _ _ _ _ _ _ q1332 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1334 := Oom.fuse_both _ _ _ _ _ _ q1333 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1335 := Oom.fuse_left _ _ _ _ _ _ q1297 q12 (Int.negSucc 103999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
   have q1336 := Oom.fuse_cancel _ _ _ _ _ _ q1335 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1337 := Oom.fuse_both _ _ _ _ _ _ q1336 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1338 := Oom.fuse_pos _ _ _ _ _ _ q1337 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1319 q967
   have q1339 := Oom.fuse_left _ _ _ _ _ _ q1302 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1340 := Oom.fuse_cancel _ _ _ _ _ _ q1339 q17 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1341 := Oom.fuse_both _ _ _ _ _ _ q1340 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1342 := Oom.fuse_pos _ _ _ _ _ _ q1341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1338 q738
   have q1343 := Oom.fuse_pos _ _ _ _ _ _ q1334 rfl rfl rfl true _ q1342 q750
   have q1344 := Oom.fuse_cancel _ _ _ _ _ _ q1164 q1166 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1345 := Oom.fuse_both _ _ _ _ _ _ q1344 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1346 := Oom.fuse_neg _ _ _ _ _ _ q1345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1343
   have q1347 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1180 q1330 q1346)
   have q1348 := Oom.fuse_pos _ _ _ _ _ _ q1175 rfl rfl rfl true _ Oom.miss_zero q1347
   have q1349 := Oom.fuse_neg _ _ _ _ _ _ q1169 rfl rfl rfl false false q1348
   have q1350 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1153 (Oom.dot (Int.ofNat 1) q1166 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q7 _ (@Oom.sum_bound _ _ _)) q1349
   have q1351 := Oom.fuse_pos _ _ _ _ _ _ q1155 rfl rfl rfl true _ q1160 (Oom.FM.Forward.toHolds _ _ q1350)
   have q1352 := Oom.fuse_left _ _ _ _ _ _ q20 q1153 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1353 := Oom.fuse_cancel _ _ _ _ _ _ q1352 q996 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1354 := Oom.fuse_both _ _ _ _ _ _ q1353 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1355 := Oom.fuse_neg _ _ _ _ _ _ q1354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1351
   have q1356 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q996 (Oom.dot (Int.ofNat 1) (Oom.L (Int.natAbs (exponent K))) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q996 (Oom.dot (Int.ofNat 1) q1153 Oom.dotZ)))) _ q999 q1147 q1355
   have q1357 := Oom.fuse_pos _ _ _ _ _ _ q998 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1356)
   have q1358 := Oom.fuse_left _ _ _ _ _ _ q20 q996 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1359 := Oom.fuse_cancel _ _ _ _ _ _ q1358 q23 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1360 := Oom.fuse_both _ _ _ _ _ _ q1359 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1361 := Oom.fuse_neg _ _ _ _ _ _ q1360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1357
   have q1362 := Oom.fuse_both _ _ _ _ _ _ q873 q12 (Int.ofNat 1000) (Int.negSucc 9999) (Int.negSucc 4499) rfl
   have q1363 := Oom.fuse_cancel _ _ _ _ _ _ q1362 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1364 := Oom.fuse_cancel _ _ _ _ _ _ q1363 q17 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1365 := Oom.fuse_cancel _ _ _ _ _ _ q1364 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1366 := Oom.fuse_cancel _ _ _ _ _ _ q1365 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1367 := Oom.fuse_both _ _ _ _ _ _ q1366 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q1368 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4500) (Int.ofNat 1)
   have q1369 := Oom.fuse_right _ _ _ _ _ _ q1368 q27 (Int.negSucc 999999999999999999) (Int.negSucc 4499999999999999999999) rfl
   have q1370 := Oom.fuse_cancel _ _ _ _ _ _ q1369 q12 (Int.negSucc 4499) (Int.ofNat 1) rfl
   have q1371 := Oom.fuse_both _ _ _ _ _ _ q1370 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1372 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4500000000000000000000) (Int.ofNat 1)
   have q1373 := Oom.fuse_right _ _ _ _ _ _ q1372 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 4499999999999999999999999999999999999999) rfl
   have q1374 := Oom.fuse_cancel _ _ _ _ _ _ q1373 q27 (Int.negSucc 4499999999999999999999) (Int.ofNat 1) rfl
   have q1375 := Oom.fuse_both _ _ _ _ _ _ q1374 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1376 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4500000000000000000000000000000000000000) (Int.ofNat 4499999999999999999999999999999999999999999999999999999999)
   have q1377 := Oom.fuse_cancel _ _ _ _ _ _ q1376 (Oom.V c.M) (Int.negSucc 4499999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1378 := @Eq.refl ℤ (Int.negSucc 4499999999999999999999999999999999999999999999999999999998)
   have q1379 := Oom.fuse_both _ _ _ _ _ _ q1377 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1378
   have q1380 := Oom.fuse_pos _ _ _ _ _ _ q1379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55
   have q1381 := Oom.fuse_pos _ _ _ _ _ _ q1375 rfl rfl rfl true _ q1380 q74
   have q1382 := Oom.fuse_pos _ _ _ _ _ _ q1371 rfl rfl rfl true _ q1381 q89
   let q1384 := Oom.L q2
   have q1387 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.negSucc 9999) (Int.ofNat 10000) rfl
   have q1388 := Oom.fuse_right _ _ _ _ _ _ q1387 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1389 := Oom.fuse_right _ _ _ _ _ _ q1388 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1390 := Oom.fuse_right _ _ _ _ _ _ q1389 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1391 := Oom.fuse_left _ _ _ _ _ _ q1390 q1384 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1392 := Oom.fuse_cancel _ _ _ _ _ _ q1391 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1393 := Oom.fuse_both _ _ _ _ _ _ q1392 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1394 := Oom.fuse_cancel _ _ _ _ _ _ q26 q12 (Int.ofNat 10000) (Int.negSucc 9999) rfl
   have q1395 := Oom.fuse_cancel _ _ _ _ _ _ q1394 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1396 := Oom.fuse_cancel _ _ _ _ _ _ q1395 q17 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1397 := Oom.fuse_cancel _ _ _ _ _ _ q1396 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1398 := Oom.fuse_cancel _ _ _ _ _ _ q1397 q1384 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1399 := Oom.fuse_both _ _ _ _ _ _ q1398 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q1401 := Oom.L (c.r ^ shield 10000)
   let q1402 := Oom.L (Focus.hop f)
   have q1406 := fun (q1400 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1384 (Oom.dot (Int.negSucc 0) q1401 (Oom.dot (Int.negSucc 0) q1402 Oom.dotZ))))) (q1403 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1402 Oom.dotZ))) (q1404 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1401 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1384 _ _ _
     (@Oom.Order.step _ _ q1402 q1401 _ _ rfl) rfl) q1400) q1403 q1404
   have q1407 := Oom.fuse_left _ _ _ _ _ _ q1390 q1402 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1408 := Oom.fuse_left _ _ _ _ _ _ q1407 q1401 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1409 := Oom.fuse_cancel _ _ _ _ _ _ q1408 q1384 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1410 := Oom.fuse_both _ _ _ _ _ _ q1409 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1411 := Oom.fuse_left _ _ _ _ _ _ q1394 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1412 := Oom.fuse_left _ _ _ _ _ _ q1411 q17 (Int.ofNat 104) (Int.ofNat 104) rfl
   have q1413 := Oom.fuse_left _ _ _ _ _ _ q1412 q19 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1414 := Oom.fuse_left _ _ _ _ _ _ q1413 q1402 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1415 := Oom.fuse_cancel _ _ _ _ _ _ q1414 q1401 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1416 := Oom.fuse_both _ _ _ _ _ _ q1415 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1417 := Oom.fuse_cancel _ _ _ _ _ _ q26 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1418 := Oom.fuse_cancel _ _ _ _ _ _ q1417 q17 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1419 := Oom.fuse_cancel _ _ _ _ _ _ q1418 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1420 := Oom.fuse_cancel _ _ _ _ _ _ q1419 q1402 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1421 := Oom.fuse_both _ _ _ _ _ _ q1420 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q1423 := Oom.L (f.b * f.w)
   have q1424 := Oom.eq_le _ (Focus.hop f) (@Eq.refl ℕ (f.b * f.w))
   have q1426 := fun (q1422 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1402 (Oom.dot (Int.negSucc 0) q1423 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1424 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q1423 q1402 _ _ rfl) q1422)
   have q1427 := Oom.fuse_right _ _ _ _ _ _ q11 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1428 := Oom.fuse_right _ _ _ _ _ _ q1427 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1429 := Oom.fuse_right _ _ _ _ _ _ q1428 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1430 := Oom.fuse_left _ _ _ _ _ _ q1429 q1423 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1431 := Oom.fuse_cancel _ _ _ _ _ _ q1430 q1402 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1432 := Oom.fuse_both _ _ _ _ _ _ q1431 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1437 := fun (q1433 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1423 (Oom.dot (Int.negSucc 0) q605 (Oom.dot (Int.negSucc 0) (Oom.L f.b) Oom.dotZ))))) (q1434 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.b) Oom.dotZ))) (q1435 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q605 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
     (@Oom.Order.ins _ q1423 _ _ _ (@Oom.Order.step _ _ _ q605 _ _ rfl) rfl) q1433) q1434 q1435
   have q1438 := Oom.fuse_left _ _ _ _ _ _ q1428 (Oom.L f.b) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1439 := Oom.fuse_right _ _ _ _ _ _ q1438 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1440 := Oom.fuse_left _ _ _ _ _ _ q1439 q605 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1441 := Oom.fuse_cancel _ _ _ _ _ _ q1440 q1423 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1442 := Oom.fuse_both _ _ _ _ _ _ q1441 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1443 := Oom.fuse_left _ _ _ _ _ _ q26 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1444 := Oom.fuse_cancel _ _ _ _ _ _ q1443 q17 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1445 := Oom.fuse_left _ _ _ _ _ _ q1444 (Oom.L f.b) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1446 := Oom.fuse_cancel _ _ _ _ _ _ q1445 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1447 := Oom.fuse_cancel _ _ _ _ _ _ q1446 q605 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1448 := Oom.fuse_both _ _ _ _ _ _ q1447 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1451 := fun (q1449 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L f.b) (Oom.dot (Int.negSucc 0) q137 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.b_eq c f)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q137 _ _ _ rfl) q1449)
   have q1452 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.d :))
   let q1454 := Oom.dot (Int.negSucc 0) q15 Oom.dotZ
   have q1455 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
   have q1457 := fun (q1453 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V f.d) q1454))) => Oom.Laws.V_le _ _ q1455 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q15 _ _ q1454 rfl) q1453)
   have q1458 := Oom.fuse_cancel _ _ _ _ _ _ q1417 (Oom.V f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1459 := Oom.fuse_both _ _ _ _ _ _ q1458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1460 := Oom.fuse_pos _ _ _ _ _ _ q1459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1457)
   have q1461 := Oom.fuse_left _ _ _ _ _ _ q1427 (Oom.V f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1462 := Oom.fuse_cancel _ _ _ _ _ _ q1461 q137 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1463 := Oom.fuse_both _ _ _ _ _ _ q1462 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1464 := Oom.fuse_neg _ _ _ _ _ _ q1463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1460
   have q1465 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q137 (Oom.dot (Int.negSucc 0) (Oom.V f.d) Oom.dotZ)))) _ q1452 q1464
   have q1466 := Oom.fuse_cancel _ _ _ _ _ _ q1417 q137 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1467 := Oom.fuse_both _ _ _ _ _ _ q1466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1468 := Oom.fuse_pos _ _ _ _ _ _ q1467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1465)
   have q1469 := Oom.fuse_left _ _ _ _ _ _ q1427 q137 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1470 := Oom.fuse_cancel _ _ _ _ _ _ q1469 (Oom.L f.b) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1471 := Oom.fuse_both _ _ _ _ _ _ q1470 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1472 := Oom.fuse_neg _ _ _ _ _ _ q1471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1468
   have q1473 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1451 q1472)
   have q1474 := Oom.fuse_cancel _ _ _ _ _ _ q1417 (Oom.L f.b) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1475 := Oom.fuse_both _ _ _ _ _ _ q1474 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1476 := Oom.fuse_pos _ _ _ _ _ _ q1475 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1473
   have q1479 := fun (q1477 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q605 q632))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Focus.w_eq c f))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q625 q605 _ q632 rfl) q1477)
   have q1480 := Oom.fuse_right _ _ _ _ _ _ q11 q17 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1481 := Oom.fuse_right _ _ _ _ _ _ q1480 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1482 := Oom.fuse_left _ _ _ _ _ _ q1481 q625 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1483 := Oom.fuse_cancel _ _ _ _ _ _ q1482 q605 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1484 := Oom.fuse_both _ _ _ _ _ _ q1483 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1485 := Oom.fuse_cancel _ _ _ _ _ _ q26 q17 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1486 := Oom.fuse_cancel _ _ _ _ _ _ q1485 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1487 := Oom.fuse_cancel _ _ _ _ _ _ q1486 q625 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1488 := Oom.fuse_both _ _ _ _ _ _ q1487 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1493 := fun (q1489 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q625 (Oom.dot (Int.negSucc 0) q630 (Oom.dot (Int.negSucc 0) (Oom.L f.d) Oom.dotZ))))) (q1490 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.d) Oom.dotZ))) (q1491 : Oom.Miss false q743) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q625 _ _ _
     (@Oom.Order.step _ _ _ q630 _ _ rfl) rfl) q1489) q1490 q1491
   have q1494 := Oom.fuse_left _ _ _ _ _ _ q1481 (Oom.L f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1495 := Oom.fuse_left _ _ _ _ _ _ q1494 q630 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1496 := Oom.fuse_cancel _ _ _ _ _ _ q1495 q625 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1497 := Oom.fuse_both _ _ _ _ _ _ q1496 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1498 := Oom.fuse_left _ _ _ _ _ _ q1485 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1499 := Oom.fuse_left _ _ _ _ _ _ q1498 (Oom.L f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1500 := Oom.fuse_cancel _ _ _ _ _ _ q1499 q630 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1501 := Oom.fuse_both _ _ _ _ _ _ q1500 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1504 := fun (q1502 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L f.d) (Oom.dot (Int.negSucc 0) (Oom.L q14) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1455 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ _ _ _ rfl) q1502)
   have q1505 := Oom.fuse_right _ _ _ _ _ _ q11 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1506 := Oom.fuse_left _ _ _ _ _ _ q1505 (Oom.L q14) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1507 := Oom.fuse_cancel _ _ _ _ _ _ q1506 (Oom.L f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1508 := Oom.fuse_both _ _ _ _ _ _ q1507 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1509 := Oom.fuse_cancel _ _ _ _ _ _ q26 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1510 := Oom.fuse_cancel _ _ _ _ _ _ q1509 (Oom.L q14) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1511 := Oom.fuse_both _ _ _ _ _ _ q1510 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1512 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q14) (Oom.dot (Int.negSucc 0) q19 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q14))
   have q1513 := Oom.fuse_pos _ _ _ _ _ _ q1511 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1512
   have q1514 := Oom.fuse_neg _ _ _ _ _ _ q1508 rfl rfl rfl false false q1513
   have q1515 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1504 q1514)
   have q1516 := Oom.fuse_cancel _ _ _ _ _ _ q1509 (Oom.L f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1517 := Oom.fuse_both _ _ _ _ _ _ q1516 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1518 := Oom.fuse_pos _ _ _ _ _ _ q1517 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1515
   have q1519 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 104 :)) _ (shield_eq 104) (@Eq.refl Bool true)
   have q1520 := Oom.fuse_right _ _ _ _ _ _ q659 q17 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q1521 := Oom.fuse_left _ _ _ _ _ _ q1520 (Oom.L c.s) (Int.negSucc 103) (Int.negSucc 0) rfl
   have q1522 := Oom.fuse_cancel _ _ _ _ _ _ q1521 q630 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1523 := Oom.fuse_both _ _ _ _ _ _ q1522 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1526 := fun (q1524 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
     (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1524)
   have q1527 := Oom.fuse_right _ _ _ _ _ _ q11 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1528 := Oom.fuse_left _ _ _ _ _ _ q1527 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1529 := Oom.fuse_cancel _ _ _ _ _ _ q1528 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1530 := Oom.fuse_both _ _ _ _ _ _ q1529 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1531 := Oom.fuse_cancel _ _ _ _ _ _ q26 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1532 := Oom.fuse_cancel _ _ _ _ _ _ q1531 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1533 := Oom.fuse_both _ _ _ _ _ _ q1532 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1534 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
   have q1535 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q17 Oom.dotZ)) :) q1534
   have q1536 := Oom.fuse_pos _ _ _ _ _ _ q1533 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1535
   have q1537 := Oom.fuse_neg _ _ _ _ _ _ q1530 rfl rfl rfl false false q1536
   have q1538 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1526 q1537)
   have q1539 := Oom.fuse_cancel _ _ _ _ _ _ q1531 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1540 := Oom.fuse_both _ _ _ _ _ _ q1539 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1541 := Oom.fuse_pos _ _ _ _ _ _ q1540 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1538
   have q1542 := Oom.fuse_neg _ _ _ _ _ _ q1523 rfl rfl rfl false false q1541
   have q1543 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q630 (Oom.dot (Int.negSucc 103) (Oom.L c.s) Oom.dotZ)))) _ q1519 q1542
   have q1544 := Oom.fuse_pos _ _ _ _ _ _ q1501 rfl rfl rfl true _ q1518 (Oom.FM.Forward.toHolds _ _ q1543)
   have q1545 := Oom.fuse_neg _ _ _ _ _ _ q1497 rfl rfl rfl false false q1544
   have q1546 := Oom.fuse_right _ _ _ _ _ _ q26 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1547 := Oom.fuse_cancel _ _ _ _ _ _ q1546 (Oom.L f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1548 := Oom.fuse_both _ _ _ _ _ _ q1547 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1549 := Oom.fuse_both _ _ _ _ _ _ q648 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1550 := Oom.fuse_pos _ _ _ _ _ _ q1549 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q750
   have q1551 := Oom.fuse_pos _ _ _ _ _ _ q1548 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1550 q1515
   let q1552 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q625 (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.negSucc 103) q17 Oom.dotZ)))
   have q1553 := Oom.FM.Forward.constImp (Oom.Miss false q1552) _ q1551
   have q1554 := Oom.fuse_pos _ _ _ _ _ _ q697 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q55
   have q1555 := Oom.fuse_pos _ _ _ _ _ _ q693 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1554 q74
   have q1556 := Oom.fuse_pos _ _ _ _ _ _ q688 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1555 q89
   have q1557 := Oom.fuse_pos _ _ _ _ _ _ q684 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1556 q738
   have q1558 := Oom.fuse_right _ _ _ _ _ _ q26 q17 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1559 := Oom.fuse_cancel _ _ _ _ _ _ q1558 q630 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1560 := Oom.fuse_both _ _ _ _ _ _ q1559 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1561 := Oom.fuse_pos _ _ _ _ _ _ q1560 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1557 (Oom.FM.Forward.toHolds _ _ q1543)
   have q1562 := Oom.FM.Forward.constImp (Oom.Miss false q1552) _ q1561
   have q1563 := Oom.FM.Forward.lift3 _ _ _ _ q1493 q1545 q1553 q1562
   have q1564 := Oom.fuse_pos _ _ _ _ _ _ q1488 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1563)
   have q1565 := Oom.fuse_neg _ _ _ _ _ _ q1484 rfl rfl rfl false false q1564
   have q1566 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1479 q1565)
   have q1567 := Oom.fuse_pos _ _ _ _ _ _ q1448 rfl rfl rfl true _ q1476 q1566
   have q1568 := Oom.fuse_neg _ _ _ _ _ _ q1442 rfl rfl rfl false false q1567
   have q1569 := Oom.fuse_right _ _ _ _ _ _ q26 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1570 := Oom.fuse_cancel _ _ _ _ _ _ q1569 (Oom.L f.b) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1571 := Oom.fuse_both _ _ _ _ _ _ q1570 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1572 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1573 := Oom.fuse_pos _ _ _ _ _ _ q1572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q967
   have q1574 := Oom.fuse_pos _ _ _ _ _ _ q1571 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1573 q1473
   let q1575 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1423 (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.negSucc 103) q17 q1454)))
   have q1576 := Oom.FM.Forward.constImp (Oom.Miss false q1575) _ q1574
   have q1577 := Oom.fuse_right _ _ _ _ _ _ q1558 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1578 := Oom.fuse_cancel _ _ _ _ _ _ q1577 q605 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1579 := Oom.fuse_both _ _ _ _ _ _ q1578 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1580 := Oom.fuse_pos _ _ _ _ _ _ q749 rfl rfl rfl false _ q1557 q750
   have q1581 := Oom.fuse_pos _ _ _ _ _ _ q1579 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1580 q1566
   have q1582 := Oom.FM.Forward.constImp (Oom.Miss false q1575) _ q1581
   have q1583 := Oom.FM.Forward.lift3 _ _ _ _ q1437 q1568 q1576 q1582
   have q1584 := Oom.fuse_cancel _ _ _ _ _ _ q1419 q1423 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1585 := Oom.fuse_both _ _ _ _ _ _ q1584 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1586 := Oom.fuse_pos _ _ _ _ _ _ q1585 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1583)
   have q1587 := Oom.fuse_neg _ _ _ _ _ _ q1432 rfl rfl rfl false false q1586
   have q1588 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1426 q1587)
   have q1589 := Oom.fuse_pos _ _ _ _ _ _ q1421 rfl rfl rfl true _ Oom.miss_zero q1588
   have q1590 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
   have q1591 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
   have q1592 := Oom.fuse_right _ _ _ _ _ _ q1591 q12 (Int.negSucc 9999) (Int.ofNat 1) rfl
   have q1593 := Oom.fuse_left _ _ _ _ _ _ q1592 (Oom.L c.r) (Int.negSucc 9999) (Int.negSucc 0) rfl
   have q1594 := Oom.fuse_cancel _ _ _ _ _ _ q1593 q1401 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1595 := Oom.fuse_both _ _ _ _ _ _ q1594 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1598 := fun (q1596 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
     (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1596)
   have q1599 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1600 := Oom.fuse_left _ _ _ _ _ _ q1599 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1601 := Oom.fuse_cancel _ _ _ _ _ _ q1600 (Oom.L c.r) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1602 := Oom.fuse_both _ _ _ _ _ _ q1601 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1603 := Oom.fuse_cancel _ _ _ _ _ _ q26 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1604 := Oom.fuse_cancel _ _ _ _ _ _ q1603 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1605 := Oom.fuse_both _ _ _ _ _ _ q1604 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1606 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R :))
   have q1607 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) (Oom.dot (Int.negSucc 0) q12 Oom.dotZ)) :) q1606
   have q1608 := Oom.fuse_pos _ _ _ _ _ _ q1605 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1607
   have q1609 := Oom.fuse_neg _ _ _ _ _ _ q1602 rfl rfl rfl false false q1608
   have q1610 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1598 q1609)
   have q1611 := Oom.fuse_cancel _ _ _ _ _ _ q1603 (Oom.L c.r) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1612 := Oom.fuse_both _ _ _ _ _ _ q1611 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1613 := Oom.fuse_pos _ _ _ _ _ _ q1612 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1610
   have q1614 := Oom.fuse_neg _ _ _ _ _ _ q1595 rfl rfl rfl false false q1613
   have q1615 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1401 (Oom.dot (Int.negSucc 9999) (Oom.L c.r) Oom.dotZ)))) _ q1590 q1614
   have q1616 := Oom.fuse_pos _ _ _ _ _ _ q1416 rfl rfl rfl true _ q1589 (Oom.FM.Forward.toHolds _ _ q1615)
   have q1617 := Oom.fuse_neg _ _ _ _ _ _ q1410 rfl rfl rfl false false q1616
   have q1618 := Oom.fuse_right _ _ _ _ _ _ q1569 q17 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1619 := Oom.fuse_right _ _ _ _ _ _ q1618 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1620 := Oom.fuse_cancel _ _ _ _ _ _ q1619 q1402 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1621 := Oom.fuse_both _ _ _ _ _ _ q1620 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1622 := Oom.fuse_left _ _ _ _ _ _ q26 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1623 := Oom.fuse_left _ _ _ _ _ _ q1622 q17 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1624 := Oom.fuse_cancel _ _ _ _ _ _ q1623 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1625 := Oom.fuse_both _ _ _ _ _ _ q1624 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1626 := Oom.fuse_left _ _ _ _ _ _ q26 q12 (Int.negSucc 103999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
   have q1627 := Oom.fuse_cancel _ _ _ _ _ _ q1626 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1628 := Oom.fuse_both _ _ _ _ _ _ q1627 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1629 := Oom.fuse_pos _ _ _ _ _ _ q1628 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1556 q967
   have q1630 := Oom.fuse_left _ _ _ _ _ _ q682 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1631 := Oom.fuse_cancel _ _ _ _ _ _ q1630 q17 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1632 := Oom.fuse_both _ _ _ _ _ _ q1631 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1633 := Oom.fuse_pos _ _ _ _ _ _ q1632 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1629 q738
   have q1634 := Oom.fuse_pos _ _ _ _ _ _ q1625 rfl rfl rfl false _ q1633 q750
   have q1635 := Oom.fuse_pos _ _ _ _ _ _ q1621 rfl rfl rfl false _ q1634 q1588
   let q1636 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1384 (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.negSucc 103) q17 (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.negSucc 9999) q12 Oom.dotZ)))))
   have q1637 := Oom.FM.Forward.constImp (Oom.Miss false q1636) _ q1635
   have q1638 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
   have q1639 := Oom.fuse_right _ _ _ _ _ _ q1638 q27 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
   have q1640 := Oom.fuse_cancel _ _ _ _ _ _ q1639 q12 (Int.negSucc 9999) (Int.ofNat 1) rfl
   have q1641 := Oom.fuse_both _ _ _ _ _ _ q1640 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1642 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
   have q1643 := Oom.fuse_right _ _ _ _ _ _ q1642 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
   have q1644 := Oom.fuse_cancel _ _ _ _ _ _ q1643 q27 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
   have q1645 := Oom.fuse_both _ _ _ _ _ _ q1644 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1646 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000001)
   have q1647 := Oom.fuse_cancel _ _ _ _ _ _ q1646 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1648 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000)
   have q1649 := Oom.fuse_both _ _ _ _ _ _ q1647 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1648
   have q1650 := Oom.fuse_pos _ _ _ _ _ _ q1649 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q55
   have q1651 := Oom.fuse_pos _ _ _ _ _ _ q1645 rfl rfl rfl false _ q1650 q74
   have q1652 := Oom.fuse_pos _ _ _ _ _ _ q1641 rfl rfl rfl false _ q1651 q89
   have q1653 := Oom.fuse_right _ _ _ _ _ _ q26 q12 (Int.negSucc 9999) (Int.negSucc 9999) rfl
   have q1654 := Oom.fuse_cancel _ _ _ _ _ _ q1653 q1401 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1655 := Oom.fuse_both _ _ _ _ _ _ q1654 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1656 := Oom.fuse_pos _ _ _ _ _ _ q1655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1652 (Oom.FM.Forward.toHolds _ _ q1615)
   have q1657 := Oom.FM.Forward.constImp (Oom.Miss false q1636) _ q1656
   have q1658 := Oom.FM.Forward.lift3 _ _ _ _ q1406 q1617 q1637 q1657
   have q1659 := Oom.fuse_pos _ _ _ _ _ _ q1399 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1658)
   have q1660 := Oom.fuse_neg _ _ _ _ _ _ q1393 rfl rfl rfl true true q1659
   have q1664 := fun (q1 : Nat.lt q2 q9) => have q1386 := (fun (q1383 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.negSucc 0) q1384 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1384 q23 _ _ rfl) q1383) :); have q1661 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1386 q1660) :);
     have q1662 := (Oom.fuse_pos _ _ _ _ _ _ q1367 rfl rfl rfl false _ q1382 q1661 :); (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q23 (Oom.dot (Int.ofNat 1) q21 Oom.dotZ))))
                                                                                          (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q23 (Oom.dot (Int.ofNat 1) q996 Oom.dotZ)))) _ q10 q991 q1361 q1662 :)
   exact Nat.le_of_not_gt q1664)

set_option maxHeartbeats 4000000 in
theorem balance :
    Twin c (boxGuess f) Score.meter (fun s => 2 ^ s.exp.val * g.coeff f s x) := by
  by_cases h : Function.Bijective x.1.dst
  · obtain ⟨π, m⟩ := g.has_perm f x h
    refine ⟨first g f x π m, ?_⟩
    apply (Side.sigma (freeze g f x π) (n := boost c * boxGuess f)
      (by (set_option backward.isDefEq.respectTransparency false in
           let q2 := g.F
           let q3 := q2.m
           let q4 := q3 + 1
           let q5 := Nat.clog 2 (Nat.card (Fin f.b → Key ((Fin q4 × q2.Site × q2.Site ⊕ Bool × Fin q3 × q2.Site) ⊕ Bool × Fin c.k) (spool f) (book₁ f)))
           let q6 := Focus.hop f * c.r ^ shield 10000
           let q7 := q5 + q6
           let q9 := 2 ^ f.bits
           let q10 := Oom.dot (Int.ofNat 1) (Oom.V q9) Oom.dotZ
           let q11 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU q10
           let q13 := Oom.dot (Int.negSucc 0) (Oom.V q9) Oom.dotZ
           have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000000000000000000000100000000000000001000000000000000000000000000000000000000000)
           have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V q9) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q18 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000000000000000000000100000000000000000999999999999999999999999999999999999999999)
           have q19 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.negSucc 105000000000000000000000000000000100000000000000000999999999999999999999999999999999999999999)
             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q18
           have q23 := fun (q8 : Oom.Miss false q11 → False) (q12 : Oom.Miss true (Oom.dot (Int.negSucc 105000000000000000000000000000000100000000000000000999999999999999999999999999999999999999999) Oom.dotU q13) → False) =>
             have q21 := (fun (q15 : Oom.Holds false q11) => have q20 := (Oom.fuse_pos _ _ _ _ _ _ q19 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q15 :); (q12 q20 :) :);
             (Oom.pivot _ _ (fun (q14 : Oom.Miss false q11) => q8 q14) q21 :)
           let q25 := Oom.V c.M
           let q26 := Oom.dot (Int.ofNat 1) q25 Oom.dotZ
           let q27 := Oom.dot (Int.negSucc 999999999999999999) Oom.dotU q26
           have q32 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
           have q33 := Oom.fuse_left _ _ _ _ _ _ q32 (Oom.V q9) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q25 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
             (@Eq.refl ℤ (Int.ofNat 0))
           have q35 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
           have q36 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999)
             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q35
           have q40 := fun (q24 : Oom.Miss false q27 → False) (q28 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q25 q10)) → False) (q29 : Oom.Miss false q11) => have q38 := (fun
             (q31 : Oom.Holds false q27) => have q37 := (Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl false _ q29 q31 :); (q28 q37 :) :); (Oom.pivot _ _ (fun (q30 : Oom.Miss false q27) => q24 q30) q38 :)
           have q43 := fun (q41 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q25 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q25 _ _ rfl) q41)
           have q44 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
           have q45 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
           have q48 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
           have q49 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q48)
           have q50 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
           have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
           have q53 := Oom.fuse_pos _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q49
           have q54 := Oom.fuse_neg _ _ _ _ _ _ q47 rfl rfl rfl false false q53
           let q56 := Oom.V c.R0
           let q57 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q56 (Oom.dot (Int.negSucc 999999999999999999) q25 Oom.dotZ))
           have q62 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
           have q63 := Oom.fuse_left _ _ _ _ _ _ q62 (Oom.V q9) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q64 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
           have q65 := Oom.fuse_right _ _ _ _ _ _ q63 q25 (Int.negSucc 999999999999999999)
             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q64
           have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q56 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q71 := fun (q55 : Oom.Miss false q57 → False) (q58 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q56 q10)) → False) (q59 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q25 q10))) => have q69 := (fun (q61 : Oom.Holds false q57) =>
             have q68 := (Oom.fuse_pos _ _ _ _ _ _ q67 rfl rfl rfl false _ q59 q61 :); (q58 q68 :) :); (Oom.pivot _ _ (fun (q60 : Oom.Miss false q57) => q55 q60) q69 :)
           have q74 := fun (q72 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q56 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q56 _ _ rfl) q72)
           have q75 := Oom.fuse_right _ _ _ _ _ _ q44 q25 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
           have q76 := Oom.fuse_left _ _ _ _ _ _ q75 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q56 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q79 := Oom.fuse_cancel _ _ _ _ _ _ q50 q25 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
           have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q82 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999) q25 Oom.dotZ)))
             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
           have q83 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q82
           have q84 := Oom.fuse_neg _ _ _ _ _ _ q78 rfl rfl rfl false false q83
           let q86 := Oom.V c.R
           let q87 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q86 (Oom.dot (Int.negSucc 999999999999999999) q56 Oom.dotZ))
           have q92 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
           have q93 := Oom.fuse_left _ _ _ _ _ _ q92 (Oom.V q9) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q94 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
           have q95 := Oom.fuse_right _ _ _ _ _ _ q93 q56 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q94
           have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 q86 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q101 := fun (q85 : Oom.Miss false q87 → False) (q88 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q86 q10)) → False) (q89 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q56 q10))) => have q99 := (fun (q91 : Oom.Holds false q87) =>
             have q98 := (Oom.fuse_pos _ _ _ _ _ _ q97 rfl rfl rfl false _ q89 q91 :); (q88 q98 :) :); (Oom.pivot _ _ (fun (q90 : Oom.Miss false q87) => q85 q90) q99 :)
           have q104 := fun (q102 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q86 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R0)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q86 _ _ rfl) q102)
           have q105 := Oom.fuse_right _ _ _ _ _ _ q44 q56 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
           have q106 := Oom.fuse_left _ _ _ _ _ _ q105 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 q86 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q109 := Oom.fuse_cancel _ _ _ _ _ _ q50 q56 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
           have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q112 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R0)) (Oom.dot (Int.negSucc 999999999999999999) q56 Oom.dotZ)))
             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
           have q113 := Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q112
           have q114 := Oom.fuse_neg _ _ _ _ _ _ q108 rfl rfl rfl false false q113
           let q116 := Oom.V c.dS
           let q117 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q116 (Oom.dot (Int.negSucc 999999999999999999) q86 Oom.dotZ))
           have q122 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
           have q123 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.V q9) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q124 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
           have q125 := Oom.fuse_right _ _ _ _ _ _ q123 q86 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q124
           have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q116 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q131 := fun (q115 : Oom.Miss false q117 → False) (q118 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q116 q10)) → False) (q119 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q86 q10))) => have q129 := (fun (q121 : Oom.Holds false q117) =>
             have q128 := (Oom.fuse_pos _ _ _ _ _ _ q127 rfl rfl rfl false _ q119 q121 :); (q118 q128 :) :); (Oom.pivot _ _ (fun (q120 : Oom.Miss false q117) => q115 q120) q129 :)
           have q134 := fun (q132 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q116 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q116 _ _ rfl) q132)
           have q135 := Oom.fuse_right _ _ _ _ _ _ q44 q86 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
           have q136 := Oom.fuse_left _ _ _ _ _ _ q135 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q116 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q139 := Oom.fuse_cancel _ _ _ _ _ _ q50 q86 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
           have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q142 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R)) (Oom.dot (Int.negSucc 999999999999999999) q86 Oom.dotZ)))
             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
           have q143 := Oom.fuse_pos _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q142
           have q144 := Oom.fuse_neg _ _ _ _ _ _ q138 rfl rfl rfl false false q143
           let q146 := Oom.V c.S
           let q147 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q146 (Oom.dot (Int.negSucc 999999999999999999) q116 Oom.dotZ))
           have q152 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
           have q153 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.V q9) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q154 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
           have q155 := Oom.fuse_right _ _ _ _ _ _ q153 q116 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q154
           have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q146 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q161 := fun (q145 : Oom.Miss false q147 → False) (q148 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q146 q10)) → False)
             (q149 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q116 q10))) => have q159 := (fun
             (q151 : Oom.Holds false q147) => have q158 := (Oom.fuse_pos _ _ _ _ _ _ q157 rfl rfl rfl false _ q149 q151 :); (q148 q158 :) :); (Oom.pivot _ _ (fun (q150 : Oom.Miss false q147) => q145 q150) q159 :)
           have q164 := fun (q162 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q146 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dS)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q146 _ _ rfl) q162)
           have q165 := Oom.fuse_right _ _ _ _ _ _ q44 q116 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
           have q166 := Oom.fuse_left _ _ _ _ _ _ q165 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 q146 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q169 := Oom.fuse_cancel _ _ _ _ _ _ q50 q116 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
           have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q172 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dS)) (Oom.dot (Int.negSucc 999999999999999999) q116 Oom.dotZ)))
             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
           have q173 := Oom.fuse_pos _ _ _ _ _ _ q171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q172
           have q174 := Oom.fuse_neg _ _ _ _ _ _ q168 rfl rfl rfl false false q173
           let q176 := Oom.V c.dp
           let q177 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q176 (Oom.dot (Int.negSucc 999999999999999999) q146 Oom.dotZ))
           have q182 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
           have q183 := Oom.fuse_left _ _ _ _ _ _ q182 (Oom.V q9) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q184 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
           have q185 := Oom.fuse_right _ _ _ _ _ _ q183 q146 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q184
           have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 q176 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q191 := fun (q175 : Oom.Miss false q177 → False) (q178 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q176 q10)) → False) (q179 : Oom.Miss false
             (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q146 q10))) => have q189 := (fun (q181 : Oom.Holds false q177) =>
             have q188 := (Oom.fuse_pos _ _ _ _ _ _ q187 rfl rfl rfl false _ q179 q181 :); (q178 q188 :) :); (Oom.pivot _ _ (fun (q180 : Oom.Miss false q177) => q175 q180) q189 :)
           have q194 := fun (q192 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q176 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q176 _ _ rfl) q192)
           have q195 := Oom.fuse_right _ _ _ _ _ _ q44 q146 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
           have q196 := Oom.fuse_left _ _ _ _ _ _ q195 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 q176 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q199 := Oom.fuse_cancel _ _ _ _ _ _ q50 q146 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
           have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q202 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q146 Oom.dotZ)))
             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
           have q203 := Oom.fuse_pos _ _ _ _ _ _ q201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q202
           have q204 := Oom.fuse_neg _ _ _ _ _ _ q198 rfl rfl rfl false false q203
           let q206 := Oom.V c.s
           let q207 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q206 (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q176 Oom.dotZ))
           have q212 := Oom.fuse_left _ _ _ _ _ _ q50 (Oom.V q9) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q213 := Oom.fuse_right _ _ _ _ _ _ q212 q176 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
           have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 q206 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q219 := fun (q205 : Oom.Miss false q207 → False) (q208 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q206 q10)) → False) (q209 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
             (Int.negSucc 999999999999999999999999999999999999999999999999999999) q176 q10))) => have q217 := (fun (q211 : Oom.Holds false q207) => have q216 := (Oom.fuse_pos _ _ _ _ _ _ q215 rfl rfl rfl false _ q209 q211 :);
             (q208 q216 :) :); (Oom.pivot _ _ (fun (q210 : Oom.Miss false q207) => q205 q210) q217 :)
           let q221 := Oom.V (shield 1000000000000000000 * c.dT)
           have q223 := fun (q220 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q206 (Oom.dot (Int.negSucc 0) q221 Oom.dotZ)))) => Oom.Laws.V_le _ _ (s_lower c) (@Oom.Order.restore _ _ _ _
             (@Oom.Order.step _ _ q221 q206 _ _ rfl) q220)
           have q224 := Oom.fuse_right _ _ _ _ _ _ q44 q176 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
           have q225 := Oom.fuse_left _ _ _ _ _ _ q224 q221 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q206 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q228 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
           have q229 := Oom.fuse_right _ _ _ _ _ _ q228 q176 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
           have q230 := Oom.fuse_left _ _ _ _ _ _ q229 (Oom.V c.dT) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
           have q231 := Oom.fuse_cancel _ _ _ _ _ _ q230 q221 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           let q234 := Oom.V (shield 1000000000000000000 * c.dJ)
           have q236 := fun (q233 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dT) (Oom.dot (Int.negSucc 0) q234 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
             (@Oom.Order.step _ _ q234 _ _ _ rfl) q233)
           have q237 := Oom.fuse_right _ _ _ _ _ _ q44 q176 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
           have q238 := Oom.fuse_left _ _ _ _ _ _ q237 q234 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 (Oom.V c.dT) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q241 := Oom.fuse_right _ _ _ _ _ _ q228 q176 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
           have q242 := Oom.fuse_left _ _ _ _ _ _ q241 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
           have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 q234 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q247 := fun (q245 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q245)
           have q248 := Oom.fuse_right _ _ _ _ _ _ q44 q176 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
           have q249 := Oom.fuse_left _ _ _ _ _ _ q248 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q252 := Oom.fuse_cancel _ _ _ _ _ _ q50 q176 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
           have q253 := Oom.fuse_cancel _ _ _ _ _ _ q252 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q255 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q176 Oom.dotZ)))
             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
           have q256 := Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q255
           have q257 := Oom.fuse_neg _ _ _ _ _ _ q251 rfl rfl rfl false false q256
           have q258 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q247 q257)
           have q259 := Oom.fuse_cancel _ _ _ _ _ _ q252 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q261 := Oom.fuse_pos _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q258
           have q262 := Oom.fuse_neg _ _ _ _ _ _ q244 rfl rfl rfl false false q261
           have q263 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q234 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q262
           have q264 := Oom.fuse_cancel _ _ _ _ _ _ q50 q176 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
           have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q234 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q267 := Oom.fuse_pos _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q263)
           have q268 := Oom.fuse_neg _ _ _ _ _ _ q240 rfl rfl rfl false false q267
           have q269 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q236 q268)
           have q270 := Oom.fuse_cancel _ _ _ _ _ _ q264 (Oom.V c.dT) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q272 := Oom.fuse_pos _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q269
           have q273 := Oom.fuse_neg _ _ _ _ _ _ q232 rfl rfl rfl false false q272
           have q274 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q221 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dT) Oom.dotZ)))) _
             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q273
           have q275 := Oom.fuse_cancel _ _ _ _ _ _ q50 q176 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
           have q276 := Oom.fuse_cancel _ _ _ _ _ _ q275 q221 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q278 := Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q274)
           have q279 := Oom.fuse_neg _ _ _ _ _ _ q227 rfl rfl rfl false false q278
           let q281 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V f.d) (Oom.dot (Int.negSucc 0) q206 Oom.dotZ))
           have q286 := Oom.fuse_right _ _ _ _ _ _ q212 q206 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q287 := Oom.fuse_cancel _ _ _ _ _ _ q286 (Oom.V f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q292 := fun (q280 : Oom.Miss false q281 → False) (q282 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.d) q10)) → False) (q283 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
             (Int.negSucc 0) q206 q10))) => have q290 := (fun (q285 : Oom.Holds false q281) => have q289 := (Oom.fuse_pos _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q283 q285 :);
             (q282 q289 :) :); (Oom.pivot _ _ (fun (q284 : Oom.Miss false q281) => q280 q284) q290 :)
           have q295 := fun (q293 : Oom.Miss false q281) => Oom.Laws.V_le _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q206 _ _ _ rfl) q293)
           have q296 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (@Focus.binary c f))
           have q297 := Oom.combine _ _ _ q219 (Oom.FM.Forward.lift1 _ _ q223 q279) (Oom.combine _ _ _ q292 q295 q296)
           have q298 := Oom.combine _ _ _ q191 (Oom.FM.Forward.lift1 _ _ q194 q204) q297
           have q299 := Oom.combine _ _ _ q161 (Oom.FM.Forward.lift1 _ _ q164 q174) q298
           have q300 := Oom.combine _ _ _ q131 (Oom.FM.Forward.lift1 _ _ q134 q144) q299
           have q301 := Oom.combine _ _ _ q101 (Oom.FM.Forward.lift1 _ _ q104 q114) q300
           have q302 := Oom.combine _ _ _ q71 (Oom.FM.Forward.lift1 _ _ q74 q84) q301
           have q303 := Oom.combine _ _ _ q40 (Oom.FM.Forward.lift1 _ _ q43 q54) q302
           have q309 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 90000000000000001000000000000000000000000) (Int.ofNat 90000000000000000999999999999999999999999999999999999999999)
           have q310 := Oom.fuse_cancel _ _ _ _ _ _ q309 q25 (Int.negSucc 90000000000000000999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q311 := @Eq.refl ℤ (Int.negSucc 90000000000000000999999999999999999999999999999999999999998)
           have q312 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q311
           have q314 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000000000000000000000100000000000000001000000000000000000000000) (Int.ofNat 1)
           have q315 := Oom.fuse_left _ _ _ _ _ _ q314 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 q25 (Int.negSucc 105000000000000000000000000000000100000000000000000999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q317 := @Eq.refl ℤ (Int.negSucc 105000000000000000000000000000000100000000000000000999999999999999999999999999999999999999999)
           have q318 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000000000000000000000100000000000000000999999999999999999999999999999999999999999) q317
           have q320 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21000000000000000000000000000000020000000000000000200000000000000000000000)
             (Int.ofNat 21000000000000000000000000000000020000000000000000199999999999999999999999999999999999999999)
           have q321 := Oom.fuse_cancel _ _ _ _ _ _ q320 q25 (Int.negSucc 21000000000000000000000000000000020000000000000000199999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q322 := @Eq.refl ℤ (Int.negSucc 21000000000000000000000000000000020000000000000000199999999999999999999999999999999999999998)
           have q323 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q322
           have q325 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 34999999999999999999666666666666700000000000000000333333333333333333333333)
             (Int.ofNat 34999999999999999999666666666666700000000000000000333333333333333333333332999999999999999993)
           have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 q25 (Int.negSucc 34999999999999999999666666666666700000000000000000333333333333333333333332) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q327 := @Eq.refl ℤ (Int.negSucc 34999999999999999999666666666666700000000000000000333333333333333333333332999999999999999992)
           have q328 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.ofNat 7) (Int.negSucc 999999999999999999) (Int.negSucc 0) q327
           have q330 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000000000000000000000100000000000000000999997000000000000000000)
             (Int.ofNat 105000000000000000000000000000000100000000000000000999996999999999999999999999999999999999993)
           have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q25 (Int.negSucc 105000000000000000000000000000000100000000000000000999996999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q332 := @Eq.refl ℤ (Int.negSucc 105000000000000000000000000000000100000000000000000999996999999999999999999999999999999999992)
           have q333 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 7) (Int.negSucc 999999999999999999) (Int.negSucc 0) q332
           have q335 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999000000000000100000000000000000999996999999999999999999)
             (Int.ofNat 104999999999999999999000000000000100000000000000000999996999999999999999998999999999999999977)
           have q336 := Oom.fuse_cancel _ _ _ _ _ _ q335 q25 (Int.negSucc 104999999999999999999000000000000100000000000000000999996999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q337 := @Eq.refl ℤ (Int.negSucc 104999999999999999999000000000000100000000000000000999996999999999999999998999999999999999976)
           have q338 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.ofNat 23) (Int.negSucc 999999999999999999) (Int.negSucc 0) q337
           have q340 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6562500000000000000000000000000006249937500000000062500000000000000000000) (Int.ofNat 6562500000000000000000000000000006249937500000000062499999999999999999999999999999999999999)
           have q341 := Oom.fuse_cancel _ _ _ _ _ _ q340 q25 (Int.negSucc 6562500000000000000000000000000006249937500000000062499999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q342 := @Eq.refl ℤ (Int.negSucc 6562500000000000000000000000000006249937500000000062499999999999999999999999999999999999998)
           have q343 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q342
           have q345 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 52500000000000000000000000000000050000000000000000499998000000000000000000)
             (Int.ofNat 52500000000000000000000000000000050000000000000000499997999999999999999999999999999999999991)
           have q346 := Oom.fuse_cancel _ _ _ _ _ _ q345 q25 (Int.negSucc 52500000000000000000000000000000050000000000000000499997999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q347 := @Eq.refl ℤ (Int.negSucc 52500000000000000000000000000000050000000000000000499997999999999999999999999999999999999990)
           have q348 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.ofNat 9) (Int.negSucc 999999999999999999) (Int.negSucc 0) q347
           have q352 := fun (q304 : Oom.Miss false q27 → False) (q305 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 90000000000000000999999999999999999999999) q25 Oom.dotZ)) → Oom.Miss true (Oom.dot
             (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 105000000000000000000000000000000100000000000000000999999999999999999999999) q25 q13)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.negSucc 21000000000000000000000000000000020000000000000000199999999999999999999999) q25 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
             (Int.negSucc 34999999999999999999666666666666700000000000000000333333333333333333333332) q25 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
             (Int.negSucc 105000000000000000000000000000000100000000000000000999996999999999999999999) q25 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot
             (Int.negSucc 104999999999999999999000000000000100000000000000000999996999999999999999998) q25 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.negSucc 6562500000000000000000000000000006249937500000000062499999999999999999999) q25 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
             (Int.negSucc 52500000000000000000000000000000050000000000000000499997999999999999999999) q25 Oom.dotZ)) → False) (q306 : Oom.Miss true (Oom.dot
             (Int.negSucc 105000000000000000000000000000000100000000000000000999999999999999999999999999999999999999999) Oom.dotU q13)) => have q350 := (fun (q308 : Oom.Holds false q27) => have q313 := (Oom.fuse_pos _ _ _ _ _ _ q312
             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q308 :); have q319 := (Oom.fuse_pos _ _ _ _ _ _ q318 rfl rfl rfl true _ q306 q308 :);
             have q324 := (Oom.fuse_pos _ _ _ _ _ _ q323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q308 :); have q329 := (Oom.fuse_pos _ _ _ _ _ _ q328 (@Eq.refl Bool true)
             (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q308 :); have q334 := (Oom.fuse_pos _ _ _ _ _ _ q333 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _
             (Oom.miss_neg true (Int.negSucc 0) rfl) q308 :); have q339 := (Oom.fuse_pos _ _ _ _ _ _ q338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q308 :);
             have q344 := (Oom.fuse_pos _ _ _ _ _ _ q343 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q308 :); have q349 := (Oom.fuse_pos _ _ _ _ _ _ q348 (@Eq.refl Bool true)
             (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q308 :); (q305 q313 q319 q324 q329 q334 q339 q344 q349 :) :); (Oom.pivot _ _ (fun (q307 : Oom.Miss false q27) => q304 q307) q350 :)
           have q365 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 90000000000000001000000) (Int.ofNat 1)
           have q366 := Oom.fuse_right _ _ _ _ _ _ q365 q25 (Int.negSucc 999999999999999999) (Int.negSucc 90000000000000000999999999999999999999999) rfl
           have q367 := Oom.fuse_cancel _ _ _ _ _ _ q366 q56 (Int.negSucc 90000000000000000999999) (Int.ofNat 1) rfl
           have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q370 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000000000000000000000100000000000000001000000) (Int.ofNat 1)
           have q371 := Oom.fuse_left _ _ _ _ _ _ q370 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q372 := @Eq.refl ℤ (Int.negSucc 105000000000000000000000000000000100000000000000000999999999999999999999999)
           have q373 := Oom.fuse_right _ _ _ _ _ _ q371 q25 (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000000000000000000000100000000000000000999999999999999999999999) q372
           have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 q56 (Int.negSucc 105000000000000000000000000000000100000000000000000999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q377 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21000000000000000000000000000000020000000000000000200000) (Int.ofNat 1)
           have q378 := @Eq.refl ℤ (Int.negSucc 21000000000000000000000000000000020000000000000000199999999999999999999999)
           have q379 := Oom.fuse_right _ _ _ _ _ _ q377 q25 (Int.negSucc 999999999999999999) (Int.negSucc 21000000000000000000000000000000020000000000000000199999999999999999999999) q378
           have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q56 (Int.negSucc 21000000000000000000000000000000020000000000000000199999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q383 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999000000000000100000000000000001000000) (Int.ofNat 3)
           have q384 := @Eq.refl ℤ (Int.negSucc 104999999999999999999000000000000100000000000000000999999999999999999999998)
           have q385 := Oom.fuse_both _ _ _ _ _ _ q383 q25 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 34999999999999999999666666666666700000000000000000333333333333333333333332) q384
           have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q56 (Int.negSucc 104999999999999999999000000000000100000000000000000999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.ofNat 21) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 21))
           have q389 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000000000000000000000100000000000000000999997) (Int.ofNat 1)
           have q390 := @Eq.refl ℤ (Int.negSucc 105000000000000000000000000000000100000000000000000999996999999999999999999)
           have q391 := Oom.fuse_right _ _ _ _ _ _ q389 q25 (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000000000000000000000100000000000000000999996999999999999999999) q390
           have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 q56 (Int.negSucc 105000000000000000000000000000000100000000000000000999996) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
           have q395 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999000000000000100000000000000000999997) (Int.ofNat 1)
           have q396 := @Eq.refl ℤ (Int.negSucc 104999999999999999999000000000000100000000000000000999996999999999999999998)
           have q397 := Oom.fuse_both _ _ _ _ _ _ q395 q25 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999000000000000100000000000000000999996999999999999999998) q396
           have q398 := Oom.fuse_cancel _ _ _ _ _ _ q397 q56 (Int.negSucc 104999999999999999999000000000000100000000000000000999996) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) (@Eq.refl ℤ (Int.ofNat 23))
           have q401 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6562500000000000000000000000000006249937500000000062500) (Int.ofNat 1)
           have q402 := @Eq.refl ℤ (Int.negSucc 6562500000000000000000000000000006249937500000000062499999999999999999999)
           have q403 := Oom.fuse_right _ _ _ _ _ _ q401 q25 (Int.negSucc 999999999999999999) (Int.negSucc 6562500000000000000000000000000006249937500000000062499999999999999999999) q402
           have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 q56 (Int.negSucc 6562500000000000000000000000000006249937500000000062499) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q407 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 52500000000000000000000000000000050000000000000000499998) (Int.ofNat 1)
           have q408 := @Eq.refl ℤ (Int.negSucc 52500000000000000000000000000000050000000000000000499997999999999999999999)
           have q409 := Oom.fuse_right _ _ _ _ _ _ q407 q25 (Int.negSucc 999999999999999999) (Int.negSucc 52500000000000000000000000000000050000000000000000499997999999999999999999) q408
           have q410 := Oom.fuse_cancel _ _ _ _ _ _ q409 q56 (Int.negSucc 52500000000000000000000000000000050000000000000000499997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
           have q415 := fun (q353 : Oom.Miss false q57 → False) (q354 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 90000000000000000999999) q56 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
             (Int.negSucc 105000000000000000000000000000000100000000000000000999999) q56 q13)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.negSucc 21000000000000000000000000000000020000000000000000199999) q56 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot
             (Int.negSucc 104999999999999999999000000000000100000000000000000999999) q56 q26)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
             (Int.negSucc 105000000000000000000000000000000100000000000000000999996) q56 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot
             (Int.negSucc 104999999999999999999000000000000100000000000000000999996) q56 q26)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.negSucc 6562500000000000000000000000000006249937500000000062499) q56 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
             (Int.negSucc 52500000000000000000000000000000050000000000000000499997) q56 Oom.dotZ)) → False) (q355 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.negSucc 90000000000000000999999999999999999999999) q25 Oom.dotZ))) (q356 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
             (Int.negSucc 105000000000000000000000000000000100000000000000000999999999999999999999999) q25 q13))) (q357 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.negSucc 21000000000000000000000000000000020000000000000000199999999999999999999999) q25 Oom.dotZ))) (q358 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
             (Int.negSucc 34999999999999999999666666666666700000000000000000333333333333333333333332) q25 Oom.dotZ))) (q359 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
             (Int.negSucc 105000000000000000000000000000000100000000000000000999996999999999999999999) q25 Oom.dotZ))) (q360 : Oom.Miss true (Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot
             (Int.negSucc 104999999999999999999000000000000100000000000000000999996999999999999999998) q25 Oom.dotZ))) (q361 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.negSucc 6562500000000000000000000000000006249937500000000062499999999999999999999) q25 Oom.dotZ))) (q362 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
             (Int.negSucc 52500000000000000000000000000000050000000000000000499997999999999999999999) q25 Oom.dotZ))) => have q413 := (fun (q364 : Oom.Holds false q57) =>
             have q369 := (Oom.fuse_pos _ _ _ _ _ _ q368 rfl rfl rfl true _ q355 q364 :); have q376 := (Oom.fuse_pos _ _ _ _ _ _ q375 rfl rfl rfl true _ q356 q364 :);
             have q382 := (Oom.fuse_pos _ _ _ _ _ _ q381 rfl rfl rfl true _ q357 q364 :); have q388 := (Oom.fuse_pos _ _ _ _ _ _ q387 rfl rfl rfl true _ q358 q364 :);
             have q394 := (Oom.fuse_pos _ _ _ _ _ _ q393 rfl rfl rfl true _ q359 q364 :); have q400 := (Oom.fuse_pos _ _ _ _ _ _ q399 rfl rfl rfl true _ q360 q364 :);
             have q406 := (Oom.fuse_pos _ _ _ _ _ _ q405 rfl rfl rfl true _ q361 q364 :); have q412 := (Oom.fuse_pos _ _ _ _ _ _ q411 rfl rfl rfl true _ q362 q364 :); (q354 q369 q376 q382 q388 q394 q400 q406 q412 :) :);
             (Oom.pivot _ _ (fun (q363 : Oom.Miss false q57) => q353 q363) q413 :)
           let q418 := Oom.dot (Int.negSucc 999999) q56 Oom.dotZ
           let q419 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 89999) q86 q418)
           let q420 := Oom.dot (Int.negSucc 999999) q56 q13
           let q421 := Oom.dot (Int.negSucc 999999) q56 q26
           let q422 := Oom.dot (Int.negSucc 999996) q56 q26
           have q433 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 90000) (Int.ofNat 1)
           have q434 := Oom.fuse_both _ _ _ _ _ _ q433 q56 (Int.negSucc 999999) (Int.negSucc 999999999999999999) (Int.negSucc 90000000000000000999999) rfl
           have q435 := Oom.fuse_cancel _ _ _ _ _ _ q434 q86 (Int.negSucc 89999) (Int.ofNat 1) rfl
           have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q438 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000000000000000000000100000) (Int.ofNat 1)
           have q439 := Oom.fuse_left _ _ _ _ _ _ q438 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q440 := Oom.fuse_both _ _ _ _ _ _ q439 q56 (Int.negSucc 999999) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000000000000000000000100000000000000000999999) rfl
           have q441 := Oom.fuse_cancel _ _ _ _ _ _ q440 q86 (Int.negSucc 105000000000000000000000000000000099999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q444 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21000000000000000000000000000000020000) (Int.ofNat 1)
           have q445 := Oom.fuse_both _ _ _ _ _ _ q444 q56 (Int.negSucc 199999) (Int.negSucc 999999999999999999) (Int.negSucc 21000000000000000000000000000000020000000000000000199999) rfl
           have q446 := Oom.fuse_cancel _ _ _ _ _ _ q445 q86 (Int.negSucc 21000000000000000000000000000000019999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q449 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999000000000000100000) (Int.ofNat 1)
           have q450 := Oom.fuse_left _ _ _ _ _ _ q449 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q451 := Oom.fuse_both _ _ _ _ _ _ q450 q56 (Int.negSucc 999999) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999000000000000100000000000000000999999) rfl
           have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q86 (Int.negSucc 104999999999999999999000000000000099999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.ofNat 21) (Int.ofNat 0) (Int.ofNat 21) rfl
           have q455 := Oom.fuse_both _ _ _ _ _ _ q438 q56 (Int.negSucc 999996) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000000000000000000000100000000000000000999996) rfl
           have q456 := Oom.fuse_cancel _ _ _ _ _ _ q455 q86 (Int.negSucc 105000000000000000000000000000000099999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q457 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
           have q459 := Oom.fuse_both _ _ _ _ _ _ q450 q56 (Int.negSucc 999996) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999000000000000100000000000000000999996) rfl
           have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q86 (Int.negSucc 104999999999999999999000000000000099999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) (@Eq.refl ℤ (Int.ofNat 23))
           have q463 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000000000000000000000099999) (Int.ofNat 16)
           have q464 := Oom.fuse_both _ _ _ _ _ _ q463 q56 (Int.negSucc 999999) (Int.negSucc 999999999999999999) (Int.negSucc 6562500000000000000000000000000006249937500000000062499) rfl
           have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q86 (Int.negSucc 105000000000000000000000000000000099998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 16))
           have q468 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 52500000000000000000000000000000050000) (Int.ofNat 1)
           have q469 := Oom.fuse_both _ _ _ _ _ _ q468 q56 (Int.negSucc 499997) (Int.negSucc 999999999999999999) (Int.negSucc 52500000000000000000000000000000050000000000000000499997) rfl
           have q470 := Oom.fuse_cancel _ _ _ _ _ _ q469 q86 (Int.negSucc 52500000000000000000000000000000049999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
           have q475 := fun (q416 : Oom.Miss false q87 → False) (q417 : Oom.Miss true q419 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 105000000000000000000000000000000099999) q86 q420)) → Oom.Miss true (Oom.dot
             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 21000000000000000000000000000000019999) q86 (Oom.dot (Int.negSucc 199999) q56 Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot
             (Int.negSucc 104999999999999999999000000000000099999) q86 q421)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 105000000000000000000000000000000099999) q86 (Oom.dot
             (Int.negSucc 999996) q56 Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999000000000000099999) q86 q422)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
             (Int.negSucc 105000000000000000000000000000000099998) q86 q418)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 52500000000000000000000000000000049999) q86 (Oom.dot
             (Int.negSucc 499997) q56 Oom.dotZ))) → False) (q423 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 90000000000000000999999) q56 Oom.dotZ))) (q424 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
             (Int.negSucc 105000000000000000000000000000000100000000000000000999999) q56 q13))) (q425 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.negSucc 21000000000000000000000000000000020000000000000000199999) q56 Oom.dotZ))) (q426 : Oom.Miss true (Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot
             (Int.negSucc 104999999999999999999000000000000100000000000000000999999) q56 q26))) (q427 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
             (Int.negSucc 105000000000000000000000000000000100000000000000000999996) q56 Oom.dotZ))) (q428 : Oom.Miss true (Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot
             (Int.negSucc 104999999999999999999000000000000100000000000000000999996) q56 q26))) (q429 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.negSucc 6562500000000000000000000000000006249937500000000062499) q56 Oom.dotZ))) (q430 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
             (Int.negSucc 52500000000000000000000000000000050000000000000000499997) q56 Oom.dotZ))) => have q473 := (fun (q432 : Oom.Holds false q87) => have q437 := (Oom.fuse_pos _ _ _ _ _ _ q436 rfl rfl rfl true _ q423 q432 :);
             have q443 := (Oom.fuse_pos _ _ _ _ _ _ q442 rfl rfl rfl true _ q424 q432 :); have q448 := (Oom.fuse_pos _ _ _ _ _ _ q447 rfl rfl rfl true _ q425 q432 :);
             have q454 := (Oom.fuse_pos _ _ _ _ _ _ q453 rfl rfl rfl true _ q426 q432 :); have q458 := (Oom.fuse_pos _ _ _ _ _ _ q457 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q427 q432 :);
             have q462 := (Oom.fuse_pos _ _ _ _ _ _ q461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q428 q432 :); have q467 := (Oom.fuse_pos _ _ _ _ _ _ q466 rfl rfl rfl true _ q429 q432 :);
             have q472 := (Oom.fuse_pos _ _ _ _ _ _ q471 rfl rfl rfl true _ q430 q432 :); (q417 q437 q443 q448 q454 q458 q462 q467 q472 :) :); (Oom.pivot _ _ (fun (q431 : Oom.Miss false q87) => q416 q431) q473 :)
           let q478 := Oom.dot (Int.negSucc 99999) q86 q420
           let q479 := Oom.dot (Int.negSucc 19999) q86 (Oom.dot (Int.negSucc 199999) q56 Oom.dotZ)
           let q480 := Oom.dot (Int.negSucc 99999) q86 q421
           let q481 := Oom.dot (Int.negSucc 99999) q86 (Oom.dot (Int.negSucc 999996) q56 Oom.dotZ)
           let q482 := Oom.dot (Int.negSucc 99999) q86 q422
           let q483 := Oom.dot (Int.negSucc 99998) q86 q418
           have q494 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000000000) (Int.ofNat 1)
           have q495 := Oom.fuse_left _ _ _ _ _ _ q494 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q496 := Oom.fuse_left _ _ _ _ _ _ q495 q56 (Int.negSucc 999999) (Int.negSucc 999999) rfl
           have q497 := Oom.fuse_both _ _ _ _ _ _ q496 q86 (Int.negSucc 99999) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000000000000000000000099999) rfl
           have q498 := Oom.fuse_cancel _ _ _ _ _ _ q497 q116 (Int.negSucc 104999999999999999999) (Int.ofNat 1) rfl
           have q499 := Oom.fuse_both _ _ _ _ _ _ q498 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q501 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21000000000000000000) (Int.ofNat 1)
           have q502 := Oom.fuse_left _ _ _ _ _ _ q501 q56 (Int.negSucc 199999) (Int.negSucc 199999) rfl
           have q503 := Oom.fuse_both _ _ _ _ _ _ q502 q86 (Int.negSucc 19999) (Int.negSucc 999999999999999999) (Int.negSucc 21000000000000000000000000000000019999) rfl
           have q504 := Oom.fuse_cancel _ _ _ _ _ _ q503 q116 (Int.negSucc 20999999999999999999) (Int.ofNat 1) rfl
           have q505 := Oom.fuse_both _ _ _ _ _ _ q504 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
           have q507 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999) (Int.ofNat 1)
           have q508 := Oom.fuse_left _ _ _ _ _ _ q507 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q509 := Oom.fuse_left _ _ _ _ _ _ q508 q56 (Int.negSucc 999999) (Int.negSucc 999999) rfl
           have q510 := Oom.fuse_both _ _ _ _ _ _ q509 q86 (Int.negSucc 99999) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999000000000000099999) rfl
           have q511 := Oom.fuse_cancel _ _ _ _ _ _ q510 q116 (Int.negSucc 104999999999999999998) (Int.ofNat 1) rfl
           have q512 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.ofNat 21) (Int.ofNat 0) (Int.ofNat 21) rfl
           have q514 := Oom.fuse_left _ _ _ _ _ _ q494 q56 (Int.negSucc 999996) (Int.negSucc 999996) rfl
           have q515 := Oom.fuse_both _ _ _ _ _ _ q514 q86 (Int.negSucc 99999) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000000000000000000000099999) rfl
           have q516 := Oom.fuse_cancel _ _ _ _ _ _ q515 q116 (Int.negSucc 104999999999999999999) (Int.ofNat 1) rfl
           have q517 := Oom.fuse_both _ _ _ _ _ _ q516 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
           have q519 := Oom.fuse_left _ _ _ _ _ _ q508 q56 (Int.negSucc 999996) (Int.negSucc 999996) rfl
           have q520 := Oom.fuse_both _ _ _ _ _ _ q519 q86 (Int.negSucc 99999) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999000000000000099999) rfl
           have q521 := Oom.fuse_cancel _ _ _ _ _ _ q520 q116 (Int.negSucc 104999999999999999998) (Int.ofNat 1) rfl
           have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) (@Eq.refl ℤ (Int.ofNat 23))
           have q524 := Oom.fuse_left _ _ _ _ _ _ q494 q56 (Int.negSucc 999999) (Int.negSucc 999999) rfl
           have q525 := Oom.fuse_both _ _ _ _ _ _ q524 q86 (Int.negSucc 99998) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000000000000000000000099998) rfl
           have q526 := Oom.fuse_cancel _ _ _ _ _ _ q525 q116 (Int.negSucc 104999999999999999999) (Int.ofNat 1) rfl
           have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
           have q529 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 52500000000000000000) (Int.ofNat 1)
           have q530 := Oom.fuse_left _ _ _ _ _ _ q529 q56 (Int.negSucc 499997) (Int.negSucc 499997) rfl
           have q531 := Oom.fuse_both _ _ _ _ _ _ q530 q86 (Int.negSucc 49999) (Int.negSucc 999999999999999999) (Int.negSucc 52500000000000000000000000000000049999) rfl
           have q532 := Oom.fuse_cancel _ _ _ _ _ _ q531 q116 (Int.negSucc 52499999999999999999) (Int.ofNat 1) rfl
           have q533 := Oom.fuse_both _ _ _ _ _ _ q532 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
           have q537 := fun (q476 : Oom.Miss false q117 → False) (q477 : Oom.Miss true q419 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999) q116 q478)) → Oom.Miss true (Oom.dot
             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 20999999999999999999) q116 q479)) → Oom.Miss true (Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999998) q116 q480)) → Oom.Miss true (Oom.dot
             (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999) q116 q481)) → Oom.Miss true (Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999998) q116 q482)) → Oom.Miss true (Oom.dot
             (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999) q116 q483)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 52499999999999999999) q116 (Oom.dot (Int.negSucc 49999) q86 (Oom.dot
             (Int.negSucc 499997) q56 Oom.dotZ)))) → False) (q484 : Oom.Miss true q419) (q485 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 105000000000000000000000000000000099999) q86 q420))) (q486 : Oom.Miss true
             (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 21000000000000000000000000000000019999) q86 (Oom.dot (Int.negSucc 199999) q56 Oom.dotZ)))) (q487 : Oom.Miss true (Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot
             (Int.negSucc 104999999999999999999000000000000099999) q86 q421))) (q488 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 105000000000000000000000000000000099999) q86 (Oom.dot
             (Int.negSucc 999996) q56 Oom.dotZ)))) (q489 : Oom.Miss true (Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999000000000000099999) q86 q422))) (q490 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU
             (Oom.dot (Int.negSucc 105000000000000000000000000000000099998) q86 q418))) (q491 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 52500000000000000000000000000000049999) q86 (Oom.dot
             (Int.negSucc 499997) q56 Oom.dotZ)))) => have q535 := (fun (q493 : Oom.Holds false q117) => have q500 := (Oom.fuse_pos _ _ _ _ _ _ q499 rfl rfl rfl true _ q485 q493 :);
             have q506 := (Oom.fuse_pos _ _ _ _ _ _ q505 rfl rfl rfl true _ q486 q493 :); have q513 := (Oom.fuse_pos _ _ _ _ _ _ q512 rfl rfl rfl true _ q487 q493 :);
             have q518 := (Oom.fuse_pos _ _ _ _ _ _ q517 rfl rfl rfl true _ q488 q493 :); have q523 := (Oom.fuse_pos _ _ _ _ _ _ q522 rfl rfl rfl true _ q489 q493 :);
             have q528 := (Oom.fuse_pos _ _ _ _ _ _ q527 rfl rfl rfl true _ q490 q493 :); have q534 := (Oom.fuse_pos _ _ _ _ _ _ q533 rfl rfl rfl true _ q491 q493 :); (q477 q484 q500 q506 q513 q518 q523 q528 q534 :) :);
             (Oom.pivot _ _ (fun (q492 : Oom.Miss false q117) => q476 q492) q535 :)
           let q540 := Oom.dot (Int.ofNat 1) q116 q480
           let q541 := Oom.dot (Int.ofNat 1) q116 q482
           let q542 := Oom.dot (Int.negSucc 99999) q86 (Oom.dot (Int.negSucc 999995) q56 Oom.dotZ)
           have q553 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105) (Int.ofNat 1)
           have q554 := Oom.fuse_left _ _ _ _ _ _ q553 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q555 := Oom.fuse_left _ _ _ _ _ _ q554 q56 (Int.negSucc 999999) (Int.negSucc 999999) rfl
           have q556 := Oom.fuse_left _ _ _ _ _ _ q555 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q557 := Oom.fuse_right _ _ _ _ _ _ q556 q116 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999) rfl
           have q558 := Oom.fuse_cancel _ _ _ _ _ _ q557 q146 (Int.negSucc 104) (Int.ofNat 1) rfl
           have q559 := Oom.fuse_both _ _ _ _ _ _ q558 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q561 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21) (Int.ofNat 1)
           have q562 := Oom.fuse_left _ _ _ _ _ _ q561 q56 (Int.negSucc 199999) (Int.negSucc 199999) rfl
           have q563 := Oom.fuse_left _ _ _ _ _ _ q562 q86 (Int.negSucc 19999) (Int.negSucc 19999) rfl
           have q564 := Oom.fuse_right _ _ _ _ _ _ q563 q116 (Int.negSucc 999999999999999999) (Int.negSucc 20999999999999999999) rfl
           have q565 := Oom.fuse_cancel _ _ _ _ _ _ q564 q146 (Int.negSucc 20) (Int.ofNat 1) rfl
           have q566 := Oom.fuse_both _ _ _ _ _ _ q565 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
           have q568 := Oom.fuse_left _ _ _ _ _ _ q553 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q569 := Oom.fuse_left _ _ _ _ _ _ q568 q56 (Int.negSucc 999999) (Int.negSucc 999999) rfl
           have q570 := Oom.fuse_left _ _ _ _ _ _ q569 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q571 := Oom.fuse_both _ _ _ _ _ _ q570 q116 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999998) rfl
           have q572 := Oom.fuse_cancel _ _ _ _ _ _ q571 q146 (Int.negSucc 104) (Int.ofNat 1) rfl
           have q573 := Oom.fuse_both _ _ _ _ _ _ q572 Oom.dotU (Int.ofNat 21) (Int.ofNat 0) (Int.ofNat 21) rfl
           have q575 := Oom.fuse_left _ _ _ _ _ _ q553 q56 (Int.negSucc 999996) (Int.negSucc 999996) rfl
           have q576 := Oom.fuse_left _ _ _ _ _ _ q575 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q577 := Oom.fuse_right _ _ _ _ _ _ q576 q116 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999) rfl
           have q578 := Oom.fuse_cancel _ _ _ _ _ _ q577 q146 (Int.negSucc 104) (Int.ofNat 1) rfl
           have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
           have q581 := Oom.fuse_left _ _ _ _ _ _ q568 q56 (Int.negSucc 999996) (Int.negSucc 999996) rfl
           have q582 := Oom.fuse_left _ _ _ _ _ _ q581 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q583 := Oom.fuse_both _ _ _ _ _ _ q582 q116 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999998) rfl
           have q584 := Oom.fuse_cancel _ _ _ _ _ _ q583 q146 (Int.negSucc 104) (Int.ofNat 1) rfl
           have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) rfl
           have q587 := Oom.fuse_left _ _ _ _ _ _ q553 q56 (Int.negSucc 999999) (Int.negSucc 999999) rfl
           have q588 := Oom.fuse_left _ _ _ _ _ _ q587 q86 (Int.negSucc 99998) (Int.negSucc 99998) rfl
           have q589 := Oom.fuse_right _ _ _ _ _ _ q588 q116 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999) rfl
           have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 q146 (Int.negSucc 104) (Int.ofNat 1) rfl
           have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
           have q593 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105) (Int.ofNat 2)
           have q594 := Oom.fuse_left _ _ _ _ _ _ q593 q56 (Int.negSucc 999995) (Int.negSucc 499997) rfl
           have q595 := Oom.fuse_left _ _ _ _ _ _ q594 q86 (Int.negSucc 99999) (Int.negSucc 49999) rfl
           have q596 := Oom.fuse_right _ _ _ _ _ _ q595 q116 (Int.negSucc 999999999999999999) (Int.negSucc 52499999999999999999) rfl
           have q597 := Oom.fuse_cancel _ _ _ _ _ _ q596 q146 (Int.negSucc 104) (Int.ofNat 1) rfl
           have q598 := Oom.fuse_both _ _ _ _ _ _ q597 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 9) rfl
           have q602 := fun (q538 : Oom.Miss false q147 → False) (q539 : Oom.Miss true q419 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q478)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.negSucc 20) q146 q479)) → Oom.Miss true (Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q540)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q481)) → Oom.Miss true
             (Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q541)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q483)) → Oom.Miss true (Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot
             (Int.negSucc 104) q146 q542)) → False) (q543 : Oom.Miss true q419) (q544 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999) q116 q478))) (q545 : Oom.Miss true (Oom.dot
             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 20999999999999999999) q116 q479))) (q546 : Oom.Miss true (Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999998) q116 q480))) (q547 : Oom.Miss true (Oom.dot
             (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999) q116 q481))) (q548 : Oom.Miss true (Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999998) q116 q482))) (q549 : Oom.Miss true (Oom.dot
             (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999) q116 q483))) (q550 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 52499999999999999999) q116 (Oom.dot (Int.negSucc 49999) q86 (Oom.dot
             (Int.negSucc 499997) q56 Oom.dotZ))))) => have q600 := (fun (q552 : Oom.Holds false q147) => have q560 := (Oom.fuse_pos _ _ _ _ _ _ q559 rfl rfl rfl true _ q544 q552 :);
             have q567 := (Oom.fuse_pos _ _ _ _ _ _ q566 rfl rfl rfl true _ q545 q552 :); have q574 := (Oom.fuse_pos _ _ _ _ _ _ q573 rfl rfl rfl true _ q546 q552 :);
             have q580 := (Oom.fuse_pos _ _ _ _ _ _ q579 rfl rfl rfl true _ q547 q552 :); have q586 := (Oom.fuse_pos _ _ _ _ _ _ q585 rfl rfl rfl true _ q548 q552 :);
             have q592 := (Oom.fuse_pos _ _ _ _ _ _ q591 rfl rfl rfl true _ q549 q552 :); have q599 := (Oom.fuse_pos _ _ _ _ _ _ q598 rfl rfl rfl true _ q550 q552 :); (q539 q543 q560 q567 q574 q580 q586 q592 q599 :) :);
             (Oom.pivot _ _ (fun (q551 : Oom.Miss false q147) => q538 q551) q600 :)
           let q604 := Oom.V f.bits
           let q605 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q604 (Oom.dot (Int.negSucc 0) q146 Oom.dotZ))
           let q607 := Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 q478)
           let q608 := Oom.dot (Int.ofNat 0) Oom.dotU q607
           let q609 := Oom.dot (Int.negSucc 99999) q86 q418
           let q610 := Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 q609)
           let q611 := Oom.dot (Int.ofNat 5) Oom.dotU q610
           let q612 := Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 q481)
           let q613 := Oom.dot (Int.ofNat 7) Oom.dotU q612
           let q614 := Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 q483))
           let q615 := Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 q542))
           have q626 := Oom.fuse_left _ _ _ _ _ _ q50 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q627 := Oom.fuse_left _ _ _ _ _ _ q626 q56 (Int.negSucc 999999) (Int.negSucc 999999) rfl
           have q628 := Oom.fuse_left _ _ _ _ _ _ q627 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q629 := Oom.fuse_both _ _ _ _ _ _ q628 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
           have q630 := Oom.fuse_cancel _ _ _ _ _ _ q629 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q631 := Oom.fuse_both _ _ _ _ _ _ q630 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q633 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
           have q634 := Oom.fuse_left _ _ _ _ _ _ q633 q56 (Int.negSucc 999999) (Int.negSucc 199999) rfl
           have q635 := Oom.fuse_left _ _ _ _ _ _ q634 q86 (Int.negSucc 99999) (Int.negSucc 19999) rfl
           have q636 := Oom.fuse_both _ _ _ _ _ _ q635 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 20) rfl
           have q637 := Oom.fuse_cancel _ _ _ _ _ _ q636 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q638 := Oom.fuse_both _ _ _ _ _ _ q637 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 1) rfl
           have q640 := Oom.fuse_left _ _ _ _ _ _ q50 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q641 := Oom.fuse_left _ _ _ _ _ _ q640 q56 (Int.negSucc 999999) (Int.negSucc 999999) rfl
           have q642 := Oom.fuse_left _ _ _ _ _ _ q641 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q643 := Oom.fuse_left _ _ _ _ _ _ q642 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q644 := Oom.fuse_both _ _ _ _ _ _ q643 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
           have q645 := Oom.fuse_cancel _ _ _ _ _ _ q644 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q646 := Oom.fuse_both _ _ _ _ _ _ q645 Oom.dotU (Int.ofNat 21) (Int.ofNat 0) (Int.ofNat 21) rfl
           have q648 := Oom.fuse_left _ _ _ _ _ _ q50 q56 (Int.negSucc 999996) (Int.negSucc 999996) rfl
           have q649 := Oom.fuse_left _ _ _ _ _ _ q648 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q650 := Oom.fuse_both _ _ _ _ _ _ q649 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
           have q651 := Oom.fuse_cancel _ _ _ _ _ _ q650 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q652 := Oom.fuse_both _ _ _ _ _ _ q651 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
           have q654 := Oom.fuse_left _ _ _ _ _ _ q640 q56 (Int.negSucc 999996) (Int.negSucc 999996) rfl
           have q655 := Oom.fuse_left _ _ _ _ _ _ q654 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q656 := Oom.fuse_left _ _ _ _ _ _ q655 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q657 := Oom.fuse_both _ _ _ _ _ _ q656 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
           have q658 := Oom.fuse_cancel _ _ _ _ _ _ q657 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) rfl
           have q661 := Oom.fuse_left _ _ _ _ _ _ q50 q56 (Int.negSucc 999999) (Int.negSucc 999999) rfl
           have q662 := Oom.fuse_left _ _ _ _ _ _ q661 q86 (Int.negSucc 99998) (Int.negSucc 99998) rfl
           have q663 := Oom.fuse_both _ _ _ _ _ _ q662 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
           have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
           have q667 := Oom.fuse_left _ _ _ _ _ _ q50 q56 (Int.negSucc 999995) (Int.negSucc 999995) rfl
           have q668 := Oom.fuse_left _ _ _ _ _ _ q667 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q669 := Oom.fuse_both _ _ _ _ _ _ q668 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
           have q670 := Oom.fuse_cancel _ _ _ _ _ _ q669 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q671 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 18) rfl
           have q675 := fun (q603 : Oom.Miss false q605 → False) (q606 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q611 → Oom.Miss true (Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot (Int.negSucc 0) q604 (Oom.dot
             (Int.negSucc 103) q146 q540))) → Oom.Miss true q613 → Oom.Miss true (Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 q541))) → Oom.Miss true q614 → Oom.Miss true q615 → False)
             (q616 : Oom.Miss true q419) (q617 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q478))) (q618 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 20) q146 q479)))
             (q619 : Oom.Miss true (Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q540))) (q620 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q481))) (q621 : Oom.Miss true (Oom.dot
             (Int.ofNat 23) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q541))) (q622 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q483))) (q623 : Oom.Miss true (Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot
             (Int.negSucc 104) q146 q542))) => have q673 := (fun (q625 : Oom.Holds false q605) => have q632 := (Oom.fuse_pos _ _ _ _ _ _ q631 rfl rfl rfl true _ q617 q625 :);
             have q639 := (Oom.fuse_pos _ _ _ _ _ _ q638 rfl rfl rfl true _ q618 q625 :); have q647 := (Oom.fuse_pos _ _ _ _ _ _ q646 rfl rfl rfl true _ q619 q625 :);
             have q653 := (Oom.fuse_pos _ _ _ _ _ _ q652 rfl rfl rfl true _ q620 q625 :); have q660 := (Oom.fuse_pos _ _ _ _ _ _ q659 rfl rfl rfl true _ q621 q625 :);
             have q666 := (Oom.fuse_pos _ _ _ _ _ _ q665 rfl rfl rfl true _ q622 q625 :); have q672 := (Oom.fuse_pos _ _ _ _ _ _ q671 rfl rfl rfl true _ q623 q625 :); (q606 q616 q632 q639 q647 q653 q660 q666 q672 :) :);
             (Oom.pivot _ _ (fun (q624 : Oom.Miss false q605) => q603 q624) q673 :)
           let q677 := Oom.L c.s
           let q678 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q677 (Oom.dot (Int.negSucc 0) q146 Oom.dotZ))
           have q683 := Oom.fuse_right _ _ _ _ _ _ q50 q146 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q684 := Oom.fuse_left _ _ _ _ _ _ q683 q604 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q685 := Oom.fuse_cancel _ _ _ _ _ _ q684 q677 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q690 := fun (q676 : Oom.Miss false q678 → False) (q679 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q677 (Oom.dot (Int.ofNat 1) q604 Oom.dotZ))) → False) (q680 : Oom.Miss false q605) =>
             have q688 := (fun (q682 : Oom.Holds false q678) => have q687 := (Oom.fuse_pos _ _ _ _ _ _ q686 rfl rfl rfl false _ q680 q682 :); (q679 q687 :) :); (Oom.pivot _ _ (fun (q681 : Oom.Miss false q678) => q676 q681) q688 :)
           let q692 := Oom.L (2 ^ c.S)
           have q694 := fun (q691 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q677 (Oom.dot (Int.negSucc 0) q692 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c)))
             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q692 q677 _ _ rfl) q691)
           have q695 := Oom.fuse_right _ _ _ _ _ _ q44 q146 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q696 := Oom.fuse_left _ _ _ _ _ _ q695 q692 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q697 := Oom.fuse_cancel _ _ _ _ _ _ q696 q677 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q698 := Oom.fuse_both _ _ _ _ _ _ q697 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q699 := Oom.fuse_cancel _ _ _ _ _ _ q50 q146 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q700 := Oom.fuse_cancel _ _ _ _ _ _ q699 q692 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q701 := Oom.fuse_both _ _ _ _ _ _ q700 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q702 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
           have q703 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q692 (Oom.dot (Int.negSucc 0) q146 Oom.dotZ))) q702
           have q704 := Oom.fuse_pos _ _ _ _ _ _ q701 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q703
           have q705 := Oom.fuse_neg _ _ _ _ _ _ q698 rfl rfl rfl false false q704
           let q707 := Oom.L f.d
           let q708 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q707 (Oom.dot (Int.negSucc 0) q677 Oom.dotZ))
           have q713 := Oom.fuse_left _ _ _ _ _ _ q50 q604 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q714 := Oom.fuse_right _ _ _ _ _ _ q713 q677 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q715 := Oom.fuse_cancel _ _ _ _ _ _ q714 q707 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q720 := fun (q706 : Oom.Miss false q708 → False) (q709 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q707 (Oom.dot (Int.ofNat 1) q604 Oom.dotZ))) → False) (q710 : Oom.Miss false (Oom.dot
             (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q677 (Oom.dot (Int.ofNat 1) q604 Oom.dotZ)))) => have q718 := (fun (q712 : Oom.Holds false q708) => have q717 := (Oom.fuse_pos _ _ _ _ _ _ q716 rfl rfl rfl false _ q710 q712 :);
             (q709 q717 :) :); (Oom.pivot _ _ (fun (q711 : Oom.Miss false q708) => q706 q711) q718 :)
           have q723 := fun (q721 : Oom.Miss false q708) => Oom.Laws.L_leRow _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q677 q707 _ _ rfl) q721)
           have q724 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
           have q725 := Oom.fuse_right _ _ _ _ _ _ q44 q604 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q726 := Oom.fuse_left _ _ _ _ _ _ q725 (Oom.L q9) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q727 := Oom.fuse_cancel _ _ _ _ _ _ q726 q707 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q728 := Oom.fuse_both _ _ _ _ _ _ q727 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q729 := Oom.fuse_cancel _ _ _ _ _ _ q50 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q730 := Oom.fuse_cancel _ _ _ _ _ _ q729 (Oom.L q9) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q731 := Oom.fuse_both _ _ _ _ _ _ q730 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q732 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q9) (Oom.dot (Int.ofNat 1) q604 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q9))
           have q733 := Oom.fuse_pos _ _ _ _ _ _ q731 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q732
           have q734 := Oom.fuse_neg _ _ _ _ _ _ q728 rfl rfl rfl false false q733
           have q735 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q707 (Oom.dot (Int.ofNat 1) (Oom.L q9) Oom.dotZ)))) _ q724 q734
           have q736 := Oom.combine _ _ _ q690 (Oom.FM.Forward.lift1 _ _ q694 q705) (Oom.combine _ _ _ q720 q723 q735)
           let q738 := Oom.L c.M
           let q739 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q738 q26)
           let q741 := Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot (Int.ofNat 1) q738 (Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 (Oom.dot (Int.ofNat 1) q116 q609))))
           let q742 := Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot (Int.ofNat 1) q738 (Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 (Oom.dot (Int.ofNat 1) q116 q481))))
           have q753 := Oom.fuse_right _ _ _ _ _ _ q50 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q754 := Oom.fuse_left _ _ _ _ _ _ q753 q56 (Int.negSucc 999999) (Int.negSucc 999999) rfl
           have q755 := Oom.fuse_left _ _ _ _ _ _ q754 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q756 := Oom.fuse_left _ _ _ _ _ _ q755 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q757 := Oom.fuse_left _ _ _ _ _ _ q756 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q758 := Oom.fuse_left _ _ _ _ _ _ q757 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q759 := Oom.fuse_cancel _ _ _ _ _ _ q758 q738 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q760 := Oom.fuse_both _ _ _ _ _ _ q759 Oom.dotU (Int.ofNat 21) (Int.ofNat 0) (Int.ofNat 21) rfl
           have q762 := Oom.fuse_left _ _ _ _ _ _ q753 q56 (Int.negSucc 999996) (Int.negSucc 999996) rfl
           have q763 := Oom.fuse_left _ _ _ _ _ _ q762 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q764 := Oom.fuse_left _ _ _ _ _ _ q763 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q765 := Oom.fuse_left _ _ _ _ _ _ q764 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q766 := Oom.fuse_left _ _ _ _ _ _ q765 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q767 := Oom.fuse_cancel _ _ _ _ _ _ q766 q738 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q768 := Oom.fuse_both _ _ _ _ _ _ q767 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) rfl
           have q772 := fun (q737 : Oom.Miss false q739 → False)
             (q740 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q611 → Oom.Miss true q741 → Oom.Miss true q613 → Oom.Miss true q742 → Oom.Miss true q614 → Oom.Miss true q615 → False) (q743 : Oom.Miss true q419)
             (q744 : Oom.Miss true q608) (q745 : Oom.Miss true q611) (q746 : Oom.Miss true (Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 q540)))) (q747 : Oom.Miss true q613)
             (q748 : Oom.Miss true (Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 q541)))) (q749 : Oom.Miss true q614) (q750 : Oom.Miss true q615) => have q770 := (fun
             (q752 : Oom.Holds false q739) => have q761 := (Oom.fuse_pos _ _ _ _ _ _ q760 rfl rfl rfl true _ q746 q752 :); have q769 := (Oom.fuse_pos _ _ _ _ _ _ q768 rfl rfl rfl true _ q748 q752 :);
             (q740 q743 q744 q745 q761 q747 q769 q749 q750 :) :); (Oom.pivot _ _ (fun (q751 : Oom.Miss false q739) => q737 q751) q770 :)
           have q773 := Oom.fuse_right _ _ _ _ _ _ q44 q25 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q774 := Oom.fuse_left _ _ _ _ _ _ q773 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q775 := Oom.fuse_cancel _ _ _ _ _ _ q774 q738 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q776 := Oom.fuse_both _ _ _ _ _ _ q775 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q777 := Oom.fuse_cancel _ _ _ _ _ _ q50 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q778 := Oom.fuse_cancel _ _ _ _ _ _ q777 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q779 := Oom.fuse_both _ _ _ _ _ _ q778 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q780 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
           have q781 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) q26) :) q780
           have q782 := Oom.fuse_pos _ _ _ _ _ _ q779 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q781
           have q783 := Oom.fuse_neg _ _ _ _ _ _ q776 rfl rfl rfl false false q782
           have q784 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q738 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q783
           let q786 := Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q738 Oom.dotZ)
           let q788 := Oom.dot (Int.negSucc 0) q738 Oom.dotZ
           let q789 := Oom.dot (Int.negSucc 6) Oom.dotU q788
           have q800 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 66)
           have q801 := Oom.fuse_cancel _ _ _ _ _ _ q800 q738 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q802 := Oom.fuse_both _ _ _ _ _ _ q801 Oom.dotU (Int.negSucc 6) (Int.negSucc 58) (Int.negSucc 0) rfl
           have q807 := fun (q785 : Oom.Miss false q786 → False)
             (q787 : Oom.Miss true q789 → Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q611 → Oom.Miss true q741 → Oom.Miss true q613 → Oom.Miss true q742 → Oom.Miss true q614 → Oom.Miss true q615 → False)
             (q790 : Oom.Miss true q419) (q791 : Oom.Miss true q608) (q792 : Oom.Miss true q611) (q793 : Oom.Miss true q741) (q794 : Oom.Miss true q613) (q795 : Oom.Miss true q742) (q796 : Oom.Miss true q614) (q797 : Oom.Miss true q615) =>
             have q805 := (fun (q799 : Oom.Holds false q786) => have q803 := (Oom.fuse_pos _ _ _ _ _ _ q802 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q799 :); (q787 q803 q790 q791 q792 q793 q794 q795 q796 q797 :) :);
             (Oom.pivot _ _ (fun (q798 : Oom.Miss false q786) => q785 q798) q805 :)
           have q810 := fun (q808 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q738 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.M_lower c)
             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q738 _ _ rfl) q808)
           have q811 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q812 := Oom.fuse_cancel _ _ _ _ _ _ q811 q738 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q813 := Oom.fuse_both _ _ _ _ _ _ q812 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
           have q814 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q815 := Oom.fuse_both _ _ _ _ _ _ q814 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
           have q816 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
           have q817 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q816
           have q818 := Oom.fuse_pos _ _ _ _ _ _ q815 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q817
           have q819 := Oom.fuse_neg _ _ _ _ _ _ q813 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q818
           let q821 := Oom.L c.R0
           let q822 := Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot (Int.ofNat 1) q821 q612)
           have q837 := Oom.fuse_both _ _ _ _ _ _ q50 q56 (Int.ofNat 1) (Int.negSucc 999996) (Int.negSucc 999995) rfl
           have q838 := Oom.fuse_right _ _ _ _ _ _ q837 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q839 := Oom.fuse_right _ _ _ _ _ _ q838 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q840 := Oom.fuse_right _ _ _ _ _ _ q839 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q841 := Oom.fuse_cancel _ _ _ _ _ _ q840 q821 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q842 := Oom.fuse_both _ _ _ _ _ _ q841 Oom.dotU (Int.ofNat 0) (Int.ofNat 18) (Int.ofNat 18) rfl
           have q845 := fun (q820 : Oom.Miss true q789 → Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q611 → Oom.Miss true q741 → Oom.Miss true q613 → Oom.Miss true q742 → Oom.Miss true q822 → Oom.Miss true q614 → False)
             (q823 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q821 (Oom.dot (Int.ofNat 1) q56 Oom.dotZ))) → False) (q824 : Oom.Miss true q789) (q825 : Oom.Miss true q419) (q826 : Oom.Miss true q608)
             (q827 : Oom.Miss true q611) (q828 : Oom.Miss true q741) (q829 : Oom.Miss true q613) (q830 : Oom.Miss true q742) (q831 : Oom.Miss true q614) (q832 : Oom.Miss true q615) => have q835 := (fun (q833 : Oom.Miss true q822) =>
             q820 q824 q825 q826 q827 q828 q829 q830 q833 q831 :); have q844 := (fun (q836 : Oom.Holds true q822) => have q843 := (Oom.fuse_pos _ _ _ _ _ _ q842 rfl rfl rfl false _ q832 q836 :); (q823 q843 :) :); (Oom.pivot _ _ q835 q844 :)
           let q847 := Oom.L c.R
           let q848 := Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.ofNat 1) q847 q610)
           have q863 := Oom.fuse_right _ _ _ _ _ _ q50 q56 (Int.negSucc 999999) (Int.negSucc 999999) rfl
           have q864 := Oom.fuse_both _ _ _ _ _ _ q863 q86 (Int.ofNat 1) (Int.negSucc 99999) (Int.negSucc 99998) rfl
           have q865 := Oom.fuse_right _ _ _ _ _ _ q864 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q866 := Oom.fuse_right _ _ _ _ _ _ q865 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q867 := Oom.fuse_cancel _ _ _ _ _ _ q866 q847 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q868 := Oom.fuse_both _ _ _ _ _ _ q867 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.ofNat 16) rfl
           have q871 := fun (q846 : Oom.Miss true q789 → Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q611 → Oom.Miss true q741 → Oom.Miss true q848 → Oom.Miss true q613 → Oom.Miss true q742 → Oom.Miss true q822 → False)
             (q849 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q847 (Oom.dot (Int.ofNat 1) q86 Oom.dotZ))) → False) (q850 : Oom.Miss true q789) (q851 : Oom.Miss true q419) (q852 : Oom.Miss true q608)
             (q853 : Oom.Miss true q611) (q854 : Oom.Miss true q741) (q855 : Oom.Miss true q613) (q856 : Oom.Miss true q742) (q857 : Oom.Miss true q822) (q858 : Oom.Miss true q614) => have q861 := (fun (q859 : Oom.Miss true q848) =>
             q846 q850 q851 q852 q853 q854 q859 q855 q856 q857 :); have q870 := (fun (q862 : Oom.Holds true q848) => have q869 := (Oom.fuse_pos _ _ _ _ _ _ q868 rfl rfl rfl false _ q858 q862 :); (q849 q869 :) :); (Oom.pivot _ _ q861 q870 :)
           let q873 := Oom.L (Nat.card (Fin f.b))
           let q874 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q873 q10)
           let q876 := Oom.dot (Int.ofNat 1) q873 q607
           let q877 := Oom.dot (Int.ofNat 5) Oom.dotU q876
           let q878 := Oom.dot (Int.ofNat 1) q873 (Oom.dot (Int.ofNat 1) q738 (Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 (Oom.dot (Int.ofNat 1) q116 q478))))
           let q879 := Oom.dot (Int.ofNat 21) Oom.dotU q878
           let q880 := Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.ofNat 1) q873 (Oom.dot (Int.ofNat 1) q847 q607))
           let q881 := Oom.dot (Int.negSucc 99999) q86 (Oom.dot (Int.negSucc 999996) q56 q13)
           let q882 := Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 q881)
           let q883 := Oom.dot (Int.ofNat 1) q873 q882
           let q884 := Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot (Int.ofNat 1) q873 (Oom.dot (Int.ofNat 1) q738 (Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 (Oom.dot (Int.ofNat 1) q116 q881)))))
           let q885 := Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot (Int.ofNat 1) q873 (Oom.dot (Int.ofNat 1) q821 q882))
           have q897 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.V q9) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q898 := Oom.fuse_left _ _ _ _ _ _ q897 q56 (Int.negSucc 999999) (Int.negSucc 999999) rfl
           have q899 := Oom.fuse_left _ _ _ _ _ _ q898 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q900 := Oom.fuse_left _ _ _ _ _ _ q899 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q901 := Oom.fuse_left _ _ _ _ _ _ q900 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q902 := Oom.fuse_cancel _ _ _ _ _ _ q901 q873 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q903 := Oom.fuse_both _ _ _ _ _ _ q902 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
           have q905 := Oom.fuse_left _ _ _ _ _ _ q899 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q906 := Oom.fuse_left _ _ _ _ _ _ q905 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q907 := Oom.fuse_left _ _ _ _ _ _ q906 q604 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q908 := Oom.fuse_left _ _ _ _ _ _ q907 q738 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q909 := Oom.fuse_cancel _ _ _ _ _ _ q908 q873 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.ofNat 21) (Int.ofNat 0) (Int.ofNat 21) rfl
           have q912 := Oom.fuse_left _ _ _ _ _ _ q901 q847 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q913 := Oom.fuse_cancel _ _ _ _ _ _ q912 q873 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q914 := Oom.fuse_both _ _ _ _ _ _ q913 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
           have q916 := Oom.fuse_left _ _ _ _ _ _ q897 q56 (Int.negSucc 999996) (Int.negSucc 999996) rfl
           have q917 := Oom.fuse_left _ _ _ _ _ _ q916 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q918 := Oom.fuse_left _ _ _ _ _ _ q917 q146 (Int.negSucc 103) (Int.negSucc 103) (@Eq.refl ℤ (Int.negSucc 103))
           have q919 := Oom.fuse_left _ _ _ _ _ _ q918 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q920 := Oom.fuse_cancel _ _ _ _ _ _ q919 q873 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q921 := Oom.fuse_both _ _ _ _ _ _ q920 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
           have q923 := Oom.fuse_left _ _ _ _ _ _ q917 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q924 := Oom.fuse_left _ _ _ _ _ _ q923 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q925 := Oom.fuse_left _ _ _ _ _ _ q924 q604 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q926 := Oom.fuse_left _ _ _ _ _ _ q925 q738 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q927 := Oom.fuse_cancel _ _ _ _ _ _ q926 q873 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q928 := Oom.fuse_both _ _ _ _ _ _ q927 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) rfl
           have q930 := Oom.fuse_left _ _ _ _ _ _ q919 q821 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q931 := Oom.fuse_cancel _ _ _ _ _ _ q930 q873 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q932 := Oom.fuse_both _ _ _ _ _ _ q931 Oom.dotU (Int.ofNat 18) (Int.ofNat 0) (Int.ofNat 18) (@Eq.refl ℤ (Int.ofNat 18))
           have q937 := fun (q872 : Oom.Miss false q874 → False) (q875 : Oom.Miss true q789 → Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q877 → Oom.Miss true q879 → Oom.Miss true q880 → Oom.Miss true (Oom.dot
             (Int.ofNat 7) Oom.dotU q883) → Oom.Miss true q884 → Oom.Miss true q885 → False) (q886 : Oom.Miss true q789) (q887 : Oom.Miss true q419) (q888 : Oom.Miss true q608) (q889 : Oom.Miss true q611) (q890 : Oom.Miss true q741)
             (q891 : Oom.Miss true q848) (q892 : Oom.Miss true q613) (q893 : Oom.Miss true q742) (q894 : Oom.Miss true q822) => have q935 := (fun (q896 : Oom.Holds false q874) =>
             have q904 := (Oom.fuse_pos _ _ _ _ _ _ q903 rfl rfl rfl true _ q889 q896 :); have q911 := (Oom.fuse_pos _ _ _ _ _ _ q910 rfl rfl rfl true _ q890 q896 :); have q915 := (Oom.fuse_pos _ _ _ _ _ _ q914 (@Eq.refl Bool true)
             (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q891 q896 :); have q922 := (Oom.fuse_pos _ _ _ _ _ _ q921 rfl rfl rfl true _ q892 q896 :); have q929 := (Oom.fuse_pos _ _ _ _ _ _ q928 rfl rfl rfl true _ q893 q896 :);
             have q933 := (Oom.fuse_pos _ _ _ _ _ _ q932 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q894 q896 :); (q875 q886 q887 q888 q904 q911 q915 q922 q929 q933 :) :);
             (Oom.pivot _ _ (fun (q895 : Oom.Miss false q874) => q872 q895) q935 :)
           have q938 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin f.b))
           have q939 := Oom.fuse_right _ _ _ _ _ _ q44 (Oom.V q9) (Int.ofNat 1) (Int.negSucc 0) rfl
           let q940 := Oom.L f.b
           have q941 := Oom.fuse_left _ _ _ _ _ _ q939 q940 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q942 := Oom.fuse_cancel _ _ _ _ _ _ q941 q873 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q943 := Oom.fuse_both _ _ _ _ _ _ q942 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q944 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.b_eq c f))
           have q945 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.d :))
           have q946 := Oom.fuse_left _ _ _ _ _ _ q939 (Oom.V f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
           let q947 := Oom.L (2 ^ f.d)
           have q948 := Oom.fuse_cancel _ _ _ _ _ _ q946 q947 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q949 := Oom.fuse_both _ _ _ _ _ _ q948 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q950 := Oom.fuse_cancel _ _ _ _ _ _ q897 (Oom.V f.d) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q951 := Oom.fuse_both _ _ _ _ _ _ q950 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q952 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.d) q10)) q296
           have q953 := Oom.fuse_pos _ _ _ _ _ _ q951 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q952
           have q954 := Oom.fuse_neg _ _ _ _ _ _ q949 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q953
           have q955 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q947 (Oom.dot (Int.ofNat 1) (Oom.V f.d) Oom.dotZ)))) _ q945 q954
           have q956 := Oom.fuse_cancel _ _ _ _ _ _ q897 q947 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q957 := Oom.fuse_both _ _ _ _ _ _ q956 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q958 := Oom.fuse_pos _ _ _ _ _ _ q957 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q955)
           have q959 := Oom.fuse_left _ _ _ _ _ _ q939 q947 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q960 := Oom.fuse_cancel _ _ _ _ _ _ q959 q940 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q961 := Oom.fuse_both _ _ _ _ _ _ q960 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q962 := Oom.fuse_neg _ _ _ _ _ _ q961 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q958
           have q963 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q940 (Oom.dot (Int.ofNat 1) q947 Oom.dotZ)))) _ q944 q962
           have q964 := Oom.fuse_cancel _ _ _ _ _ _ q897 q940 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q965 := Oom.fuse_both _ _ _ _ _ _ q964 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q966 := Oom.fuse_pos _ _ _ _ _ _ q965 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q963)
           have q967 := Oom.fuse_neg _ _ _ _ _ _ q943 rfl rfl rfl false false q966
           have q968 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q873 (Oom.dot (Int.ofNat 1) q940 Oom.dotZ)))) _ q938 q967
           let q971 := Oom.dot (Int.ofNat 1) (Oom.L 1) q876
           let q972 := Oom.dot (Int.ofNat 4) Oom.dotU q971
           have q985 := Oom.fuse_left _ _ _ _ _ _ q628 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q986 := Oom.fuse_left _ _ _ _ _ _ q985 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q987 := Oom.fuse_left _ _ _ _ _ _ q986 q873 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q988 := Oom.fuse_cancel _ _ _ _ _ _ q987 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q989 := Oom.fuse_both _ _ _ _ _ _ q988 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
           have q992 := Oom.fuse_left _ _ _ _ _ _ q626 q56 (Int.negSucc 999996) (Int.negSucc 999996) rfl
           have q993 := Oom.fuse_left _ _ _ _ _ _ q992 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q994 := Oom.fuse_left _ _ _ _ _ _ q993 q146 (Int.negSucc 103) (Int.negSucc 103) (@Eq.refl ℤ (Int.negSucc 103))
           have q995 := Oom.fuse_left _ _ _ _ _ _ q994 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q996 := Oom.fuse_left _ _ _ _ _ _ q995 q873 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q997 := Oom.fuse_cancel _ _ _ _ _ _ q996 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q998 := Oom.fuse_both _ _ _ _ _ _ q997 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
           have q1003 := fun (q969 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False)
             (q970 : Oom.Miss true q789 → Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q877 → Oom.Miss true q879 → Oom.Miss true q880 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1)
             (Oom.L 1) q883)) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q883) → Oom.Miss true q884 → Oom.Miss true q885 → False) (q973 : Oom.Miss true q789) (q974 : Oom.Miss true q419) (q975 : Oom.Miss true q608)
             (q976 : Oom.Miss true q877) (q977 : Oom.Miss true q879) (q978 : Oom.Miss true q880) (q979 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q883)) (q980 : Oom.Miss true q884) (q981 : Oom.Miss true q885) => have q983 := (fun
             (q982 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q969 q982 :); have q990 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 5) q876 rfl q976 :);
             have q1000 := (Oom.weaken true true (Int.ofNat 6) (Int.ofNat 7) q883 rfl q979 :); have q1002 := (fun (q984 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) =>
             have q991 := (Oom.fuse_pos _ _ _ _ _ _ q989 rfl rfl rfl true _ q990 q984 :); have q999 := (Oom.fuse_pos _ _ _ _ _ _ q998 rfl rfl rfl true _ q979 q984 :); (q970 q973 q974 q975 q991 q976 q977 q978 q999 q1000 q980 q981 :) :);
             (Oom.pivot _ _ q983 q1002 :)
           have q1004 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
           let q1006 := Nat.card ((Fin q4 × q2.Site × q2.Site ⊕ Bool × Fin q3 × q2.Site) ⊕ Bool × Fin c.k)
           let q1007 := Oom.L q1006
           let q1008 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q1007 (Oom.dot (Int.ofNat 3) q56 Oom.dotZ))
           let q1010 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1007 q971)
           let q1011 := Oom.dot (Int.ofNat 1) q1007 q876
           let q1012 := Oom.dot (Int.ofNat 3) Oom.dotU q1011
           let q1013 := Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.ofNat 1) q1007 q878)
           let q1014 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.ofNat 1) q1007 (Oom.dot (Int.ofNat 1) q873 (Oom.dot (Int.ofNat 1) q821 q607)))
           have q1029 := Oom.fuse_both _ _ _ _ _ _ q626 q56 (Int.negSucc 999999) (Int.ofNat 3) (Int.negSucc 999996) rfl
           have q1030 := Oom.fuse_left _ _ _ _ _ _ q1029 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q1031 := Oom.fuse_left _ _ _ _ _ _ q1030 q146 (Int.negSucc 103) (Int.negSucc 103) (@Eq.refl ℤ (Int.negSucc 103))
           have q1032 := Oom.fuse_left _ _ _ _ _ _ q1031 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1033 := Oom.fuse_left _ _ _ _ _ _ q1032 q873 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1034 := Oom.fuse_left _ _ _ _ _ _ q1033 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1035 := Oom.fuse_cancel _ _ _ _ _ _ q1034 q1007 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1036 := Oom.fuse_both _ _ _ _ _ _ q1035 Oom.dotU (Int.ofNat 4) (Int.ofNat 3) (Int.ofNat 7) rfl
           have q1038 := Oom.fuse_left _ _ _ _ _ _ q1030 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1039 := Oom.fuse_left _ _ _ _ _ _ q1038 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q1040 := Oom.fuse_left _ _ _ _ _ _ q1039 q604 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1041 := Oom.fuse_left _ _ _ _ _ _ q1040 q738 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q1042 := Oom.fuse_left _ _ _ _ _ _ q1041 q873 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1043 := Oom.fuse_cancel _ _ _ _ _ _ q1042 q1007 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1044 := Oom.fuse_both _ _ _ _ _ _ q1043 Oom.dotU (Int.ofNat 20) (Int.ofNat 3) (Int.ofNat 23) rfl
           have q1046 := Oom.fuse_left _ _ _ _ _ _ q1032 q821 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1047 := Oom.fuse_left _ _ _ _ _ _ q1046 q873 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q1047 q1007 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1049 := Oom.fuse_both _ _ _ _ _ _ q1048 Oom.dotU (Int.ofNat 15) (Int.ofNat 3) (Int.ofNat 18) (@Eq.refl ℤ (Int.ofNat 18))
           have q1053 := fun (q1005 : Oom.Miss false q1008 → False)
             (q1009 : Oom.Miss true q789 → Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q877 → Oom.Miss true q879 → Oom.Miss true q880 → Oom.Miss true q1010 → Oom.Miss true q1012 → Oom.Miss true q1013 → Oom.Miss true q1014 → False)
             (q1015 : Oom.Miss true q789) (q1016 : Oom.Miss true q419) (q1017 : Oom.Miss true q608) (q1018 : Oom.Miss true q972) (q1019 : Oom.Miss true q877) (q1020 : Oom.Miss true q879) (q1021 : Oom.Miss true q880) (q1022 : Oom.Miss true
             (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) q883))) (q1023 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q883)) (q1024 : Oom.Miss true q884) (q1025 : Oom.Miss true q885) => have q1027 := (fun
             (q1026 : Oom.Miss false q1008) => q1005 q1026 :); have q1052 := (fun (q1028 : Oom.Holds false q1008) => have q1037 := (Oom.fuse_pos _ _ _ _ _ _ q1036 rfl rfl rfl true _ q1022 q1028 :);
             have q1045 := (Oom.fuse_pos _ _ _ _ _ _ q1044 rfl rfl rfl true _ q1024 q1028 :); have q1050 := (Oom.fuse_pos _ _ _ _ _ _ q1049 rfl rfl rfl true _ q1025 q1028 :); (q1009 q1015 q1016 q1017 q1018 q1019 q1020 q1021 q1037
             (@Oom.fuse_pos _ _ _ q1012 q1008 _ (@Oom.fuse_both _ _ _ q1011 _ q883 (@Oom.fuse_cancel _ _ _ q876 _ q883 q1033 q1007 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
             (@Eq.refl Bool true) _ _ q1023 q1028) q1045 q1050 :) :); (Oom.pivot _ _ q1027 q1052 :)
           have q1054 := @Finite.instProd _ _ (@Euc.Frame.finite c.k q2) (@Euc.Frame.finite c.k q2)
           have q1055 := @Finite.instProd _ _ (@Finite.of_fintype (Fin q4) (Fin.fintype q4)) q1054
           have q1056 := @Finite.instProd _ _ (@Finite.of_fintype (Fin q3) (Fin.fintype q3)) (@Euc.Frame.finite c.k q2)
           have q1057 := @Finite.instSum _ _ q1055 (@Finite.instProd _ _ Bool.instFinite q1056)
           have q1058 := @Finite.instProd _ _ Bool.instFinite (@Finite.of_fintype (Fin c.k) (Fin.fintype c.k))
           have q1059 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Nat.card_sum _ _ q1057 q1058))
           have q1060 := Oom.fuse_right _ _ _ _ _ _ q44 q56 (Int.ofNat 3) (Int.negSucc 2) rfl
           let q1061 := Nat.card (Fin q4 × q2.Site × q2.Site ⊕ Bool × Fin q3 × q2.Site)
           let q1062 := Oom.L (q1061 + Nat.card (Bool × Fin c.k))
           have q1063 := Oom.fuse_left _ _ _ _ _ _ q1060 q1062 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1064 := Oom.fuse_cancel _ _ _ _ _ _ q1063 q1007 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1065 := Oom.fuse_both _ _ _ _ _ _ q1064 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
           have q1066 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1061 + Nat.card (Bool × Fin c.k)))
           let q1067 := Nat.card (Fin q4 × q2.Site × q2.Site)
           let q1068 := Nat.card (Bool × Fin q3 × q2.Site)
           have q1069 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1067 + q1068))
           let q1071 := Nat.card (q2.Site × q2.Site)
           let q1072 := Oom.L (Nat.card (Fin q4) * q1071)
           let q1073 := Oom.L q1071
           let q1074 := Oom.L (Nat.card (Fin q4))
           have q1077 := fun (q1070 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1072 (Oom.dot (Int.ofNat 1) q1073 (Oom.dot (Int.ofNat 1) q1074 Oom.dotZ))))) (q1075 : Oom.Miss false (Oom.dot
             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1072 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q1071 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1072 _ _ _
             (@Oom.Order.step _ _ q1074 q1073 _ _ rfl) rfl) q1070) q1075
           have q1078 := Oom.fuse_left _ _ _ _ _ _ q1060 q1074 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1079 := Oom.fuse_left _ _ _ _ _ _ q1078 q1073 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1080 := Oom.fuse_cancel _ _ _ _ _ _ q1079 q1072 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1081 := Oom.fuse_both _ _ _ _ _ _ q1080 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1082 := Oom.fuse_both _ _ _ _ _ _ q50 q56 (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
           have q1083 := Oom.fuse_left _ _ _ _ _ _ q1082 q1074 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q1083 q1073 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1086 := Oom.fuse_right _ _ _ _ _ _ q44 q56 (Int.ofNat 1) (Int.negSucc 0) rfl
           let q1087 := Oom.L q4
           have q1088 := Oom.fuse_left _ _ _ _ _ _ q1086 q1087 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1089 := Oom.fuse_cancel _ _ _ _ _ _ q1088 q1074 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1090 := Oom.fuse_both _ _ _ _ _ _ q1089 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1091 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
           have q1092 := Oom.Laws.L_leRow _ _ (@Base.P_m c.k c.M g.toBase)
           have q1093 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
           have q1094 := Oom.fuse_cancel _ _ _ _ _ _ q50 q56 (Int.negSucc 0) (Int.ofNat 1) rfl
           let q1095 := 2 ^ c.R0
           have q1096 := Oom.fuse_cancel _ _ _ _ _ _ q1094 (Oom.L q1095) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1097 := Oom.fuse_both _ _ _ _ _ _ q1096 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1098 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1095) (Oom.dot (Int.ofNat 1) q56 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q1095))
           have q1099 := Oom.fuse_pos _ _ _ _ _ _ q1097 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1098
           have q1100 := Oom.fuse_left _ _ _ _ _ _ q1086 (Oom.L q1095) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1101 := Oom.fuse_cancel _ _ _ _ _ _ q1100 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1102 := Oom.fuse_both _ _ _ _ _ _ q1101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1103 := Oom.fuse_neg _ _ _ _ _ _ q1102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1099
           let q1104 := Oom.dot (Int.ofNat 1) (Oom.L q1095) Oom.dotZ
           have q1105 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r0) q1104))) _ q1093 q1103
           have q1106 := Oom.fuse_cancel _ _ _ _ _ _ q1094 (Oom.L c.r0) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1107 := Oom.fuse_both _ _ _ _ _ _ q1106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1108 := Oom.fuse_pos _ _ _ _ _ _ q1107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1105)
           have q1109 := Oom.fuse_left _ _ _ _ _ _ q1086 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1110 := Oom.fuse_cancel _ _ _ _ _ _ q1109 (Oom.L g.P) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1111 := Oom.fuse_both _ _ _ _ _ _ q1110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1112 := Oom.fuse_neg _ _ _ _ _ _ q1111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1108
           have q1113 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L g.P) (Oom.dot (Int.ofNat 1) (Oom.L c.r0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@P_upper c g)) q1112
           have q1114 := Oom.fuse_cancel _ _ _ _ _ _ q1094 (Oom.L g.P) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1115 := Oom.fuse_both _ _ _ _ _ _ q1114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1116 := Oom.fuse_pos _ _ _ _ _ _ q1115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1113)
           have q1117 := Oom.fuse_left _ _ _ _ _ _ q1086 (Oom.L g.P) (Int.ofNat 1) (Int.ofNat 1) rfl
           let q1118 := Oom.L q3
           have q1119 := Oom.fuse_cancel _ _ _ _ _ _ q1117 q1118 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1120 := Oom.fuse_both _ _ _ _ _ _ q1119 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1121 := Oom.fuse_neg _ _ _ _ _ _ q1120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1116
           have q1122 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1118 (Oom.dot (Int.ofNat 1) (Oom.L g.P) Oom.dotZ)))) _ q1092 q1121
           have q1123 := Oom.fuse_cancel _ _ _ _ _ _ q1094 q1118 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1124 := Oom.fuse_both _ _ _ _ _ _ q1123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1125 := Oom.fuse_pos _ _ _ _ _ _ q1124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1122)
           have q1126 := Oom.fuse_left _ _ _ _ _ _ q1086 q1118 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1127 := Oom.fuse_cancel _ _ _ _ _ _ q1126 q1087 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1128 := Oom.fuse_both _ _ _ _ _ _ q1127 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1129 := Oom.fuse_neg _ _ _ _ _ _ q1128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1125
           have q1130 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
           have q1131 := Oom.fuse_right _ _ _ _ _ _ q1130 q25 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
           have q1132 := Oom.fuse_cancel _ _ _ _ _ _ q1131 q56 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1133 := Oom.fuse_both _ _ _ _ _ _ q1132 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1134 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q74 q84)
           have q1135 := Oom.fuse_pos _ _ _ _ _ _ q1133 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q27 _ (@Oom.fuse_both _ _ _ _ q26 _ (@Oom.fuse_cancel _ _ _ _ _ _ q1130 q25 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
             (Int.negSucc 999999999999999999))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ q27 (Oom.FM.Forward.lift1 _ _ q43 q54))) q1134
           have q1136 := Oom.fuse_left _ _ _ _ _ _ q50 q56 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1137 := Oom.fuse_cancel _ _ _ _ _ _ q1136 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1138 := Oom.fuse_both _ _ _ _ _ _ q1137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1139 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q1004
           have q1140 := Oom.fuse_pos _ _ _ _ _ _ q1138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1135 q1139
           have q1141 := Oom.fuse_left _ _ _ _ _ _ q1086 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1142 := Oom.fuse_cancel _ _ _ _ _ _ q1141 q1087 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1143 := Oom.fuse_both _ _ _ _ _ _ q1142 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1144 := Oom.fuse_neg _ _ _ _ _ _ q1143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1140
           have q1145 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1087 (Oom.dot (Int.ofNat 1) q1118 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.negSucc 0) q1087 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1091 q1129 q1144
           have q1146 := Oom.fuse_cancel _ _ _ _ _ _ q1094 q1087 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1147 := Oom.fuse_both _ _ _ _ _ _ q1146 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
           have q1148 := Oom.fuse_pos _ _ _ _ _ _ q1147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1145)
           have q1149 := Oom.fuse_neg _ _ _ _ _ _ q1090 rfl rfl rfl false false q1148
           have q1150 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1074 (Oom.dot (Int.ofNat 1) q1087 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ q4 (@Oom.eq_le _ q4 (@Nat.card_fin q4))) q1149
           have q1151 := Oom.fuse_cancel _ _ _ _ _ _ q1094 q1074 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1152 := Oom.fuse_both _ _ _ _ _ _ q1151 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
           have q1153 := Oom.fuse_pos _ _ _ _ _ _ q1152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1150)
           have q1154 := Oom.fuse_right _ _ _ _ _ _ q44 q56 (Int.ofNat 2) (Int.negSucc 1) rfl
           let q1155 := Nat.card q2.Site
           let q1156 := Oom.L (q1155 * q1155)
           have q1157 := Oom.fuse_left _ _ _ _ _ _ q1154 q1156 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1158 := Oom.fuse_cancel _ _ _ _ _ _ q1157 q1073 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1159 := Oom.fuse_both _ _ _ _ _ _ q1158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           let q1161 := Oom.L q1155
           have q1164 := fun (q1160 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1156 (Oom.dot (Int.ofNat 2) q1161 Oom.dotZ)))) (q1162 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
             (Int.negSucc 0) q1156 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q1155 q1155 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1156 _ _ _ (@Oom.Order.add _ _ _ q1161 _ rfl) rfl) q1160) q1162
           have q1165 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
           have q1166 := Oom.fuse_right _ _ _ _ _ _ q1165 q56 (Int.ofNat 2) (Int.negSucc 0) rfl
           have q1167 := Oom.fuse_left _ _ _ _ _ _ q1166 q1161 (Int.ofNat 2) (Int.ofNat 1) rfl
           have q1168 := Oom.fuse_cancel _ _ _ _ _ _ q1167 q1156 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1169 := Oom.fuse_both _ _ _ _ _ _ q1168 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1170 := Oom.Laws.L_leRow _ _ (@Base.P_site c.k c.M g.toBase)
           have q1171 := Oom.fuse_cancel _ _ _ _ _ _ q1117 q1161 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1172 := Oom.fuse_both _ _ _ _ _ _ q1171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1173 := Oom.fuse_neg _ _ _ _ _ _ q1172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1116
           have q1174 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1161 (Oom.dot (Int.ofNat 1) (Oom.L g.P) Oom.dotZ)))) _ q1170 q1173
           have q1175 := Oom.fuse_cancel _ _ _ _ _ _ q1094 q1161 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1176 := Oom.fuse_both _ _ _ _ _ _ q1175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1177 := Oom.fuse_pos _ _ _ _ _ _ q1176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1174)
           have q1178 := Oom.fuse_neg _ _ _ _ _ _ q1169 rfl rfl rfl false false q1177
           have q1179 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
           have q1180 := Oom.fuse_right _ _ _ _ _ _ q1179 q25 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999) rfl
           have q1181 := Oom.fuse_cancel _ _ _ _ _ _ q1180 q56 (Int.negSucc 1) (Int.ofNat 1) rfl
           have q1182 := Oom.fuse_both _ _ _ _ _ _ q1181 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1183 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q43 q54)
           have q1184 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 2000000000000000000000000000000000001)
           have q1185 := Oom.fuse_cancel _ _ _ _ _ _ q1184 q25 (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
           have q1186 := Oom.fuse_both _ _ _ _ _ _ q1185 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
           have q1187 := Oom.fuse_pos _ _ _ _ _ _ q1186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1183
           have q1188 := Oom.fuse_pos _ _ _ _ _ _ q1182 rfl rfl rfl true _ q1187 q1134
           have q1189 := Oom.fuse_cancel _ _ _ _ _ _ q1154 q1156 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1190 := Oom.fuse_both _ _ _ _ _ _ q1189 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
           have q1191 := Oom.fuse_neg _ _ _ _ _ _ q1190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1188
           have q1192 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1164 q1178 q1191)
           have q1193 := Oom.fuse_cancel _ _ _ _ _ _ q50 q56 (Int.negSucc 1) (Int.ofNat 2) rfl
           have q1194 := Oom.fuse_cancel _ _ _ _ _ _ q1193 q1156 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1195 := Oom.fuse_both _ _ _ _ _ _ q1194 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1196 := Oom.fuse_pos _ _ _ _ _ _ q1195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1192
           have q1197 := Oom.fuse_neg _ _ _ _ _ _ q1159 rfl rfl rfl false false q1196
           have q1198 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1073 (Oom.dot (Int.ofNat 1) q1156 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1071 _ (@Oom.eq_le q1071 _
             (@Nat.card_prod _ _))) q1197
           have q1199 := Oom.fuse_pos _ _ _ _ _ _ q1085 rfl rfl rfl true _ q1153 (Oom.FM.Forward.toHolds _ _ q1198)
           have q1200 := Oom.fuse_neg _ _ _ _ _ _ q1081 rfl rfl rfl false false q1199
           have q1201 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 2)
           have q1202 := Oom.fuse_right _ _ _ _ _ _ q1201 q25 (Int.negSucc 999999999999999999) (Int.negSucc 1499999999999999999) rfl
           have q1203 := Oom.fuse_cancel _ _ _ _ _ _ q1202 q56 (Int.negSucc 2) (Int.ofNat 1) rfl
           have q1204 := Oom.fuse_both _ _ _ _ _ _ q1203 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
           have q1205 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1500000000000000000) (Int.ofNat 1500000000000000000000000000000000001)
           have q1206 := Oom.fuse_cancel _ _ _ _ _ _ q1205 q25 (Int.negSucc 1499999999999999999) (Int.ofNat 1) rfl
           have q1207 := Oom.fuse_both _ _ _ _ _ _ q1206 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
           have q1208 := Oom.fuse_pos _ _ _ _ _ _ q1207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1183
           have q1209 := Oom.fuse_pos _ _ _ _ _ _ q1204 rfl rfl rfl true _ q1208 q1134
           have q1210 := Oom.fuse_cancel _ _ _ _ _ _ q1060 q1072 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1211 := Oom.fuse_both _ _ _ _ _ _ q1210 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
           have q1212 := Oom.fuse_neg _ _ _ _ _ _ q1211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1209
           have q1213 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1077 q1200 q1212)
           have q1214 := Oom.fuse_cancel _ _ _ _ _ _ q50 q56 (Int.negSucc 2) (Int.ofNat 3) rfl
           have q1215 := Oom.fuse_cancel _ _ _ _ _ _ q1214 q1072 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1216 := Oom.fuse_both _ _ _ _ _ _ q1215 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
           have q1217 := Oom.fuse_pos _ _ _ _ _ _ q1216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1213
           have q1218 := Oom.fuse_left _ _ _ _ _ _ q1060 q1072 (Int.ofNat 1) (Int.ofNat 1) rfl
           let q1219 := Oom.L q1067
           have q1220 := Oom.fuse_cancel _ _ _ _ _ _ q1218 q1219 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1221 := Oom.fuse_both _ _ _ _ _ _ q1220 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1222 := Oom.fuse_neg _ _ _ _ _ _ q1221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1217
           have q1223 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1219 (Oom.dot (Int.ofNat 1) q1072 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1067 _ (@Oom.eq_le q1067 _
             (@Nat.card_prod _ _))) q1222
           have q1224 := Oom.fuse_cancel _ _ _ _ _ _ q1214 q1219 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1225 := Oom.fuse_both _ _ _ _ _ _ q1224 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
           have q1226 := Oom.fuse_pos _ _ _ _ _ _ q1225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1223)
           have q1227 := Oom.fuse_left _ _ _ _ _ _ q1060 q1219 (Int.ofNat 1) (Int.ofNat 1) rfl
           let q1228 := Oom.L (q1067 + q1068)
           have q1229 := Oom.fuse_cancel _ _ _ _ _ _ q1227 q1228 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1230 := Oom.fuse_both _ _ _ _ _ _ q1229 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1231 := Oom.fuse_neg _ _ _ _ _ _ q1230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1226
           let q1233 := Nat.card (Fin q3 × q2.Site)
           let q1234 := Oom.L (Nat.card Bool * q1233)
           let q1235 := Oom.L q1233
           have q1238 := fun (q1232 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1234 (Oom.dot (Int.ofNat 1) q1235 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))))) (q1236 : Oom.Miss false (Oom.dot
             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1234 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q1233 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1234 _ _ _
             (@Oom.Order.step _ _ _ q1235 _ _ rfl) rfl) q1232) q1236
           have q1239 := Oom.fuse_left _ _ _ _ _ _ q1154 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1240 := Oom.fuse_left _ _ _ _ _ _ q1239 q1235 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1241 := Oom.fuse_cancel _ _ _ _ _ _ q1240 q1234 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1242 := Oom.fuse_both _ _ _ _ _ _ q1241 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1243 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1244 := Oom.fuse_both _ _ _ _ _ _ q1243 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
           have q1245 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
           have q1246 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1247 := Oom.fuse_cancel _ _ _ _ _ _ q1246 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1248 := Oom.fuse_both _ _ _ _ _ _ q1247 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1249 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1250 := Oom.fuse_both _ _ _ _ _ _ q1249 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
           have q1251 := Oom.fuse_pos _ _ _ _ _ _ q1250 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
           have q1252 := Oom.fuse_neg _ _ _ _ _ _ q1248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1251
           have q1253 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ q1245 q1252
           have q1254 := Oom.fuse_pos _ _ _ _ _ _ q1244 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1253)
           let q1255 := Nat.card (Fin q3)
           have q1256 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q1255 * q1155))
           let q1257 := Oom.L (q1255 * q1155)
           have q1258 := Oom.fuse_left _ _ _ _ _ _ q1154 q1161 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1259 := Oom.fuse_left _ _ _ _ _ _ q1258 (Oom.L q1255) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1260 := Oom.fuse_cancel _ _ _ _ _ _ q1259 q1257 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1261 := Oom.fuse_both _ _ _ _ _ _ q1260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1262 := Oom.fuse_both _ _ _ _ _ _ q50 q56 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1263 := Oom.fuse_left _ _ _ _ _ _ q1262 q1161 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1264 := Oom.fuse_cancel _ _ _ _ _ _ q1263 (Oom.L q1255) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1265 := Oom.fuse_both _ _ _ _ _ _ q1264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1266 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q3))
           have q1267 := Oom.fuse_cancel _ _ _ _ _ _ q1126 (Oom.L q1255) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1268 := Oom.fuse_both _ _ _ _ _ _ q1267 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1269 := Oom.fuse_neg _ _ _ _ _ _ q1268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1125
           have q1270 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1255) (Oom.dot (Int.ofNat 1) q1118 Oom.dotZ)))) _ q1266 q1269
           have q1271 := Oom.fuse_pos _ _ _ _ _ _ q1265 rfl rfl rfl true _ q1177 (Oom.FM.Forward.toHolds _ _ q1270)
           have q1272 := Oom.fuse_neg _ _ _ _ _ _ q1261 rfl rfl rfl false false q1271
           have q1273 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1257 (Oom.dot (Int.ofNat 1) (Oom.L q1255) (Oom.dot (Int.ofNat 1) q1161 Oom.dotZ))))) (Oom.Miss false (Oom.dot
             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1257 Oom.dotZ))) _ (And.left q1256) q1272 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q1154 q1257 _ _ (@Eq.refl ℤ
             (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1188)
           have q1274 := Oom.fuse_cancel _ _ _ _ _ _ q1193 q1257 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1275 := Oom.fuse_both _ _ _ _ _ _ q1274 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1276 := Oom.fuse_pos _ _ _ _ _ _ q1275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1273)
           have q1277 := Oom.fuse_left _ _ _ _ _ _ q1154 q1257 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1278 := Oom.fuse_cancel _ _ _ _ _ _ q1277 q1235 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1279 := Oom.fuse_both _ _ _ _ _ _ q1278 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1280 := Oom.fuse_neg _ _ _ _ _ _ q1279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1276
           have q1281 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1235 (Oom.dot (Int.ofNat 1) q1257 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1233 _ (@Oom.eq_le q1233 _
             (@Nat.card_prod _ _))) q1280
           have q1282 := Oom.fuse_left _ _ _ _ _ _ q1193 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1283 := Oom.fuse_cancel _ _ _ _ _ _ q1282 q1235 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1284 := Oom.fuse_both _ _ _ _ _ _ q1283 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1285 := Oom.fuse_pos _ _ _ _ _ _ q1284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1254 (Oom.FM.Forward.toHolds _ _ q1281)
           have q1286 := Oom.fuse_neg _ _ _ _ _ _ q1242 rfl rfl rfl false false q1285
           have q1287 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1000000000000000000000000000000000001)
           have q1288 := Oom.fuse_cancel _ _ _ _ _ _ q1287 q25 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
           have q1289 := Oom.fuse_both _ _ _ _ _ _ q1288 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
           have q1290 := Oom.fuse_pos _ _ _ _ _ _ q1289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1183
           have q1291 := Oom.fuse_right _ _ _ _ _ _ q50 q25 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
           have q1292 := Oom.fuse_cancel _ _ _ _ _ _ q1291 q56 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1293 := Oom.fuse_both _ _ _ _ _ _ q1292 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1294 := Oom.fuse_pos _ _ _ _ _ _ q1293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1290 q1134
           have q1295 := Oom.fuse_cancel _ _ _ _ _ _ q1166 q1234 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1296 := Oom.fuse_both _ _ _ _ _ _ q1295 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1297 := Oom.fuse_neg _ _ _ _ _ _ q1296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1294
           have q1298 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1238 q1286 q1297)
           have q1299 := Oom.fuse_cancel _ _ _ _ _ _ q1193 q1234 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1300 := Oom.fuse_both _ _ _ _ _ _ q1299 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
           have q1301 := Oom.fuse_pos _ _ _ _ _ _ q1300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1298
           have q1302 := Oom.fuse_left _ _ _ _ _ _ q1154 q1234 (Int.ofNat 1) (Int.ofNat 1) rfl
           let q1303 := Oom.L q1068
           have q1304 := Oom.fuse_cancel _ _ _ _ _ _ q1302 q1303 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1305 := Oom.fuse_both _ _ _ _ _ _ q1304 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1306 := Oom.fuse_neg _ _ _ _ _ _ q1305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1301
           have q1307 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1303 (Oom.dot (Int.ofNat 1) q1234 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1068 _ (@Oom.eq_le q1068 _
             (@Nat.card_prod Bool _))) q1306
           have q1308 := Oom.fuse_cancel _ _ _ _ _ _ q1082 q1303 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1309 := Oom.fuse_both _ _ _ _ _ _ q1308 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
           have q1310 := Oom.fuse_pos _ _ _ _ _ _ q1309 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1135 (Oom.FM.Forward.toHolds _ _ q1307)
           have q1311 := Oom.fuse_left _ _ _ _ _ _ q1060 q1303 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1312 := Oom.fuse_cancel _ _ _ _ _ _ q1311 q1228 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1313 := Oom.fuse_both _ _ _ _ _ _ q1312 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1314 := Oom.fuse_neg _ _ _ _ _ _ q1313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1310
           have q1315 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1228 (Oom.dot (Int.ofNat 1) q1219 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.negSucc 0) q1228 (Oom.dot (Int.ofNat 1) q1303 Oom.dotZ)))) _ (And.left q1069) q1231 q1314
           have q1316 := Oom.fuse_cancel _ _ _ _ _ _ q1214 q1228 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1317 := Oom.fuse_both _ _ _ _ _ _ q1316 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
           have q1318 := Oom.fuse_pos _ _ _ _ _ _ q1317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1315)
           have q1319 := Oom.fuse_left _ _ _ _ _ _ q1060 q1228 (Int.ofNat 1) (Int.ofNat 1) rfl
           let q1320 := Oom.L q1061
           have q1321 := Oom.fuse_cancel _ _ _ _ _ _ q1319 q1320 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1322 := Oom.fuse_both _ _ _ _ _ _ q1321 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
           have q1323 := Oom.fuse_neg _ _ _ _ _ _ q1322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1318
           have q1324 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1320 (Oom.dot (Int.ofNat 1) q1228 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1061 _ (@Oom.eq_le q1061 _ (@Nat.card_sum _ _ q1055
             (@Finite.instProd _ _ Bool.instFinite q1056)))) q1323
           have q1325 := Oom.fuse_cancel _ _ _ _ _ _ q1214 q1320 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1326 := Oom.fuse_both _ _ _ _ _ _ q1325 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
           have q1327 := Oom.fuse_pos _ _ _ _ _ _ q1326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1324)
           have q1328 := Oom.fuse_left _ _ _ _ _ _ q1060 q1320 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1329 := Oom.fuse_cancel _ _ _ _ _ _ q1328 q1062 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1330 := Oom.fuse_both _ _ _ _ _ _ q1329 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
           have q1331 := Oom.fuse_neg _ _ _ _ _ _ q1330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1327
           have q1332 := Oom.fuse_left _ _ _ _ _ _ q50 q56 (Int.negSucc 2) (Int.negSucc 2) rfl
           have q1333 := Oom.fuse_right _ _ _ _ _ _ q1332 q738 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1334 := Oom.fuse_cancel _ _ _ _ _ _ q1333 (Oom.L (Nat.card (Bool × Fin c.k))) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1335 := Oom.fuse_both _ _ _ _ _ _ q1334 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1336 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1)
           have q1337 := Oom.fuse_both _ _ _ _ _ _ q1336 q25 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 2999999999999999998) rfl
           have q1338 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q56 (Int.negSucc 2) (Int.ofNat 1) rfl
           have q1339 := Oom.fuse_both _ _ _ _ _ _ q1338 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1340 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2999999999999999999) (Int.ofNat 2999999999999999999000000000000000001)
           have q1341 := Oom.fuse_cancel _ _ _ _ _ _ q1340 q25 (Int.negSucc 2999999999999999998) (Int.ofNat 1) rfl
           have q1342 := Oom.fuse_both _ _ _ _ _ _ q1341 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
           have q1343 := Oom.fuse_pos _ _ _ _ _ _ q1342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1183
           have q1344 := Oom.fuse_pos _ _ _ _ _ _ q1339 rfl rfl rfl true _ q1343 q1134
           have q1345 := Oom.fuse_left _ _ _ _ _ _ q753 q56 (Int.negSucc 2) (Int.negSucc 2) rfl
           have q1346 := Oom.fuse_cancel _ _ _ _ _ _ q1345 q738 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1347 := Oom.fuse_both _ _ _ _ _ _ q1346 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1348 := Oom.fuse_pos _ _ _ _ _ _ q1347 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1344 (Oom.FM.Forward.toHolds _ _ q784)
           have q1349 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod Bool (Fin c.k)))
           have q1350 := Oom.fuse_right _ _ _ _ _ _ q44 q738 (Int.ofNat 1) (Int.negSucc 0) rfl
           let q1351 := Oom.L (Nat.card Bool * Nat.card (Fin c.k))
           have q1352 := Oom.fuse_left _ _ _ _ _ _ q1350 q1351 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1353 := Oom.fuse_cancel _ _ _ _ _ _ q1352 (Oom.L (Nat.card (Bool × Fin c.k))) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1354 := Oom.fuse_both _ _ _ _ _ _ q1353 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1357 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card Bool * Nat.card (Fin c.k)))
           have q1359 := fun (q1355 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1351 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin c.k))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)))))
             (q1356 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1351 Oom.dotZ))) => And.left q1357 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1351 _ _ _
             (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1355) q1356
           have q1360 := Oom.fuse_left _ _ _ _ _ _ q1350 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1361 := Oom.fuse_left _ _ _ _ _ _ q1360 (Oom.L (Nat.card (Fin c.k))) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1362 := Oom.fuse_cancel _ _ _ _ _ _ q1361 q1351 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1363 := Oom.fuse_both _ _ _ _ _ _ q1362 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1364 := Oom.fuse_cancel _ _ _ _ _ _ q50 q738 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1365 := Oom.fuse_left _ _ _ _ _ _ q1364 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1366 := Oom.fuse_cancel _ _ _ _ _ _ q1365 (Oom.L (Nat.card (Fin c.k))) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1367 := Oom.fuse_both _ _ _ _ _ _ q1366 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1368 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin c.k))
           have q1369 := Oom.fuse_cancel _ _ _ _ _ _ q1364 (Oom.L c.k) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1370 := Oom.fuse_both _ _ _ _ _ _ q1369 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1371 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.k) (Oom.dot (Int.ofNat 1) q738 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (Scale.k_upper c))
           have q1372 := Oom.fuse_pos _ _ _ _ _ _ q1370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1371
           have q1373 := Oom.fuse_left _ _ _ _ _ _ q1350 (Oom.L c.k) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1374 := Oom.fuse_cancel _ _ _ _ _ _ q1373 (Oom.L (Nat.card (Fin c.k))) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1375 := Oom.fuse_both _ _ _ _ _ _ q1374 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1376 := Oom.fuse_neg _ _ _ _ _ _ q1375 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1372
           have q1377 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin c.k))) (Oom.dot (Int.ofNat 1) (Oom.L c.k) Oom.dotZ)))) _ q1368 q1376
           have q1378 := Oom.fuse_pos _ _ _ _ _ _ q1367 rfl rfl rfl true _ q1254 (Oom.FM.Forward.toHolds _ _ q1377)
           have q1379 := Oom.fuse_neg _ _ _ _ _ _ q1363 rfl rfl rfl false false q1378
           have q1380 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 61)
           have q1381 := Oom.fuse_cancel _ _ _ _ _ _ q1380 q738 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1382 := Oom.fuse_both _ _ _ _ _ _ q1381 Oom.dotU (Int.negSucc 1) (Int.negSucc 58) (Int.negSucc 0) rfl
           have q1383 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q810 q819)
           have q1384 := Oom.fuse_pos _ _ _ _ _ _ q1382 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1383
           have q1385 := Oom.fuse_cancel _ _ _ _ _ _ q1350 q1351 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1386 := Oom.fuse_both _ _ _ _ _ _ q1385 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
           have q1387 := Oom.fuse_neg _ _ _ _ _ _ q1386 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1384
           have q1388 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1359 q1379 q1387)
           have q1389 := Oom.fuse_cancel _ _ _ _ _ _ q1364 q1351 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1390 := Oom.fuse_both _ _ _ _ _ _ q1389 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
           have q1391 := Oom.fuse_pos _ _ _ _ _ _ q1390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1388
           have q1392 := Oom.fuse_neg _ _ _ _ _ _ q1354 rfl rfl rfl false false q1391
           have q1393 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Bool × Fin c.k))) (Oom.dot (Int.ofNat 1) q1351 Oom.dotZ)))) _ q1349 q1392
           have q1394 := Oom.fuse_pos _ _ _ _ _ _ q1335 rfl rfl rfl true _ q1348 (Oom.FM.Forward.toHolds _ _ q1393)
           have q1395 := Oom.fuse_left _ _ _ _ _ _ q1060 (Oom.L (Nat.card (Bool × Fin c.k))) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1396 := Oom.fuse_cancel _ _ _ _ _ _ q1395 q1062 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1397 := Oom.fuse_both _ _ _ _ _ _ q1396 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
           have q1398 := Oom.fuse_neg _ _ _ _ _ _ q1397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1394
           have q1399 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1062 (Oom.dot (Int.ofNat 1) q1320 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.negSucc 0) q1062 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Bool × Fin c.k))) Oom.dotZ)))) _ (And.left q1066) q1331 q1398
           have q1400 := Oom.fuse_cancel _ _ _ _ _ _ q1214 q1062 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1401 := Oom.fuse_both _ _ _ _ _ _ q1400 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
           have q1402 := Oom.fuse_pos _ _ _ _ _ _ q1401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1399)
           have q1403 := Oom.fuse_neg _ _ _ _ _ _ q1065 rfl rfl rfl false false q1402
           have q1404 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1007 (Oom.dot (Int.ofNat 1) q1062 Oom.dotZ)))) _ q1059 q1403
           let q1406 := Oom.L (Nat.clog 2 c.h)
           let q1407 := Oom.dot (Int.ofNat 1) q738 (Oom.dot (Int.ofNat 1) q116 Oom.dotZ)
           let q1408 := Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1406 q1407)
           let q1410 := Oom.dot (Int.negSucc 0) q738 (Oom.dot (Int.negSucc 0) q116 Oom.dotZ)
           have q1425 := Oom.fuse_cancel _ _ _ _ _ _ q50 q116 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1426 := Oom.fuse_cancel _ _ _ _ _ _ q1425 q738 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1427 := Oom.fuse_cancel _ _ _ _ _ _ q1426 q1406 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1428 := Oom.fuse_both _ _ _ _ _ _ q1427 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
           have q1432 := fun (q1405 : Oom.Miss false q1408 → False) (q1409 : Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot
             (Int.ofNat 1) q1406 q1410)) → Oom.Miss true q789 → Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q877 → Oom.Miss true q879 → Oom.Miss true q880 → Oom.Miss true q1010 → Oom.Miss true q1012 → Oom.Miss true q1013 → Oom.Miss true q1014 → False)
             (q1411 : Oom.Miss true q789) (q1412 : Oom.Miss true q419) (q1413 : Oom.Miss true q608) (q1414 : Oom.Miss true q972) (q1415 : Oom.Miss true q877) (q1416 : Oom.Miss true q879) (q1417 : Oom.Miss true q880)
             (q1418 : Oom.Miss true q1010) (q1419 : Oom.Miss true q1012) (q1420 : Oom.Miss true q1013) (q1421 : Oom.Miss true q1014) => have q1423 := (fun (q1422 : Oom.Miss false q1408) => q1405 q1422 :); have q1431 := (fun
             (q1424 : Oom.Holds false q1408) => have q1429 := (Oom.fuse_pos _ _ _ _ _ _ q1428 rfl rfl rfl true _ Oom.miss_zero q1424 :); (q1409 q1429 q1411 q1412 q1413 q1414 q1415 q1416 q1417 q1418 q1419 q1420 q1421 :) :);
             (Oom.pivot _ _ q1423 q1431 :)
           have q1433 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.h_eq c)))
           have q1434 := Oom.fuse_right _ _ _ _ _ _ q44 q116 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1435 := Oom.fuse_right _ _ _ _ _ _ q1434 q738 (Int.ofNat 1) (Int.negSucc 0) rfl
           let q1436 := Oom.L (Nat.clog 2 (c.p ^ shield 10000))
           have q1437 := Oom.fuse_left _ _ _ _ _ _ q1435 q1436 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1438 := Oom.fuse_cancel _ _ _ _ _ _ q1437 q1406 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1439 := Oom.fuse_both _ _ _ _ _ _ q1438 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) rfl
           let q1441 := Oom.L (Nat.clog 2 c.p * shield 10000)
           let q1442 := Oom.L (Nat.clog 2 c.p)
           have q1445 := fun (q1440 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1441 (Oom.dot (Int.ofNat 1) (Oom.L (shield 10000)) (Oom.dot (Int.ofNat 1) q1442 Oom.dotZ))))) (q1443 : Oom.Miss false (Oom.dot
             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1441 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1441 _ _ _ (@Oom.Order.step _ _ q1442 _ _ _ rfl) rfl) q1440) q1443
           have q1446 := Oom.fuse_left _ _ _ _ _ _ q1435 q1442 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1447 := Oom.fuse_left _ _ _ _ _ _ q1446 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1448 := Oom.fuse_cancel _ _ _ _ _ _ q1447 q1441 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1449 := Oom.fuse_both _ _ _ _ _ _ q1448 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
           have q1450 := Oom.fuse_left _ _ _ _ _ _ q50 q116 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1451 := Oom.fuse_left _ _ _ _ _ _ q1450 q738 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1452 := Oom.fuse_left _ _ _ _ _ _ q1451 q1442 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1453 := Oom.fuse_cancel _ _ _ _ _ _ q1452 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1454 := Oom.fuse_both _ _ _ _ _ _ q1453 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
           have q1455 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.p_eq c)))
           have q1456 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dp))
           have q1457 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dp_eq c))
           let q1459 := Oom.L (c.M * c.S)
           have q1461 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
           have q1463 := fun (q1458 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1459 (Oom.dot (Int.ofNat 1) (Oom.L c.S) (Oom.dot (Int.ofNat 1) q738 Oom.dotZ))))) (q1460 : Oom.Miss false (Oom.dot
             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1459 Oom.dotZ))) => And.left q1461 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1459 _ _ _ (@Oom.Order.step _ _ q738 _ _ _ rfl) rfl) q1458) q1460
           have q1464 := Oom.fuse_cancel _ _ _ _ _ _ q1434 q738 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1465 := Oom.fuse_left _ _ _ _ _ _ q1464 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1466 := Oom.fuse_cancel _ _ _ _ _ _ q1465 q1459 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1467 := Oom.fuse_both _ _ _ _ _ _ q1466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1468 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
           have q1469 := Oom.fuse_left _ _ _ _ _ _ q1434 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1470 := Oom.fuse_cancel _ _ _ _ _ _ q1469 (Oom.L c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1471 := Oom.fuse_both _ _ _ _ _ _ q1470 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1472 := Oom.fuse_cancel _ _ _ _ _ _ q1425 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1473 := Oom.fuse_both _ _ _ _ _ _ q1472 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1474 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS :))
           have q1475 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.ofNat 1) q116 Oom.dotZ)) :) q1474
           have q1476 := Oom.fuse_pos _ _ _ _ _ _ q1473 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1475
           have q1477 := Oom.fuse_neg _ _ _ _ _ _ q1471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1476
           have q1478 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.S) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) Oom.dotZ))) :) _ q1468 q1477
           have q1479 := Oom.fuse_cancel _ _ _ _ _ _ q1425 (Oom.L c.S) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1480 := Oom.fuse_both _ _ _ _ _ _ q1479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1481 := Oom.fuse_pos _ _ _ _ _ _ q1480 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1478)
           have q1482 := Oom.fuse_neg _ _ _ _ _ _ q1467 rfl rfl rfl false false q1481
           have q1483 := Oom.fuse_cancel _ _ _ _ _ _ q1450 q738 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1484 := Oom.fuse_both _ _ _ _ _ _ q1483 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
           have q1485 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
           have q1486 := Oom.fuse_right _ _ _ _ _ _ q1485 q86 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999) rfl
           have q1487 := Oom.fuse_cancel _ _ _ _ _ _ q1486 q116 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1488 := Oom.fuse_both _ _ _ _ _ _ q1487 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
           have q1489 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000) (Int.ofNat 1)
           have q1490 := Oom.fuse_right _ _ _ _ _ _ q1489 q56 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999999999999999999999) rfl
           have q1491 := Oom.fuse_cancel _ _ _ _ _ _ q1490 q86 (Int.negSucc 49999999999999999) (Int.ofNat 1) rfl
           have q1492 := Oom.fuse_both _ _ _ _ _ _ q1491 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
           have q1493 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000) (Int.ofNat 1)
           have q1494 := Oom.fuse_right _ _ _ _ _ _ q1493 q25 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999) rfl
           have q1495 := Oom.fuse_cancel _ _ _ _ _ _ q1494 q56 (Int.negSucc 49999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q1496 := Oom.fuse_both _ _ _ _ _ _ q1495 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
           have q1497 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000003)
           have q1498 := Oom.fuse_cancel _ _ _ _ _ _ q1497 q25 (Int.negSucc 49999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q1499 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000002)
           have q1500 := Oom.fuse_both _ _ _ _ _ _ q1498 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1499
           have q1501 := Oom.fuse_pos _ _ _ _ _ _ q1500 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1183
           have q1502 := Oom.fuse_pos _ _ _ _ _ _ q1496 rfl rfl rfl true _ q1501 q1134
           have q1503 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q104 q114)
           have q1504 := Oom.fuse_pos _ _ _ _ _ _ q1492 rfl rfl rfl true _ q1502 q1503
           have q1505 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q134 q144)
           have q1506 := Oom.fuse_pos _ _ _ _ _ _ q1488 rfl rfl rfl true _ q1504 q1505
           have q1507 := Oom.fuse_pos _ _ _ _ _ _ q1484 rfl rfl rfl true _ q1506 q1383
           have q1508 := Oom.fuse_cancel _ _ _ _ _ _ q1435 q1459 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1509 := Oom.fuse_both _ _ _ _ _ _ q1508 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
           have q1510 := Oom.fuse_neg _ _ _ _ _ _ q1509 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1507
           have q1511 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1463 q1482 q1510)
           have q1512 := Oom.fuse_cancel _ _ _ _ _ _ q1426 q1459 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1513 := Oom.fuse_both _ _ _ _ _ _ q1512 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1514 := Oom.fuse_pos _ _ _ _ _ _ q1513 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1511
           have q1515 := Oom.fuse_left _ _ _ _ _ _ q1435 q1459 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1516 := Oom.fuse_cancel _ _ _ _ _ _ q1515 (Oom.L c.dp) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1517 := Oom.fuse_both _ _ _ _ _ _ q1516 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1518 := Oom.fuse_neg _ _ _ _ _ _ q1517 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1514
           have q1519 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dp) (Oom.dot (Int.ofNat 1) q1459 Oom.dotZ)))) _ q1457 q1518
           have q1520 := Oom.fuse_cancel _ _ _ _ _ _ q1426 (Oom.L c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1521 := Oom.fuse_both _ _ _ _ _ _ q1520 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1522 := Oom.fuse_pos _ _ _ _ _ _ q1521 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1519)
           have q1523 := Oom.fuse_left _ _ _ _ _ _ q1435 (Oom.L c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
           let q1524 := Oom.L (Nat.clog 2 (2 ^ c.dp))
           have q1525 := Oom.fuse_cancel _ _ _ _ _ _ q1523 q1524 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1526 := Oom.fuse_both _ _ _ _ _ _ q1525 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1527 := Oom.fuse_neg _ _ _ _ _ _ q1526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1522
           have q1528 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1524 (Oom.dot (Int.ofNat 1) (Oom.L c.dp) Oom.dotZ)))) _ q1456 q1527
           have q1529 := Oom.fuse_cancel _ _ _ _ _ _ q1426 q1524 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1530 := Oom.fuse_both _ _ _ _ _ _ q1529 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1531 := Oom.fuse_pos _ _ _ _ _ _ q1530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1528)
           have q1532 := Oom.fuse_left _ _ _ _ _ _ q1435 q1524 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1533 := Oom.fuse_cancel _ _ _ _ _ _ q1532 q1442 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1534 := Oom.fuse_both _ _ _ _ _ _ q1533 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1535 := Oom.fuse_neg _ _ _ _ _ _ q1534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1531
           have q1536 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1442 (Oom.dot (Int.ofNat 1) q1524 Oom.dotZ)))) _ q1455 q1535
           have q1537 := Oom.fuse_cancel _ _ _ _ _ _ q1426 q1442 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1538 := Oom.fuse_both _ _ _ _ _ _ q1537 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1539 := Oom.fuse_pos _ _ _ _ _ _ q1538 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1536)
           have q1540 := Oom.fuse_pos _ _ _ _ _ _ q1454 rfl rfl rfl true _ q1539 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 10000 (@shield_eq _) 14 (@Eq.refl Bool true)))
           have q1541 := Oom.fuse_neg _ _ _ _ _ _ q1449 rfl rfl rfl false false q1540
           have q1542 := Oom.fuse_both _ _ _ _ _ _ q1483 Oom.dotU (Int.negSucc 14) (Int.negSucc 58) (Int.negSucc 73) rfl
           have q1543 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
           have q1544 := Oom.fuse_right _ _ _ _ _ _ q1543 q86 (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999) rfl
           have q1545 := Oom.fuse_cancel _ _ _ _ _ _ q1544 q116 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1546 := Oom.fuse_both _ _ _ _ _ _ q1545 Oom.dotU (Int.negSucc 73) (Int.ofNat 0) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 73))
           have q1547 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000) (Int.ofNat 1)
           have q1548 := Oom.fuse_right _ _ _ _ _ _ q1547 q56 (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999999999999999999999) rfl
           have q1549 := Oom.fuse_cancel _ _ _ _ _ _ q1548 q86 (Int.negSucc 499999999999999999) (Int.ofNat 1) rfl
           have q1550 := Oom.fuse_both _ _ _ _ _ _ q1549 Oom.dotU (Int.negSucc 36) (Int.ofNat 0) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 36))
           have q1551 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000) (Int.ofNat 1)
           have q1552 := Oom.fuse_right _ _ _ _ _ _ q1551 q25 (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999999999999999999999999999999999999999) rfl
           have q1553 := Oom.fuse_cancel _ _ _ _ _ _ q1552 q56 (Int.negSucc 499999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q1554 := Oom.fuse_both _ _ _ _ _ _ q1553 Oom.dotU (Int.negSucc 36) (Int.ofNat 0) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 36))
           have q1555 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000) (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000037)
           have q1556 := Oom.fuse_cancel _ _ _ _ _ _ q1555 q25 (Int.negSucc 499999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q1557 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000036)
           have q1558 := Oom.fuse_both _ _ _ _ _ _ q1556 Oom.dotU (Int.negSucc 36) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1557
           have q1559 := Oom.fuse_pos _ _ _ _ _ _ q1558 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1183
           have q1560 := Oom.fuse_pos _ _ _ _ _ _ q1554 rfl rfl rfl true _ q1559 q1134
           have q1561 := Oom.fuse_pos _ _ _ _ _ _ q1550 rfl rfl rfl true _ q1560 q1503
           have q1562 := Oom.fuse_pos _ _ _ _ _ _ q1546 rfl rfl rfl true _ q1561 q1505
           have q1563 := Oom.fuse_pos _ _ _ _ _ _ q1542 rfl rfl rfl true _ q1562 q1383
           have q1564 := Oom.fuse_cancel _ _ _ _ _ _ q1435 q1441 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1565 := Oom.fuse_both _ _ _ _ _ _ q1564 Oom.dotU (Int.negSucc 0) (Int.ofNat 14) (Int.negSucc 14) rfl
           have q1566 := Oom.fuse_neg _ _ _ _ _ _ q1565 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1563
           have q1567 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1445 q1541 q1566)
           have q1568 := Oom.fuse_cancel _ _ _ _ _ _ q1426 q1441 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1569 := Oom.fuse_both _ _ _ _ _ _ q1568 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
           have q1570 := Oom.fuse_pos _ _ _ _ _ _ q1569 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1567
           have q1571 := Oom.fuse_left _ _ _ _ _ _ q1435 q1441 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1572 := Oom.fuse_cancel _ _ _ _ _ _ q1571 q1436 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1573 := Oom.fuse_both _ _ _ _ _ _ q1572 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
           have q1574 := Oom.fuse_neg _ _ _ _ _ _ q1573 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1570
           have q1575 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1436 (Oom.dot (Int.ofNat 1) q1441 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q1574
           have q1576 := Oom.fuse_cancel _ _ _ _ _ _ q1426 q1436 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1577 := Oom.fuse_both _ _ _ _ _ _ q1576 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
           have q1578 := Oom.fuse_pos _ _ _ _ _ _ q1577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1575)
           have q1579 := Oom.fuse_neg _ _ _ _ _ _ q1439 rfl rfl rfl false false q1578
           have q1580 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1406 (Oom.dot (Int.ofNat 1) q1436 Oom.dotZ)))) _ q1433 q1579
           let q1582 := Oom.L (Nat.clog 2 f.d)
           let q1583 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1582 (Oom.dot (Int.ofNat 1) q1406 Oom.dotZ))
           let q1585 := Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) q1582 q1410)
           have q1601 := Oom.fuse_right _ _ _ _ _ _ q1451 q1406 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1602 := Oom.fuse_cancel _ _ _ _ _ _ q1601 q1582 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1603 := Oom.fuse_both _ _ _ _ _ _ q1602 Oom.dotU (Int.negSucc 13) (Int.ofNat 0) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
           have q1607 := fun (q1581 : Oom.Miss false q1583 → False)
             (q1584 : Oom.Miss true q1585 → Oom.Miss true q789 → Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q877 → Oom.Miss true q879 → Oom.Miss true q880 → Oom.Miss true q1010 → Oom.Miss true q1012 → Oom.Miss true q1013 → Oom.Miss true q1014 → False)
             (q1586 : Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) q1406 q1410))) (q1587 : Oom.Miss true q789) (q1588 : Oom.Miss true q419) (q1589 : Oom.Miss true q608) (q1590 : Oom.Miss true q972)
             (q1591 : Oom.Miss true q877) (q1592 : Oom.Miss true q879) (q1593 : Oom.Miss true q880) (q1594 : Oom.Miss true q1010) (q1595 : Oom.Miss true q1012) (q1596 : Oom.Miss true q1013) (q1597 : Oom.Miss true q1014) =>
             have q1599 := (fun (q1598 : Oom.Miss false q1583) => q1581 q1598 :); have q1606 := (fun (q1600 : Oom.Holds false q1583) => have q1604 := (Oom.fuse_pos _ _ _ _ _ _ q1603 (@Eq.refl Bool true) (@Eq.refl Bool true)
             (@Eq.refl Bool true) true _ q1586 q1600 :); (q1584 q1604 q1587 q1588 q1589 q1590 q1591 q1592 q1593 q1594 q1595 q1596 q1597 :) :); (Oom.pivot _ _ q1599 q1606 :)
           have q1608 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (@Focus.d_top c f))
           let q1610 := c.s ^ shield 104
           let q1611 := Nat.clog 2 q1610
           let q1612 := Oom.L q1611
           let q1613 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q1612 (Oom.dot (Int.ofNat 1) q116 Oom.dotZ))
           let q1615 := Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) q1612 q1410)
           have q1631 := Oom.fuse_left _ _ _ _ _ _ q1425 q738 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1632 := Oom.fuse_cancel _ _ _ _ _ _ q1631 q1612 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1633 := Oom.fuse_both _ _ _ _ _ _ q1632 Oom.dotU (Int.negSucc 13) (Int.ofNat 7) (Int.negSucc 6) rfl
           have q1637 := fun (q1609 : Oom.Miss false q1613 → False)
             (q1614 : Oom.Miss true q1585 → Oom.Miss true q1615 → Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q877 → Oom.Miss true q879 → Oom.Miss true q880 → Oom.Miss true q1010 → Oom.Miss true q1012 → Oom.Miss true q1013 → Oom.Miss true q1014 → False)
             (q1616 : Oom.Miss true q1585) (q1617 : Oom.Miss true q789) (q1618 : Oom.Miss true q419) (q1619 : Oom.Miss true q608) (q1620 : Oom.Miss true q972) (q1621 : Oom.Miss true q877) (q1622 : Oom.Miss true q879)
             (q1623 : Oom.Miss true q880) (q1624 : Oom.Miss true q1010) (q1625 : Oom.Miss true q1012) (q1626 : Oom.Miss true q1013) (q1627 : Oom.Miss true q1014) => have q1629 := (fun (q1628 : Oom.Miss false q1613) => q1609 q1628 :);
             have q1636 := (fun (q1630 : Oom.Holds false q1613) => have q1634 := (Oom.fuse_pos _ _ _ _ _ _ q1633 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1617 q1630 :);
             (q1614 q1616 q1634 q1618 q1619 q1620 q1621 q1622 q1623 q1624 q1625 q1626 q1627 :) :); (Oom.pivot _ _ q1629 q1636 :)
           let q1639 := Oom.L (Nat.clog 2 c.s * shield 104)
           have q1642 := fun (q1638 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1639 (Oom.dot (Int.ofNat 1) (Oom.L (shield 104)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.s)) Oom.dotZ)))))
             (q1640 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1639 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1639 _ _ _
             (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1638) q1640
           have q1643 := Oom.fuse_left _ _ _ _ _ _ q1434 (Oom.L (Nat.clog 2 c.s)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1644 := Oom.fuse_left _ _ _ _ _ _ q1643 (Oom.L (shield 104)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1645 := Oom.fuse_cancel _ _ _ _ _ _ q1644 q1639 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1646 := Oom.fuse_both _ _ _ _ _ _ q1645 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
           have q1647 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.s_eq c)))
           have q1648 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.S))
           have q1649 := Oom.fuse_left _ _ _ _ _ _ q1434 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1650 := Oom.fuse_cancel _ _ _ _ _ _ q1649 (Oom.L (Nat.clog 2 (2 ^ c.S)) :) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1651 := Oom.fuse_both _ _ _ _ _ _ q1650 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1652 := Oom.fuse_neg _ _ _ _ _ _ q1651 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1481
           have q1653 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.S))) (Oom.dot (Int.ofNat 1) (Oom.L c.S) Oom.dotZ))) :) _ q1648 q1652
           have q1654 := Oom.fuse_cancel _ _ _ _ _ _ q1425 (Oom.L (Nat.clog 2 (2 ^ c.S)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1655 := Oom.fuse_both _ _ _ _ _ _ q1654 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1656 := Oom.fuse_pos _ _ _ _ _ _ q1655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1653)
           have q1657 := Oom.fuse_left _ _ _ _ _ _ q1434 (Oom.L (Nat.clog 2 (2 ^ c.S)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1658 := Oom.fuse_cancel _ _ _ _ _ _ q1657 (Oom.L (Nat.clog 2 c.s)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1659 := Oom.fuse_both _ _ _ _ _ _ q1658 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1660 := Oom.fuse_neg _ _ _ _ _ _ q1659 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1656
           have q1661 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.s)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ c.S))) Oom.dotZ))) :) _ q1647 q1660
           have q1662 := Oom.fuse_cancel _ _ _ _ _ _ q1425 (Oom.L (Nat.clog 2 c.s)) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1663 := Oom.fuse_both _ _ _ _ _ _ q1662 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1664 := Oom.fuse_pos _ _ _ _ _ _ q1663 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1661)
           have q1665 := Oom.fuse_left _ _ _ _ _ _ q1450 (Oom.L (Nat.clog 2 c.s)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1666 := Oom.fuse_cancel _ _ _ _ _ _ q1665 (Oom.L (shield 104)) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1667 := Oom.fuse_both _ _ _ _ _ _ q1666 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1668 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 104)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 104) 7 rfl)
           have q1669 := Oom.fuse_pos _ _ _ _ _ _ q1667 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1664 q1668
           have q1670 := Oom.fuse_neg _ _ _ _ _ _ q1646 rfl rfl rfl false false q1669
           have q1671 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
           have q1672 := Oom.fuse_right _ _ _ _ _ _ q1671 q86 (Int.negSucc 999999999999999999) (Int.negSucc 124999999999999999) rfl
           have q1673 := Oom.fuse_cancel _ _ _ _ _ _ q1672 q116 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1674 := Oom.fuse_both _ _ _ _ _ _ q1673 Oom.dotU (Int.negSucc 7) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 7))
           have q1675 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000) (Int.ofNat 1)
           have q1676 := Oom.fuse_right _ _ _ _ _ _ q1675 q56 (Int.negSucc 999999999999999999) (Int.negSucc 124999999999999999999999999999999999) rfl
           have q1677 := Oom.fuse_cancel _ _ _ _ _ _ q1676 q86 (Int.negSucc 124999999999999999) (Int.ofNat 1) rfl
           have q1678 := Oom.fuse_both _ _ _ _ _ _ q1677 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1679 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000000000000000000000) (Int.ofNat 1)
           have q1680 := Oom.fuse_right _ _ _ _ _ _ q1679 q25 (Int.negSucc 999999999999999999) (Int.negSucc 124999999999999999999999999999999999999999999999999999) rfl
           have q1681 := Oom.fuse_cancel _ _ _ _ _ _ q1680 q56 (Int.negSucc 124999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q1682 := Oom.fuse_both _ _ _ _ _ _ q1681 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1683 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000000000000000000000000000000000000000) (Int.ofNat 125000000000000000000000000000000000000000000000000000000000000000000001)
           have q1684 := Oom.fuse_cancel _ _ _ _ _ _ q1683 q25 (Int.negSucc 124999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q1685 := @Eq.refl ℤ (Int.negSucc 125000000000000000000000000000000000000000000000000000000000000000000000)
           have q1686 := Oom.fuse_both _ _ _ _ _ _ q1684 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1685
           have q1687 := Oom.fuse_pos _ _ _ _ _ _ q1686 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1183
           have q1688 := Oom.fuse_pos _ _ _ _ _ _ q1682 rfl rfl rfl true _ q1687 q1134
           have q1689 := Oom.fuse_pos _ _ _ _ _ _ q1678 rfl rfl rfl true _ q1688 q1503
           have q1690 := Oom.fuse_pos _ _ _ _ _ _ q1674 rfl rfl rfl true _ q1689 q1505
           have q1691 := Oom.fuse_cancel _ _ _ _ _ _ q1434 q1639 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1692 := Oom.fuse_both _ _ _ _ _ _ q1691 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) rfl
           have q1693 := Oom.fuse_neg _ _ _ _ _ _ q1692 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1690
           have q1694 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1642 q1670 q1693)
           have q1695 := Oom.fuse_cancel _ _ _ _ _ _ q1425 q1639 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1696 := Oom.fuse_both _ _ _ _ _ _ q1695 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
           have q1697 := Oom.fuse_pos _ _ _ _ _ _ q1696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1694
           have q1698 := Oom.fuse_left _ _ _ _ _ _ q1434 q1639 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1699 := Oom.fuse_cancel _ _ _ _ _ _ q1698 q1612 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1700 := Oom.fuse_both _ _ _ _ _ _ q1699 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
           have q1701 := Oom.fuse_neg _ _ _ _ _ _ q1700 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1697
           have q1702 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1612 (Oom.dot (Int.ofNat 1) q1639 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1611 _ (@Oom.C.pow _ _)) q1701
           let q1704 := Oom.L (Nat.clog 2 f.d + q1611)
           let q1719 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q1704 q1407)
           have q1724 := Oom.fuse_right _ _ _ _ _ _ q628 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1725 := Oom.fuse_left _ _ _ _ _ _ q1724 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q1726 := Oom.fuse_left _ _ _ _ _ _ q1725 q604 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q1727 := Oom.fuse_right _ _ _ _ _ _ q1726 q738 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q1728 := Oom.fuse_left _ _ _ _ _ _ q1727 q873 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1729 := Oom.fuse_cancel _ _ _ _ _ _ q1728 q1704 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1730 := Oom.fuse_both _ _ _ _ _ _ q1729 Oom.dotU (Int.ofNat 6) (Int.ofNat 15) (Int.ofNat 21) rfl
           have q1732 := Oom.fuse_left _ _ _ _ _ _ q1728 q1007 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1733 := Oom.fuse_cancel _ _ _ _ _ _ q1732 q1704 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1734 := Oom.fuse_both _ _ _ _ _ _ q1733 Oom.dotU (Int.ofNat 5) (Int.ofNat 15) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
           have q1738 := fun (q1703 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1704 (Oom.dot (Int.ofNat 1) q1582 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1704
             (Oom.dot (Int.ofNat 1) q1612 Oom.dotZ))) → False) (q1705 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q877 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
             (Int.ofNat 1) q1704 q876)) → Oom.Miss true q880 → Oom.Miss true q1010 → Oom.Miss true q1012 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1704 q1011)) → Oom.Miss true q1014 → False)
             (q1706 : Oom.Miss true q1585) (q1707 : Oom.Miss true q1615) (q1708 : Oom.Miss true q419) (q1709 : Oom.Miss true q608) (q1710 : Oom.Miss true q972) (q1711 : Oom.Miss true q877) (q1712 : Oom.Miss true q879)
             (q1713 : Oom.Miss true q880) (q1714 : Oom.Miss true q1010) (q1715 : Oom.Miss true q1012) (q1716 : Oom.Miss true q1013) (q1717 : Oom.Miss true q1014) => have q1722 := (fun (q1718 : Oom.Miss false q1719) =>
             have q1720 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1704 (Oom.dot (Int.ofNat 1) q1582 Oom.dotZ))) q1719 q1585 (@Oom.fuse_both _ _ _ _ _ _
             (@Oom.fuse_cancel _ _ _ _ q1407 _ (@Oom.fuse_left _ _ _ _ q1407 q1410 q1435 q1582 _ _ (@Eq.refl ℤ (Int.ofNat 1))) q1704 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
             (Int.negSucc 13))) rfl rfl rfl false false q1706 q1718 :); have q1721 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1704 (Oom.dot
             (Int.ofNat 1) q1612 Oom.dotZ))) q1719 q1615 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1407 _ (@Oom.fuse_left _ _ _ _ q1407 q1410 q1435 q1612 _ _ (@Eq.refl ℤ (Int.ofNat 1))) q1704 _ _ (@Eq.refl ℤ
             (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 13))) rfl rfl rfl false false q1707 q1718 :); (q1703 q1720 q1721 :) :); have q1737 := (fun (q1723 : Oom.Holds false q1719) =>
             have q1731 := (Oom.fuse_pos _ _ _ _ _ _ q1730 rfl rfl rfl true _ q1712 q1723 :); have q1735 := (Oom.fuse_pos _ _ _ _ _ _ q1734 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1716 q1723 :);
             (q1705 q1708 q1709 q1710 q1711 q1731 q1713 q1714 q1715 q1735 q1717 :) :); (Oom.pivot _ _ q1722 q1737 :)
           have q1739 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 f.d + q1611))
           let q1741 := Oom.L (Nat.clog 2 f.w)
           let q1742 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1741 (Oom.dot (Int.ofNat 1) q1704 Oom.dotZ))
           let q1744 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1741 q876)
           let q1745 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1741 q1011)
           have q1759 := Oom.fuse_right _ _ _ _ _ _ q987 q1704 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1760 := Oom.fuse_cancel _ _ _ _ _ _ q1759 q1741 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1761 := Oom.fuse_both _ _ _ _ _ _ q1760 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
           have q1763 := Oom.fuse_left _ _ _ _ _ _ q987 q1007 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1764 := Oom.fuse_right _ _ _ _ _ _ q1763 q1704 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1765 := Oom.fuse_cancel _ _ _ _ _ _ q1764 q1741 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1766 := Oom.fuse_both _ _ _ _ _ _ q1765 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
           have q1770 := fun (q1740 : Oom.Miss false q1742 → False)
             (q1743 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q877 → Oom.Miss true q1744 → Oom.Miss true q880 → Oom.Miss true q1010 → Oom.Miss true q1012 → Oom.Miss true q1745 → Oom.Miss true q1014 → False)
             (q1746 : Oom.Miss true q419) (q1747 : Oom.Miss true q608) (q1748 : Oom.Miss true q972) (q1749 : Oom.Miss true q877) (q1750 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1704 q876)))
             (q1751 : Oom.Miss true q880) (q1752 : Oom.Miss true q1010) (q1753 : Oom.Miss true q1012) (q1754 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1704 q1011))) (q1755 : Oom.Miss true q1014) =>
             have q1757 := (fun (q1756 : Oom.Miss false q1742) => q1740 q1756 :); have q1769 := (fun (q1758 : Oom.Holds false q1742) => have q1762 := (Oom.fuse_pos _ _ _ _ _ _ q1761 (@Eq.refl Bool true) (@Eq.refl Bool true)
             (@Eq.refl Bool true) true _ q1750 q1758 :); have q1767 := (Oom.fuse_pos _ _ _ _ _ _ q1766 rfl rfl rfl true _ q1754 q1758 :); (q1743 q1746 q1747 q1748 q1749 q1762 q1751 q1752 q1753 q1767 q1755 :) :);
             (Oom.pivot _ _ q1757 q1769 :)
           have q1771 := Oom.Laws.L_leRow _ _ (@Oom.Push.cLog _ _ (@Oom.eq_le _ _ (@Focus.w_eq c f)))
           have q1772 := Oom.fuse_right _ _ _ _ _ _ q44 q1704 (Int.ofNat 1) (Int.negSucc 0) rfl
           let q1773 := f.d * q1610
           have q1774 := Oom.fuse_left _ _ _ _ _ _ q1772 (Oom.L (Nat.clog 2 q1773)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1775 := Oom.fuse_cancel _ _ _ _ _ _ q1774 q1741 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1776 := Oom.fuse_both _ _ _ _ _ _ q1775 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1777 := Oom.fuse_cancel _ _ _ _ _ _ q50 q1704 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1778 := Oom.fuse_cancel _ _ _ _ _ _ q1777 (Oom.L (Nat.clog 2 q1773)) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1779 := Oom.fuse_both _ _ _ _ _ _ q1778 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1780 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q1773)) (Oom.dot (Int.ofNat 1) q1704 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ q1610))
           have q1781 := Oom.fuse_pos _ _ _ _ _ _ q1779 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1780
           have q1782 := Oom.fuse_neg _ _ _ _ _ _ q1776 rfl rfl rfl false false q1781
           have q1783 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1741 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q1773)) Oom.dotZ)))) _ q1771 q1782
           let q1785 := Nat.clog 2 (c.r0 ^ shield 1000)
           let q1786 := Oom.L q1785
           let q1787 := Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q1786 (Oom.dot (Int.ofNat 1) q821 Oom.dotZ))
           have q1802 := Oom.fuse_right _ _ _ _ _ _ q986 q821 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1803 := Oom.fuse_left _ _ _ _ _ _ q1802 q873 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1804 := Oom.fuse_left _ _ _ _ _ _ q1803 q1007 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q1805 := Oom.fuse_cancel _ _ _ _ _ _ q1804 q1786 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1806 := Oom.fuse_both _ _ _ _ _ _ q1805 Oom.dotU (Int.ofNat 5) (Int.ofNat 10) (Int.ofNat 15) rfl
           have q1810 := fun (q1784 : Oom.Miss false q1787 → False)
             (q1788 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q877 → Oom.Miss true q1744 → Oom.Miss true q880 → Oom.Miss true q1010 → Oom.Miss true q1012 → Oom.Miss true q1745 → Oom.Miss true (Oom.dot
             (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1786 q1011)) → False) (q1789 : Oom.Miss true q419) (q1790 : Oom.Miss true q608) (q1791 : Oom.Miss true q972) (q1792 : Oom.Miss true q877) (q1793 : Oom.Miss true q1744)
             (q1794 : Oom.Miss true q880) (q1795 : Oom.Miss true q1010) (q1796 : Oom.Miss true q1012) (q1797 : Oom.Miss true q1745) (q1798 : Oom.Miss true q1014) => have q1800 := (fun (q1799 : Oom.Miss false q1787) => q1784 q1799 :);
             have q1809 := (fun (q1801 : Oom.Holds false q1787) => have q1807 := (Oom.fuse_pos _ _ _ _ _ _ q1806 rfl rfl rfl true _ q1798 q1801 :); (q1788 q1789 q1790 q1791 q1792 q1793 q1794 q1795 q1796 q1797 q1807 :) :);
             (Oom.pivot _ _ q1800 q1809 :)
           have q1811 := Oom.fuse_right _ _ _ _ _ _ q44 q821 (Int.ofNat 1) (Int.negSucc 0) rfl
           let q1812 := Oom.L (Nat.clog 2 c.r0 * shield 1000)
           have q1813 := Oom.fuse_left _ _ _ _ _ _ q1811 q1812 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1814 := Oom.fuse_cancel _ _ _ _ _ _ q1813 q1786 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1815 := Oom.fuse_both _ _ _ _ _ _ q1814 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
           have q1819 := fun (q1816 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1812 (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.r0)) Oom.dotZ)))))
             (q1817 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1812 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1812 _ _ _
             (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1816) q1817
           have q1820 := Oom.fuse_left _ _ _ _ _ _ q1811 (Oom.L (Nat.clog 2 c.r0)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1821 := Oom.fuse_left _ _ _ _ _ _ q1820 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1822 := Oom.fuse_cancel _ _ _ _ _ _ q1821 q1812 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1823 := Oom.fuse_both _ _ _ _ _ _ q1822 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
           have q1824 := Oom.fuse_left _ _ _ _ _ _ q50 q821 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1825 := Oom.fuse_left _ _ _ _ _ _ q1824 (Oom.L (Nat.clog 2 c.r0)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1826 := Oom.fuse_cancel _ _ _ _ _ _ q1825 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1827 := Oom.fuse_both _ _ _ _ _ _ q1826 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1828 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
           have q1829 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.R0))
           have q1830 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q1095)) (Oom.dot (Int.ofNat 1) q821 Oom.dotZ))) q1829
           have q1831 := Oom.fuse_cancel _ _ _ _ _ _ q50 q821 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1832 := Oom.fuse_cancel _ _ _ _ _ _ q1831 (Oom.L (Nat.clog 2 q1095)) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1833 := Oom.fuse_both _ _ _ _ _ _ q1832 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1834 := Oom.fuse_pos _ _ _ _ _ _ q1833 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1830
           have q1835 := Oom.fuse_left _ _ _ _ _ _ q1811 (Oom.L (Nat.clog 2 q1095)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1836 := Oom.fuse_cancel _ _ _ _ _ _ q1835 (Oom.L (Nat.clog 2 c.r0)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1837 := Oom.fuse_both _ _ _ _ _ _ q1836 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1838 := Oom.fuse_neg _ _ _ _ _ _ q1837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1834
           have q1839 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.r0)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q1095)) Oom.dotZ)))) _
             (Oom.Laws.L_leRow _ _ q1828) q1838
           have q1840 := Oom.fuse_cancel _ _ _ _ _ _ q1831 (Oom.L (Nat.clog 2 c.r0)) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1841 := Oom.fuse_both _ _ _ _ _ _ q1840 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q1842 := Oom.fuse_pos _ _ _ _ _ _ q1841 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1839)
           have q1843 := Oom.fuse_pos _ _ _ _ _ _ q1827 rfl rfl rfl true _ q1842 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1000 (@shield_eq _) 10 (@Eq.refl Bool true)))
           have q1844 := Oom.fuse_neg _ _ _ _ _ _ q1823 rfl rfl rfl false false q1843
           have q1845 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 129)
           have q1846 := Oom.fuse_cancel _ _ _ _ _ _ q1845 q738 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1847 := Oom.fuse_both _ _ _ _ _ _ q1846 Oom.dotU (Int.negSucc 69) (Int.negSucc 58) (Int.negSucc 0) rfl
           have q1848 := Oom.fuse_pos _ _ _ _ _ _ q1847 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1383
           let q1850 := Oom.L (shield 1000000000000000000 * c.M)
           have q1852 := fun (q1849 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q821 (Oom.dot (Int.negSucc 0) q1850 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
             (@Oom.Order.step _ _ q1850 q821 _ _ rfl) q1849)
           have q1853 := Oom.fuse_right _ _ _ _ _ _ q44 q738 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1854 := Oom.fuse_left _ _ _ _ _ _ q1853 q1850 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1855 := Oom.fuse_cancel _ _ _ _ _ _ q1854 q821 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1856 := Oom.fuse_both _ _ _ _ _ _ q1855 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
           have q1861 := fun (q1857 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1850 (Oom.dot (Int.negSucc 0) q738 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))))
             (q1858 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q1859 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q788)) =>
             Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1850 _ _ _ (@Oom.Order.step _ _ _ q738 _ _ rfl) rfl) q1857) q1858 q1859
           have q1862 := Oom.fuse_cancel _ _ _ _ _ _ q811 q738 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1863 := Oom.fuse_cancel _ _ _ _ _ _ q1862 q1850 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q1864 := Oom.fuse_both _ _ _ _ _ _ q1863 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
           have q1865 := Oom.fuse_neg _ _ _ _ _ _ q1864 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q818
           have q1866 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
           have q1867 := Oom.fuse_cancel _ _ _ _ _ _ q1866 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1868 := Oom.fuse_both _ _ _ _ _ _ q1867 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
           have q1869 := Oom.fuse_pos _ _ _ _ _ _ q1868 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q817
           let q1870 := Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q1850 q788)
           have q1871 := Oom.FM.Forward.constImp (Oom.Miss false q1870) _ q1869
           have q1872 := Oom.fuse_cancel _ _ _ _ _ _ q1866 q738 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1873 := Oom.fuse_both _ _ _ _ _ _ q1872 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
           have q1874 := Oom.fuse_pos _ _ _ _ _ _ q1873 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1383
           have q1875 := Oom.FM.Forward.constImp (Oom.Miss false q1870) _ q1874
           have q1876 := Oom.FM.Forward.lift3 _ _ _ _ q1861 q1865 q1871 q1875
           have q1877 := Oom.fuse_cancel _ _ _ _ _ _ q50 q738 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1878 := Oom.fuse_cancel _ _ _ _ _ _ q1877 q1850 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1879 := Oom.fuse_both _ _ _ _ _ _ q1878 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
           have q1880 := Oom.fuse_pos _ _ _ _ _ _ q1879 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1876)
           have q1881 := Oom.fuse_neg _ _ _ _ _ _ q1856 rfl rfl rfl false false q1880
           have q1882 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1852 q1881)
           have q1883 := Oom.fuse_right _ _ _ _ _ _ q50 q738 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1884 := Oom.fuse_cancel _ _ _ _ _ _ q1883 q821 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1885 := Oom.fuse_both _ _ _ _ _ _ q1884 Oom.dotU (Int.negSucc 10) (Int.negSucc 58) (Int.negSucc 69) rfl
           have q1886 := Oom.fuse_pos _ _ _ _ _ _ q1885 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1848 q1882
           have q1887 := Oom.fuse_cancel _ _ _ _ _ _ q1811 q1812 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1888 := Oom.fuse_both _ _ _ _ _ _ q1887 Oom.dotU (Int.negSucc 0) (Int.ofNat 10) (Int.negSucc 10) rfl
           have q1889 := Oom.fuse_neg _ _ _ _ _ _ q1888 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1886
           have q1890 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1819 q1844 q1889)
           have q1891 := Oom.fuse_cancel _ _ _ _ _ _ q1831 q1812 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1892 := Oom.fuse_both _ _ _ _ _ _ q1891 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
           have q1893 := Oom.fuse_pos _ _ _ _ _ _ q1892 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1890
           have q1894 := Oom.fuse_neg _ _ _ _ _ _ q1815 rfl rfl rfl false false q1893
           have q1895 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1786 (Oom.dot (Int.ofNat 1) q1812 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1785 _ (@Oom.C.pow _ _)) q1894
           let q1897 := Oom.L (Nat.clog 2 f.w + q1785)
           let q1898 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1897 q1011)
           have q1914 := Oom.fuse_right _ _ _ _ _ _ q50 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1915 := Oom.fuse_right _ _ _ _ _ _ q1914 q56 (Int.negSucc 999999) (Int.negSucc 999999) rfl
           have q1916 := Oom.fuse_right _ _ _ _ _ _ q1915 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q1917 := Oom.fuse_right _ _ _ _ _ _ q1916 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q1918 := Oom.fuse_right _ _ _ _ _ _ q1917 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1919 := Oom.fuse_right _ _ _ _ _ _ q1918 q873 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1920 := Oom.fuse_right _ _ _ _ _ _ q1919 q1007 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1921 := Oom.fuse_left _ _ _ _ _ _ q1920 q1741 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1922 := Oom.fuse_cancel _ _ _ _ _ _ q1921 q1897 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1923 := Oom.fuse_both _ _ _ _ _ _ q1922 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) rfl
           have q1925 := Oom.fuse_left _ _ _ _ _ _ q1920 q1786 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1926 := Oom.fuse_cancel _ _ _ _ _ _ q1925 q1897 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1927 := Oom.fuse_both _ _ _ _ _ _ q1926 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
           have q1930 := fun (q1896 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q877 → Oom.Miss true q1744 → Oom.Miss true q880 → Oom.Miss true q1010 → Oom.Miss true q1898 → Oom.Miss true q1012 → False)
             (q1899 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1897 (Oom.dot (Int.ofNat 1) q1741 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1897 (Oom.dot
             (Int.ofNat 1) q1786 Oom.dotZ))) → False) (q1900 : Oom.Miss true q419) (q1901 : Oom.Miss true q608) (q1902 : Oom.Miss true q972) (q1903 : Oom.Miss true q877) (q1904 : Oom.Miss true q1744) (q1905 : Oom.Miss true q880)
             (q1906 : Oom.Miss true q1010) (q1907 : Oom.Miss true q1012) (q1908 : Oom.Miss true q1745) (q1909 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1786 q1011))) => have q1912 := (fun
             (q1910 : Oom.Miss true q1898) => q1896 q1900 q1901 q1902 q1903 q1904 q1905 q1906 q1910 q1907 :); have q1929 := (fun (q1913 : Oom.Holds true q1898) =>
             have q1924 := (Oom.fuse_pos _ _ _ _ _ _ q1923 rfl rfl rfl false _ q1908 q1913 :); have q1928 := (Oom.fuse_pos _ _ _ _ _ _ q1927 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1909 q1913 :);
             (q1899 q1924 q1928 :) :); (Oom.pivot _ _ q1912 q1929 :)
           let q1932 := Oom.L (Nat.clog 2 (spool f))
           let q1933 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1932 (Oom.dot (Int.ofNat 1) q1897 Oom.dotZ))
           let q1935 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1932 q1011)
           have q1948 := Oom.fuse_right _ _ _ _ _ _ q1763 q1897 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1949 := Oom.fuse_cancel _ _ _ _ _ _ q1948 q1932 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1950 := Oom.fuse_both _ _ _ _ _ _ q1949 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
           have q1954 := fun (q1931 : Oom.Miss false q1933 → False)
             (q1934 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q877 → Oom.Miss true q1744 → Oom.Miss true q880 → Oom.Miss true q1010 → Oom.Miss true q1935 → Oom.Miss true q1012 → False)
             (q1936 : Oom.Miss true q419) (q1937 : Oom.Miss true q608) (q1938 : Oom.Miss true q972) (q1939 : Oom.Miss true q877) (q1940 : Oom.Miss true q1744) (q1941 : Oom.Miss true q880) (q1942 : Oom.Miss true q1010)
             (q1943 : Oom.Miss true q1898) (q1944 : Oom.Miss true q1012) => have q1946 := (fun (q1945 : Oom.Miss false q1933) => q1931 q1945 :); have q1953 := (fun (q1947 : Oom.Holds false q1933) =>
             have q1951 := (Oom.fuse_pos _ _ _ _ _ _ q1950 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1943 q1947 :); (q1934 q1936 q1937 q1938 q1939 q1940 q1941 q1942 q1951 q1944 :) :);
             (Oom.pivot _ _ q1946 q1953 :)
           have q1955 := Oom.fuse_right _ _ _ _ _ _ q44 q1897 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1956 := Oom.fuse_left _ _ _ _ _ _ q1955 (Oom.L (Nat.clog 2 (f.w * c.r0 ^ shield 1000)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1957 := Oom.fuse_cancel _ _ _ _ _ _ q1956 q1932 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1958 := Oom.fuse_both _ _ _ _ _ _ q1957 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1959 := Oom.fuse_cancel _ _ _ _ _ _ q50 q1897 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1960 := Oom.fuse_cancel _ _ _ _ _ _ q1959 (Oom.L (Nat.clog 2 (f.w * c.r0 ^ shield 1000)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1961 := Oom.fuse_both _ _ _ _ _ _ q1960 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q1962 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (f.w * c.r0 ^ shield 1000))) (Oom.dot (Int.ofNat 1) q1897 Oom.dotZ)) :) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _))
           have q1963 := Oom.fuse_pos _ _ _ _ _ _ q1961 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1962
           have q1964 := Oom.fuse_neg _ _ _ _ _ _ q1958 rfl rfl rfl false false q1963
           have q1965 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1932 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (f.w * c.r0 ^ shield 1000))) Oom.dotZ))) :) _ (@Oom.Laws.L_leRow _ _
             (@Oom.Push.cLog _ _ (@Oom.eq_le _ _ rfl))) q1964
           let q1968 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) q876)
           have q1982 := Oom.fuse_cancel _ _ _ _ _ _ q987 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1983 := Oom.fuse_both _ _ _ _ _ _ q1982 Oom.dotU (Int.ofNat 4) (Int.negSucc 0) (Int.ofNat 3) rfl
           have q1985 := Oom.fuse_cancel _ _ _ _ _ _ q1763 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1986 := Oom.fuse_both _ _ _ _ _ _ q1985 Oom.dotU (Int.ofNat 4) (Int.negSucc 0) (Int.ofNat 3) rfl
           have q1990 := fun (q1966 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ)) → False)
             (q1967 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q1968 → Oom.Miss true q877 → Oom.Miss true q1744 → Oom.Miss true q880 → Oom.Miss true q1010 → Oom.Miss true q1935 → Oom.Miss true (Oom.dot
             (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) q1011)) → False) (q1969 : Oom.Miss true q419) (q1970 : Oom.Miss true q608) (q1971 : Oom.Miss true q972) (q1972 : Oom.Miss true q877)
             (q1973 : Oom.Miss true q1744) (q1974 : Oom.Miss true q880) (q1975 : Oom.Miss true q1010) (q1976 : Oom.Miss true q1935) (q1977 : Oom.Miss true q1012) => have q1979 := (fun (q1978 : Oom.Miss false (Oom.dot
             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q1966 q1978 :); have q1981 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 5) q876 rfl q1972 :); have q1989 := (fun
             (q1980 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => have q1984 := (Oom.fuse_pos _ _ _ _ _ _ q1983 (@Eq.refl Bool true) (@Eq.refl Bool true)
             (@Eq.refl Bool true) true _ q1981 q1980 :); have q1987 := (Oom.fuse_pos _ _ _ _ _ _ q1986 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1977 q1980 :);
             (q1967 q1969 q1970 q1971 q1984 q1972 q1973 q1974 q1975 q1976 q1987 :) :); (Oom.pivot _ _ q1979 q1989 :)
           have q1991 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
           have q1992 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q1993 := Oom.fuse_cancel _ _ _ _ _ _ q1992 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q1994 := Oom.fuse_both _ _ _ _ _ _ q1993 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q1995 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q1996 := Oom.fuse_both _ _ _ _ _ _ q1995 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
           have q1997 := Oom.fuse_pos _ _ _ _ _ _ q1996 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
           have q1998 := Oom.fuse_neg _ _ _ _ _ _ q1994 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1997
           have q1999 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1991)) q1998
           let q2001 := max (Nat.clog 2 (spool f)) (Nat.clog 2 1)
           let q2002 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2001) q1011)
           have q2018 := Oom.fuse_left _ _ _ _ _ _ q1920 q1932 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2019 := Oom.fuse_cancel _ _ _ _ _ _ q2018 (Oom.L q2001) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2020 := Oom.fuse_both _ _ _ _ _ _ q2019 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
           have q2022 := Oom.fuse_left _ _ _ _ _ _ q1920 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2023 := Oom.fuse_cancel _ _ _ _ _ _ q2022 (Oom.L q2001) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2024 := Oom.fuse_both _ _ _ _ _ _ q2023 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
           have q2027 := fun (q2000 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q1968 → Oom.Miss true q877 → Oom.Miss true q1744 → Oom.Miss true q880 → Oom.Miss true q2002 → Oom.Miss true q1010 → False)
             (q2003 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2001) (Oom.dot (Int.ofNat 1) q1932 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2001)
             (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) → False) (q2004 : Oom.Miss true q419) (q2005 : Oom.Miss true q608) (q2006 : Oom.Miss true q972) (q2007 : Oom.Miss true q1968) (q2008 : Oom.Miss true q877)
             (q2009 : Oom.Miss true q1744) (q2010 : Oom.Miss true q880) (q2011 : Oom.Miss true q1010) (q2012 : Oom.Miss true q1935) (q2013 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
             (Nat.clog 2 1)) q1011))) => have q2016 := (fun (q2014 : Oom.Miss true q2002) => q2000 q2004 q2005 q2006 q2007 q2008 q2009 q2010 q2014 q2011 :); have q2026 := (fun (q2017 : Oom.Holds true q2002) =>
             have q2021 := (Oom.fuse_pos _ _ _ _ _ _ q2020 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2012 q2017 :); have q2025 := (Oom.fuse_pos _ _ _ _ _ _ q2024 (@Eq.refl Bool true) (@Eq.refl Bool true)
             (@Eq.refl Bool true) false _ q2013 q2017 :); (q2003 q2021 q2025 :) :); (Oom.pivot _ _ q2016 q2026 :)
           let q2029 := Oom.L (q2001 + 1)
           let q2030 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2029 q1011)
           have q2045 := Oom.fuse_left _ _ _ _ _ _ q1920 (Oom.L q2001) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2046 := Oom.fuse_cancel _ _ _ _ _ _ q2045 q2029 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2047 := Oom.fuse_both _ _ _ _ _ _ q2046 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
           have q2049 := Oom.fuse_left _ _ _ _ _ _ q1919 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2050 := Oom.fuse_right _ _ _ _ _ _ q2049 q1007 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2051 := Oom.fuse_cancel _ _ _ _ _ _ q2050 q2029 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2052 := Oom.fuse_both _ _ _ _ _ _ q2051 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
           have q2055 := fun (q2028 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q1968 → Oom.Miss true q877 → Oom.Miss true q1744 → Oom.Miss true q880 → Oom.Miss true q2030 → False) (q2031 : Oom.Miss false
             (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2029 (Oom.dot (Int.ofNat 1) (Oom.L q2001) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2029 (Oom.dot (Int.ofNat 1)
             (Oom.L 1) Oom.dotZ))) → False) (q2032 : Oom.Miss true q419) (q2033 : Oom.Miss true q608) (q2034 : Oom.Miss true q972) (q2035 : Oom.Miss true q1968) (q2036 : Oom.Miss true q877) (q2037 : Oom.Miss true q1744)
             (q2038 : Oom.Miss true q880) (q2039 : Oom.Miss true q2002) (q2040 : Oom.Miss true q1010) => have q2043 := (fun (q2041 : Oom.Miss true q2030) => q2028 q2032 q2033 q2034 q2035 q2036 q2037 q2038 q2041 :); have q2054 := (fun
             (q2044 : Oom.Holds true q2030) => have q2048 := (Oom.fuse_pos _ _ _ _ _ _ q2047 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2039 q2044 :);
             have q2053 := (Oom.fuse_pos _ _ _ _ _ _ q2052 rfl rfl rfl false _ q2040 q2044 :); (q2031 q2048 q2053 :) :); (Oom.pivot _ _ q2043 q2054 :)
           let q2057 := spool f + 1
           let q2058 := Oom.L (width (Fin q2057))
           let q2059 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2058 (Oom.dot (Int.ofNat 1) q2029 Oom.dotZ))
           have q2072 := Oom.fuse_right _ _ _ _ _ _ q1763 q2029 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2073 := Oom.fuse_cancel _ _ _ _ _ _ q2072 q2058 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2074 := Oom.fuse_both _ _ _ _ _ _ q2073 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
           have q2078 := fun (q2056 : Oom.Miss false q2059 → False) (q2060 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q1968 → Oom.Miss true q877 → Oom.Miss true q1744 → Oom.Miss true q880 → Oom.Miss true
             (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2058 q1011)) → False) (q2061 : Oom.Miss true q419) (q2062 : Oom.Miss true q608) (q2063 : Oom.Miss true q972) (q2064 : Oom.Miss true q1968) (q2065 : Oom.Miss true q877)
             (q2066 : Oom.Miss true q1744) (q2067 : Oom.Miss true q880) (q2068 : Oom.Miss true q2030) => have q2070 := (fun (q2069 : Oom.Miss false q2059) => q2056 q2069 :); have q2077 := (fun (q2071 : Oom.Holds false q2059) =>
             have q2075 := (Oom.fuse_pos _ _ _ _ _ _ q2074 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2068 q2071 :); (q2060 q2061 q2062 q2063 q2064 q2065 q2066 q2067 q2075 :) :); (Oom.pivot _ _ q2070 q2077 :)
           have q2079 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin q2057))
           have q2080 := Oom.fuse_right _ _ _ _ _ _ q44 q2029 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2081 := Oom.fuse_left _ _ _ _ _ _ q2080 (Oom.L (Nat.clog 2 q2057)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2082 := Oom.fuse_cancel _ _ _ _ _ _ q2081 q2058 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2083 := Oom.fuse_both _ _ _ _ _ _ q2082 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2084 := Oom.fuse_cancel _ _ _ _ _ _ q50 q2029 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2085 := Oom.fuse_cancel _ _ _ _ _ _ q2084 (Oom.L (Nat.clog 2 q2057)) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2086 := Oom.fuse_both _ _ _ _ _ _ q2085 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2087 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q2057)) (Oom.dot (Int.ofNat 1) q2029 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _))
           have q2088 := Oom.fuse_pos _ _ _ _ _ _ q2086 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2087
           have q2089 := Oom.fuse_neg _ _ _ _ _ _ q2083 rfl rfl rfl false false q2088
           have q2090 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2058 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q2057)) Oom.dotZ)))) _ q2079 q2089
           let q2092 := Oom.L (q1006 * width (Fin q2057))
           let q2093 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2092 q876)
           have q2107 := Oom.fuse_left _ _ _ _ _ _ q1919 q1007 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2108 := Oom.fuse_left _ _ _ _ _ _ q2107 q2058 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2109 := Oom.fuse_cancel _ _ _ _ _ _ q2108 q2092 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2110 := Oom.fuse_both _ _ _ _ _ _ q2109 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
           have q2113 := Oom.fuse_cancel _ _ _ _ _ _ q1919 q2092 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2114 := Oom.fuse_both _ _ _ _ _ _ q2113 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) rfl
           have q2117 := fun (q2091 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q1968 → Oom.Miss true q2093 → Oom.Miss true q877 → Oom.Miss true q1744 → Oom.Miss true q880 → False) (q2094 : Oom.Miss false
             (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2092 (Oom.dot (Int.ofNat 1) q2058 (Oom.dot (Int.ofNat 1) q1007 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
             (Int.negSucc 0) q2092 Oom.dotZ)) → False) (q2095 : Oom.Miss true q419) (q2096 : Oom.Miss true q608) (q2097 : Oom.Miss true q972) (q2098 : Oom.Miss true q1968) (q2099 : Oom.Miss true q877) (q2100 : Oom.Miss true q1744)
             (q2101 : Oom.Miss true q880) (q2102 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2058 q1011))) => have q2105 := (fun (q2103 : Oom.Miss true q2093) =>
             q2091 q2095 q2096 q2097 q2098 q2103 q2099 q2100 q2101 :); have q2112 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 5) q876 rfl q2099 :); have q2116 := (fun (q2106 : Oom.Holds true q2093) =>
             have q2111 := (Oom.fuse_pos _ _ _ _ _ _ q2110 rfl rfl rfl false _ q2102 q2106 :); have q2115 := (Oom.fuse_pos _ _ _ _ _ _ q2114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2112 q2106 :);
             (q2094 q2111 q2115 :) :); (Oom.pivot _ _ q2105 q2116 :)
           let q2119 := width ((Fin q4 × q2.Site × q2.Site ⊕ Bool × Fin q3 × q2.Site) ⊕ Bool × Fin c.k → Fin q2057)
           let q2120 := Oom.L q2119
           let q2121 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2120 (Oom.dot (Int.ofNat 1) q2092 Oom.dotZ))
           let q2123 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2120 q876)
           have q2135 := Oom.fuse_right _ _ _ _ _ _ q987 q2092 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2136 := Oom.fuse_cancel _ _ _ _ _ _ q2135 q2120 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2137 := Oom.fuse_both _ _ _ _ _ _ q2136 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
           have q2141 := fun (q2118 : Oom.Miss false q2121 → False)
             (q2122 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q1968 → Oom.Miss true q2123 → Oom.Miss true q877 → Oom.Miss true q1744 → Oom.Miss true q880 → False) (q2124 : Oom.Miss true q419)
             (q2125 : Oom.Miss true q608) (q2126 : Oom.Miss true q972) (q2127 : Oom.Miss true q1968) (q2128 : Oom.Miss true q2093) (q2129 : Oom.Miss true q877) (q2130 : Oom.Miss true q1744) (q2131 : Oom.Miss true q880) => have q2133 := (fun
             (q2132 : Oom.Miss false q2121) => q2118 q2132 :); have q2140 := (fun (q2134 : Oom.Holds false q2121) => have q2138 := (Oom.fuse_pos _ _ _ _ _ _ q2137 (@Eq.refl Bool true) (@Eq.refl Bool true)
             (@Eq.refl Bool true) true _ q2128 q2134 :); (q2122 q2124 q2125 q2126 q2127 q2138 q2129 q2130 q2131 :) :); (Oom.pivot _ _ q2133 q2140 :)
           have q2142 := Oom.Laws.L_leRow _ _ (@Oom.eq_le q2119 _ (@width_fun _ _ _ (@Finite.instSum _ _ q1057 q1058) (@instFinitePinFin q2057)))
           let q2145 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) q876)
           have q2159 := fun (q2143 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) Oom.dotZ)) → False)
             (q2144 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q1968 → Oom.Miss true q2123 → Oom.Miss true q2145 → Oom.Miss true q1744 → Oom.Miss true q880 → False) (q2146 : Oom.Miss true q419)
             (q2147 : Oom.Miss true q608) (q2148 : Oom.Miss true q972) (q2149 : Oom.Miss true q1968) (q2150 : Oom.Miss true q2123) (q2151 : Oom.Miss true q877) (q2152 : Oom.Miss true q1744) (q2153 : Oom.Miss true q880) => have q2155 := (fun
             (q2154 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) Oom.dotZ))) => q2143 q2154 :); have q2158 := (fun (q2156 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
             (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) Oom.dotZ))) => q2144 q2146 q2147 q2148 q2149 q2150 (@Oom.fuse_pos _ _ _ q2145 _ q877 (@Oom.fuse_both _ _ _ _ _ q876 (@Oom.fuse_cancel _ _ _ q876 _ q876 q987 _ _ _ (@Eq.refl ℤ
             (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2151 q2156) q2152 q2153 :); (Oom.pivot _ _ q2155 q2158 :)
           have q2160 := Oom.C.num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true) (@Eq.refl Bool true)
           have q2161 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2162 := Oom.fuse_cancel _ _ _ _ _ _ q2161 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2163 := Oom.fuse_both _ _ _ _ _ _ q2162 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q2164 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2165 := Oom.fuse_both _ _ _ _ _ _ q2164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q2166 := Oom.fuse_pos _ _ _ _ _ _ q2165 rfl rfl rfl true _ Oom.miss_zero q1139
           have q2167 := Oom.fuse_neg _ _ _ _ _ _ q2163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2166
           have q2168 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q2160)) q2167
           let q2170 := Nat.clog 2 (c.r ^ shield 1000)
           let q2171 := Oom.L q2170
           let q2172 := Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q2171 (Oom.dot (Int.ofNat 1) q847 Oom.dotZ))
           have q2185 := Oom.fuse_right _ _ _ _ _ _ q986 q847 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2186 := Oom.fuse_left _ _ _ _ _ _ q2185 q873 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2187 := Oom.fuse_cancel _ _ _ _ _ _ q2186 q2171 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2188 := Oom.fuse_both _ _ _ _ _ _ q2187 Oom.dotU (Int.ofNat 6) (Int.ofNat 10) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
           have q2192 := fun (q2169 : Oom.Miss false q2172 → False)
             (q2173 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q1968 → Oom.Miss true q2123 → Oom.Miss true q2145 → Oom.Miss true q1744 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
             (Int.ofNat 1) q2171 q876)) → False) (q2174 : Oom.Miss true q419) (q2175 : Oom.Miss true q608) (q2176 : Oom.Miss true q972) (q2177 : Oom.Miss true q1968) (q2178 : Oom.Miss true q2123) (q2179 : Oom.Miss true q2145)
             (q2180 : Oom.Miss true q1744) (q2181 : Oom.Miss true q880) => have q2183 := (fun (q2182 : Oom.Miss false q2172) => q2169 q2182 :); have q2191 := (fun (q2184 : Oom.Holds false q2172) =>
             have q2189 := (Oom.fuse_pos _ _ _ _ _ _ q2188 rfl rfl rfl true _ q2181 q2184 :); (q2173 q2174 q2175 q2176 q2177 q2178 q2179 q2180 q2189 :) :); (Oom.pivot _ _ q2183 q2191 :)
           have q2193 := Oom.fuse_right _ _ _ _ _ _ q44 q847 (Int.ofNat 1) (Int.negSucc 0) rfl
           let q2194 := Oom.L (Nat.clog 2 c.r * shield 1000)
           have q2195 := Oom.fuse_left _ _ _ _ _ _ q2193 q2194 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2196 := Oom.fuse_cancel _ _ _ _ _ _ q2195 q2171 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2197 := Oom.fuse_both _ _ _ _ _ _ q2196 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
           have q2198 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 c.r * shield 1000))
           have q2199 := Oom.fuse_left _ _ _ _ _ _ q2193 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2200 := Oom.fuse_left _ _ _ _ _ _ q2199 (Oom.L (Nat.clog 2 c.r)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2201 := Oom.fuse_cancel _ _ _ _ _ _ q2200 q2194 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2202 := Oom.fuse_both _ _ _ _ _ _ q2201 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
           have q2203 := Oom.fuse_cancel _ _ _ _ _ _ q50 q847 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2204 := Oom.fuse_left _ _ _ _ _ _ q2203 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2205 := Oom.fuse_cancel _ _ _ _ _ _ q2204 (Oom.L (Nat.clog 2 c.r)) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2206 := Oom.fuse_both _ _ _ _ _ _ q2205 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
           have q2207 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2208 := Oom.fuse_both _ _ _ _ _ _ q2207 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
           have q2209 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 1000) 10 rfl)
           have q2210 := Oom.fuse_pos _ _ _ _ _ _ q2208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2209
           have q2211 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.r_eq c)))
           have q2212 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.R))
           let q2213 := 2 ^ c.R
           have q2214 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q2213)) (Oom.dot (Int.ofNat 1) q847 Oom.dotZ))) q2212
           have q2215 := Oom.fuse_cancel _ _ _ _ _ _ q2203 (Oom.L (Nat.clog 2 q2213)) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2216 := Oom.fuse_both _ _ _ _ _ _ q2215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2217 := Oom.fuse_pos _ _ _ _ _ _ q2216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2214
           have q2218 := Oom.fuse_left _ _ _ _ _ _ q2193 (Oom.L (Nat.clog 2 q2213)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2219 := Oom.fuse_cancel _ _ _ _ _ _ q2218 (Oom.L (Nat.clog 2 c.r)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2220 := Oom.fuse_both _ _ _ _ _ _ q2219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2221 := Oom.fuse_neg _ _ _ _ _ _ q2220 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2217
           have q2222 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.r)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q2213)) Oom.dotZ)))) _ q2211 q2221
           have q2223 := Oom.fuse_pos _ _ _ _ _ _ q2206 rfl rfl rfl true _ q2210 (Oom.FM.Forward.toHolds _ _ q2222)
           have q2224 := Oom.fuse_neg _ _ _ _ _ _ q2202 rfl rfl rfl false false q2223
           have q2225 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 188)
           have q2226 := Oom.fuse_cancel _ _ _ _ _ _ q2225 q738 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2227 := Oom.fuse_both _ _ _ _ _ _ q2226 Oom.dotU (Int.negSucc 128) (Int.negSucc 58) (Int.negSucc 0) rfl
           have q2228 := Oom.fuse_pos _ _ _ _ _ _ q2227 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1383
           have q2229 := Oom.fuse_both _ _ _ _ _ _ q1884 Oom.dotU (Int.negSucc 69) (Int.negSucc 58) (Int.negSucc 128) rfl
           have q2230 := Oom.fuse_pos _ _ _ _ _ _ q2229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2228 q1882
           let q2232 := Oom.L (shield 1000000000000000000 * c.R0)
           have q2234 := fun (q2231 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q847 (Oom.dot (Int.negSucc 0) q2232 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
             (@Oom.Order.step _ _ q2232 q847 _ _ rfl) q2231)
           have q2235 := Oom.fuse_right _ _ _ _ _ _ q44 q821 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2236 := Oom.fuse_left _ _ _ _ _ _ q2235 q2232 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2237 := Oom.fuse_cancel _ _ _ _ _ _ q2236 q847 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2238 := Oom.fuse_both _ _ _ _ _ _ q2237 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
           have q2243 := fun (q2239 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2232 (Oom.dot (Int.negSucc 0) q821 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))))
             (q2240 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q2241 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
             (Int.negSucc 0) q821 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2232 _ _ _ (@Oom.Order.step _ _ _ q821 _ _ rfl) rfl) q2239) q2240 q2241
           have q2244 := Oom.fuse_cancel _ _ _ _ _ _ q811 q821 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2245 := Oom.fuse_cancel _ _ _ _ _ _ q2244 q2232 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2246 := Oom.fuse_both _ _ _ _ _ _ q2245 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
           have q2247 := Oom.fuse_neg _ _ _ _ _ _ q2246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q818
           have q2248 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 119)
           have q2249 := Oom.fuse_cancel _ _ _ _ _ _ q2248 q738 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2250 := Oom.fuse_both _ _ _ _ _ _ q2249 Oom.dotU (Int.negSucc 59) (Int.negSucc 58) (Int.negSucc 0) rfl
           have q2251 := Oom.fuse_pos _ _ _ _ _ _ q2250 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1383
           have q2252 := Oom.fuse_both _ _ _ _ _ _ q1884 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
           have q2253 := Oom.fuse_pos _ _ _ _ _ _ q2252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2251 q1882
           have q2254 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q2232 (Oom.dot (Int.negSucc 0) q821 Oom.dotZ)))) _ q2253
           have q2255 := Oom.FM.Forward.lift3 _ _ _ _ q2243 q2247 (@Oom.FM.Forward.constImp _ _ q1869) q2254
           have q2256 := Oom.fuse_cancel _ _ _ _ _ _ q50 q821 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2257 := Oom.fuse_cancel _ _ _ _ _ _ q2256 q2232 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2258 := Oom.fuse_both _ _ _ _ _ _ q2257 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
           have q2259 := Oom.fuse_pos _ _ _ _ _ _ q2258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2255)
           have q2260 := Oom.fuse_neg _ _ _ _ _ _ q2238 rfl rfl rfl false false q2259
           have q2261 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2234 q2260)
           have q2262 := Oom.fuse_right _ _ _ _ _ _ q50 q821 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2263 := Oom.fuse_cancel _ _ _ _ _ _ q2262 q847 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2264 := Oom.fuse_both _ _ _ _ _ _ q2263 Oom.dotU (Int.negSucc 10) (Int.negSucc 58) (Int.negSucc 69) rfl
           have q2265 := Oom.fuse_pos _ _ _ _ _ _ q2264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2230 q2261
           have q2266 := Oom.fuse_cancel _ _ _ _ _ _ q2193 q2194 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2267 := Oom.fuse_both _ _ _ _ _ _ q2266 Oom.dotU (Int.negSucc 0) (Int.ofNat 10) (Int.negSucc 10) rfl
           have q2268 := Oom.fuse_neg _ _ _ _ _ _ q2267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2265
           have q2269 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2194 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.r)) (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000)) Oom.dotZ)))))
             (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2194 Oom.dotZ))) _ (And.left q2198) q2224 q2268
           have q2270 := Oom.fuse_cancel _ _ _ _ _ _ q2203 q2194 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2271 := Oom.fuse_both _ _ _ _ _ _ q2270 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
           have q2272 := Oom.fuse_pos _ _ _ _ _ _ q2271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2269)
           have q2273 := Oom.fuse_neg _ _ _ _ _ _ q2197 rfl rfl rfl false false q2272
           have q2274 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2171 (Oom.dot (Int.ofNat 1) q2194 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q2170 _ (@Oom.C.pow _ _)) q2273
           let q2276 := Oom.L (Nat.clog 2 f.w + q2170)
           let q2277 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q2276 q876)
           have q2290 := Oom.fuse_left _ _ _ _ _ _ q1919 q1741 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2291 := Oom.fuse_cancel _ _ _ _ _ _ q2290 q2276 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2292 := Oom.fuse_both _ _ _ _ _ _ q2291 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
           have q2294 := Oom.fuse_left _ _ _ _ _ _ q1919 q2171 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2295 := Oom.fuse_cancel _ _ _ _ _ _ q2294 q2276 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2296 := Oom.fuse_both _ _ _ _ _ _ q2295 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
           have q2299 := fun (q2275 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q2277 → Oom.Miss true q1968 → Oom.Miss true q2123 → Oom.Miss true q2145 → False) (q2278 : Oom.Miss false (Oom.dot
             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2276 (Oom.dot (Int.ofNat 1) q1741 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2276 (Oom.dot (Int.ofNat 1) q2171 Oom.dotZ))) → False)
             (q2279 : Oom.Miss true q419) (q2280 : Oom.Miss true q608) (q2281 : Oom.Miss true q972) (q2282 : Oom.Miss true q1968) (q2283 : Oom.Miss true q2123) (q2284 : Oom.Miss true q2145) (q2285 : Oom.Miss true q1744)
             (q2286 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q2171 q876))) => have q2288 := (fun (q2287 : Oom.Miss true q2277) => q2275 q2279 q2280 q2281 q2287 q2282 q2283 q2284 :); have q2298 := (fun
             (q2289 : Oom.Holds true q2277) => have q2293 := (Oom.fuse_pos _ _ _ _ _ _ q2292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2285 q2289 :); have q2297 := (Oom.fuse_pos _ _ _ _ _ _ q2296
             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2286 q2289 :); (q2278 q2293 q2297 :) :); (Oom.pivot _ _ q2288 q2298 :)
           let q2301 := Oom.L (Nat.clog 2 (book₁ f))
           let q2302 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2301 (Oom.dot (Int.ofNat 1) q2276 Oom.dotZ))
           let q2304 := Oom.dot (Int.ofNat 1) q2301 q876
           have q2315 := Oom.fuse_right _ _ _ _ _ _ q987 q2276 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2316 := Oom.fuse_cancel _ _ _ _ _ _ q2315 q2301 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2317 := Oom.fuse_both _ _ _ _ _ _ q2316 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
           have q2320 := fun (q2300 : Oom.Miss false q2302 → False) (q2303 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true (Oom.dot
             (Int.ofNat 5) Oom.dotU q2304) → Oom.Miss true q1968 → Oom.Miss true q2123 → Oom.Miss true q2145 → False) (q2305 : Oom.Miss true q419) (q2306 : Oom.Miss true q608) (q2307 : Oom.Miss true q972) (q2308 : Oom.Miss true q2277)
             (q2309 : Oom.Miss true q1968) (q2310 : Oom.Miss true q2123) (q2311 : Oom.Miss true q2145) => have q2313 := (fun (q2312 : Oom.Miss false q2302) => q2300 q2312 :); have q2319 := (fun (q2314 : Oom.Holds false q2302) =>
             have q2318 := (Oom.fuse_pos _ _ _ _ _ _ q2317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2308 q2314 :); (q2303 q2305 q2306 q2307 q2318 q2309 q2310 q2311 :) :); (Oom.pivot _ _ q2313 q2319 :)
           have q2321 := Oom.fuse_right _ _ _ _ _ _ q44 q2276 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2322 := Oom.fuse_left _ _ _ _ _ _ q2321 (Oom.L (Nat.clog 2 (f.w * c.r ^ shield 1000)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2323 := Oom.fuse_cancel _ _ _ _ _ _ q2322 q2301 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2324 := Oom.fuse_both _ _ _ _ _ _ q2323 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2325 := Oom.fuse_cancel _ _ _ _ _ _ q50 q2276 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2326 := Oom.fuse_cancel _ _ _ _ _ _ q2325 (Oom.L (Nat.clog 2 (f.w * c.r ^ shield 1000)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2327 := Oom.fuse_both _ _ _ _ _ _ q2326 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2328 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (f.w * c.r ^ shield 1000))) (Oom.dot (Int.ofNat 1) q2276 Oom.dotZ)) :) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _))
           have q2329 := Oom.fuse_pos _ _ _ _ _ _ q2327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2328
           have q2330 := Oom.fuse_neg _ _ _ _ _ _ q2324 rfl rfl rfl false false q2329
           have q2331 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2301 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (f.w * c.r ^ shield 1000))) Oom.dotZ))) :) _ (@Oom.Laws.L_leRow _ _
             (@Oom.Push.cLog _ _ (@Oom.eq_le _ _ rfl))) q2330
           let q2333 := Oom.dot (Int.ofNat 4) Oom.dotU q2304
           let q2334 := Oom.L (Nat.clog 2 2 + Nat.clog 2 (book₁ f))
           let q2335 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2334 q876)
           have q2348 := Oom.fuse_left _ _ _ _ _ _ q1919 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2349 := Oom.fuse_cancel _ _ _ _ _ _ q2348 q2334 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2350 := Oom.fuse_both _ _ _ _ _ _ q2349 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
           have q2352 := Oom.fuse_left _ _ _ _ _ _ q1919 q2301 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2353 := Oom.fuse_cancel _ _ _ _ _ _ q2352 q2334 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2354 := Oom.fuse_both _ _ _ _ _ _ q2353 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
           have q2357 := fun (q2332 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q2333 → Oom.Miss true q1968 → Oom.Miss true q2123 → Oom.Miss true q2335 → False) (q2336 : Oom.Miss false (Oom.dot
             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2334 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2334 (Oom.dot
             (Int.ofNat 1) q2301 Oom.dotZ))) → False) (q2337 : Oom.Miss true q419) (q2338 : Oom.Miss true q608) (q2339 : Oom.Miss true q972) (q2340 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q2304)) (q2341 : Oom.Miss true q1968)
             (q2342 : Oom.Miss true q2123) (q2343 : Oom.Miss true q2145) => have q2345 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 5) q2304 rfl q2340 :); have q2346 := (fun (q2344 : Oom.Miss true q2335) =>
             q2332 q2337 q2338 q2339 q2345 q2341 q2342 q2344 :); have q2356 := (fun (q2347 : Oom.Holds true q2335) => have q2351 := (Oom.fuse_pos _ _ _ _ _ _ q2350 (@Eq.refl Bool true) (@Eq.refl Bool true)
             (@Eq.refl Bool true) false _ q2343 q2347 :); have q2355 := (Oom.fuse_pos _ _ _ _ _ _ q2354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2340 q2347 :); (q2336 q2351 q2355 :) :);
             (Oom.pivot _ _ q2346 q2356 :)
           let q2359 := 2 * book₁ f
           let q2360 := Oom.L (Nat.clog 2 q2359)
           let q2361 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2360 (Oom.dot (Int.ofNat 1) q2334 Oom.dotZ))
           have q2373 := Oom.fuse_right _ _ _ _ _ _ q987 q2334 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2374 := Oom.fuse_cancel _ _ _ _ _ _ q2373 q2360 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2375 := Oom.fuse_both _ _ _ _ _ _ q2374 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
           have q2378 := fun (q2358 : Oom.Miss false q2361 → False) (q2362 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q2333 → Oom.Miss true q1968 → Oom.Miss true q2123 → Oom.Miss true (Oom.dot
             (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2360 q876)) → False) (q2363 : Oom.Miss true q419) (q2364 : Oom.Miss true q608) (q2365 : Oom.Miss true q972) (q2366 : Oom.Miss true q2333) (q2367 : Oom.Miss true q1968)
             (q2368 : Oom.Miss true q2123) (q2369 : Oom.Miss true q2335) => have q2371 := (fun (q2370 : Oom.Miss false q2361) => q2358 q2370 :); have q2377 := (fun (q2372 : Oom.Holds false q2361) =>
             have q2376 := (Oom.fuse_pos _ _ _ _ _ _ q2375 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2369 q2372 :); (q2362 q2363 q2364 q2365 q2366 q2367 q2368 q2376 :) :); (Oom.pivot _ _ q2371 q2377 :)
           let q2380 := max (Nat.clog 2 q2359) (Nat.clog 2 1)
           let q2381 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2380) q876)
           have q2393 := Oom.fuse_left _ _ _ _ _ _ q1919 q2360 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2394 := Oom.fuse_cancel _ _ _ _ _ _ q2393 (Oom.L q2380) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2395 := Oom.fuse_both _ _ _ _ _ _ q2394 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
           have q2397 := Oom.fuse_left _ _ _ _ _ _ q1919 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2398 := Oom.fuse_cancel _ _ _ _ _ _ q2397 (Oom.L q2380) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2399 := Oom.fuse_both _ _ _ _ _ _ q2398 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
           have q2402 := fun (q2379 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q2333 → Oom.Miss true q1968 → Oom.Miss true q2123 → Oom.Miss true q2381 → False) (q2382 : Oom.Miss false (Oom.dot
             (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2380) (Oom.dot (Int.ofNat 1) q2360 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2380) (Oom.dot (Int.ofNat 1) (Oom.L
             (Nat.clog 2 1)) Oom.dotZ))) → False) (q2383 : Oom.Miss true q419) (q2384 : Oom.Miss true q608) (q2385 : Oom.Miss true q972) (q2386 : Oom.Miss true q2333) (q2387 : Oom.Miss true q1968) (q2388 : Oom.Miss true q2123)
             (q2389 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2360 q876))) => have q2391 := (fun (q2390 : Oom.Miss true q2381) => q2379 q2383 q2384 q2385 q2386 q2387 q2388 q2390 :); have q2401 := (fun
             (q2392 : Oom.Holds true q2381) => have q2396 := (Oom.fuse_pos _ _ _ _ _ _ q2395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2389 q2392 :); have q2400 := (Oom.fuse_pos _ _ _ _ _ _ q2399
             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2387 q2392 :); (q2382 q2396 q2400 :) :); (Oom.pivot _ _ q2391 q2401 :)
           let q2404 := Oom.L (q2380 + 1)
           let q2405 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2404 q876)
           have q2417 := Oom.fuse_left _ _ _ _ _ _ q1919 (Oom.L q2380) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2418 := Oom.fuse_cancel _ _ _ _ _ _ q2417 q2404 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2419 := Oom.fuse_both _ _ _ _ _ _ q2418 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
           have q2423 := fun (q2403 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q2333 → Oom.Miss true q1968 → Oom.Miss true q2123 → Oom.Miss true q2405 → False) (q2406 : Oom.Miss false (Oom.dot
             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2404 (Oom.dot (Int.ofNat 1) (Oom.L q2380) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2404 (Oom.dot (Int.ofNat 1)
             (Oom.L 1) Oom.dotZ))) → False) (q2407 : Oom.Miss true q419) (q2408 : Oom.Miss true q608) (q2409 : Oom.Miss true q972) (q2410 : Oom.Miss true q2333) (q2411 : Oom.Miss true q1968) (q2412 : Oom.Miss true q2123)
             (q2413 : Oom.Miss true q2381) => have q2415 := (fun (q2414 : Oom.Miss true q2405) => q2403 q2407 q2408 q2409 q2410 q2411 q2412 q2414 :); have q2422 := (fun (q2416 : Oom.Holds true q2405) =>
             have q2420 := (Oom.fuse_pos _ _ _ _ _ _ q2419 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2413 q2416 :); (q2406 q2420 (@Oom.fuse_pos _ _ _ _ q2405 q972 (@Oom.fuse_both _ _ _ _ _ q971
             (@Oom.fuse_cancel _ _ _ _ q876 q971 q2049 q2404 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2409 q2416) :) :);
             (Oom.pivot _ _ q2415 q2422 :)
           let q2425 := Oom.L (width (Signed (book₁ f)))
           let q2426 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2425 (Oom.dot (Int.ofNat 1) q2404 Oom.dotZ))
           have q2438 := Oom.fuse_right _ _ _ _ _ _ q987 q2404 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2439 := Oom.fuse_cancel _ _ _ _ _ _ q2438 q2425 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2440 := Oom.fuse_both _ _ _ _ _ _ q2439 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
           have q2443 := fun (q2424 : Oom.Miss false q2426 → False) (q2427 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q972 → Oom.Miss true q2333 → Oom.Miss true q1968 → Oom.Miss true q2123 → Oom.Miss true (Oom.dot
             (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2425 q876)) → False) (q2428 : Oom.Miss true q419) (q2429 : Oom.Miss true q608) (q2430 : Oom.Miss true q972) (q2431 : Oom.Miss true q2333) (q2432 : Oom.Miss true q1968)
             (q2433 : Oom.Miss true q2123) (q2434 : Oom.Miss true q2405) => have q2436 := (fun (q2435 : Oom.Miss false q2426) => q2424 q2435 :); have q2442 := (fun (q2437 : Oom.Holds false q2426) =>
             have q2441 := (Oom.fuse_pos _ _ _ _ _ _ q2440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2434 q2437 :); (q2427 q2428 q2429 q2430 q2431 q2432 q2433 q2441 :) :); (Oom.pivot _ _ q2436 q2442 :)
           have q2444 := Oom.fuse_right _ _ _ _ _ _ q44 q2404 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2445 := Oom.fuse_left _ _ _ _ _ _ q2444 (Oom.L (Nat.clog 2 (q2359 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2446 := Oom.fuse_cancel _ _ _ _ _ _ q2445 q2425 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2447 := Oom.fuse_both _ _ _ _ _ _ q2446 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2448 := Oom.fuse_cancel _ _ _ _ _ _ q50 q2404 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2449 := Oom.fuse_cancel _ _ _ _ _ _ q2448 (Oom.L (Nat.clog 2 (q2359 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2450 := Oom.fuse_both _ _ _ _ _ _ q2449 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2451 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (q2359 + 1))) (Oom.dot (Int.ofNat 1) q2404 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add q2359 _))
           have q2452 := Oom.fuse_pos _ _ _ _ _ _ q2450 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2451
           have q2453 := Oom.fuse_neg _ _ _ _ _ _ q2447 rfl rfl rfl false false q2452
           have q2454 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2425 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (q2359 + 1))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
             (@Signed.width_eq _))) q2453
           let q2456 := Oom.L (q2119 + width (Signed (book₁ f)))
           let q2457 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2456 q876)
           have q2469 := Oom.fuse_left _ _ _ _ _ _ q1919 q2120 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2470 := Oom.fuse_cancel _ _ _ _ _ _ q2469 q2456 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2471 := Oom.fuse_both _ _ _ _ _ _ q2470 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
           have q2473 := Oom.fuse_left _ _ _ _ _ _ q1919 q2425 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2474 := Oom.fuse_cancel _ _ _ _ _ _ q2473 q2456 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2475 := Oom.fuse_both _ _ _ _ _ _ q2474 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
           have q2478 := fun (q2455 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q2457 → Oom.Miss true q972 → Oom.Miss true q2333 → Oom.Miss true q1968 → False) (q2458 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.negSucc 0) q2456 (Oom.dot (Int.ofNat 1) q2120 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2456 (Oom.dot (Int.ofNat 1) q2425 Oom.dotZ))) → False) (q2459 : Oom.Miss true q419)
             (q2460 : Oom.Miss true q608) (q2461 : Oom.Miss true q972) (q2462 : Oom.Miss true q2333) (q2463 : Oom.Miss true q1968) (q2464 : Oom.Miss true q2123) (q2465 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
             (Int.ofNat 1) q2425 q876))) => have q2467 := (fun (q2466 : Oom.Miss true q2457) => q2455 q2459 q2460 q2466 q2461 q2462 q2463 :); have q2477 := (fun (q2468 : Oom.Holds true q2457) => have q2472 := (Oom.fuse_pos _ _ _ _ _ _ q2471
             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2464 q2468 :); have q2476 := (Oom.fuse_pos _ _ _ _ _ _ q2475 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2465 q2468 :);
             (q2458 q2472 q2476 :) :); (Oom.pivot _ _ q2467 q2477 :)
           let q2480 := width (((Fin q4 × q2.Site × q2.Site ⊕ Bool × Fin q3 × q2.Site) ⊕ Bool × Fin c.k → Fin q2057) × Signed (book₁ f))
           let q2481 := Oom.L q2480
           let q2482 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2481 (Oom.dot (Int.ofNat 1) q2456 Oom.dotZ))
           let q2484 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2481 q876)
           have q2494 := Oom.fuse_right _ _ _ _ _ _ q987 q2456 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2495 := Oom.fuse_cancel _ _ _ _ _ _ q2494 q2481 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2496 := Oom.fuse_both _ _ _ _ _ _ q2495 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
           have q2499 := fun (q2479 : Oom.Miss false q2482 → False) (q2483 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q2484 → Oom.Miss true q972 → Oom.Miss true q2333 → Oom.Miss true q1968 → False)
             (q2485 : Oom.Miss true q419) (q2486 : Oom.Miss true q608) (q2487 : Oom.Miss true q2457) (q2488 : Oom.Miss true q972) (q2489 : Oom.Miss true q2333) (q2490 : Oom.Miss true q1968) => have q2492 := (fun
             (q2491 : Oom.Miss false q2482) => q2479 q2491 :); have q2498 := (fun (q2493 : Oom.Holds false q2482) => have q2497 := (Oom.fuse_pos _ _ _ _ _ _ q2496 (@Eq.refl Bool true) (@Eq.refl Bool true)
             (@Eq.refl Bool true) true _ q2487 q2493 :); (q2483 q2485 q2486 q2497 q2488 q2489 q2490 :) :); (Oom.pivot _ _ q2492 q2498 :)
           have q2501 := fun (q2500 : (Fin q4 × q2.Site × q2.Site ⊕ Bool × Fin q3 × q2.Site) ⊕ Bool × Fin c.k) => @instFinitePinFin q2057
           have q2502 := @instFinitePinForall _ _ _ (@Finite.instSum _ _ q1057 q1058) q2501
           have q2503 := @width_prod _ _ _ _ q2502 (@Signed.instFinitePin (book₁ f))
           let q2505 := max (Nat.clog 2 (book₁ f)) (Nat.clog 2 1)
           let q2506 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2505) q876)
           have q2519 := fun (q2504 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q2484 → Oom.Miss true q2506 → Oom.Miss true q972 → False) (q2507 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
             (Oom.L q2505) (Oom.dot (Int.ofNat 1) q2301 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2505) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) → False)
             (q2508 : Oom.Miss true q419) (q2509 : Oom.Miss true q608) (q2510 : Oom.Miss true q2484) (q2511 : Oom.Miss true q972) (q2512 : Oom.Miss true q2333) (q2513 : Oom.Miss true q1968) => have q2515 := (fun
             (q2514 : Oom.Miss true q2506) => q2504 q2508 q2509 q2510 q2514 q2511 :); have q2518 := (fun (q2516 : Oom.Holds true q2506) => q2507 (@Oom.fuse_pos _ _ _ _ q2506 q2333 (@Oom.fuse_both _ _ _ _ _ q2304
             (@Oom.fuse_cancel _ _ _ _ q876 q2304 q2352 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2512 q2516) (@Oom.fuse_pos _ _ _ _ q2506 q1968
             (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q876 _ q2397 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2513 q2516) :);
             (Oom.pivot _ _ q2515 q2518 :)
           let q2521 := Oom.L (q2505 + 1)
           let q2522 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2521 q876)
           have q2532 := Oom.fuse_left _ _ _ _ _ _ q1919 (Oom.L q2505) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2533 := Oom.fuse_cancel _ _ _ _ _ _ q2532 q2521 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2534 := Oom.fuse_both _ _ _ _ _ _ q2533 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
           have q2538 := fun (q2520 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q2484 → Oom.Miss true q2522 → False) (q2523 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2521 (Oom.dot (Int.ofNat 1)
             (Oom.L q2505) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2521 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q2524 : Oom.Miss true q419) (q2525 : Oom.Miss true q608)
             (q2526 : Oom.Miss true q2484) (q2527 : Oom.Miss true q2506) (q2528 : Oom.Miss true q972) => have q2530 := (fun (q2529 : Oom.Miss true q2522) => q2520 q2524 q2525 q2526 q2529 :); have q2537 := (fun
             (q2531 : Oom.Holds true q2522) => have q2535 := (Oom.fuse_pos _ _ _ _ _ _ q2534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2527 q2531 :); (q2523 q2535 (@Oom.fuse_pos _ _ _ _ q2522 q972
             (@Oom.fuse_both _ _ _ _ _ q971 (@Oom.fuse_cancel _ _ _ _ q876 q971 q2049 q2521 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true)
             (@Eq.refl Bool true) _ _ q2528 q2531) :) :); (Oom.pivot _ _ q2530 q2537 :)
           let q2540 := book₁ f + 1
           let q2541 := width (Fin q2540 × Fin q2540)
           let q2542 := Oom.L q2541
           let q2543 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2542 (Oom.dot (Int.ofNat 1) q2521 Oom.dotZ))
           have q2552 := Oom.fuse_right _ _ _ _ _ _ q987 q2521 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2553 := Oom.fuse_cancel _ _ _ _ _ _ q2552 q2542 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2554 := Oom.fuse_both _ _ _ _ _ _ q2553 Oom.dotU (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
           have q2557 := fun (q2539 : Oom.Miss false q2543 → False) (q2544 : Oom.Miss true q419 → Oom.Miss true q608 → Oom.Miss true q2484 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2542 q876)) → False)
             (q2545 : Oom.Miss true q419) (q2546 : Oom.Miss true q608) (q2547 : Oom.Miss true q2484) (q2548 : Oom.Miss true q2522) => have q2550 := (fun (q2549 : Oom.Miss false q2543) => q2539 q2549 :); have q2556 := (fun
             (q2551 : Oom.Holds false q2543) => have q2555 := (Oom.fuse_pos _ _ _ _ _ _ q2554 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2548 q2551 :); (q2544 q2545 q2546 q2547 q2555 :) :);
             (Oom.pivot _ _ q2550 q2556 :)
           have q2558 := Oom.Laws.L_leRow _ _ (@Oom.eq_le q2541 _ (@width_prod _ _ _ _ (@instFinitePinFin q2540) (@instFinitePinFin q2540)))
           have q2559 := Oom.fuse_right _ _ _ _ _ _ q44 q2521 (Int.ofNat 1) (Int.negSucc 0) rfl
           let q2560 := width (Fin q2540)
           let q2561 := Oom.L (q2560 + q2560)
           have q2562 := Oom.fuse_left _ _ _ _ _ _ q2559 q2561 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2563 := Oom.fuse_cancel _ _ _ _ _ _ q2562 q2542 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2564 := Oom.fuse_both _ _ _ _ _ _ q2563 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2565 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin q2540))
           have q2566 := Oom.fuse_cancel _ _ _ _ _ _ q50 q2521 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2567 := Oom.fuse_cancel _ _ _ _ _ _ q2566 (Oom.L (Nat.clog 2 q2540)) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2568 := Oom.fuse_both _ _ _ _ _ _ q2567 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2569 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q2540)) (Oom.dot (Int.ofNat 1) q2521 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _))
           have q2570 := Oom.fuse_pos _ _ _ _ _ _ q2568 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2569
           have q2571 := Oom.fuse_left _ _ _ _ _ _ q2559 (Oom.L (Nat.clog 2 q2540)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2572 := Oom.fuse_cancel _ _ _ _ _ _ q2571 (Oom.L q2560) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2573 := Oom.fuse_both _ _ _ _ _ _ q2572 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2574 := Oom.fuse_neg _ _ _ _ _ _ q2573 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2570
           have q2575 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2560) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q2540)) Oom.dotZ)))) _ q2565 q2574
           have q2576 := Oom.fuse_cancel _ _ _ _ _ _ q2566 (Oom.L q2560) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2577 := Oom.fuse_both _ _ _ _ _ _ q2576 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2578 := Oom.fuse_pos _ _ _ _ _ _ q2577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2575)
           have q2579 := Oom.fuse_left _ _ _ _ _ _ q2559 (Oom.L q2560) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2580 := Oom.fuse_cancel _ _ _ _ _ _ q2579 q2561 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2581 := Oom.fuse_both _ _ _ _ _ _ q2580 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2582 := Oom.fuse_neg _ _ _ _ _ _ q2581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2578
           let q2583 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2561 (Oom.dot (Int.ofNat 1) (Oom.L q2560) Oom.dotZ))
           have q2584 := Oom.FM.Forward.lift2 (Oom.Miss false q2583) (Oom.Miss false q2583) _ (And.left (@Oom.Laws.L_add_up q2560 q2560 _ rfl)) q2582 q2582
           have q2585 := Oom.fuse_cancel _ _ _ _ _ _ q2566 q2561 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2586 := Oom.fuse_both _ _ _ _ _ _ q2585 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2587 := Oom.fuse_pos _ _ _ _ _ _ q2586 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2584)
           have q2588 := Oom.fuse_neg _ _ _ _ _ _ q2564 rfl rfl rfl false false q2587
           have q2589 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2542 (Oom.dot (Int.ofNat 1) q2561 Oom.dotZ)))) _ q2558 q2588
           let q2591 := Oom.L (q2480 + q2541)
           let q2592 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2591 q876)
           have q2601 := Oom.fuse_left _ _ _ _ _ _ q1919 q2481 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2602 := Oom.fuse_cancel _ _ _ _ _ _ q2601 q2591 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2603 := Oom.fuse_both _ _ _ _ _ _ q2602 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
           have q2605 := Oom.fuse_left _ _ _ _ _ _ q1919 q2542 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2606 := Oom.fuse_cancel _ _ _ _ _ _ q2605 q2591 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2607 := Oom.fuse_both _ _ _ _ _ _ q2606 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
           have q2610 := fun (q2590 : Oom.Miss true q419 → Oom.Miss true q2592 → Oom.Miss true q608 → False) (q2593 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2591 (Oom.dot
             (Int.ofNat 1) q2481 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2591 (Oom.dot (Int.ofNat 1) q2542 Oom.dotZ))) → False) (q2594 : Oom.Miss true q419) (q2595 : Oom.Miss true q608)
             (q2596 : Oom.Miss true q2484) (q2597 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2542 q876))) => have q2599 := (fun (q2598 : Oom.Miss true q2592) => q2590 q2594 q2598 q2595 :); have q2609 := (fun
             (q2600 : Oom.Holds true q2592) => have q2604 := (Oom.fuse_pos _ _ _ _ _ _ q2603 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2596 q2600 :); have q2608 := (Oom.fuse_pos _ _ _ _ _ _ q2607
             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2597 q2600 :); (q2593 q2604 q2608 :) :); (Oom.pivot _ _ q2599 q2609 :)
           let q2612 := width (Key ((Fin q4 × q2.Site × q2.Site ⊕ Bool × Fin q3 × q2.Site) ⊕ Bool × Fin c.k) (spool f) (book₁ f))
           let q2613 := Oom.L q2612
           let q2614 := Oom.dot (Int.ofNat 1) q2591 Oom.dotZ
           let q2615 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2613 q2614)
           have q2623 := Oom.fuse_right _ _ _ _ _ _ q987 q2591 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2624 := Oom.fuse_cancel _ _ _ _ _ _ q2623 q2613 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2625 := Oom.fuse_both _ _ _ _ _ _ q2624 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q2628 := fun (q2611 : Oom.Miss false q2615 → False) (q2616 : Oom.Miss true q419 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2613 q876)) → Oom.Miss true q608 → False) (q2617 : Oom.Miss true q419)
             (q2618 : Oom.Miss true q2592) (q2619 : Oom.Miss true q608) => have q2621 := (fun (q2620 : Oom.Miss false q2615) => q2611 q2620 :); have q2627 := (fun (q2622 : Oom.Holds false q2615) =>
             have q2626 := (Oom.fuse_pos _ _ _ _ _ _ q2625 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2618 q2622 :); (q2616 q2617 q2626 q2619 :) :); (Oom.pivot _ _ q2621 q2627 :)
           have q2629 := Oom.fuse_right _ _ _ _ _ _ q44 q2591 (Int.ofNat 1) (Int.negSucc 0) rfl
           let q2630 := Oom.L (width ((((Fin q4 × q2.Site × q2.Site ⊕ Bool × Fin q3 × q2.Site) ⊕ Bool × Fin c.k → Fin q2057) × Signed (book₁ f)) × Fin q2540 × Fin q2540))
           have q2631 := Oom.fuse_left _ _ _ _ _ _ q2629 q2630 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2632 := Oom.fuse_cancel _ _ _ _ _ _ q2631 q2613 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2633 := Oom.fuse_both _ _ _ _ _ _ q2632 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2634 := Oom.eq_le _ _ (@width_prod _ _ _ _ (@instFinitePinProd _ _ _ _ q2502 (@Signed.instFinitePin (book₁ f))) (@instFinitePinProd _ _ _ _ (@instFinitePinFin q2540) (@instFinitePinFin q2540)))
           have q2635 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2630 q2614)) (Oom.Laws.L_leRow _ _ q2634)
           have q2636 := Oom.fuse_cancel _ _ _ _ _ _ q50 q2591 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2637 := Oom.fuse_cancel _ _ _ _ _ _ q2636 q2630 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2638 := Oom.fuse_both _ _ _ _ _ _ q2637 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2639 := Oom.fuse_pos _ _ _ _ _ _ q2638 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2635
           have q2640 := Oom.fuse_neg _ _ _ _ _ _ q2633 rfl rfl rfl false false q2639
           have q2641 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2613 (Oom.dot (Int.ofNat 1) q2630 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q2612 _ (@Oom.eq_le q2612 _
             (@Key.bus_width _ _ _))) q2640
           let q2643 := Oom.L (Nat.card (Fin f.b) * q2612)
           let q2644 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2643 q607)
           have q2652 := Oom.fuse_left _ _ _ _ _ _ q1918 q873 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2653 := Oom.fuse_left _ _ _ _ _ _ q2652 q2613 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2654 := Oom.fuse_cancel _ _ _ _ _ _ q2653 q2643 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2655 := Oom.fuse_both _ _ _ _ _ _ q2654 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q2659 := fun (q2642 : Oom.Miss true q2644 → Oom.Miss true q419 → False) (q2645 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2643 (Oom.dot (Int.ofNat 1) q2613 (Oom.dot
             (Int.ofNat 1) q873 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2643 Oom.dotZ)) → False) (q2646 : Oom.Miss true q419) (q2647 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.ofNat 1) q2613 q876))) (q2648 : Oom.Miss true q608) => have q2650 := (fun (q2649 : Oom.Miss true q2644) => q2642 q2649 q2646 :); have q2658 := (fun (q2651 : Oom.Holds true q2644) =>
             have q2656 := (Oom.fuse_pos _ _ _ _ _ _ q2655 rfl rfl rfl false _ q2647 q2651 :); (q2645 q2656 (@Oom.fuse_pos _ _ _ _ q2644 q608 (@Oom.fuse_both _ _ _ _ _ q607 (@Oom.fuse_cancel _ _ _ _ q607 q607 q1918 q2643 _ _ (@Eq.refl ℤ
             (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2648 q2651) :) :); (Oom.pivot _ _ q2650 q2658 :)
           let q2661 := Oom.L q5
           let q2662 := Oom.dot (Int.ofNat 1) q2643 Oom.dotZ
           let q2663 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2661 q2662)
           let q2665 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2661 q607)
           have q2671 := Oom.fuse_right _ _ _ _ _ _ q986 q2643 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2672 := Oom.fuse_cancel _ _ _ _ _ _ q2671 q2661 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2673 := Oom.fuse_both _ _ _ _ _ _ q2672 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q2676 := fun (q2660 : Oom.Miss false q2663 → False) (q2664 : Oom.Miss true q2665 → Oom.Miss true q419 → False) (q2666 : Oom.Miss true q2644) (q2667 : Oom.Miss true q419) => have q2669 := (fun
             (q2668 : Oom.Miss false q2663) => q2660 q2668 :); have q2675 := (fun (q2670 : Oom.Holds false q2663) => have q2674 := (Oom.fuse_pos _ _ _ _ _ _ q2673 (@Eq.refl Bool true) (@Eq.refl Bool true)
             (@Eq.refl Bool true) true _ q2666 q2670 :); (q2664 q2674 q2667 :) :); (Oom.pivot _ _ q2669 q2675 :)
           have q2678 := @Finite.of_fintype (Base.Rung g.toBase) (Fin.fintype q3)
           have q2679 := @Finite.instProd _ _ q2678 (@Euc.Frame.finite c.k q2)
           have q2680 := @Finite.of_fintype (Base.Row g.toBase) (Fin.fintype q4)
           have q2681 := @Finite.instSum _ _ (@Finite.instProd _ _ q2680 q1054) (@Finite.instProd _ _ Bool.instFinite q2679)
           have q2682 := @Key.bus_pin _ (@Finite.instSum _ _ q2681 q1058) (spool f) (book₁ f)
           have q2683 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Slot f) (Fin.fintype f.b)) (fun (q2677 : Slot f) => q2682)
           have q2684 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (@Bus.card _ _ q2683))
           have q2685 := Oom.fuse_right _ _ _ _ _ _ q44 q2643 (Int.ofNat 1) (Int.negSucc 0) rfl
           let q2686 := width (Fin f.b → Key ((Fin q4 × q2.Site × q2.Site ⊕ Bool × Fin q3 × q2.Site) ⊕ Bool × Fin c.k) (spool f) (book₁ f))
           let q2687 := Oom.L (Nat.clog 2 (2 ^ q2686))
           have q2688 := Oom.fuse_left _ _ _ _ _ _ q2685 q2687 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2689 := Oom.fuse_cancel _ _ _ _ _ _ q2688 q2661 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2690 := Oom.fuse_both _ _ _ _ _ _ q2689 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2691 := @Key.bus_pin _ (@Finite.instSum _ _ q1057 q1058) (spool f) (book₁ f)
           have q2692 := @width_fun _ _ _ (@Finite.of_fintype (Fin f.b) (Fin.fintype f.b)) q2691
           let q2693 := Oom.L q2686
           have q2694 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2693 q2662)) (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q2692))
           have q2695 := Oom.fuse_cancel _ _ _ _ _ _ q50 q2643 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2696 := Oom.fuse_cancel _ _ _ _ _ _ q2695 q2693 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2697 := Oom.fuse_both _ _ _ _ _ _ q2696 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2698 := Oom.fuse_pos _ _ _ _ _ _ q2697 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2694
           have q2699 := Oom.fuse_left _ _ _ _ _ _ q2685 q2693 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2700 := Oom.fuse_cancel _ _ _ _ _ _ q2699 q2687 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2701 := Oom.fuse_both _ _ _ _ _ _ q2700 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2702 := Oom.fuse_neg _ _ _ _ _ _ q2701 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2698
           have q2703 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2687 (Oom.dot (Int.ofNat 1) q2693 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ q2686 (@Oom.eq_le _ q2686
             (@Oom.C.two q2686))) q2702
           have q2704 := Oom.fuse_cancel _ _ _ _ _ _ q2695 q2687 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2705 := Oom.fuse_both _ _ _ _ _ _ q2704 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2706 := Oom.fuse_pos _ _ _ _ _ _ q2705 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2703)
           have q2707 := Oom.fuse_neg _ _ _ _ _ _ q2690 rfl rfl rfl false false q2706
           have q2708 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2661 (Oom.dot (Int.ofNat 1) q2687 Oom.dotZ)))) _ q2684 q2707
           let q2710 := Oom.L q6
           let q2711 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2710 (Oom.dot (Int.ofNat 1) q604 (Oom.dot (Int.ofNat 104) q146 (Oom.dot (Int.ofNat 10000) q86 q10))))
           have q2718 := Oom.fuse_both _ _ _ _ _ _ q898 q86 (Int.negSucc 99999) (Int.ofNat 10000) (Int.negSucc 89999) rfl
           have q2719 := Oom.fuse_cancel _ _ _ _ _ _ q2718 q146 (Int.negSucc 103) (Int.ofNat 104) rfl
           have q2720 := Oom.fuse_cancel _ _ _ _ _ _ q2719 q604 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2721 := Oom.fuse_cancel _ _ _ _ _ _ q2720 q2710 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2722 := Oom.fuse_both _ _ _ _ _ _ q2721 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
           have q2725 := fun (q2709 : Oom.Miss false q2711 → False) (q2712 : Oom.Miss true q2665 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2710 q607)) → False) (q2713 : Oom.Miss true q2665)
             (q2714 : Oom.Miss true q419) => have q2716 := (fun (q2715 : Oom.Miss false q2711) => q2709 q2715 :); have q2724 := (fun (q2717 : Oom.Holds false q2711) =>
             have q2723 := (Oom.fuse_pos _ _ _ _ _ _ q2722 rfl rfl rfl true _ q2714 q2717 :); (q2712 q2713 q2723 :) :); (Oom.pivot _ _ q2716 q2724 :)
           let q2727 := Oom.L (c.r ^ shield 10000)
           let q2728 := Oom.L (Focus.hop f)
           have q2731 := fun (q2726 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2710 (Oom.dot (Int.ofNat 1) q2727 (Oom.dot (Int.ofNat 1) q2728 Oom.dotZ))))) (q2729 : Oom.Miss false (Oom.dot
             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2710 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q6)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2710 _ _ _
             (@Oom.Order.step _ _ q2728 q2727 _ _ rfl) rfl) q2726) q2729
           have q2732 := Oom.fuse_right _ _ _ _ _ _ q939 q86 (Int.ofNat 10000) (Int.negSucc 9999) rfl
           have q2733 := Oom.fuse_right _ _ _ _ _ _ q2732 q146 (Int.ofNat 104) (Int.negSucc 103) rfl
           have q2734 := Oom.fuse_right _ _ _ _ _ _ q2733 q604 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2735 := Oom.fuse_left _ _ _ _ _ _ q2734 q2728 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q2736 := Oom.fuse_left _ _ _ _ _ _ q2735 q2727 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2737 := Oom.fuse_cancel _ _ _ _ _ _ q2736 q2710 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2738 := Oom.fuse_both _ _ _ _ _ _ q2737 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q2739 := Oom.fuse_cancel _ _ _ _ _ _ q626 q86 (Int.negSucc 9999) (Int.ofNat 10000) rfl
           have q2740 := Oom.fuse_left _ _ _ _ _ _ q2739 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q2741 := Oom.fuse_left _ _ _ _ _ _ q2740 q604 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2742 := Oom.fuse_left _ _ _ _ _ _ q2741 q2728 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q2743 := Oom.fuse_cancel _ _ _ _ _ _ q2742 q2727 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2744 := Oom.fuse_both _ _ _ _ _ _ q2743 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q2745 := Oom.fuse_cancel _ _ _ _ _ _ q897 q146 (Int.negSucc 103) (Int.ofNat 104) rfl
           have q2746 := Oom.fuse_cancel _ _ _ _ _ _ q2745 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2747 := Oom.fuse_cancel _ _ _ _ _ _ q2746 q2728 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2748 := Oom.fuse_both _ _ _ _ _ _ q2747 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2749 := Oom.eq_le (Focus.hop f) _ (@Eq.refl ℕ (f.b * f.w))
           let q2750 := Oom.L (f.b * f.w)
           have q2751 := Oom.fuse_right _ _ _ _ _ _ q939 q146 (Int.ofNat 104) (Int.negSucc 103) rfl
           have q2752 := Oom.fuse_right _ _ _ _ _ _ q2751 q604 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2753 := Oom.fuse_left _ _ _ _ _ _ q2752 q2750 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q2754 := Oom.fuse_cancel _ _ _ _ _ _ q2753 q2728 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2755 := Oom.fuse_both _ _ _ _ _ _ q2754 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           let q2757 := Oom.L f.w
           let q2759 := Oom.dot (Int.negSucc 0) q2750 Oom.dotZ
           have q2760 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (f.b * f.w))
           have q2762 := fun (q2756 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2750 (Oom.dot (Int.ofNat 1) q2757 (Oom.dot (Int.ofNat 1) q940 Oom.dotZ))))) (q2758 : Oom.Miss false (Oom.dot
             (Int.negSucc 0) Oom.dotU q2759)) => And.left q2760 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2750 _ _ _ (@Oom.Order.step _ _ q940 q2757 _ _ rfl) rfl) q2756) q2758
           have q2763 := Oom.fuse_left _ _ _ _ _ _ q2751 q940 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2764 := Oom.fuse_right _ _ _ _ _ _ q2763 q604 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2765 := Oom.fuse_left _ _ _ _ _ _ q2764 q2757 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q2766 := Oom.fuse_cancel _ _ _ _ _ _ q2765 q2750 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2767 := Oom.fuse_both _ _ _ _ _ _ q2766 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q2768 := Oom.fuse_cancel _ _ _ _ _ _ q626 q146 (Int.negSucc 103) (Int.ofNat 104) rfl
           have q2769 := Oom.fuse_left _ _ _ _ _ _ q2768 q940 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2770 := Oom.fuse_cancel _ _ _ _ _ _ q2769 q604 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2771 := Oom.fuse_cancel _ _ _ _ _ _ q2770 q2757 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2772 := Oom.fuse_both _ _ _ _ _ _ q2771 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q2773 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.w_eq c f))
           have q2774 := Oom.fuse_right _ _ _ _ _ _ q44 q146 (Int.ofNat 104) (Int.negSucc 103) rfl
           have q2775 := Oom.fuse_right _ _ _ _ _ _ q2774 q604 (Int.ofNat 1) (Int.negSucc 0) rfl
           let q2776 := Oom.L q1773
           have q2777 := Oom.fuse_left _ _ _ _ _ _ q2775 q2776 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2778 := Oom.fuse_cancel _ _ _ _ _ _ q2777 q2757 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2779 := Oom.fuse_both _ _ _ _ _ _ q2778 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q2780 := Oom.fuse_cancel _ _ _ _ _ _ q50 q146 (Int.negSucc 103) (Int.ofNat 104) rfl
           have q2781 := Oom.fuse_cancel _ _ _ _ _ _ q2780 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2782 := Oom.fuse_cancel _ _ _ _ _ _ q2781 q2776 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2783 := Oom.fuse_both _ _ _ _ _ _ q2782 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           let q2785 := Oom.L q1610
           let q2787 := Oom.dot (Int.negSucc 0) q2776 Oom.dotZ
           have q2789 := fun (q2784 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2776 (Oom.dot (Int.ofNat 1) q2785 (Oom.dot (Int.ofNat 1) q707 Oom.dotZ))))) (q2786 : Oom.Miss false (Oom.dot
             (Int.negSucc 0) Oom.dotU q2787)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1773)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2776 _ _ _ (@Oom.Order.step _ _ q707 q2785 _ _ rfl) rfl) q2784) q2786
           have q2790 := Oom.fuse_left _ _ _ _ _ _ q2775 q707 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2791 := Oom.fuse_left _ _ _ _ _ _ q2790 q2785 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q2792 := Oom.fuse_cancel _ _ _ _ _ _ q2791 q2776 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2793 := Oom.fuse_both _ _ _ _ _ _ q2792 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2794 := Oom.fuse_left _ _ _ _ _ _ q2780 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2795 := Oom.fuse_left _ _ _ _ _ _ q2794 q707 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2796 := Oom.fuse_cancel _ _ _ _ _ _ q2795 q2785 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2797 := Oom.fuse_both _ _ _ _ _ _ q2796 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2798 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q1610) _ (shield_eq 104) (@Eq.refl Bool true)
           have q2799 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
           have q2800 := Oom.fuse_right _ _ _ _ _ _ q2799 q146 (Int.ofNat 104) (Int.negSucc 0) rfl
           have q2801 := Oom.fuse_left _ _ _ _ _ _ q2800 q677 (Int.ofNat 104) (Int.ofNat 1) rfl
           have q2802 := Oom.fuse_cancel _ _ _ _ _ _ q2801 q2785 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2803 := Oom.fuse_both _ _ _ _ _ _ q2802 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q2804 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
           have q2805 := Oom.fuse_right _ _ _ _ _ _ q44 q146 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2806 := Oom.fuse_left _ _ _ _ _ _ q2805 q692 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2807 := Oom.fuse_cancel _ _ _ _ _ _ q2806 q677 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2808 := Oom.fuse_both _ _ _ _ _ _ q2807 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2809 := Oom.fuse_cancel _ _ _ _ _ _ q50 q146 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2810 := Oom.fuse_cancel _ _ _ _ _ _ q2809 q692 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2811 := Oom.fuse_both _ _ _ _ _ _ q2810 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q2812 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
           have q2813 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q692 (Oom.dot (Int.ofNat 1) q146 Oom.dotZ))) q2812
           have q2814 := Oom.fuse_pos _ _ _ _ _ _ q2811 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2813
           have q2815 := Oom.fuse_neg _ _ _ _ _ _ q2808 rfl rfl rfl false false q2814
           have q2816 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q677 (Oom.dot (Int.ofNat 1) q692 Oom.dotZ)))) _ q2804 q2815
           have q2817 := Oom.fuse_cancel _ _ _ _ _ _ q2809 q677 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2818 := Oom.fuse_both _ _ _ _ _ _ q2817 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q2819 := Oom.fuse_pos _ _ _ _ _ _ q2818 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2816)
           have q2820 := Oom.fuse_neg _ _ _ _ _ _ q2803 rfl rfl rfl false false q2819
           have q2821 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
           have q2822 := Oom.fuse_right _ _ _ _ _ _ q2821 q116 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
           have q2823 := Oom.fuse_cancel _ _ _ _ _ _ q2822 q146 (Int.negSucc 103) (Int.ofNat 1) rfl
           have q2824 := Oom.fuse_both _ _ _ _ _ _ q2823 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2825 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000) (Int.ofNat 1)
           have q2826 := Oom.fuse_right _ _ _ _ _ _ q2825 q86 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
           have q2827 := Oom.fuse_cancel _ _ _ _ _ _ q2826 q116 (Int.negSucc 103999999999999999999) (Int.ofNat 1) rfl
           have q2828 := Oom.fuse_both _ _ _ _ _ _ q2827 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2829 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000) (Int.ofNat 1)
           have q2830 := Oom.fuse_right _ _ _ _ _ _ q2829 q56 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
           have q2831 := Oom.fuse_cancel _ _ _ _ _ _ q2830 q86 (Int.negSucc 103999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2832 := Oom.fuse_both _ _ _ _ _ _ q2831 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2833 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
           have q2834 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999)
           have q2835 := Oom.fuse_right _ _ _ _ _ _ q2833 q25 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) q2834
           have q2836 := Oom.fuse_cancel _ _ _ _ _ _ q2835 q56 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2837 := Oom.fuse_both _ _ _ _ _ _ q2836 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2838 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000)
             (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
           have q2839 := Oom.fuse_cancel _ _ _ _ _ _ q2838 q25 (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2840 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
           have q2841 := Oom.fuse_both _ _ _ _ _ _ q2839 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2840
           have q2842 := Oom.fuse_pos _ _ _ _ _ _ q2841 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1183
           have q2843 := Oom.fuse_pos _ _ _ _ _ _ q2837 rfl rfl rfl true _ q2842 q1134
           have q2844 := Oom.fuse_pos _ _ _ _ _ _ q2832 rfl rfl rfl true _ q2843 q1503
           have q2845 := Oom.fuse_pos _ _ _ _ _ _ q2828 rfl rfl rfl true _ q2844 q1505
           have q2846 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q164 q174)
           have q2847 := Oom.fuse_pos _ _ _ _ _ _ q2824 rfl rfl rfl true _ q2845 q2846
           have q2848 := Oom.fuse_cancel _ _ _ _ _ _ q2774 q2785 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2849 := Oom.fuse_both _ _ _ _ _ _ q2848 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
           have q2850 := Oom.fuse_neg _ _ _ _ _ _ q2849 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2847
           let q2851 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2785 Oom.dotZ)
           have q2852 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2785 (Oom.dot (Int.ofNat 104) q677 Oom.dotZ)))) (Oom.Miss false q2851) _ q2798 q2820 q2850
           have q2853 := Oom.fuse_pos _ _ _ _ _ _ q2797 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q729 q707 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q735)) (Oom.FM.Forward.toHolds _ _ q2852)
           have q2854 := Oom.fuse_neg _ _ _ _ _ _ q2793 rfl rfl rfl false false q2853
           have q2855 := Oom.fuse_left _ _ _ _ _ _ q50 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q2856 := Oom.fuse_cancel _ _ _ _ _ _ q2855 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2857 := Oom.fuse_both _ _ _ _ _ _ q2856 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
           have q2858 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor f.bits)
           have q2859 := Oom.fuse_pos _ _ _ _ _ _ q2857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2847 q2858
           have q2860 := Oom.fuse_cancel _ _ _ _ _ _ q2775 q2776 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2861 := Oom.fuse_both _ _ _ _ _ _ q2860 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2862 := Oom.fuse_neg _ _ _ _ _ _ q2861 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2859
           have q2863 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2789 q2854 q2862)
           have q2864 := Oom.fuse_pos _ _ _ _ _ _ q2783 rfl rfl rfl true _ Oom.miss_zero q2863
           have q2865 := Oom.fuse_neg _ _ _ _ _ _ q2779 rfl rfl rfl false false q2864
           have q2866 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2757 (Oom.dot (Int.ofNat 1) q2776 Oom.dotZ)))) _ q2773 q2865
           have q2867 := Oom.fuse_pos _ _ _ _ _ _ q2772 rfl rfl rfl true _ q966 (Oom.FM.Forward.toHolds _ _ q2866)
           have q2868 := Oom.fuse_neg _ _ _ _ _ _ q2767 rfl rfl rfl false false q2867
           have q2869 := Oom.fuse_left _ _ _ _ _ _ q2821 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2870 := Oom.fuse_right _ _ _ _ _ _ q2869 q116 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
           have q2871 := Oom.fuse_cancel _ _ _ _ _ _ q2870 q146 (Int.negSucc 103) (Int.ofNat 1) rfl
           have q2872 := Oom.fuse_both _ _ _ _ _ _ q2871 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2873 := Oom.fuse_left _ _ _ _ _ _ q2825 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2874 := Oom.fuse_right _ _ _ _ _ _ q2873 q86 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
           have q2875 := Oom.fuse_cancel _ _ _ _ _ _ q2874 q116 (Int.negSucc 103999999999999999999) (Int.ofNat 1) rfl
           have q2876 := Oom.fuse_both _ _ _ _ _ _ q2875 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2877 := Oom.fuse_left _ _ _ _ _ _ q2829 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2878 := Oom.fuse_right _ _ _ _ _ _ q2877 q56 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
           have q2879 := Oom.fuse_cancel _ _ _ _ _ _ q2878 q86 (Int.negSucc 103999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2880 := Oom.fuse_both _ _ _ _ _ _ q2879 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2881 := Oom.fuse_left _ _ _ _ _ _ q2833 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2882 := Oom.fuse_right _ _ _ _ _ _ q2881 q25 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) q2834
           have q2883 := Oom.fuse_cancel _ _ _ _ _ _ q2882 q56 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2884 := Oom.fuse_both _ _ _ _ _ _ q2883 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2885 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
           have q2886 := Oom.fuse_left _ _ _ _ _ _ q2885 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2887 := Oom.fuse_cancel _ _ _ _ _ _ q2886 q25 (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2888 := Oom.fuse_both _ _ _ _ _ _ q2887 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q2840
           have q2889 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
           have q2890 := Oom.fuse_cancel _ _ _ _ _ _ q2889 (Oom.V q9) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2891 := Oom.fuse_both _ _ _ _ _ _ q2890 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) q2840
           have q2892 := Oom.fuse_pos _ _ _ _ _ _ q2891 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q9))
           have q2893 := Oom.fuse_pos _ _ _ _ _ _ q2888 rfl rfl rfl true _ q2892 q1183
           have q2894 := Oom.fuse_pos _ _ _ _ _ _ q2884 rfl rfl rfl true _ q2893 q1134
           have q2895 := Oom.fuse_pos _ _ _ _ _ _ q2880 rfl rfl rfl true _ q2894 q1503
           have q2896 := Oom.fuse_pos _ _ _ _ _ _ q2876 rfl rfl rfl true _ q2895 q1505
           have q2897 := Oom.fuse_pos _ _ _ _ _ _ q2872 rfl rfl rfl true _ q2896 q2846
           have q2898 := Oom.fuse_left _ _ _ _ _ _ q626 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q2899 := Oom.fuse_cancel _ _ _ _ _ _ q2898 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2900 := Oom.fuse_both _ _ _ _ _ _ q2899 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2901 := Oom.fuse_pos _ _ _ _ _ _ q2900 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2897 q2858
           have q2902 := Oom.fuse_cancel _ _ _ _ _ _ q2752 q2750 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2903 := Oom.fuse_both _ _ _ _ _ _ q2902 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2904 := Oom.fuse_neg _ _ _ _ _ _ q2903 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2901
           have q2905 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2762 q2868 q2904)
           have q2906 := Oom.fuse_cancel _ _ _ _ _ _ q2746 q2750 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2907 := Oom.fuse_both _ _ _ _ _ _ q2906 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2908 := Oom.fuse_pos _ _ _ _ _ _ q2907 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2905
           have q2909 := Oom.fuse_neg _ _ _ _ _ _ q2755 rfl rfl rfl false false q2908
           have q2910 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2728 (Oom.dot (Int.ofNat 1) q2750 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2749) q2909
           have q2911 := Oom.fuse_pos _ _ _ _ _ _ q2748 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2910)
           have q2912 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
           have q2913 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
           have q2914 := Oom.fuse_right _ _ _ _ _ _ q2913 q86 (Int.ofNat 10000) (Int.negSucc 0) rfl
           let q2915 := Oom.L c.r
           have q2916 := Oom.fuse_left _ _ _ _ _ _ q2914 q2915 (Int.ofNat 10000) (Int.ofNat 1) rfl
           have q2917 := Oom.fuse_cancel _ _ _ _ _ _ q2916 q2727 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2918 := Oom.fuse_both _ _ _ _ _ _ q2917 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q2919 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r_eq c))
           have q2920 := Oom.fuse_right _ _ _ _ _ _ q44 q86 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2921 := Oom.fuse_left _ _ _ _ _ _ q2920 (Oom.L q2213) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q2922 := Oom.fuse_cancel _ _ _ _ _ _ q2921 q2915 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2923 := Oom.fuse_both _ _ _ _ _ _ q2922 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q2924 := Oom.fuse_cancel _ _ _ _ _ _ q50 q86 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q2925 := Oom.fuse_cancel _ _ _ _ _ _ q2924 (Oom.L q2213) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2926 := Oom.fuse_both _ _ _ _ _ _ q2925 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q2927 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2213) (Oom.dot (Int.ofNat 1) q86 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q2213))
           have q2928 := Oom.fuse_pos _ _ _ _ _ _ q2926 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2927
           have q2929 := Oom.fuse_neg _ _ _ _ _ _ q2923 rfl rfl rfl false false q2928
           let q2930 := Oom.dot (Int.ofNat 1) (Oom.L q2213) Oom.dotZ
           have q2931 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2915 q2930))) _ q2919 q2929
           have q2932 := Oom.fuse_cancel _ _ _ _ _ _ q2924 q2915 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q2933 := Oom.fuse_both _ _ _ _ _ _ q2932 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q2934 := Oom.fuse_pos _ _ _ _ _ _ q2933 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2931)
           have q2935 := Oom.fuse_neg _ _ _ _ _ _ q2918 rfl rfl rfl false false q2934
           have q2936 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
           have q2937 := Oom.fuse_right _ _ _ _ _ _ q2936 q56 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
           have q2938 := Oom.fuse_cancel _ _ _ _ _ _ q2937 q86 (Int.negSucc 9999) (Int.ofNat 1) rfl
           have q2939 := Oom.fuse_both _ _ _ _ _ _ q2938 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2940 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
           have q2941 := Oom.fuse_right _ _ _ _ _ _ q2940 q25 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
           have q2942 := Oom.fuse_cancel _ _ _ _ _ _ q2941 q56 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
           have q2943 := Oom.fuse_both _ _ _ _ _ _ q2942 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2944 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000001)
           have q2945 := Oom.fuse_cancel _ _ _ _ _ _ q2944 q25 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2946 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000)
           have q2947 := Oom.fuse_both _ _ _ _ _ _ q2945 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2946
           have q2948 := Oom.fuse_pos _ _ _ _ _ _ q2947 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1183
           have q2949 := Oom.fuse_pos _ _ _ _ _ _ q2943 rfl rfl rfl true _ q2948 q1134
           have q2950 := Oom.fuse_pos _ _ _ _ _ _ q2939 rfl rfl rfl true _ q2949 q1503
           have q2951 := Oom.fuse_right _ _ _ _ _ _ q44 q86 (Int.ofNat 10000) (Int.negSucc 9999) rfl
           have q2952 := Oom.fuse_cancel _ _ _ _ _ _ q2951 q2727 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2953 := Oom.fuse_both _ _ _ _ _ _ q2952 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
           have q2954 := Oom.fuse_neg _ _ _ _ _ _ q2953 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2950
           have q2955 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2727 (Oom.dot (Int.ofNat 10000) q2915 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
             (Int.negSucc 0) q2727 Oom.dotZ))) _ q2912 q2935 q2954
           have q2956 := Oom.fuse_pos _ _ _ _ _ _ q2744 rfl rfl rfl true _ q2911 (Oom.FM.Forward.toHolds _ _ q2955)
           have q2957 := Oom.fuse_neg _ _ _ _ _ _ q2738 rfl rfl rfl false false q2956
           have q2958 := Oom.fuse_left _ _ _ _ _ _ q626 q86 (Int.negSucc 9999) (Int.negSucc 9999) rfl
           have q2959 := Oom.fuse_left _ _ _ _ _ _ q2958 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q2960 := Oom.fuse_cancel _ _ _ _ _ _ q2959 q604 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2961 := Oom.fuse_both _ _ _ _ _ _ q2960 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2962 := Oom.fuse_left _ _ _ _ _ _ q2869 q86 (Int.negSucc 9999) (Int.negSucc 9999) rfl
           have q2963 := Oom.fuse_right _ _ _ _ _ _ q2962 q116 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
           have q2964 := Oom.fuse_cancel _ _ _ _ _ _ q2963 q146 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2965 := Oom.fuse_both _ _ _ _ _ _ q2964 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2966 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000010000) (Int.ofNat 1)
           have q2967 := Oom.fuse_left _ _ _ _ _ _ q2966 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2968 := Oom.fuse_right _ _ _ _ _ _ q2967 q56 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000009999999999999999999999) rfl
           have q2969 := Oom.fuse_cancel _ _ _ _ _ _ q2968 q86 (Int.negSucc 104000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2970 := Oom.fuse_both _ _ _ _ _ _ q2969 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
           have q2971 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
           have q2972 := Oom.fuse_left _ _ _ _ _ _ q2971 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2973 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000009999999999999999999999999999999999999999)
           have q2974 := Oom.fuse_right _ _ _ _ _ _ q2972 q25 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000009999999999999999999999999999999999999999) q2973
           have q2975 := Oom.fuse_cancel _ _ _ _ _ _ q2974 q56 (Int.negSucc 104000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2976 := Oom.fuse_both _ _ _ _ _ _ q2975 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
           have q2977 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000010000000000000000000000000000000000000000) (Int.ofNat 1)
           have q2978 := Oom.fuse_left _ _ _ _ _ _ q2977 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2979 := Oom.fuse_cancel _ _ _ _ _ _ q2978 q25 (Int.negSucc 104000000000000000000000000000000009999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2980 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000)
           have q2981 := Oom.fuse_both _ _ _ _ _ _ q2979 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000) q2980
           have q2982 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000010000000000000000000000000000000000000000000000000000000001)
           have q2983 := Oom.fuse_cancel _ _ _ _ _ _ q2982 (Oom.V q9) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q2984 := Oom.fuse_both _ _ _ _ _ _ q2983 Oom.dotU (Int.negSucc 104000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) q2980
           have q2985 := Oom.fuse_pos _ _ _ _ _ _ q2984 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q9))
           have q2986 := Oom.fuse_pos _ _ _ _ _ _ q2981 rfl rfl rfl true _ q2985 q1183
           have q2987 := Oom.fuse_pos _ _ _ _ _ _ q2976 rfl rfl rfl true _ q2986 q1134
           have q2988 := Oom.fuse_pos _ _ _ _ _ _ q2970 rfl rfl rfl true _ q2987 q1503
           have q2989 := Oom.fuse_both _ _ _ _ _ _ q2873 q86 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000009999) rfl
           have q2990 := Oom.fuse_cancel _ _ _ _ _ _ q2989 q116 (Int.negSucc 103999999999999999999) (Int.ofNat 1) rfl
           have q2991 := Oom.fuse_both _ _ _ _ _ _ q2990 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2992 := Oom.fuse_pos _ _ _ _ _ _ q2991 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2988 q1505
           have q2993 := Oom.fuse_pos _ _ _ _ _ _ q2965 rfl rfl rfl true _ q2992 q2846
           have q2994 := Oom.fuse_pos _ _ _ _ _ _ q2961 rfl rfl rfl true _ q2993 q2858
           have q2995 := Oom.fuse_cancel _ _ _ _ _ _ q2734 q2710 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q2996 := Oom.fuse_both _ _ _ _ _ _ q2995 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q2997 := Oom.fuse_neg _ _ _ _ _ _ q2996 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2994
           let q2999 := Oom.L q7
           let q3000 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2999 q607)
           have q3006 := Oom.fuse_left _ _ _ _ _ _ q1918 q2661 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q3007 := Oom.fuse_cancel _ _ _ _ _ _ q3006 q2999 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3008 := Oom.fuse_both _ _ _ _ _ _ q3007 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q3010 := Oom.fuse_left _ _ _ _ _ _ q1918 q2710 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q3011 := Oom.fuse_cancel _ _ _ _ _ _ q3010 q2999 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3012 := Oom.fuse_both _ _ _ _ _ _ q3011 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q3016 := fun (q2998 : Oom.Miss true q3000 → False) (q3001 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2999 (Oom.dot (Int.ofNat 1) q2661 Oom.dotZ))) → Oom.Miss false (Oom.dot
             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2999 (Oom.dot (Int.ofNat 1) q2710 Oom.dotZ))) → False) (q3002 : Oom.Miss true q2665) (q3003 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
             (Int.ofNat 1) q2710 q607))) => have q3014 := (fun (q3005 : Oom.Holds true q3000) => have q3009 := (Oom.fuse_pos _ _ _ _ _ _ q3008 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3002 q3005 :);
             have q3013 := (Oom.fuse_pos _ _ _ _ _ _ q3012 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3003 q3005 :); (q3001 q3009 q3013 :) :);
             (Oom.pivot _ _ (fun (q3004 : Oom.Miss true q3000) => q2998 q3004) q3014 :)
           let q3018 := Oom.L (boost c * boxGuess f)
           have q3021 := Oom.fuse_right _ _ _ _ _ _ q44 (Oom.V q9) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3022 := Oom.fuse_right _ _ _ _ _ _ q3021 q56 (Int.negSucc 999999) (Int.ofNat 1000000) rfl
           have q3023 := Oom.fuse_right _ _ _ _ _ _ q3022 q86 (Int.negSucc 99999) (Int.ofNat 100000) rfl
           have q3024 := Oom.fuse_right _ _ _ _ _ _ q3023 q146 (Int.negSucc 103) (Int.ofNat 104) (@Eq.refl ℤ (Int.ofNat 104))
           have q3025 := Oom.fuse_right _ _ _ _ _ _ q3024 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3026 := Oom.fuse_left _ _ _ _ _ _ q3025 q3018 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3027 := Oom.fuse_cancel _ _ _ _ _ _ q3026 q2999 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q3028 := Oom.fuse_both _ _ _ _ _ _ q3027 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3029 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.V q9) (Int.ofNat 1) (Int.negSucc 0) rfl
           have q3030 := Oom.fuse_cancel _ _ _ _ _ _ q3029 q56 (Int.ofNat 1000000) (Int.negSucc 999999) rfl
           have q3031 := Oom.fuse_cancel _ _ _ _ _ _ q3030 q86 (Int.ofNat 100000) (Int.negSucc 99999) rfl
           have q3032 := Oom.fuse_cancel _ _ _ _ _ _ q3031 q146 (Int.ofNat 104) (Int.negSucc 103) (@Eq.refl ℤ (Int.ofNat 0))
           have q3033 := Oom.fuse_cancel _ _ _ _ _ _ q3032 q604 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q3034 := Oom.fuse_cancel _ _ _ _ _ _ q3033 q3018 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3035 := Oom.fuse_both _ _ _ _ _ _ q3034 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           let q3037 := Oom.L (boxGuess f)
           have q3041 := fun (q3036 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3018 (Oom.dot (Int.negSucc 0) q3037 (Oom.dot (Int.negSucc 0) (Oom.L (boost c)) Oom.dotZ))))) (q3038 : Oom.Miss false (Oom.dot
             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (boost c)) Oom.dotZ))) (q3039 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3037 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
             (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q3018 _ _ _ (@Oom.Order.step _ _ _ q3037 _ _ rfl) rfl) q3036) q3038 q3039
           have q3042 := Oom.fuse_left _ _ _ _ _ _ q3025 (Oom.L (boost c)) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3043 := Oom.fuse_left _ _ _ _ _ _ q3042 q3037 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3044 := Oom.fuse_cancel _ _ _ _ _ _ q3043 q3018 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3045 := Oom.fuse_both _ _ _ _ _ _ q3044 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3046 := Oom.fuse_left _ _ _ _ _ _ q3030 q86 (Int.ofNat 100000) (Int.ofNat 100000) rfl
           have q3047 := Oom.fuse_cancel _ _ _ _ _ _ q3046 q146 (Int.ofNat 104) (Int.negSucc 103) (@Eq.refl ℤ (Int.ofNat 0))
           have q3048 := Oom.fuse_cancel _ _ _ _ _ _ q3047 q604 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3049 := Oom.fuse_left _ _ _ _ _ _ q3048 (Oom.L (boost c)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3050 := Oom.fuse_cancel _ _ _ _ _ _ q3049 q3037 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3051 := Oom.fuse_both _ _ _ _ _ _ q3050 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           let q3053 := Oom.L (c.r ^ shield 100000)
           have q3054 := Oom.eq_le _ (boost c) (@Eq.refl ℕ (c.r ^ shield 100000 :))
           have q3056 := fun (q3052 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (boost c)) (Oom.dot (Int.negSucc 0) q3053 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q3054 (@Oom.Order.restore _ _ _ _
             (@Oom.Order.step _ _ q3053 _ _ _ rfl) q3052)
           have q3057 := Oom.fuse_right _ _ _ _ _ _ q44 q86 (Int.negSucc 99999) (Int.ofNat 100000) rfl
           have q3058 := Oom.fuse_left _ _ _ _ _ _ q3057 q3053 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3059 := Oom.fuse_cancel _ _ _ _ _ _ q3058 (Oom.L (boost c)) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q3060 := Oom.fuse_both _ _ _ _ _ _ q3059 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3061 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 100000 :)) _ (shield_eq 100000) (@Eq.refl Bool true)
           have q3062 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 100000)
           have q3063 := Oom.fuse_right _ _ _ _ _ _ q3062 q86 (Int.negSucc 99999) (Int.ofNat 1) rfl
           have q3064 := Oom.fuse_left _ _ _ _ _ _ q3063 q2915 (Int.negSucc 99999) (Int.negSucc 0) rfl
           have q3065 := Oom.fuse_cancel _ _ _ _ _ _ q3064 q3053 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q3066 := Oom.fuse_both _ _ _ _ _ _ q3065 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3069 := fun (q3067 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2915 (Oom.dot (Int.negSucc 0) (Oom.L q2213) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r_eq c)))
             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q2915 _ _ rfl) q3067)
           have q3070 := Oom.fuse_right _ _ _ _ _ _ q44 q86 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3071 := Oom.fuse_left _ _ _ _ _ _ q3070 (Oom.L q2213) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3072 := Oom.fuse_cancel _ _ _ _ _ _ q3071 q2915 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q3073 := Oom.fuse_both _ _ _ _ _ _ q3072 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3074 := Oom.fuse_cancel _ _ _ _ _ _ q50 q86 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q3075 := Oom.fuse_cancel _ _ _ _ _ _ q3074 (Oom.L q2213) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3076 := Oom.fuse_both _ _ _ _ _ _ q3075 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3077 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2213) (Oom.dot (Int.negSucc 0) q86 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q2213))
           have q3078 := Oom.fuse_pos _ _ _ _ _ _ q3076 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3077
           have q3079 := Oom.fuse_neg _ _ _ _ _ _ q3073 rfl rfl rfl false false q3078
           have q3080 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3069 q3079)
           have q3081 := Oom.fuse_cancel _ _ _ _ _ _ q3074 q2915 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3082 := Oom.fuse_both _ _ _ _ _ _ q3081 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3083 := Oom.fuse_pos _ _ _ _ _ _ q3082 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3080
           have q3084 := Oom.fuse_neg _ _ _ _ _ _ q3066 rfl rfl rfl false false q3083
           have q3085 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3053 (Oom.dot (Int.negSucc 99999) q2915 Oom.dotZ)))) _ q3061 q3084
           have q3086 := Oom.fuse_cancel _ _ _ _ _ _ q50 q86 (Int.ofNat 100000) (Int.negSucc 99999) rfl
           have q3087 := Oom.fuse_cancel _ _ _ _ _ _ q3086 q3053 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3088 := Oom.fuse_both _ _ _ _ _ _ q3087 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3089 := Oom.fuse_pos _ _ _ _ _ _ q3088 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3085)
           have q3090 := Oom.fuse_neg _ _ _ _ _ _ q3060 rfl rfl rfl false false q3089
           have q3091 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3056 q3090)
           have q3092 := Oom.fuse_cancel _ _ _ _ _ _ q3086 (Oom.L (boost c)) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3093 := Oom.fuse_both _ _ _ _ _ _ q3092 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3094 := Oom.fuse_pos _ _ _ _ _ _ q3093 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3091
           let q3096 := Oom.L (Focus.hop f * c.r0 ^ shield 1000000)
           have q3098 := fun (q3095 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3037 (Oom.dot (Int.negSucc 0) q3096 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
             (@Oom.Order.step _ _ q3096 q3037 _ _ rfl) q3095)
           have q3099 := Oom.fuse_right _ _ _ _ _ _ q3022 q146 (Int.negSucc 103) (Int.ofNat 104) rfl
           have q3100 := Oom.fuse_right _ _ _ _ _ _ q3099 q604 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q3101 := Oom.fuse_left _ _ _ _ _ _ q3100 q3096 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3102 := Oom.fuse_cancel _ _ _ _ _ _ q3101 q3037 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3103 := Oom.fuse_both _ _ _ _ _ _ q3102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3104 := Oom.fuse_cancel _ _ _ _ _ _ q3030 q146 (Int.ofNat 104) (Int.negSucc 103) rfl
           have q3105 := Oom.fuse_cancel _ _ _ _ _ _ q3104 q604 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3106 := Oom.fuse_cancel _ _ _ _ _ _ q3105 q3096 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3107 := Oom.fuse_both _ _ _ _ _ _ q3106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           let q3109 := Oom.L (c.r0 ^ shield 1000000)
           have q3113 := fun (q3108 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3096 (Oom.dot (Int.negSucc 0) q3109 (Oom.dot (Int.negSucc 0) q2728 Oom.dotZ))))) (q3110 : Oom.Miss false (Oom.dot
             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2728 Oom.dotZ))) (q3111 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3109 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
             (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q3096 _ _ _ (@Oom.Order.step _ _ q2728 q3109 _ _ rfl) rfl) q3108) q3110 q3111
           have q3114 := Oom.fuse_left _ _ _ _ _ _ q3100 q2728 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3115 := Oom.fuse_left _ _ _ _ _ _ q3114 q3109 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3116 := Oom.fuse_cancel _ _ _ _ _ _ q3115 q3096 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3117 := Oom.fuse_both _ _ _ _ _ _ q3116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3118 := Oom.fuse_cancel _ _ _ _ _ _ q212 q56 (Int.ofNat 1000000) (Int.negSucc 999999) rfl
           have q3119 := Oom.fuse_left _ _ _ _ _ _ q3118 q146 (Int.ofNat 104) (Int.ofNat 104) rfl
           have q3120 := Oom.fuse_left _ _ _ _ _ _ q3119 q604 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q3121 := Oom.fuse_left _ _ _ _ _ _ q3120 q2728 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3122 := Oom.fuse_cancel _ _ _ _ _ _ q3121 q3109 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3123 := Oom.fuse_both _ _ _ _ _ _ q3122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3124 := Oom.fuse_cancel _ _ _ _ _ _ q3029 q146 (Int.ofNat 104) (Int.negSucc 103) rfl
           have q3125 := Oom.fuse_cancel _ _ _ _ _ _ q3124 q604 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q3126 := Oom.fuse_cancel _ _ _ _ _ _ q3125 q2728 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3127 := Oom.fuse_both _ _ _ _ _ _ q3126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3129 := Oom.eq_le _ (Focus.hop f) (@Eq.refl ℕ (f.b * f.w))
           have q3131 := fun (q3128 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2728 q2759))) => Oom.Laws.L_leRow _ _ q3129 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q2750 q2728 _ q2759 rfl) q3128)
           have q3132 := Oom.fuse_right _ _ _ _ _ _ q3021 q146 (Int.negSucc 103) (Int.ofNat 104) rfl
           have q3133 := Oom.fuse_right _ _ _ _ _ _ q3132 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3134 := Oom.fuse_left _ _ _ _ _ _ q3133 q2750 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3135 := Oom.fuse_cancel _ _ _ _ _ _ q3134 q2728 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3136 := Oom.fuse_both _ _ _ _ _ _ q3135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3141 := fun (q3137 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2750 (Oom.dot (Int.negSucc 0) q2757 (Oom.dot (Int.negSucc 0) q940 Oom.dotZ))))) (q3138 : Oom.Miss false (Oom.dot
             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q940 Oom.dotZ))) (q3139 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2757 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
             (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2750 _ _ _ (@Oom.Order.step _ _ q940 q2757 _ _ rfl) rfl) q3137) q3138 q3139
           have q3142 := Oom.fuse_left _ _ _ _ _ _ q3132 q940 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3143 := Oom.fuse_right _ _ _ _ _ _ q3142 q604 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
           have q3144 := Oom.fuse_left _ _ _ _ _ _ q3143 q2757 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3145 := Oom.fuse_cancel _ _ _ _ _ _ q3144 q2750 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3146 := Oom.fuse_both _ _ _ _ _ _ q3145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3147 := Oom.fuse_cancel _ _ _ _ _ _ q212 q146 (Int.ofNat 104) (Int.negSucc 103) rfl
           have q3148 := Oom.fuse_left _ _ _ _ _ _ q3147 q940 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3149 := Oom.fuse_cancel _ _ _ _ _ _ q3148 q604 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3150 := Oom.fuse_cancel _ _ _ _ _ _ q3149 q2757 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3151 := Oom.fuse_both _ _ _ _ _ _ q3150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3154 := fun (q3152 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q940 (Oom.dot (Int.negSucc 0) q947 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.b_eq c f)))
             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q947 q940 _ _ rfl) q3152)
           have q3155 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.d :))
           have q3157 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
           have q3159 := fun (q3156 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V f.d) q13))) => Oom.Laws.V_le _ _ q3157 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ q13 rfl) q3156)
           have q3160 := Oom.fuse_cancel _ _ _ _ _ _ q3029 (Oom.V f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3161 := Oom.fuse_both _ _ _ _ _ _ q3160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3162 := Oom.fuse_pos _ _ _ _ _ _ q3161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3159)
           have q3163 := Oom.fuse_left _ _ _ _ _ _ q3021 (Oom.V f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3164 := Oom.fuse_cancel _ _ _ _ _ _ q3163 q947 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q3165 := Oom.fuse_both _ _ _ _ _ _ q3164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3166 := Oom.fuse_neg _ _ _ _ _ _ q3165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3162
           have q3167 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q947 (Oom.dot (Int.negSucc 0) (Oom.V f.d) Oom.dotZ)))) _ q3155 q3166
           have q3168 := Oom.fuse_cancel _ _ _ _ _ _ q3029 q947 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3169 := Oom.fuse_both _ _ _ _ _ _ q3168 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3170 := Oom.fuse_pos _ _ _ _ _ _ q3169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3167)
           have q3171 := Oom.fuse_left _ _ _ _ _ _ q3021 q947 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3172 := Oom.fuse_cancel _ _ _ _ _ _ q3171 q940 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q3173 := Oom.fuse_both _ _ _ _ _ _ q3172 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3174 := Oom.fuse_neg _ _ _ _ _ _ q3173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3170
           have q3175 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3154 q3174)
           have q3176 := Oom.fuse_cancel _ _ _ _ _ _ q3029 q940 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3177 := Oom.fuse_both _ _ _ _ _ _ q3176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3178 := Oom.fuse_pos _ _ _ _ _ _ q3177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3175
           have q3181 := fun (q3179 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2757 q2787))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.w_eq c f))) (@Oom.Order.restore _ _ _ _
             (@Oom.Order.step _ _ q2776 q2757 _ q2787 rfl) q3179)
           have q3182 := Oom.fuse_right _ _ _ _ _ _ q44 q146 (Int.negSucc 103) (Int.ofNat 104) rfl
           have q3183 := Oom.fuse_right _ _ _ _ _ _ q3182 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3184 := Oom.fuse_left _ _ _ _ _ _ q3183 q2776 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3185 := Oom.fuse_cancel _ _ _ _ _ _ q3184 q2757 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3186 := Oom.fuse_both _ _ _ _ _ _ q3185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3187 := Oom.fuse_cancel _ _ _ _ _ _ q50 q146 (Int.ofNat 104) (Int.negSucc 103) rfl
           have q3188 := Oom.fuse_cancel _ _ _ _ _ _ q3187 q604 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q3189 := Oom.fuse_cancel _ _ _ _ _ _ q3188 q2776 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3190 := Oom.fuse_both _ _ _ _ _ _ q3189 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3195 := fun (q3191 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2776 (Oom.dot (Int.negSucc 0) q2785 (Oom.dot (Int.negSucc 0) q707 Oom.dotZ))))) (q3192 : Oom.Miss false (Oom.dot
             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q707 Oom.dotZ))) (q3193 : Oom.Miss false q2851) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2776 _ _ _
             (@Oom.Order.step _ _ q707 q2785 _ _ rfl) rfl) q3191) q3192 q3193
           have q3196 := Oom.fuse_left _ _ _ _ _ _ q3183 q707 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3197 := Oom.fuse_left _ _ _ _ _ _ q3196 q2785 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3198 := Oom.fuse_cancel _ _ _ _ _ _ q3197 q2776 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3199 := Oom.fuse_both _ _ _ _ _ _ q3198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3200 := Oom.fuse_left _ _ _ _ _ _ q3187 q604 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q3201 := Oom.fuse_left _ _ _ _ _ _ q3200 q707 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3202 := Oom.fuse_cancel _ _ _ _ _ _ q3201 q2785 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3203 := Oom.fuse_both _ _ _ _ _ _ q3202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3206 := fun (q3204 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q707 (Oom.dot (Int.negSucc 0) (Oom.L q9) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q3157 (@Oom.Order.restore _ _ _ _
             (@Oom.Order.step _ _ _ q707 _ _ rfl) q3204)
           have q3207 := Oom.fuse_right _ _ _ _ _ _ q44 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3208 := Oom.fuse_left _ _ _ _ _ _ q3207 (Oom.L q9) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3209 := Oom.fuse_cancel _ _ _ _ _ _ q3208 q707 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q3210 := Oom.fuse_both _ _ _ _ _ _ q3209 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3211 := Oom.fuse_cancel _ _ _ _ _ _ q50 q604 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q3212 := Oom.fuse_cancel _ _ _ _ _ _ q3211 (Oom.L q9) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3213 := Oom.fuse_both _ _ _ _ _ _ q3212 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3214 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q9) (Oom.dot (Int.negSucc 0) q604 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q9))
           have q3215 := Oom.fuse_pos _ _ _ _ _ _ q3213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3214
           have q3216 := Oom.fuse_neg _ _ _ _ _ _ q3210 rfl rfl rfl false false q3215
           have q3217 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3206 q3216)
           have q3218 := Oom.fuse_cancel _ _ _ _ _ _ q3211 q707 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3219 := Oom.fuse_both _ _ _ _ _ _ q3218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3220 := Oom.fuse_pos _ _ _ _ _ _ q3219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3217
           have q3221 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q1610) _ (shield_eq 104) (@Eq.refl Bool true)
           have q3222 := Oom.fuse_right _ _ _ _ _ _ q2799 q146 (Int.negSucc 103) (Int.ofNat 1) rfl
           have q3223 := Oom.fuse_left _ _ _ _ _ _ q3222 q677 (Int.negSucc 103) (Int.negSucc 0) rfl
           have q3224 := Oom.fuse_cancel _ _ _ _ _ _ q3223 q2785 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q3225 := Oom.fuse_both _ _ _ _ _ _ q3224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3226 := Oom.fuse_neg _ _ _ _ _ _ q3225 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ q678 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q699 q677 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
             (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ q678 (Oom.FM.Forward.lift1 _ _ q694 q705)))
           have q3227 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2785 (Oom.dot (Int.negSucc 103) q677 Oom.dotZ)))) _ q3221 q3226
           have q3228 := Oom.fuse_pos _ _ _ _ _ _ q3203 rfl rfl rfl true _ q3220 (Oom.FM.Forward.toHolds _ _ q3227)
           have q3229 := Oom.fuse_neg _ _ _ _ _ _ q3199 rfl rfl rfl false false q3228
           have q3230 := Oom.fuse_right _ _ _ _ _ _ q50 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3231 := Oom.fuse_cancel _ _ _ _ _ _ q3230 q707 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3232 := Oom.fuse_both _ _ _ _ _ _ q3231 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
           have q3233 := Oom.fuse_both _ _ _ _ _ _ q729 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
           have q3234 := Oom.fuse_pos _ _ _ _ _ _ q3233 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2858
           have q3235 := Oom.fuse_pos _ _ _ _ _ _ q3232 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3234 q3217
           let q3236 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2776 (Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 Oom.dotZ)))
           have q3237 := Oom.FM.Forward.constImp (Oom.Miss false q3236) _ q3235
           have q3238 := Oom.fuse_pos _ _ _ _ _ _ q2841 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1183
           have q3239 := Oom.fuse_pos _ _ _ _ _ _ q2837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3238 q1134
           have q3240 := Oom.fuse_pos _ _ _ _ _ _ q2832 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3239 q1503
           have q3241 := Oom.fuse_pos _ _ _ _ _ _ q2828 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3240 q1505
           have q3242 := Oom.fuse_pos _ _ _ _ _ _ q2824 rfl rfl rfl false _ q3241 q2846
           have q3243 := Oom.fuse_right _ _ _ _ _ _ q50 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q3244 := Oom.fuse_cancel _ _ _ _ _ _ q3243 q2785 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3245 := Oom.fuse_both _ _ _ _ _ _ q3244 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
           have q3246 := Oom.fuse_pos _ _ _ _ _ _ q3245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3242 (Oom.FM.Forward.toHolds _ _ q3227)
           have q3247 := Oom.FM.Forward.constImp (Oom.Miss false q3236) _ q3246
           have q3248 := Oom.FM.Forward.lift3 _ _ _ _ q3195 q3229 q3237 q3247
           have q3249 := Oom.fuse_pos _ _ _ _ _ _ q3190 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3248)
           have q3250 := Oom.fuse_neg _ _ _ _ _ _ q3186 rfl rfl rfl false false q3249
           have q3251 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3181 q3250)
           have q3252 := Oom.fuse_pos _ _ _ _ _ _ q3151 rfl rfl rfl true _ q3178 q3251
           have q3253 := Oom.fuse_neg _ _ _ _ _ _ q3146 rfl rfl rfl false false q3252
           let q3254 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2750 (Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 q13)))
           have q3255 := Oom.fuse_cancel _ _ _ _ _ _ q1914 q940 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3256 := Oom.fuse_both _ _ _ _ _ _ q3255 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
           have q3257 := Oom.fuse_both _ _ _ _ _ _ q897 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
           have q3258 := Oom.fuse_pos _ _ _ _ _ _ q3257 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q9))
           have q3259 := Oom.fuse_pos _ _ _ _ _ _ q3256 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3258 q3175
           have q3260 := Oom.FM.Forward.constImp (Oom.Miss false q3254) _ q3259
           have q3261 := Oom.fuse_right _ _ _ _ _ _ q3243 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3262 := Oom.fuse_cancel _ _ _ _ _ _ q3261 q2757 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3263 := Oom.fuse_both _ _ _ _ _ _ q3262 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3264 := Oom.fuse_pos _ _ _ _ _ _ q2857 rfl rfl rfl false _ q3242 q2858
           have q3265 := Oom.fuse_pos _ _ _ _ _ _ q3263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3264 q3251
           have q3266 := Oom.FM.Forward.constImp (Oom.Miss false q3254) _ q3265
           have q3267 := Oom.FM.Forward.lift3 _ _ _ _ q3141 q3253 q3260 q3266
           have q3268 := Oom.fuse_cancel _ _ _ _ _ _ q3125 q2750 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3269 := Oom.fuse_both _ _ _ _ _ _ q3268 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3270 := Oom.fuse_pos _ _ _ _ _ _ q3269 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3267)
           have q3271 := Oom.fuse_neg _ _ _ _ _ _ q3136 rfl rfl rfl false false q3270
           have q3272 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3131 q3271)
           have q3273 := Oom.fuse_pos _ _ _ _ _ _ q3127 rfl rfl rfl true _ Oom.miss_zero q3272
           have q3274 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 1000000 :)) _ (shield_eq 1000000) (@Eq.refl Bool true)
           have q3275 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000)
           have q3276 := Oom.fuse_right _ _ _ _ _ _ q3275 q56 (Int.negSucc 999999) (Int.ofNat 1) rfl
           have q3277 := Oom.fuse_left _ _ _ _ _ _ q3276 (Oom.L c.r0) (Int.negSucc 999999) (Int.negSucc 0) rfl
           have q3278 := Oom.fuse_cancel _ _ _ _ _ _ q3277 q3109 (Int.ofNat 1) (Int.ofNat 1) rfl
           have q3279 := Oom.fuse_both _ _ _ _ _ _ q3278 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3282 := fun (q3280 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r0) (Oom.dot (Int.negSucc 0) (Oom.L q1095) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
             (Scale.r0_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q3280)
           have q3283 := Oom.fuse_right _ _ _ _ _ _ q44 q56 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3284 := Oom.fuse_left _ _ _ _ _ _ q3283 (Oom.L q1095) (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3285 := Oom.fuse_cancel _ _ _ _ _ _ q3284 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) rfl
           have q3286 := Oom.fuse_both _ _ _ _ _ _ q3285 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3287 := Oom.fuse_cancel _ _ _ _ _ _ q50 q56 (Int.ofNat 1) (Int.negSucc 0) rfl
           have q3288 := Oom.fuse_cancel _ _ _ _ _ _ q3287 (Oom.L q1095) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3289 := Oom.fuse_both _ _ _ _ _ _ q3288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3290 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q1095) (Oom.dot (Int.negSucc 0) q56 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q1095))
           have q3291 := Oom.fuse_pos _ _ _ _ _ _ q3289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3290
           have q3292 := Oom.fuse_neg _ _ _ _ _ _ q3286 rfl rfl rfl false false q3291
           have q3293 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3282 q3292)
           have q3294 := Oom.fuse_cancel _ _ _ _ _ _ q3287 (Oom.L c.r0) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3295 := Oom.fuse_both _ _ _ _ _ _ q3294 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
           have q3296 := Oom.fuse_pos _ _ _ _ _ _ q3295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3293
           have q3297 := Oom.fuse_neg _ _ _ _ _ _ q3279 rfl rfl rfl false false q3296
           have q3298 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3109 (Oom.dot (Int.negSucc 999999) (Oom.L c.r0) Oom.dotZ)))) _ q3274 q3297
           have q3299 := Oom.fuse_pos _ _ _ _ _ _ q3123 rfl rfl rfl true _ q3273 (Oom.FM.Forward.toHolds _ _ q3298)
           have q3300 := Oom.fuse_neg _ _ _ _ _ _ q3117 rfl rfl rfl false false q3299
           have q3301 := Oom.fuse_right _ _ _ _ _ _ q1914 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q3302 := Oom.fuse_right _ _ _ _ _ _ q3301 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3303 := Oom.fuse_cancel _ _ _ _ _ _ q3302 q2728 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3304 := Oom.fuse_both _ _ _ _ _ _ q3303 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3305 := Oom.fuse_pos _ _ _ _ _ _ q2891 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q9))
           have q3306 := Oom.fuse_pos _ _ _ _ _ _ q2888 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3305 q1183
           have q3307 := Oom.fuse_pos _ _ _ _ _ _ q2884 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3306 q1134
           have q3308 := Oom.fuse_pos _ _ _ _ _ _ q2880 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3307 q1503
           have q3309 := Oom.fuse_pos _ _ _ _ _ _ q2876 rfl rfl rfl false _ q3308 q1505
           have q3310 := Oom.fuse_pos _ _ _ _ _ _ q2872 rfl rfl rfl false _ q3309 q2846
           have q3311 := Oom.fuse_pos _ _ _ _ _ _ q2900 rfl rfl rfl false _ q3310 q2858
           have q3312 := Oom.fuse_pos _ _ _ _ _ _ q3304 rfl rfl rfl false _ q3311 q3272
           let q3313 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3096 (Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.negSucc 103) q146 q420)))
           have q3314 := Oom.FM.Forward.constImp (Oom.Miss false q3313) _ q3312
           have q3315 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000) (Int.ofNat 1)
           have q3316 := Oom.fuse_right _ _ _ _ _ _ q3315 q25 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999) rfl
           have q3317 := Oom.fuse_cancel _ _ _ _ _ _ q3316 q56 (Int.negSucc 999999) (Int.ofNat 1) rfl
           have q3318 := Oom.fuse_both _ _ _ _ _ _ q3317 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3319 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000000001)
           have q3320 := Oom.fuse_cancel _ _ _ _ _ _ q3319 q25 (Int.negSucc 999999999999999999999999) (Int.ofNat 1) rfl
           have q3321 := Oom.fuse_both _ _ _ _ _ _ q3320 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
           have q3322 := Oom.fuse_pos _ _ _ _ _ _ q3321 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1183
           have q3323 := Oom.fuse_pos _ _ _ _ _ _ q3318 rfl rfl rfl false _ q3322 q1134
           have q3324 := Oom.fuse_cancel _ _ _ _ _ _ q863 q3109 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3325 := Oom.fuse_both _ _ _ _ _ _ q3324 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
           have q3326 := Oom.fuse_pos _ _ _ _ _ _ q3325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3323 (Oom.FM.Forward.toHolds _ _ q3298)
           have q3327 := Oom.FM.Forward.constImp (Oom.Miss false q3313) _ q3326
           have q3328 := Oom.FM.Forward.lift3 _ _ _ _ q3113 q3300 q3314 q3327
           have q3329 := Oom.fuse_pos _ _ _ _ _ _ q3107 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3328)
           have q3330 := Oom.fuse_neg _ _ _ _ _ _ q3103 rfl rfl rfl false false q3329
           have q3331 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3098 q3330)
           have q3332 := Oom.fuse_pos _ _ _ _ _ _ q3051 rfl rfl rfl true _ q3094 q3331
           have q3333 := Oom.fuse_neg _ _ _ _ _ _ q3045 rfl rfl rfl false false q3332
           have q3334 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000) (Int.ofNat 1)
           have q3335 := Oom.fuse_right _ _ _ _ _ _ q3334 q56 (Int.negSucc 999999999999999999) (Int.negSucc 99999999999999999999999) rfl
           have q3336 := Oom.fuse_cancel _ _ _ _ _ _ q3335 q86 (Int.negSucc 99999) (Int.ofNat 1) rfl
           have q3337 := Oom.fuse_both _ _ _ _ _ _ q3336 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3338 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000) (Int.ofNat 1)
           have q3339 := Oom.fuse_right _ _ _ _ _ _ q3338 q25 (Int.negSucc 999999999999999999) (Int.negSucc 99999999999999999999999999999999999999999) rfl
           have q3340 := Oom.fuse_cancel _ _ _ _ _ _ q3339 q56 (Int.negSucc 99999999999999999999999) (Int.ofNat 1) rfl
           have q3341 := Oom.fuse_both _ _ _ _ _ _ q3340 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3342 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000000) (Int.ofNat 100000000000000000000000000000000000000000000000000000000001)
           have q3343 := Oom.fuse_cancel _ _ _ _ _ _ q3342 q25 (Int.negSucc 99999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3344 := @Eq.refl ℤ (Int.negSucc 100000000000000000000000000000000000000000000000000000000000)
           have q3345 := Oom.fuse_both _ _ _ _ _ _ q3343 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q3344
           have q3346 := Oom.fuse_pos _ _ _ _ _ _ q3345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1183
           have q3347 := Oom.fuse_pos _ _ _ _ _ _ q3341 rfl rfl rfl false _ q3346 q1134
           have q3348 := Oom.fuse_pos _ _ _ _ _ _ q3337 rfl rfl rfl false _ q3347 q1503
           have q3349 := Oom.fuse_right _ _ _ _ _ _ q50 q86 (Int.negSucc 99999) (Int.negSucc 99999) rfl
           have q3350 := Oom.fuse_cancel _ _ _ _ _ _ q3349 (Oom.L (boost c)) (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3351 := Oom.fuse_both _ _ _ _ _ _ q3350 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
           have q3352 := Oom.fuse_pos _ _ _ _ _ _ q3351 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3348 q3091
           let q3353 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3018 q607)
           have q3354 := Oom.FM.Forward.constImp (Oom.Miss false q3353) _ q3352
           have q3355 := Oom.fuse_right _ _ _ _ _ _ q1915 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q3356 := Oom.fuse_right _ _ _ _ _ _ q3355 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3357 := Oom.fuse_cancel _ _ _ _ _ _ q3356 q3037 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3358 := Oom.fuse_both _ _ _ _ _ _ q3357 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3359 := Oom.fuse_left _ _ _ _ _ _ q2869 q56 (Int.negSucc 999999) (Int.negSucc 999999) rfl
           have q3360 := Oom.fuse_right _ _ _ _ _ _ q3359 q116 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
           have q3361 := Oom.fuse_cancel _ _ _ _ _ _ q3360 q146 (Int.negSucc 103) (Int.ofNat 1) rfl
           have q3362 := Oom.fuse_both _ _ _ _ _ _ q3361 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3363 := Oom.fuse_left _ _ _ _ _ _ q2873 q56 (Int.negSucc 999999) (Int.negSucc 999999) rfl
           have q3364 := Oom.fuse_right _ _ _ _ _ _ q3363 q86 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
           have q3365 := Oom.fuse_cancel _ _ _ _ _ _ q3364 q116 (Int.negSucc 103999999999999999999) (Int.ofNat 1) rfl
           have q3366 := Oom.fuse_both _ _ _ _ _ _ q3365 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3367 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000001000000) (Int.ofNat 1)
           have q3368 := Oom.fuse_left _ _ _ _ _ _ q3367 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3369 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000999999999999999999999999)
           have q3370 := Oom.fuse_right _ _ _ _ _ _ q3368 q25 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000999999999999999999999999) q3369
           have q3371 := Oom.fuse_cancel _ _ _ _ _ _ q3370 q56 (Int.negSucc 104000000000000000000000000000000000000000000000000999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3372 := Oom.fuse_both _ _ _ _ _ _ q3371 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
           have q3373 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000001000000000000000000000000) (Int.ofNat 1)
           have q3374 := Oom.fuse_left _ _ _ _ _ _ q3373 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3375 := Oom.fuse_cancel _ _ _ _ _ _ q3374 q25 (Int.negSucc 104000000000000000000000000000000000000000000000000999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3376 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000)
           have q3377 := Oom.fuse_both _ _ _ _ _ _ q3375 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000) q3376
           have q3378 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000001000000000000000000000000000000000000000001)
           have q3379 := Oom.fuse_cancel _ _ _ _ _ _ q3378 (Oom.V q9) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3380 := Oom.fuse_both _ _ _ _ _ _ q3379 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) q3376
           have q3381 := Oom.fuse_pos _ _ _ _ _ _ q3380 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q9))
           have q3382 := Oom.fuse_pos _ _ _ _ _ _ q3377 rfl rfl rfl false _ q3381 q1183
           have q3383 := Oom.fuse_pos _ _ _ _ _ _ q3372 rfl rfl rfl false _ q3382 q1134
           have q3384 := Oom.fuse_both _ _ _ _ _ _ q2877 q56 (Int.negSucc 999999) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000999999) rfl
           have q3385 := Oom.fuse_cancel _ _ _ _ _ _ q3384 q86 (Int.negSucc 103999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
           have q3386 := Oom.fuse_both _ _ _ _ _ _ q3385 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3387 := Oom.fuse_pos _ _ _ _ _ _ q3386 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3383 q1503
           have q3388 := Oom.fuse_pos _ _ _ _ _ _ q3366 rfl rfl rfl false _ q3387 q1505
           have q3389 := Oom.fuse_pos _ _ _ _ _ _ q3362 rfl rfl rfl false _ q3388 q2846
           have q3390 := Oom.fuse_left _ _ _ _ _ _ q627 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
           have q3391 := Oom.fuse_cancel _ _ _ _ _ _ q3390 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
           have q3392 := Oom.fuse_both _ _ _ _ _ _ q3391 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
           have q3393 := Oom.fuse_pos _ _ _ _ _ _ q3392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3389 q2858
           have q3394 := Oom.fuse_pos _ _ _ _ _ _ q3358 rfl rfl rfl false _ q3393 q3331
           have q3395 := Oom.FM.Forward.constImp (Oom.Miss false q3353) _ q3394
           have q3396 := Oom.FM.Forward.lift3 _ _ _ _ q3041 q3333 q3354 q3395
           have q3397 := Oom.fuse_pos _ _ _ _ _ _ q3035 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3396)
           have q3398 := Oom.fuse_neg _ _ _ _ _ _ q3028 rfl rfl rfl true true q3397
           have q3399 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
           have q3405 := fun (q3402 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2643 (Oom.dot (Int.ofNat 1) q2613 (Oom.dot (Int.ofNat 1) q873 Oom.dotZ))))) (q3403 : Oom.Miss false (Oom.dot
             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2643 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q2612 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2643 _ _ _
             (@Oom.Order.step _ _ q873 q2613 _ _ rfl) rfl) q3402) q3403
           have q3408 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2505 + 1)))
           have q3412 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2119 + width (Signed (book₁ f))))
           have q3414 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2380 + 1)))
           have q3417 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 2 + Nat.clog 2 (book₁ f)))
           have q3419 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 f.w + q2170))
           have q3425 := fun (q3422 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2092 (Oom.dot (Int.ofNat 1) q2058 (Oom.dot (Int.ofNat 1) q1007 Oom.dotZ))))) (q3423 : Oom.Miss false (Oom.dot
             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2092 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q1006 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2092 _ _ _
             (@Oom.Order.step _ _ q1007 q2058 _ _ rfl) rfl) q3422) q3423
           have q3427 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2001 + 1)))
           have q3430 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 f.w + q1785))
           have q3436 := Oom.fuse_cancel _ _ _ _ _ _ q2921 q847 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3437 := Oom.fuse_both _ _ _ _ _ _ q3436 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3438 := Oom.fuse_neg _ _ _ _ _ _ q3437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2928
           have q3439 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q847 q2930))) _ (Oom.Laws.L_leRow _ _ (Scale.R_upper c)) q3438
           have q3440 := Oom.fuse_cancel _ _ _ _ _ _ q1100 q821 (Int.negSucc 0) (Int.negSucc 0) rfl
           have q3441 := Oom.fuse_both _ _ _ _ _ _ q3440 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
           have q3442 := Oom.fuse_neg _ _ _ _ _ _ q3441 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1099
           have q3443 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q821 q1104))) _ (Oom.Laws.L_leRow _ _ (Scale.R0_upper c)) q3442
           have q3452 := fun (q1 : Nat.lt (boost c * boxGuess f) q7) => have q3020 := (fun (q3017 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2999 (Oom.dot (Int.negSucc 0) q3018 Oom.dotZ)))) => And.left
             (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q3018 q2999 _ _ rfl) q3017) :); have q3400 := (Oom.combine _ _ _ q3016 (Oom.FM.Forward.lift1 _ _ q3020 q3398) q3399 :);
             have q3401 := (Oom.combine _ _ _ q2725 (Oom.FM.Forward.lift2 _ _ _ q2731 q2957 q2997) q3400 :); have q3406 := (Oom.combine _ _ _ q2659 (Oom.combine _ _ _ q2676 q2708 q3401) q3405 :); have q3407 := (Oom.combine _ _ _ q2610
             (Oom.combine _ _ _ q2628 q2641 q3406) (And.left (@Oom.Laws.L_add_up q2480 q2541 _ rfl)) :); have q3409 := (Oom.combine _ _ _ q2538 (Oom.combine _ _ _ q2557 q2589 q3407) q3408 :); have q3410 := (Oom.combine _ _ _ q2519 q3409
             (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q2505)) :); have q3411 := (Oom.combine _ _ _ q2499 (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q2503)) q3410 :); have q3413 := (Oom.combine _ _ _ q2443 q2454 (Oom.combine _ _ _ q2478 q3411
             (And.left q3412)) :); have q3415 := (Oom.combine _ _ _ q2402 (Oom.combine _ _ _ q2423 q3413 q3414) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q2380)) :); have q3416 := (Oom.combine _ _ _ q2378 (@Oom.Laws.L_leRow _ _
             (@Oom.C.mul _ _)) q3415 :); have q3418 := (Oom.combine _ _ _ q2320 q2331 (Oom.combine _ _ _ q2357 q3416 (And.left q3417)) :); have q3420 := (Oom.combine _ _ _ q2192 q2274 (Oom.combine _ _ _ q2299 q3418 (And.left q3419)) :);
             have q3421 := (Oom.combine _ _ _ q2141 q2142 (Oom.combine _ _ _ q2159 q2168 q3420) :); have q3426 := (Oom.combine _ _ _ q2078 q2090 (Oom.combine _ _ _ q2117 q3421 q3425) :); have q3428 := (Oom.combine _ _ _ q2027
             (Oom.combine _ _ _ q2055 q3426 q3427) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q2001)) :); have q3429 := (Oom.combine _ _ _ q1954 q1965 (Oom.combine _ _ _ q1990 q1999 q3428) :); have q3431 := (Oom.combine _ _ _ q1810 q1895
             (Oom.combine _ _ _ q1930 q3429 (And.left q3430)) :); have q3432 := (Oom.combine _ _ _ q1738 (And.left q1739) (Oom.combine _ _ _ q1770 q1783 q3431) :); have q3433 := (Oom.combine _ _ _ q1607 q1608
             (Oom.combine _ _ _ q1637 q1702 q3432) :); have q3434 := (Oom.combine _ _ _ q1053 q1404 (Oom.combine _ _ _ q1432 q1580 q3433) :); have q3435 := (Oom.combine _ _ _ q937 q968 (Oom.combine _ _ _ q1003 q1004 q3434) :);
             have q3444 := (Oom.combine _ _ _ q845 (Oom.combine _ _ _ q871 q3435 q3439) q3443 :); have q3445 := (Oom.combine _ _ _ q807 (Oom.FM.Forward.lift1 _ _ q810 q819) q3444 :); have q3446 := (Oom.combine _ _ _ q675 q736
             (Oom.combine _ _ _ q772 q784 q3445) :); have q3447 := (Oom.combine _ _ _ q602 (Oom.FM.Forward.lift1 _ _ q164 q174) q3446 :); have q3448 := (Oom.combine _ _ _ q537 (Oom.FM.Forward.lift1 _ _ q134 q144) q3447 :);
             have q3449 := (Oom.combine _ _ _ q475 (Oom.FM.Forward.lift1 _ _ q104 q114) q3448 :); have q3450 := (Oom.combine _ _ _ q415 (Oom.FM.Forward.lift1 _ _ q74 q84) q3449 :); have q3451 := (Oom.combine _ _ _ q352
             (Oom.FM.Forward.lift1 _ _ q43 q54) q3450 :); (Oom.combine _ _ _ q23 q303 q3451 :)
           exact Nat.le_of_not_gt q3452))).transfer
    intro t
    rw [Fintype.sum_sigma]
    exact g.coeff_tests f x π m _
  · simp only [g.coeff_bad _ _ h, mul_zero]
    exact Twin.zero

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
