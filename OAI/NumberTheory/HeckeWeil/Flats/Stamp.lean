-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Grid
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Clock
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Invoice
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Counter
public import OAI.NumberTheory.HeckeWeil.T.Exact.Laws

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open OAI.NumberTheory.Transcendence Schanuel TensorPrice
open scoped Classical

theorem Engine.sound (E : Engine) {B : ℕ} (hb : E.toJob.fuel ^ 100 ≤ B)
    (hr : E.T.reserve ≤ E.M.minimum E.r + (E.M.ε : ℝ) * E.r.mass + B) :
    Sound E.M E.r E.N E.L E.H B E.form := by
  have cheap : E.X * E.Y ^ 40 ≤ hardware E.w E.b B :=
    E.cost_hw.trans (by unfold hardware; gcongr)
  exact {
    total := E.total
    balance := E.balance
    locality := fun s k _ => E.digit_local s k
    widths := fun _ hk => hk.2.1
    mark := fun _ hk => hk.2.2.1
    price := fun k hk z hz => hk.2.2.2.trans (by
      rw [add_right_comm (z + _)]
      exact add_le_add (hr.trans (add_le_add (add_le_add (E.M.minimum_le hz) le_rfl)
        le_rfl)) le_rfl)
    test := E.valid_wire.le cheap
    gate := fun s => (E.sign_wire s).le cheap
  }

instance : API where
  stamps M := by
    let := Laws.hwAssembled
    obtain ⟨N, pos, h⟩ := all_ships M
    refine ⟨N, pos, ?_⟩
    intro D _ L H hL _
    obtain ⟨s, g⟩ := h D L H hL
    let J : Job := ⟨M, D, N, pos, L, H, s⟩
    let B := max s (J.fuel ^ 100)
    have bs : s ≤ B := le_max_left ..
    refine ⟨B, by (set_option backward.isDefEq.respectTransparency false in
                   have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 52001)
                   have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q4 := Oom.fuse_both _ _ _ _ _ _ q3 Oom.dotU (Int.negSucc 0) (Int.negSucc 51999) (Int.negSucc 0) rfl
                   have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                   have q9 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.negSucc 51999) (Int.ofNat 52000) rfl
                   have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                   have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 52000) (Int.negSucc 51999) (Int.ofNat 0) rfl
                   let q16 := Job.fuel J ^ 100
                   have q18 := fun (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L B) (Oom.dot (Int.negSucc 0) (Oom.L (max s q16)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Eq.refl ℕ
                     (max s q16))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q15)
                   have q19 := And.right (Oom.Laws.L_max_lo _ _ _ (@Eq.refl ℕ (max s q16)))
                   have q20 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q16) _ (@Eq.refl ℕ 100) (@Eq.refl Bool true)
                   have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 100)
                   have q22 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L (Job.fuel J)) (Int.negSucc 99) (Int.negSucc 0) rfl
                   let q23 := Oom.L q16
                   have q24 := Oom.fuse_cancel _ _ _ _ _ _ q22 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.negSucc 51999) (Int.ofNat 520) rfl
                   have q26 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (Job.fuel J)) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                   have q30 := fun (q28 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Job.fuel J)) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 520)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                     (Job.fuel_large J) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q28)
                   have q31 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 520 :))
                   have q32 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 519) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 520)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 520)))
                   have q33 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V (shield 520)) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                   have q35 := Oom.fuse_pos _ _ _ _ _ _ q34 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q32
                   have q36 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (shield 520)) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 (Oom.L (2 ^ shield 520) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                   have q39 := Oom.fuse_neg _ _ _ _ _ _ q38 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q35
                   have q40 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 520)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 520)) Oom.dotZ))) :) _ q31 q39
                   have q41 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 520) (Int.negSucc 519) (Int.ofNat 0) rfl
                   have q43 := Oom.fuse_pos _ _ _ _ _ _ q42 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q40)
                   have q44 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (2 ^ shield 520) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (Job.fuel J)) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.negSucc 519) (Int.ofNat 520) (@Eq.refl ℤ (Int.ofNat 520))
                   have q47 := Oom.fuse_neg _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q43
                   have q48 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q30 q47)
                   have q49 := Oom.fuse_pos _ _ _ _ _ _ q27 rfl rfl rfl true _ Oom.miss_zero q48
                   have q50 := Oom.fuse_neg _ _ _ _ _ _ q25 rfl rfl rfl false false q49
                   have q51 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.negSucc 99) (Oom.L (Job.fuel J)) Oom.dotZ)))) _ q20 q50
                   have q52 := Oom.fuse_cancel _ _ _ _ _ _ q12 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 52000) (Int.negSucc 51999) (Int.ofNat 0) rfl
                   have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q51)
                   have q55 := Oom.fuse_left _ _ _ _ _ _ q8 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 (Oom.L (max s q16)) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.negSucc 51999) (Int.ofNat 52000) (@Eq.refl ℤ (Int.ofNat 52000))
                   have q58 := Oom.fuse_neg _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q54
                   have q59 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (max s q16)) (Oom.dot (Int.negSucc 0) q23 Oom.dotZ)))) _ q19 q58
                   have q60 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (max s q16)) (Int.negSucc 0) (Int.ofNat 1) rfl
                   have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 52000) (Int.negSucc 51999) (Int.ofNat 0) rfl
                   have q62 := Oom.fuse_pos _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q59)
                   have q63 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (max s q16)) (Int.negSucc 0) (Int.negSucc 0) rfl
                   have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                   have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.negSucc 51999) (Int.ofNat 52000) (@Eq.refl ℤ (Int.ofNat 52000))
                   have q66 := Oom.fuse_neg _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q62
                   have q67 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q18 q66)
                   have q68 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ Oom.miss_zero q67
                   have q69 := Oom.fuse_neg _ _ _ _ _ _ q11 rfl rfl rfl false false q68
                   have q72 := fun (q1 : Nat.le B 0) => have q7 := (fun (q5 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L B) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1
                     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q5) :); have q70 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q7 q69) :); have q71 := (Oom.fuse_pos _ _ _ _ _ _ q4 rfl rfl rfl false _
                     (Oom.miss_neg false (Int.negSucc 0) rfl) q70 :); (Oom.Laws.L_zeroRow _ rfl q71 :)
                   exact Nat.lt_of_not_ge q72), ?_⟩
    intro r w b wide big
    obtain ⟨T, runs, e⟩ := g r
    let E : Engine := ⟨J, r, w, b, wide, (Nat.mul_le_mul_right _ bs).trans big, T, runs⟩
    exact ⟨E.form, E.sound (le_max_right ..)
      (e.trans (add_le_add le_rfl (Nat.cast_le.mpr bs)))⟩

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
