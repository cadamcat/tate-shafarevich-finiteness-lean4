-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire.Bus

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

instance : Bus ℕ where
  Pin := ℕ
  send := Nat.testBit
  inj _ _ h := Nat.eq_of_testBit_eq (congrFun h)

variable {σ : Type} {D : Deck σ} {n k l : ℕ}

lemma Gates.testBit (i : ℕ) :
    Gates (fun x : ℕ => x.testBit i) 0 :=
  Cost.zero_bool.mpr (.inl ⟨i, rfl⟩)

lemma high_fin (x : Fin n) (i : ℕ) (h : Nat.clog 2 n ≤ i) :
    x.val.testBit i = false :=
  Nat.testBit_lt_two_pow (by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := 2 ^ i
                              have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                              have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L x.val) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              let q8 := Oom.L q2
                              have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                              have q12 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q13 := Oom.fuse_left _ _ _ _ _ _ q12 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L x.val) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              let q17 := Oom.V (Nat.clog 2 n)
                              have q19 := fun (q16 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V i) (Oom.dot (Int.negSucc 0) q17 Oom.dotZ)))) => Oom.Laws.V_le _ _ h (@Oom.Order.restore _ _ _ _
                                (@Oom.Order.step _ _ q17 _ _ _ rfl) q16)
                              have q20 := Oom.fuse_left _ _ _ _ _ _ q12 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V i) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q23 := Oom.fuse_cancel _ _ _ _ _ _ q4 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q25 := Oom.Laws.V_clog_lo _ _ (@Eq.refl ℕ (Nat.clog 2 n))
                              have q26 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ))) q25
                              have q27 := Oom.fuse_pos _ _ _ _ _ _ q24 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q26
                              have q28 := Oom.fuse_neg _ _ _ _ _ _ q22 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q27
                              have q29 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q19 q28)
                              have q30 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.V i) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q32 := Oom.fuse_pos _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q29
                              have q33 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.V i) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q36 := Oom.fuse_neg _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q32
                              have q37 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) (Oom.V i) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q2)) q36
                              have q38 := Oom.fuse_cancel _ _ _ _ _ _ q4 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q40 := Oom.fuse_pos _ _ _ _ _ _ q39 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q37)
                              have q41 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q40
                              have q45 := fun (q1 : Nat.le q2 x.val) => have q10 := (fun (q7 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L x.val) (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)))) =>
                                Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q8 _ _ _ rfl) q7) :); have q42 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q10 q41) :);
                                have q43 := (Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl true _ Oom.miss_zero q42 :); (And.left (Oom.Laws.L_ltRow _ _ (@Oom.fin_lt n x)) q43 :)
                              exact Nat.lt_of_not_ge q45))

lemma ext_low_fin (x y : Fin n) (b : ℕ) (hb : Nat.clog 2 n ≤ b)
    (h : ∀ i : Fin b, x.val.testBit i = y.val.testBit i) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  rcases lt_or_ge i b with hl | hg
  · exact h ⟨i, hl⟩
  · rw [high_fin x i (hb.trans hg), high_fin y i (hb.trans hg)]

instance : Bus (Fin n) where
  Pin := Fin (Nat.clog 2 n)
  send x i := x.val.testBit i
  inj x y h := ext_low_fin x y _ le_rfl (congrFun h)

instance : Finite (Pin (Fin n)) :=
  inferInstanceAs (Finite (Fin _))

lemma width_fin : width (Fin n) = Nat.clog 2 n :=
  Nat.card_fin _

lemma Cost.fin {x : σ → ℕ} (hf : ∀ s, x s < n) (h : Cost D x k) :
    Cost D (fun s => (⟨x s, hf s⟩ : Fin n)) k :=
  h.makes.restrict (by rintro _ ⟨i, rfl⟩; exact ⟨Fin.val i, rfl⟩)

lemma Gates.fin_val : Gates (@Fin.val n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  rcases lt_or_ge i (Nat.clog 2 n) with hl | hg
  · exact .inl ⟨⟨i, hl⟩, rfl⟩
  · exact .inr ⟨false, funext (fun x => (high_fin x i hg).symm)⟩

lemma Cost.fin_val {x : σ → Fin n} (h : Cost D x k) :
    Cost D (fun s => (x s).val) k :=
  h.map Gates.fin_val

/-- Shortest bit-length needed (assuming finite domain). -/
def span (x : σ → ℕ) : ℕ := Nat.clog 2 (peak x + 1)

lemma span_lt [Finite σ] (x : σ → ℕ) (s : σ) : x s < 2 ^ span x := by
  exact (le_peak x s).trans_lt (Nat.lt_of_succ_le (show peak x + 1 ≤ _ from by (set_option backward.isDefEq.respectTransparency false in
                                                                                let q2 := 2 ^ span x
                                                                                have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L (peak x + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                have q8 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.L (peak x + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q9 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (span x)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                have q14 := fun (q12 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (span x)) (Oom.dot (Int.negSucc 0) (Oom.V (Nat.clog 2
                                                                                  (peak x + 1))) Oom.dotZ)))) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q12)
                                                                                have q15 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (Nat.clog 2 (peak x + 1))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V (span x)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q18 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.V (Nat.clog 2 (peak x + 1))) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q20 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (Nat.clog 2 (peak x + 1))) (Oom.dot (Int.negSucc 0) (Oom.L
                                                                                  (peak x + 1)) Oom.dotZ))) (@Oom.Laws.V_clog_lo _ _ rfl)
                                                                                have q21 := Oom.fuse_pos _ _ _ _ _ _ q19 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q20
                                                                                have q22 := Oom.fuse_neg _ _ _ _ _ _ q17 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q21
                                                                                have q23 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q14 q22)
                                                                                have q24 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.V (span x)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                have q26 := Oom.fuse_pos _ _ _ _ _ _ q25 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q23
                                                                                have q27 := Oom.fuse_neg _ _ _ _ _ _ q11 rfl rfl rfl false false q26
                                                                                have q28 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                                  (span x)) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q2)) q27
                                                                                have q29 := Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q28)
                                                                                have q30 := fun (q1 : Nat.lt q2 (peak x + 1)) => And.left (Oom.Laws.L_ltRow _ _ q1) q29
                                                                                exact Nat.le_of_not_gt q30)))

lemma Gates.bit : Gates (fun p : Bool × ℕ => Nat.bit p.1 p.2) 0 := by
  apply Makes.free
  rintro _ ⟨_ | i, rfl⟩
  · exact .inl ⟨Sum.inl (), funext (fun _ => (Nat.testBit_bit_zero ..).symm)⟩
  · exact .inl ⟨Sum.inr i, funext (fun _ => (Nat.testBit_bit_succ ..).symm)⟩

lemma Gates.modTwo (n : ℕ) :
    Gates (fun x : ℕ => x % 2 ^ n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  change (fun x => (x % 2 ^ n).testBit i) ∈ _
  by_cases h : i < n
  · simp only [Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and]
    exact .inl ⟨i, rfl⟩
  · exact .inr ⟨false, funext (fun _ => by simp [Nat.testBit_mod_two_pow, h])⟩

lemma Gates.divTwo (n : ℕ) :
    Gates (fun x : ℕ => x / 2 ^ n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  exact .inl ⟨i + n, funext (fun _ => (Nat.testBit_div_two_pow ..).symm)⟩

lemma Gates.twoMul (n : ℕ) :
    Gates (fun x : ℕ => 2 ^ n * x) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  change (fun x => (2 ^ n * x).testBit i) ∈ _
  by_cases h : i ≥ n
  · simp only [Nat.testBit_two_pow_mul, h, decide_true, Bool.true_and]
    exact .inl ⟨i - n, rfl⟩
  · exact .inr ⟨false, funext (fun _ => by simp [Nat.testBit_two_pow_mul, h])⟩

lemma Gates.mulTwo (n : ℕ) :
    Gates (fun x : ℕ => x * 2 ^ n) 0 :=
  (Gates.twoMul n).congr (fun _ => mul_comm ..)

lemma Gates.half : Gates (fun x : ℕ => x / 2) 0 :=
  divTwo 1

lemma Gates.boolNat : Gates Bool.toNat 0 := by
  have h : Gates (fun b => Nat.bit b 0) 0 := by (suffices q0 : 0 + 0 + 0 ≤ 0 from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q1 := @Cost.pair _ _ _ _ _ _ _ _ (fun s => s) _ (@Cost.own Bool instBusBool) (@Cost.const Bool ℕ instBusNat (Deck.own Bool) 0)
                                                    exact Cost.le (Cost.map q1 bit) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                                                           have q2 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
                                                                                           have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                           have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                           have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                           have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                                           have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                           have q8 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                           have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                                           have q10 := Oom.fuse_pos _ _ _ _ _ _ q9 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                                                           have q11 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl false false q10
                                                                                           have q12 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                                                           have q13 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                           have q14 := Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _
                                                                                             (@Oom.Laws.L_zeroRow _ rfl))
                                                                                           have q15 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q14
                                                                                           have q16 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                           have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                           have q18 := Oom.fuse_neg _ _ _ _ _ _ q17 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q10
                                                                                           have q19 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1)
                                                                                             (Oom.L 0) Oom.dotZ)))) _ _ (And.right q12) q18 q15
                                                                                           have q20 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                           have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                           have q22 := Oom.fuse_pos _ _ _ _ _ _ q21 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                                                                                             (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q19)
                                                                                           have q23 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q22
                                                                                           have q25 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                           have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                           have q29 := fun (q1 : Nat.lt 0 (0 + 0 + 0)) => have q24 := (Oom.FM.Forward.toHolds _ _ (And.right (@Oom.Laws.L_ltRow _ _ q1)) :);
                                                                                             have q27 := (Oom.fuse_pos _ _ _ _ _ _ q26 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                                                                                             (Int.negSucc 0) rfl) q24 :); (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0))
                                                                                                                             (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q2) q11 q23 q27 :)
                                                                                           exact Nat.le_of_not_gt q29)
  exact h.congr (by decide)

namespace ALU

def low (x : ℕ) := x.testBit 0


def maj (a b c : Bool) := a && b || (a || b) && c


def add (x y : ℕ) (b : Bool) : ℕ := x + y + b.toNat

-- Subtract y+b from x; borrow out is also returned so we can zero out
-- the low bit at each step in case the result is clipped.
def sub (x y : ℕ) (b : Bool) : Bool × ℕ :=
  (decide (x < y + b.toNat), x - (y + b.toNat))

lemma recLow (x : ℕ) : x = Nat.bit (low x) (x / 2) := by
  simp [low, Nat.bit]
  by_cases h : x % 2 = 1 <;> simp [h] <;> omega

lemma add_rec (x y : ℕ) (b : Bool) :
    Nat.bit (xor b (xor (low x) (low y)))
      (add (x / 2) (y / 2) (maj (low x) (low y) b)) = add x y b := by
  conv => rhs; rw [recLow x, recLow y]
  generalize x / 2 = a; generalize y / 2 = c
  cases low x <;> cases low y <;> cases b <;>
    simp [Nat.bit, add, maj] <;> omega

lemma sub_rec (x y : ℕ) (b : Bool) :
    (let z := sub (x / 2) (y / 2) (maj (!low x) (low y) b)
     (z.1, Nat.bit (xor b (xor (low x) (low y)) && !z.1) z.2)) = sub x y b := by
  conv => rhs; rw [recLow x, recLow y]
  generalize x / 2 = a; generalize y / 2 = c
  cases low x <;> cases low y <;> cases b <;>
    simp [Nat.bit, sub, maj, Bool.cond_eq_ite] <;> try split
  all_goals omega

lemma add_cost (n) {x y : σ → ℕ} {b : σ → Bool}
    (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x 0) (hy : Cost D y 0) (hb : Cost D b 0) :
    Cost D (fun s => add (x s) (y s) (b s)) (16 * n) := by
  induction n generalizing D x y b with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at fx fy
    have h : Cost D (fun s => (b s).toNat) 0 := by (suffices q0 : 0 + 0 ≤ 0 from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       exact Cost.le (Cost.map hb Gates.boolNat) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                                                                        have q2 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                                                                        have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                                        have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                        have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                        have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                        have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                                        have q8 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                        have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                                                        have q10 := Oom.fuse_pos _ _ _ _ _ _ q9 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                                                                        have q11 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl false false q10
                                                                                                        have q12 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                        have q13 := Oom.fuse_pos _ _ _ _ _ _ q12 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _
                                                                                                          (@Oom.Laws.L_zeroRow _ rfl))
                                                                                                        have q14 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                                                                                          (0 + 0)) Oom.dotZ))) _ q13
                                                                                                        have q16 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                        have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                                        have q20 := fun (q1 : Nat.lt 0 (0 + 0)) => have q15 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :);
                                                                                                          have q18 := (Oom.fuse_pos _ _ _ _ _ _ q17 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                                                                                                          (Int.negSucc 0) rfl) q15 :); (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                                                                                                                          (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q2) q11 q14 q18 :)
                                                                                                        exact Nat.le_of_not_gt q20)
    exact h.congr (by intro s; rw [fx, fy]; cases b s <;> rfl)
  | succ n ih =>
    have hc : Cost D (fun s => maj (low (x s)) (low (y s)) (b s)) 8 := by
      (suffices q0 : 0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1) + 1 ≤ 8 from (by
          set_option backward.isDefEq.respectTransparency false in
          have q1 := @Cost.pair _ _ _ _ _ _ _ _ (fun s => low (x s)) (fun s => low (y s)) (Cost.map hx (Gates.testBit 0)) (Cost.map hy (Gates.testBit 0))
          have q2 := Cost.pair (Cost.map q1 Gates.andBool) (@Cost.map σ _ _ _ Bool _ _ D _ _ (@Cost.pair σ _ _ Bool Bool _ _ D _ _ (@Cost.map σ _ _ _ Bool _ _ D _ _ q1 Gates.orBool) hb) Gates.andBool)
          exact @Cost.le _ _ _ _ _ _ (fun s => maj (low (x s)) (low (y s)) (b s)) (Cost.map q2 Gates.orBool) q0)); 
                         (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Eq.refl ℕ (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1) + 1)
                          have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                          have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1) + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                          have q7 := @Eq.refl ℕ (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1))
                          have q8 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + (0 + 0) + 1))
                          have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                          have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                          have q12 := Oom.fuse_pos _ _ _ _ _ _ q11 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 rfl))
                          have q13 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (0 + 0 + (0 + 0) + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q16 := Oom.fuse_neg _ _ _ _ _ _ q15 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q12
                          have q17 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + (0 + 0)))
                          have q18 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                          have q19 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q22 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                          have q24 := Oom.fuse_pos _ _ _ _ _ _ q23 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                          have q25 := Oom.fuse_neg _ _ _ _ _ _ q21 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q24
                          have q26 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q27 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                          have q28 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q27
                          have q29 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q18) q25 q28
                          have q30 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                          have q32 := Oom.fuse_pos _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q29)
                          have q33 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L (0 + 0 + (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                          have q36 := Oom.fuse_neg _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q32
                          have q37 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)))) _ _ (And.right
                            (And.right q17)) q36 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q30 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false
                            (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q29)))
                          have q38 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L (0 + 0 + (0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                          have q40 := Oom.fuse_pos _ _ _ _ _ _ q39 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q37)
                          have q41 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0) + 1)) Oom.dotZ))) _ q40
                          have q42 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0) + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ _ (And.right
                            (And.right q8)) q16 q41
                          have q43 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L (0 + 0 + (0 + 0) + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                          have q45 := Oom.fuse_pos _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q42)
                          have q46 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (0 + 0 + (0 + 0) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.L (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                          have q49 := Oom.fuse_neg _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q45
                          have q50 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + (0 + 0) + 1 + 0 + 1))
                          have q51 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + (0 + 0) + 1 + 0))
                          have q52 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.L (0 + 0 + (0 + 0) + 1 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q54 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                          have q55 := Oom.fuse_pos _ _ _ _ _ _ q54 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q42)
                          have q56 := Oom.fuse_neg _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q55
                          have q57 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0) + 1 + 0)) Oom.dotZ))) _ q27
                          have q58 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0) + 1 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + (0 + 0) + 1)) Oom.dotZ)))) _ _
                            (And.left (And.right q51)) q56 q57
                          have q59 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L (0 + 0 + (0 + 0) + 1 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q61 := Oom.fuse_pos _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q58)
                          have q62 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (0 + 0 + (0 + 0) + 1 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L (0 + 0 + (0 + 0) + 1 + 0 + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q65 := Oom.fuse_neg _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q61
                          have q66 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0) + 1 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + (0 + 0) + 1 + 0)) Oom.dotZ))))
                            (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0) + 1 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (And.left q50) q65 (@Oom.fuse_neg _ _ _ _ _ _
                            (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q13 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q12)
                          have q67 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L (0 + 0 + (0 + 0) + 1 + 0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q69 := Oom.fuse_pos _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q66)
                          have q70 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (0 + 0 + (0 + 0) + 1 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 (Oom.L (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                          have q73 := Oom.fuse_neg _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q69
                          have q74 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1))) (Oom.dot (Int.ofNat 1) (Oom.L
                            (0 + 0 + (0 + 0) + 1)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1))) (Oom.dot (Int.ofNat 1) (Oom.L
                            (0 + 0 + (0 + 0) + 1 + 0 + 1)) Oom.dotZ)))) _ (And.left (Oom.Laws.L_add_up _ _ _ q7)) q49 q73
                          have q75 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q77 := Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q74)
                          have q78 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl false false q77
                          have q79 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                          have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                          have q82 := Oom.fuse_pos _ _ _ _ _ _ q81 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                          have q83 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1) + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                          have q85 := Oom.fuse_neg _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q82
                          have q89 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 8) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 (Oom.L (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                          have q92 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L 8) (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 0) rfl
                          have q94 := Oom.fuse_pos _ _ _ _ _ _ q93 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 8 rfl 3 (@Eq.refl Bool true)))
                          have q95 := Oom.fuse_neg _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q94
                          have q97 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1) + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q101 := fun (q1 : Nat.lt 8 (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1) + 1)) => have q88 := (fun (q86 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                            (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1) + 1)) (Oom.dot (Int.negSucc 0) (Oom.L 8) Oom.dotZ)))) => And.left (@Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                            (@Oom.Order.step _ _ _ _ _ _ rfl) q86) :); have q96 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q88 q95) :); have q99 := (Oom.fuse_pos _ _ _ _ _ _ q98 (@Eq.refl Bool true) (@Eq.refl Bool true)
                            (@Eq.refl Bool true) false _ Oom.miss_zero q96 :); (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1) + 1))
                                                                                  (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1))) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                                  (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0) + 1 + (0 + 0 + (0 + 0) + 1 + 0 + 1) + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (And.left
                                                                                  (Oom.Laws.L_add_up _ _ _ q2)) q78 q85 q99 :)
                          exact Nat.le_of_not_gt q101)
    rw [show 16 * (n + 1) = 8 + (16 * n + 8) by omega]
    apply hc.bind
    have hr := ih (x := fun s => x s / 2) (y := fun s => y s / 2)
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fx s))
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fy s))
      ((hx.map Gates.half).weaken _) ((hy.map Gates.half).weaken _)
      (Cost.last _ (fun s => maj (low (x s)) (low (y s)) (b s)))
    refine Cost.congr ?_ (fun s => add_rec ..)
    (suffices q0 : 0 + (0 + 0 + (0 + 0) + 1) + 1 + 16 * n + 0 ≤ 16 * n + 8 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Cost.weaken _ _ _ Bool _ instBusBool _ _ hb (fun s => maj (low (x s)) (low (y s)) (b s))
        have q2 := @Cost.weaken _ _ _ Bool _ instBusBool _ _ hx (fun s => maj (low (x s)) (low (y s)) (b s))
        have q3 := @Cost.weaken _ _ _ Bool _ instBusBool _ _ hy (fun s => maj (low (x s)) (low (y s)) (b s))
        have q4 := @Cost.pair _ _ _ _ _ _ _ _ (fun s => low (x s)) (fun s => low (y s)) (Cost.map q2 (Gates.testBit 0)) (Cost.map q3 (Gates.testBit 0))
        have q5 := Cost.map (Cost.pair q1 (Cost.map q4 Gates.xorBool)) Gates.xorBool
        exact Cost.le (Cost.map (Cost.pair q5 hr) Gates.bit) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := 16 * n
                                                                    let q3 := 0 + (0 + 0 + (0 + 0) + 1) + 1 + q2
                                                                    let q4 := q3 + 0
                                                                    have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                    have q6 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V n) (Int.ofNat 16) (Int.negSucc 15) rfl
                                                                    have q7 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    let q8 := Oom.V q3
                                                                    have q9 := Oom.fuse_left _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    let q10 := Oom.V q4
                                                                    have q11 := Oom.fuse_cancel _ _ _ _ _ _ q9 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) rfl
                                                                    have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                    have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V n) (Int.negSucc 15) (Int.ofNat 16) rfl
                                                                    have q15 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                                    have q18 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q20 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 0)))
                                                                    have q21 := Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl true _ Oom.miss_zero q20
                                                                    let q22 := Oom.V q2
                                                                    have q23 := Oom.fuse_left _ _ _ _ _ _ q6 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q24 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q8 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                    have q27 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.V n) (Int.negSucc 15) (Int.negSucc 15) rfl
                                                                    have q28 := Oom.fuse_left _ _ _ _ _ _ q27 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q31 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q32 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.V (0 + (0 + 0 + (0 + 0) + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                    have q35 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                    have q37 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                                                                    have q38 := Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl true _ Oom.miss_zero q37
                                                                    have q41 := fun (q39 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + (0 + 0) + 1))) (Oom.dot (Int.ofNat 1) (Oom.V
                                                                      (0 + 0 + (0 + 0) + 1)) (Oom.dot (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
                                                                      (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q39)
                                                                    have q42 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q43 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.V (0 + 0 + (0 + 0) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.V (0 + (0 + 0 + (0 + 0) + 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q48 := fun (q46 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + (0 + 0) + 1)) (Oom.dot (Int.ofNat 1) (Oom.V 1) (Oom.dot
                                                                      (Int.ofNat 1) (Oom.V (0 + 0 + (0 + 0))) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
                                                                      (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q46)
                                                                    have q49 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V (0 + 0 + (0 + 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q50 := Oom.fuse_left _ _ _ _ _ _ q49 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.V (0 + 0 + (0 + 0) + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q55 := fun (q53 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + (0 + 0))) (Oom.dot (Int.ofNat 2) (Oom.V
                                                                      (0 + 0)) Oom.dotZ)))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q53)
                                                                    have q56 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                                    have q57 := Oom.fuse_left _ _ _ _ _ _ q56 (Oom.V (0 + 0)) (Int.ofNat 2) (Int.ofNat 1) rfl
                                                                    have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.V (0 + 0 + (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q62 := fun (q60 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0)) (Oom.dot (Int.ofNat 2) (Oom.V 0) Oom.dotZ)))) =>
                                                                      Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q60)
                                                                    have q63 := Oom.fuse_left _ _ _ _ _ _ q56 (Oom.V 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                                                                    have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 (Oom.V (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q66 := Oom.fuse_neg _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q21
                                                                    have q67 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q62 q66)
                                                                    have q68 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q70 := Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q67
                                                                    have q71 := Oom.fuse_neg _ _ _ _ _ _ q59 rfl rfl rfl false false q70
                                                                    have q72 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q55 q71)
                                                                    have q73 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V (0 + 0 + (0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q75 := Oom.fuse_pos _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q72
                                                                    have q76 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.V (0 + 0 + (0 + 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q79 := Oom.fuse_pos _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q75 q37
                                                                    have q80 := Oom.fuse_neg _ _ _ _ _ _ q52 rfl rfl rfl false false q79
                                                                    have q81 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q48 q80)
                                                                    have q82 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 (Oom.V (0 + 0 + (0 + 0) + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q85 := Oom.fuse_pos _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q21 q81
                                                                    have q86 := Oom.fuse_neg _ _ _ _ _ _ q45 rfl rfl rfl false false q85
                                                                    have q87 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q41 q86)
                                                                    have q88 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.V (0 + (0 + 0 + (0 + 0) + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q91 := Oom.fuse_pos _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q38 q87
                                                                    have q92 := Oom.fuse_neg _ _ _ _ _ _ q34 rfl rfl rfl false false q91
                                                                    have q93 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1)) (Oom.dot (Int.ofNat 1)
                                                                      (Oom.V (0 + (0 + 0 + (0 + 0) + 1))) (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q92
                                                                    have q94 := Oom.fuse_pos _ _ _ _ _ _ q30 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q14 q22 _ _ (@Eq.refl ℤ
                                                                      (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) rfl rfl rfl _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_mul_l_up n _ q2 rfl 16 rfl)))
                                                                      (Oom.FM.Forward.toHolds _ _ q93)
                                                                    have q95 := Oom.fuse_neg _ _ _ _ _ _ q26 rfl rfl rfl false false q94
                                                                    have q96 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1))
                                                                      (Oom.dot (Int.ofNat 1) q22 Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ q2 q3 rfl) q95
                                                                    have q97 := Oom.fuse_pos _ _ _ _ _ _ q17 rfl rfl rfl true _ q21 (Oom.FM.Forward.toHolds _ _ q96)
                                                                    have q98 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q97
                                                                    have q99 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 7)
                                                                    have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.V n) (Int.ofNat 16) (Int.negSucc 15) rfl
                                                                    have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 2) (Int.negSucc 8) (Int.negSucc 0) rfl
                                                                    let q104 := Oom.V (q2 + 8)
                                                                    have q107 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V n) (Int.negSucc 15) (Int.ofNat 16) rfl
                                                                    have q108 := Oom.fuse_left _ _ _ _ _ _ q107 q104 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.negSucc 0) (Int.negSucc 8) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                                                    have q113 := fun (q111 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q104 (Oom.dot (Int.negSucc 0) (Oom.V 8) (Oom.dot
                                                                      (Int.negSucc 0) q22 Oom.dotZ))))) => Oom.Laws.V_add_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q104 _ _ _ (@Oom.Order.step _ _ q22 _ _ _ rfl) rfl) q111)
                                                                    have q114 := Oom.fuse_left _ _ _ _ _ _ q107 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q115 := Oom.fuse_left _ _ _ _ _ _ q114 (Oom.V 8) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 q104 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                                                    have q118 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.V n) (Int.ofNat 16) (Int.ofNat 16) rfl
                                                                    have q119 := Oom.fuse_left _ _ _ _ _ _ q118 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 (Oom.V 8) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 8) (Int.negSucc 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q122 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V n) (Int.ofNat 16) (Int.negSucc 15) rfl
                                                                    have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q125 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 16)
                                                                    have q126 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q22 (Oom.dot (Int.negSucc 15) (Oom.V n) Oom.dotZ))) q125
                                                                    have q127 := Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q126
                                                                    have q128 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 8) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 8)))
                                                                    have q129 := Oom.fuse_pos _ _ _ _ _ _ q121 rfl rfl rfl true _ q127 q128
                                                                    have q130 := Oom.fuse_neg _ _ _ _ _ _ q117 rfl rfl rfl false false q129
                                                                    have q131 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q113 q130)
                                                                    have q132 := Oom.fuse_cancel _ _ _ _ _ _ q122 q104 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 8) (Int.negSucc 7) (Int.ofNat 0) rfl
                                                                    have q134 := Oom.fuse_pos _ _ _ _ _ _ q133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q131
                                                                    have q135 := Oom.fuse_neg _ _ _ _ _ _ q110 rfl rfl rfl false false q134
                                                                    have q139 := fun (q1 : Nat.lt (q2 + 8) q4) => have q106 := (fun (q103 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot
                                                                      (Int.negSucc 0) q104 Oom.dotZ)))) => Oom.Laws.V_lt _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q104 q10 _ _ rfl) q103) :);
                                                                      have q136 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q106 q135) :); have q137 := (Oom.fuse_pos _ _ _ _ _ _ q102 rfl rfl rfl false _ (Oom.miss_neg false
                                                                      (Int.negSucc 0) rfl) q136 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q8 (Oom.dot
                                                                                                       (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) _ (Oom.Laws.V_add_up _ _ _ (@Eq.refl ℕ q4)) q98 q137 :)
                                                                    exact Nat.le_of_not_gt q139)

lemma sub_cost (n) {x y : σ → ℕ} {b : σ → Bool}
    (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x 0) (hy : Cost D y 0) (hb : Cost D b 0) :
    Cost D (fun s => sub (x s) (y s) (b s)) (16 * n) := by
  induction n generalizing D x y b with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at fx fy
    have h : Cost D (fun s => (b s, (0 : ℕ))) 0 := by (suffices q0 : 0 + 0 ≤ 0 from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          exact Cost.le (Cost.pair hb (@Cost.const σ ℕ instBusNat D 0)) q0)); 
                                                                 (set_option backward.isDefEq.respectTransparency false in
                                                                  have q2 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                                  have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                  have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                  have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                  have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                  have q8 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                  have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                  have q10 := Oom.fuse_pos _ _ _ _ _ _ q9 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                                  have q11 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl false false q10
                                                                  have q12 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                  have q13 := Oom.fuse_pos _ _ _ _ _ _ q12 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                                  have q14 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q13
                                                                  have q16 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                  have q20 := fun (q1 : Nat.lt 0 (0 + 0)) => have q15 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q18 := (Oom.fuse_pos _ _ _ _ _ _ q17
                                                                    (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q15 :);
                                                                    (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                                       (And.right q2) q11 q14 q18 :)
                                                                  exact Nat.le_of_not_gt q20)
    exact h.congr (by intro s; rw [fx, fy]; cases b s <;> rfl)
  | succ n ih =>
    have hc : Cost D (fun s => maj (!low (x s)) (low (y s)) (b s)) 8 := by
      (suffices q0 : 0 + 0 + 1 + (0 + 0) + 1 + (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1) + 1 ≤ 8 from (by
          set_option backward.isDefEq.respectTransparency false in
          have q1 := @Cost.map _ _ _ _ _ _ _ _ (fun s => low (x s)) _ (Cost.map hx (Gates.testBit 0)) Gates.notBool
          have q2 := @Cost.pair _ _ _ _ _ _ _ _ _ (fun s => low (y s)) q1 (Cost.map hy (Gates.testBit 0))
          have q3 := Cost.pair (Cost.map q2 Gates.andBool) (@Cost.map σ _ _ _ Bool _ _ D _ _ (@Cost.pair σ _ _ Bool Bool _ _ D _ _ (@Cost.map σ _ _ _ Bool _ _ D _ _ q2 Gates.orBool) hb) Gates.andBool)
          exact @Cost.le _ _ _ _ _ _ (fun s => maj (!low (x s)) (low (y s)) (b s)) (Cost.map q3 Gates.orBool) q0)); 
                         (set_option backward.isDefEq.respectTransparency false in
                          have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                          have q3 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1) + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) rfl
                          have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                          have q8 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.negSucc 5) (Int.ofNat 5) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                          have q11 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                          have q13 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                          have q14 := Oom.fuse_pos _ _ _ _ _ _ q12 rfl rfl rfl true _ Oom.miss_zero q13
                          have q17 := fun (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1))) (Oom.dot (Int.ofNat 1) (Oom.V
                            (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0 + 1 + (0 + 0) + 1)) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
                            (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q15)
                          have q18 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V (0 + 0 + 1 + (0 + 0) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q19 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                          have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                          have q22 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q23 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.V (0 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 (Oom.V (0 + 0 + 1 + (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                          have q28 := fun (q26 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0)) (Oom.dot (Int.ofNat 2) (Oom.V 0) Oom.dotZ)))) => Oom.Laws.V_add_up _ _ _ rfl
                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q26)
                          have q29 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                          have q30 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.V 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                          have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.V (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                          have q33 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                          have q35 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 0)))
                          have q36 := Oom.fuse_pos _ _ _ _ _ _ q34 rfl rfl rfl true _ Oom.miss_zero q35
                          have q37 := Oom.fuse_neg _ _ _ _ _ _ q32 rfl rfl rfl false false q36
                          have q38 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q28 q37)
                          have q39 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                          have q41 := Oom.fuse_pos _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q38
                          have q44 := fun (q42 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.V 1) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0)) Oom.dotZ))))) =>
                            Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q42)
                          have q45 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q48 := Oom.fuse_pos _ _ _ _ _ _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q41 q13
                          have q49 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.V (0 + 0 + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                          have q52 := Oom.fuse_neg _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q48
                          have q53 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q44 q52)
                          have q54 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.V (0 + 0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q41 q53
                          have q57 := Oom.fuse_neg _ _ _ _ _ _ q25 rfl rfl rfl false false q56
                          have q58 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + 1 + (0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.V
                            (0 + 0)) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q57
                          have q59 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V (0 + 0 + 1 + (0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                          have q61 := Oom.fuse_pos _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q14 (Oom.FM.Forward.toHolds _ _ q58)
                          have q62 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (0 + 0 + 1 + (0 + 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.V (0 + 0 + 1 + (0 + 0) + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                          have q65 := Oom.fuse_neg _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q61
                          have q66 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + 1 + (0 + 0) + 1)) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0 + 1 + (0 + 0))) (Oom.dot
                            (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q65
                          have q67 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V (0 + 0 + 1 + (0 + 0) + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q69 := Oom.fuse_pos _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q66)
                          have q70 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q71 := Oom.fuse_left _ _ _ _ _ _ q70 (Oom.V (0 + 0 + 1 + (0 + 0) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + 0)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                          have q74 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.V (0 + 0 + 1 + (0 + 0) + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q77 := Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q36 (Oom.FM.Forward.toHolds _ _ q66)
                          have q78 := Oom.fuse_neg _ _ _ _ _ _ q73 rfl rfl rfl false false q77
                          have q79 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + 0)) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0 + 1 + (0 + 0) + 1)) (Oom.dot
                            (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q78
                          have q80 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                          have q82 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q14 (Oom.FM.Forward.toHolds _ _ q79)
                          have q83 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                          have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q82
                          have q87 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + 0))
                            (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q86
                          have q88 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V (0 + 0 + 1 + (0 + 0) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.negSucc 4) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                          have q91 := Oom.fuse_pos _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q69 (Oom.FM.Forward.toHolds _ _ q87)
                          have q92 := Oom.fuse_neg _ _ _ _ _ _ q21 rfl rfl rfl false false q91
                          have q93 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q17 q92)
                          have q94 := Oom.fuse_pos _ _ _ _ _ _ q10 rfl rfl rfl true _ q14 q93
                          have q95 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl false false q94
                          have q99 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V 8) (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 8) (Int.negSucc 7) (Int.ofNat 0) rfl
                          have q101 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 8) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 8)))
                          have q102 := Oom.fuse_pos _ _ _ _ _ _ q100 rfl rfl rfl true _ Oom.miss_zero q101
                          have q103 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V 8) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.negSucc 0) (Int.negSucc 8) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                          have q106 := Oom.fuse_neg _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q102
                          have q108 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
                          have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1) + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 6) (Int.negSucc 8) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 2))
                          have q113 := fun (q1 : Nat.lt 8 (0 + 0 + 1 + (0 + 0) + 1 + (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1) + 1)) => have q98 := (fun (q96 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V
                            (0 + 0 + 1 + (0 + 0) + 1 + (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1) + 1)) (Oom.dot (Int.negSucc 0) (Oom.V 8) Oom.dotZ)))) => Oom.Laws.V_lt _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q96) :);
                            have q107 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q98 q106) :); have q111 := (Oom.fuse_pos _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _
                            (Oom.miss_neg false (Int.negSucc 0) rfl) q107 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V
                                                                                 (0 + 0 + 1 + (0 + 0) + 1 + (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1) + 1)) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0 + 1 + (0 + 0) + 1 + (0 + 0 + 1 + (0 + 0) + 1 + 0 + 1)))
                                                                                 (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q95 q111 :)
                          exact Nat.le_of_not_gt q113)
    rw [show 16 * (n + 1) = 8 + (16 * n + 8) by omega]
    apply hc.bind
    have hr := ih (x := fun s => x s / 2) (y := fun s => y s / 2)
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fx s))
      (fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ, mul_comm] using fy s))
      ((hx.map Gates.half).weaken _) ((hy.map Gates.half).weaken _)
      (Cost.last _ (fun s => maj (!low (x s)) (low (y s)) (b s)))
    refine Cost.congr ?_ (fun s => sub_rec ..)
    (suffices q0 : 16 * n + (0 + (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0 + 0)) ≤ 16 * n + 8 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Cost.weaken _ _ _ Bool _ instBusBool _ _ hx (fun s => maj (!low (x s)) (low (y s)) (b s))
        have q2 := @Cost.weaken _ _ _ (Bool × ℕ) _ instBusProd _ _ q1 (fun s => sub (x s / 2) (y s / 2) (maj (!low (x s)) (low (y s)) (b s)))
        have q3 := @Cost.weaken _ _ _ Bool _ instBusBool _ _ hy (fun s => maj (!low (x s)) (low (y s)) (b s))
        have q4 := @Cost.weaken _ _ _ (Bool × ℕ) _ instBusProd _ _ q3 (fun s => sub (x s / 2) (y s / 2) (maj (!low (x s)) (low (y s)) (b s)))
        have q5 := @Cost.pair _ _ _ _ _ _ _ _ (fun s => low (x s)) (fun s => low (y s)) (Cost.map q2 (Gates.testBit 0)) (Cost.map q4 (Gates.testBit 0))
        have q6 := Cost.pair (@Cost.weaken σ _ Bool _ _ _ _ _ (@Cost.weaken σ _ Bool Bool _ _ D _ hb _) _) (Cost.map q5 Gates.xorBool)
        have q7 := Cost.pair (Cost.map q6 Gates.xorBool) (@Cost.map σ _ _ Bool Bool _ _ _ _ _ (@Cost.fst σ _ Bool ℕ _ _ _ _ (@Cost.last σ _ _ _ _)) Gates.notBool)
        have q8 := Cost.pair (Cost.map q7 Gates.andBool) (@Cost.snd σ _ Bool ℕ _ _ _ _ (@Cost.last σ _ _ _ _))
        have q9 := Cost.pair (@Cost.fst σ _ Bool ℕ _ _ _ _ (@Cost.last σ _ _ _ _)) (Cost.map q8 Gates.bit)
        exact Cost.le (Cost.bind hr q9) q0)); (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := 16 * n
                                               let q3 := q2 + (0 + (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0 + 0))
                                               let q5 := Oom.V q3
                                               let q6 := Oom.V q2
                                               have q8 := fun (q4 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) (Oom.V (0 + (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0 + 0)))
                                                 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q5 _ _ _ (@Oom.Order.step _ _ q6 _ _ _ rfl) rfl) q4)
                                               have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                               have q10 := Oom.fuse_right _ _ _ _ _ _ q9 (Oom.V n) (Int.ofNat 16) (Int.negSucc 15) rfl
                                               have q11 := Oom.fuse_left _ _ _ _ _ _ q10 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q12 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V (0 + (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0 + 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) rfl
                                               have q15 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                               have q16 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.V n) (Int.negSucc 15) (Int.negSucc 15) rfl
                                               have q17 := Oom.fuse_left _ _ _ _ _ _ q16 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V (0 + (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                               have q20 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V n) (Int.negSucc 15) (Int.ofNat 16) rfl
                                               have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q23 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 16)
                                               have q24 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 16) (Oom.V n) Oom.dotZ))) q23
                                               have q25 := Oom.fuse_pos _ _ _ _ _ _ q22 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q24
                                               have q28 := fun (q26 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.V
                                                 (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
                                                 (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q26)
                                               have q29 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q30 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.V (0 + (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0 + 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                               have q33 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q35 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 0)))
                                               have q36 := Oom.fuse_pos _ _ _ _ _ _ q34 rfl rfl rfl true _ Oom.miss_zero q35
                                               have q37 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q38 := Oom.fuse_left _ _ _ _ _ _ q37 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                               have q41 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q43 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                                               have q44 := Oom.fuse_pos _ _ _ _ _ _ q42 rfl rfl rfl true _ Oom.miss_zero q43
                                               have q47 := fun (q45 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1))) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 1)) (Oom.dot
                                                 (Int.ofNat 1) (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1)) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
                                                 (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q45)
                                               have q48 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q49 := Oom.fuse_left _ _ _ _ _ _ q48 (Oom.V (0 + 1)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                               have q54 := fun (q52 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + (0 + 0) + 1))) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0 + (0 + 0) + 1)) (Oom.dot
                                                 (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q52)
                                               have q57 := fun (q55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + (0 + 0) + 1)) (Oom.dot (Int.ofNat 1) (Oom.V 1) (Oom.dot (Int.ofNat 1) (Oom.V
                                                 (0 + 0 + (0 + 0))) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q55)
                                               have q58 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.V (0 + 0 + (0 + 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q59 := Oom.fuse_left _ _ _ _ _ _ q58 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 (Oom.V (0 + 0 + (0 + 0) + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q64 := fun (q62 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + (0 + 0))) (Oom.dot (Int.ofNat 2) (Oom.V (0 + 0)) Oom.dotZ)))) =>
                                                 Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q62)
                                               have q65 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                               have q66 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.V (0 + 0)) (Int.ofNat 2) (Int.ofNat 1) rfl
                                               have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 (Oom.V (0 + 0 + (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q71 := fun (q69 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0)) (Oom.dot (Int.ofNat 2) (Oom.V 0) Oom.dotZ)))) => Oom.Laws.V_add_up _ _ _ rfl
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q69)
                                               have q72 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.V 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                                               have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.V (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q75 := Oom.fuse_neg _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q36
                                               have q76 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q71 q75)
                                               have q77 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q79 := Oom.fuse_pos _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q76
                                               have q80 := Oom.fuse_neg _ _ _ _ _ _ q68 rfl rfl rfl false false q79
                                               have q81 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q64 q80)
                                               have q82 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V (0 + 0 + (0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q84 := Oom.fuse_pos _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q81
                                               have q85 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.V (0 + 0 + (0 + 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q88 := Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q84 q43
                                               have q89 := Oom.fuse_neg _ _ _ _ _ _ q61 rfl rfl rfl false false q88
                                               have q90 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q57 q89)
                                               have q91 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.V (0 + 0 + (0 + 0) + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q94 := Oom.fuse_pos _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q36 q90
                                               have q95 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.V (0 + 0 + (0 + 0) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 (Oom.V (0 + (0 + 0 + (0 + 0) + 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q98 := Oom.fuse_neg _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q94
                                               have q99 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q54 q98)
                                               have q100 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 (Oom.V (0 + (0 + 0 + (0 + 0) + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q103 := Oom.fuse_pos _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q44 q99
                                               have q104 := Oom.fuse_left _ _ _ _ _ _ q37 (Oom.V (0 + (0 + 0 + (0 + 0) + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                               have q107 := Oom.fuse_neg _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q103
                                               have q108 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1)) (Oom.dot (Int.ofNat 1) (Oom.V
                                                 (0 + (0 + 0 + (0 + 0) + 1))) (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q107
                                               have q109 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q111 := Oom.fuse_pos _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q108)
                                               have q114 := fun (q112 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.V 1) (Oom.dot (Int.ofNat 1)
                                                 (Oom.V 0) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q112)
                                               have q115 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 (Oom.V (0 + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q118 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q120 := Oom.fuse_pos _ _ _ _ _ _ q119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q36 q43
                                               have q121 := Oom.fuse_neg _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q120
                                               have q122 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q114 q121)
                                               have q123 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.V (0 + 1)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                               have q126 := Oom.fuse_pos _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q111 q122
                                               have q127 := Oom.fuse_neg _ _ _ _ _ _ q51 rfl rfl rfl false false q126
                                               have q128 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q47 q127)
                                               have q129 := Oom.fuse_cancel _ _ _ _ _ _ q100 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.negSucc 3) (Int.ofNat 3) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q131 := Oom.fuse_pos _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q44 q128
                                               have q132 := Oom.fuse_neg _ _ _ _ _ _ q40 rfl rfl rfl false false q131
                                               have q133 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1)) (Oom.dot (Int.ofNat 1) (Oom.V
                                                 (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1))) (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q132
                                               have q134 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q136 := Oom.fuse_pos _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q36 (Oom.FM.Forward.toHolds _ _ q133)
                                               have q137 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                               have q140 := Oom.fuse_neg _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q136
                                               have q141 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0)) (Oom.dot (Int.ofNat 1)
                                                 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1)) (Oom.dot (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q140
                                               have q142 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q144 := Oom.fuse_pos _ _ _ _ _ _ q143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q36 (Oom.FM.Forward.toHolds _ _ q141)
                                               have q145 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                               have q148 := Oom.fuse_neg _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q144
                                               have q149 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0 + 0)) (Oom.dot (Int.ofNat 1)
                                                 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0)) (Oom.dot (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q148
                                               have q150 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.V (0 + (0 + 0 + (0 + 0) + 1) + 1 + (0 + 1) + 1 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q152 := Oom.fuse_pos _ _ _ _ _ _ q151 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q36 (Oom.FM.Forward.toHolds _ _ q149)
                                               have q153 := Oom.fuse_neg _ _ _ _ _ _ q32 rfl rfl rfl false false q152
                                               have q154 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q28 q153)
                                               have q155 := Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl true _ q25 q154
                                               have q156 := Oom.fuse_neg _ _ _ _ _ _ q14 rfl rfl rfl false false q155
                                               have q157 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
                                               have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 (Oom.V n) (Int.ofNat 16) (Int.negSucc 15) rfl
                                               have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 4) (Int.negSucc 8) (Int.negSucc 0) rfl
                                               let q162 := Oom.V (q2 + 8)
                                               have q165 := Oom.fuse_right _ _ _ _ _ _ q9 (Oom.V n) (Int.negSucc 15) (Int.ofNat 16) rfl
                                               have q166 := Oom.fuse_left _ _ _ _ _ _ q165 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.negSucc 0) (Int.negSucc 8) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                               have q171 := fun (q169 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q162 (Oom.dot (Int.negSucc 0) (Oom.V 8) (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))))) =>
                                                 Oom.Laws.V_add_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q162 _ _ _ (@Oom.Order.step _ _ q6 _ _ _ rfl) rfl) q169)
                                               have q172 := Oom.fuse_left _ _ _ _ _ _ q165 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q173 := Oom.fuse_left _ _ _ _ _ _ q172 (Oom.V 8) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q162 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                               have q176 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.V n) (Int.ofNat 16) (Int.ofNat 16) rfl
                                               have q177 := Oom.fuse_left _ _ _ _ _ _ q176 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 (Oom.V 8) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 8) (Int.negSucc 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q180 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V n) (Int.ofNat 16) (Int.negSucc 15) rfl
                                               have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q183 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 16)
                                               have q184 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 15) (Oom.V n) Oom.dotZ))) q183
                                               have q185 := Oom.fuse_pos _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q184
                                               have q186 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 8) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 8)))
                                               have q187 := Oom.fuse_pos _ _ _ _ _ _ q179 rfl rfl rfl true _ q185 q186
                                               have q188 := Oom.fuse_neg _ _ _ _ _ _ q175 rfl rfl rfl false false q187
                                               have q189 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q171 q188)
                                               have q190 := Oom.fuse_cancel _ _ _ _ _ _ q180 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 8) (Int.negSucc 7) (Int.ofNat 0) rfl
                                               have q192 := Oom.fuse_pos _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q189
                                               have q193 := Oom.fuse_neg _ _ _ _ _ _ q168 rfl rfl rfl false false q192
                                               have q196 := fun (q1 : Nat.lt (q2 + 8) q3) => have q164 := (fun (q161 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q162 Oom.dotZ)))) =>
                                                 Oom.Laws.V_lt _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q162 q5 _ _ rfl) q161) :); have q194 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q164 q193) :);
                                                 have q195 := (Oom.fuse_pos _ _ _ _ _ _ q160 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q194 :); (Oom.FM.Forward.lift1 _ _ q8 q156 q195 :)
                                               exact Nat.le_of_not_gt q196)

end ALU

namespace Cost

variable {x y : σ → ℕ}

lemma addN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s + y s) (k + l + 16 * n) := by
  apply (hx.pair hy).bind
  have h := Cost.last D (fun s => (x s, y s))
  have g := (ALU.add_cost n fx fy h.fst h.snd (Cost.const _ false))
  simpa [ALU.add] using g

lemma addNat [Finite σ] (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s + y s) (k + l + 16 * max (span x) (span y)) :=
  addN _ (fun s => by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       let q2 := max (span x) (span y)
                       have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                       let q4 := Oom.V (Nat.clog 2 (peak x + 1))
                       have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (x s)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                       let q7 := Oom.L (2 ^ q2)
                       have q8 := Oom.fuse_cancel _ _ _ _ _ _ q6 q7 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q10 := And.left (Oom.Laws.L_ltRow _ _ (@span_lt _ qi1 x s))
                       have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                       have q12 := Oom.fuse_right _ _ _ _ _ _ q11 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                       let q13 := Oom.L (2 ^ span x)
                       have q14 := Oom.fuse_left _ _ _ _ _ _ q12 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                       have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L (x s)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q17 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ span x))
                       have q18 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                       let q19 := Oom.V (span x)
                       have q20 := Oom.fuse_cancel _ _ _ _ _ _ q18 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q22 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))) (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl))
                       have q23 := Oom.fuse_pos _ _ _ _ _ _ q21 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q22
                       have q24 := Oom.fuse_left _ _ _ _ _ _ q12 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q13 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q27 := Oom.fuse_neg _ _ _ _ _ _ q26 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q23
                       have q28 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ)))) _ q17 q27
                       have q29 := Oom.fuse_cancel _ _ _ _ _ _ q18 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q31 := Oom.fuse_pos _ _ _ _ _ _ q30 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q28)
                       have q32 := Oom.fuse_neg _ _ _ _ _ _ q16 rfl rfl rfl true true q31
                       have q33 := Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (x s)) (Oom.dot (Int.ofNat 1) q13 Oom.dotZ)))) _ q10 q32
                       have q34 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L (x s)) (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q36 := Oom.fuse_pos _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q33)
                       have q37 := Oom.fuse_right _ _ _ _ _ _ q11 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                       let q38 := Oom.V q2
                       have q39 := Oom.fuse_left _ _ _ _ _ _ q37 q38 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q42 := And.left (Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ q2))
                       have q45 := fun (q43 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) q4 Oom.dotZ)))) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
                         (@Oom.Order.step _ _ q4 q19 _ _ rfl) q43)
                       have q46 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q49 := Oom.fuse_pos _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q45)
                       have q50 := Oom.fuse_left _ _ _ _ _ _ q37 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q38 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q53 := Oom.fuse_neg _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q49
                       have q54 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 0) q19 Oom.dotZ)))) _ q42 q53
                       have q55 := Oom.fuse_cancel _ _ _ _ _ _ q46 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q54)
                       have q58 := Oom.fuse_neg _ _ _ _ _ _ q41 rfl rfl rfl false false q57
                       have q59 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q38 Oom.dotZ)))) _ (@Oom.Laws.L_powTwo_lo q2 _ rfl) q58
                       have q60 := Oom.fuse_pos _ _ _ _ _ _ q9 rfl rfl rfl false _ q36 (Oom.FM.Forward.toHolds _ _ q59)
                       have q61 := fun (q1 : Nat.le (2 ^ q2) (x s)) => Oom.Laws.L_leRow _ _ q1 q60
                       exact Nat.lt_of_not_ge q61)) (fun s => by (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1
                                                                  let q2 := max (span x) (span y)
                                                                  let q3 := 2 ^ q2
                                                                  let q5 := Oom.V (span y)
                                                                  let q6 := Oom.V (Nat.clog 2 (peak y + 1))
                                                                  let q7 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))
                                                                  let q9 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))
                                                                  have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                  have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                  have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q5 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q19 := fun (q4 : Oom.Miss false q7 → False) (q8 : Oom.Miss true q9 → False) => have q17 := (fun (q11 : Oom.Holds false q7) =>
                                                                    have q16 := (Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl true _ Oom.miss_zero q11 :); (q8 q16 :) :); (Oom.pivot _ _ (fun (q10 : Oom.Miss false q7) => q4 q10) q17 :)
                                                                  have q22 := fun (q20 : Oom.Miss false q7) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q6 q5 _ _ rfl) q20)
                                                                  let q24 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (y s)) (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))
                                                                  have q29 := Oom.fuse_left _ _ _ _ _ _ q12 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                  have q30 := Oom.fuse_right _ _ _ _ _ _ q29 q5 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                  have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L (y s)) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q36 := fun (q23 : Oom.Miss false q24 → False) (q25 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (y s)) (Oom.dot
                                                                    (Int.ofNat 1) q6 Oom.dotZ))) → False) (q26 : Oom.Miss true q9) => have q34 := (fun (q28 : Oom.Holds false q24) =>
                                                                    have q33 := (Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ q26 q28 :); (q25 q33 :) :); (Oom.pivot _ _ (fun (q27 : Oom.Miss false q24) => q23 q27) q34 :)
                                                                  let q38 := Oom.V q2
                                                                  let q39 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))
                                                                  have q44 := Oom.fuse_right _ _ _ _ _ _ q12 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                  have q45 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L (y s)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                  have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q51 := fun (q37 : Oom.Miss false q39 → False) (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.ofNat 1) (Oom.L
                                                                    (y s)) Oom.dotZ))) → False) (q41 : Oom.Miss false q24) => have q49 := (fun (q43 : Oom.Holds false q39) =>
                                                                    have q48 := (Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl false _ q41 q43 :); (q40 q48 :) :); (Oom.pivot _ _ (fun (q42 : Oom.Miss false q39) => q37 q42) q49 :)
                                                                  have q52 := And.right (Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ q2))
                                                                  let q54 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) (Oom.dot (Int.negSucc 0) q38 Oom.dotZ))
                                                                  have q59 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L (y s)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                  have q60 := Oom.fuse_right _ _ _ _ _ _ q59 q38 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                  have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L q3) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q66 := fun (q53 : Oom.Miss false q54 → False) (q55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                    (y s)) Oom.dotZ))) → False) (q56 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.ofNat 1) (Oom.L (y s)) Oom.dotZ)))) =>
                                                                    have q64 := (fun (q58 : Oom.Holds false q54) => have q63 := (Oom.fuse_pos _ _ _ _ _ _ q62 rfl rfl rfl false _ q56 q58 :); (q55 q63 :) :);
                                                                    (Oom.pivot _ _ (fun (q57 : Oom.Miss false q54) => q53 q57) q64 :)
                                                                  have q68 := And.left (Oom.Laws.L_ltRow _ _ (@span_lt _ qi1 y s))
                                                                  have q69 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                  have q70 := Oom.fuse_right _ _ _ _ _ _ q69 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                  let q71 := Oom.L (2 ^ span y)
                                                                  have q72 := Oom.fuse_left _ _ _ _ _ _ q70 q71 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                  have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (y s)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                  have q75 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ span y))
                                                                  have q76 := Oom.FM.Forward.toHolds _ q9 (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl))
                                                                  have q77 := Oom.fuse_cancel _ _ _ _ _ _ q12 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 q5 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q80 := Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q76
                                                                  have q81 := Oom.fuse_left _ _ _ _ _ _ q70 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                  have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q71 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q84 := Oom.fuse_neg _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q80
                                                                  have q85 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q71 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ)))) _ q75 q84
                                                                  have q86 := Oom.fuse_cancel _ _ _ _ _ _ q77 q71 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                  have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q88 := Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q85)
                                                                  have q89 := Oom.fuse_neg _ _ _ _ _ _ q74 rfl rfl rfl true true q88
                                                                  have q90 := Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (y s)) (Oom.dot (Int.ofNat 1) q71 Oom.dotZ)))) _ q68 q89
                                                                  have q92 := fun (q1 : Nat.le q3 (y s)) => have q67 := (Oom.combine _ _ _ q66 (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q3)) (Oom.Laws.L_leRow _ _ q1) :);
                                                                    have q91 := (Oom.combine _ _ _ q36 (Oom.combine _ _ _ q51 q52 q67) q90 :); (Oom.combine _ _ _ q19 q22 q91 :)
                                                                  exact Nat.lt_of_not_ge q92)) hx hy

lemma ltN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s < y s) (k + l + 16 * n) := by
  apply (hx.pair hy).bind
  have h := Cost.last D (fun s => (x s, y s))
  have g := (ALU.sub_cost n fx fy h.fst h.snd (Cost.const _ false)).fst
  exact (g.map Gates.true_eq).congr (by simp [ALU.sub])

lemma ltNat [Finite σ] (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s < y s) (k + l + 16 * max (span x) (span y)) :=
  ltN _ (fun s => by (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1
                      let q2 := max (span x) (span y)
                      have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                      let q4 := Oom.V (Nat.clog 2 (peak x + 1))
                      have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                      have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (x s)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                      let q7 := Oom.L (2 ^ q2)
                      have q8 := Oom.fuse_cancel _ _ _ _ _ _ q6 q7 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                      have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                      have q10 := And.left (Oom.Laws.L_ltRow _ _ (@span_lt _ qi1 x s))
                      have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                      have q12 := Oom.fuse_right _ _ _ _ _ _ q11 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                      let q13 := Oom.L (2 ^ span x)
                      have q14 := Oom.fuse_left _ _ _ _ _ _ q12 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                      have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L (x s)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                      have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                      have q17 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ span x))
                      have q18 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                      let q19 := Oom.V (span x)
                      have q20 := Oom.fuse_cancel _ _ _ _ _ _ q18 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                      have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                      have q22 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))) (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl))
                      have q23 := Oom.fuse_pos _ _ _ _ _ _ q21 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q22
                      have q24 := Oom.fuse_left _ _ _ _ _ _ q12 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                      have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q13 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                      have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                      have q27 := Oom.fuse_neg _ _ _ _ _ _ q26 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q23
                      have q28 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ)))) _ q17 q27
                      have q29 := Oom.fuse_cancel _ _ _ _ _ _ q18 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                      have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                      have q31 := Oom.fuse_pos _ _ _ _ _ _ q30 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q28)
                      have q32 := Oom.fuse_neg _ _ _ _ _ _ q16 rfl rfl rfl true true q31
                      have q33 := Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (x s)) (Oom.dot (Int.ofNat 1) q13 Oom.dotZ)))) _ q10 q32
                      have q34 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L (x s)) (Int.ofNat 1) (Int.negSucc 0) rfl
                      have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                      have q36 := Oom.fuse_pos _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q33)
                      have q37 := Oom.fuse_right _ _ _ _ _ _ q11 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                      let q38 := Oom.V q2
                      have q39 := Oom.fuse_left _ _ _ _ _ _ q37 q38 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                      have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                      have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                      have q42 := And.left (Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ q2))
                      have q45 := fun (q43 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) q4 Oom.dotZ)))) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
                        (@Oom.Order.step _ _ q4 q19 _ _ rfl) q43)
                      have q46 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                      have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                      have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                      have q49 := Oom.fuse_pos _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q45)
                      have q50 := Oom.fuse_left _ _ _ _ _ _ q37 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                      have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q38 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                      have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                      have q53 := Oom.fuse_neg _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q49
                      have q54 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 0) q19 Oom.dotZ)))) _ q42 q53
                      have q55 := Oom.fuse_cancel _ _ _ _ _ _ q46 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
                      have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                      have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q54)
                      have q58 := Oom.fuse_neg _ _ _ _ _ _ q41 rfl rfl rfl false false q57
                      have q59 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q38 Oom.dotZ)))) _ (@Oom.Laws.L_powTwo_lo q2 _ rfl) q58
                      have q60 := Oom.fuse_pos _ _ _ _ _ _ q9 rfl rfl rfl false _ q36 (Oom.FM.Forward.toHolds _ _ q59)
                      have q61 := fun (q1 : Nat.le (2 ^ q2) (x s)) => Oom.Laws.L_leRow _ _ q1 q60
                      exact Nat.lt_of_not_ge q61)) (fun s => by (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1
                                                                 let q2 := max (span x) (span y)
                                                                 let q3 := 2 ^ q2
                                                                 let q5 := Oom.V (span y)
                                                                 let q6 := Oom.V (Nat.clog 2 (peak y + 1))
                                                                 let q7 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))
                                                                 let q9 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))
                                                                 have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                 have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                 have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q5 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                 have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                 have q19 := fun (q4 : Oom.Miss false q7 → False) (q8 : Oom.Miss true q9 → False) => have q17 := (fun (q11 : Oom.Holds false q7) =>
                                                                   have q16 := (Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl true _ Oom.miss_zero q11 :); (q8 q16 :) :); (Oom.pivot _ _ (fun (q10 : Oom.Miss false q7) => q4 q10) q17 :)
                                                                 have q22 := fun (q20 : Oom.Miss false q7) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q6 q5 _ _ rfl) q20)
                                                                 let q24 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (y s)) (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))
                                                                 have q29 := Oom.fuse_left _ _ _ _ _ _ q12 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                 have q30 := Oom.fuse_right _ _ _ _ _ _ q29 q5 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                 have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L (y s)) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                 have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                 have q36 := fun (q23 : Oom.Miss false q24 → False) (q25 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (y s)) (Oom.dot
                                                                   (Int.ofNat 1) q6 Oom.dotZ))) → False) (q26 : Oom.Miss true q9) => have q34 := (fun (q28 : Oom.Holds false q24) =>
                                                                   have q33 := (Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ q26 q28 :); (q25 q33 :) :); (Oom.pivot _ _ (fun (q27 : Oom.Miss false q24) => q23 q27) q34 :)
                                                                 let q38 := Oom.V q2
                                                                 let q39 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))
                                                                 have q44 := Oom.fuse_right _ _ _ _ _ _ q12 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                 have q45 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L (y s)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                 have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                 have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                 have q51 := fun (q37 : Oom.Miss false q39 → False) (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.ofNat 1) (Oom.L
                                                                   (y s)) Oom.dotZ))) → False) (q41 : Oom.Miss false q24) => have q49 := (fun (q43 : Oom.Holds false q39) =>
                                                                   have q48 := (Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl false _ q41 q43 :); (q40 q48 :) :); (Oom.pivot _ _ (fun (q42 : Oom.Miss false q39) => q37 q42) q49 :)
                                                                 have q52 := And.right (Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ q2))
                                                                 let q54 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) (Oom.dot (Int.negSucc 0) q38 Oom.dotZ))
                                                                 have q59 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L (y s)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                 have q60 := Oom.fuse_right _ _ _ _ _ _ q59 q38 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                 have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L q3) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                 have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                 have q66 := fun (q53 : Oom.Miss false q54 → False) (q55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                   (y s)) Oom.dotZ))) → False) (q56 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.ofNat 1) (Oom.L (y s)) Oom.dotZ)))) =>
                                                                   have q64 := (fun (q58 : Oom.Holds false q54) => have q63 := (Oom.fuse_pos _ _ _ _ _ _ q62 rfl rfl rfl false _ q56 q58 :); (q55 q63 :) :);
                                                                   (Oom.pivot _ _ (fun (q57 : Oom.Miss false q54) => q53 q57) q64 :)
                                                                 have q68 := And.left (Oom.Laws.L_ltRow _ _ (@span_lt _ qi1 y s))
                                                                 have q69 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                 have q70 := Oom.fuse_right _ _ _ _ _ _ q69 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                 let q71 := Oom.L (2 ^ span y)
                                                                 have q72 := Oom.fuse_left _ _ _ _ _ _ q70 q71 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                 have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (y s)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                 have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                 have q75 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ span y))
                                                                 have q76 := Oom.FM.Forward.toHolds _ q9 (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl))
                                                                 have q77 := Oom.fuse_cancel _ _ _ _ _ _ q12 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                 have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 q5 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                 have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                 have q80 := Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q76
                                                                 have q81 := Oom.fuse_left _ _ _ _ _ _ q70 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                 have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q71 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                 have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                 have q84 := Oom.fuse_neg _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q80
                                                                 have q85 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q71 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ)))) _ q75 q84
                                                                 have q86 := Oom.fuse_cancel _ _ _ _ _ _ q77 q71 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                 have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                 have q88 := Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q85)
                                                                 have q89 := Oom.fuse_neg _ _ _ _ _ _ q74 rfl rfl rfl true true q88
                                                                 have q90 := Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (y s)) (Oom.dot (Int.ofNat 1) q71 Oom.dotZ)))) _ q68 q89
                                                                 have q92 := fun (q1 : Nat.le q3 (y s)) => have q67 := (Oom.combine _ _ _ q66 (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q3)) (Oom.Laws.L_leRow _ _ q1) :);
                                                                   have q91 := (Oom.combine _ _ _ q36 (Oom.combine _ _ _ q51 q52 q67) q90 :); (Oom.combine _ _ _ q19 q22 q91 :)
                                                                 exact Nat.lt_of_not_ge q92)) hx hy

lemma subN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s - y s) (k + l + 16 * n) := by
  apply (hx.pair hy).bind
  have h := Cost.last D (fun s => (x s, y s))
  have g := (ALU.sub_cost n fx fy h.fst h.snd (Cost.const _ false)).snd
  simpa [ALU.sub] using g

lemma subNat [Finite σ] (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s - y s) (k + l + 16 * max (span x) (span y)) :=
  subN _ (fun s => by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       let q2 := max (span x) (span y)
                       have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                       let q4 := Oom.V (Nat.clog 2 (peak x + 1))
                       have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (x s)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                       let q7 := Oom.L (2 ^ q2)
                       have q8 := Oom.fuse_cancel _ _ _ _ _ _ q6 q7 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q10 := And.left (Oom.Laws.L_ltRow _ _ (@span_lt _ qi1 x s))
                       have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                       have q12 := Oom.fuse_right _ _ _ _ _ _ q11 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                       let q13 := Oom.L (2 ^ span x)
                       have q14 := Oom.fuse_left _ _ _ _ _ _ q12 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                       have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L (x s)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q17 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ span x))
                       have q18 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                       let q19 := Oom.V (span x)
                       have q20 := Oom.fuse_cancel _ _ _ _ _ _ q18 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q22 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))) (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl))
                       have q23 := Oom.fuse_pos _ _ _ _ _ _ q21 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q22
                       have q24 := Oom.fuse_left _ _ _ _ _ _ q12 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q13 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q27 := Oom.fuse_neg _ _ _ _ _ _ q26 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q23
                       have q28 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ)))) _ q17 q27
                       have q29 := Oom.fuse_cancel _ _ _ _ _ _ q18 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q31 := Oom.fuse_pos _ _ _ _ _ _ q30 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q28)
                       have q32 := Oom.fuse_neg _ _ _ _ _ _ q16 rfl rfl rfl true true q31
                       have q33 := Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (x s)) (Oom.dot (Int.ofNat 1) q13 Oom.dotZ)))) _ q10 q32
                       have q34 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L (x s)) (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q36 := Oom.fuse_pos _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q33)
                       have q37 := Oom.fuse_right _ _ _ _ _ _ q11 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                       let q38 := Oom.V q2
                       have q39 := Oom.fuse_left _ _ _ _ _ _ q37 q38 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q42 := And.left (Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ q2))
                       have q45 := fun (q43 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) q4 Oom.dotZ)))) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
                         (@Oom.Order.step _ _ q4 q19 _ _ rfl) q43)
                       have q46 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q49 := Oom.fuse_pos _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q45)
                       have q50 := Oom.fuse_left _ _ _ _ _ _ q37 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q38 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q53 := Oom.fuse_neg _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q49
                       have q54 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 0) q19 Oom.dotZ)))) _ q42 q53
                       have q55 := Oom.fuse_cancel _ _ _ _ _ _ q46 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q54)
                       have q58 := Oom.fuse_neg _ _ _ _ _ _ q41 rfl rfl rfl false false q57
                       have q59 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q38 Oom.dotZ)))) _ (@Oom.Laws.L_powTwo_lo q2 _ rfl) q58
                       have q60 := Oom.fuse_pos _ _ _ _ _ _ q9 rfl rfl rfl false _ q36 (Oom.FM.Forward.toHolds _ _ q59)
                       have q61 := fun (q1 : Nat.le (2 ^ q2) (x s)) => Oom.Laws.L_leRow _ _ q1 q60
                       exact Nat.lt_of_not_ge q61)) (fun s => by (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1
                                                                  let q2 := max (span x) (span y)
                                                                  let q3 := 2 ^ q2
                                                                  let q5 := Oom.V (span y)
                                                                  let q6 := Oom.V (Nat.clog 2 (peak y + 1))
                                                                  let q7 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))
                                                                  let q9 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))
                                                                  have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                  have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                  have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q5 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q19 := fun (q4 : Oom.Miss false q7 → False) (q8 : Oom.Miss true q9 → False) => have q17 := (fun (q11 : Oom.Holds false q7) =>
                                                                    have q16 := (Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl true _ Oom.miss_zero q11 :); (q8 q16 :) :); (Oom.pivot _ _ (fun (q10 : Oom.Miss false q7) => q4 q10) q17 :)
                                                                  have q22 := fun (q20 : Oom.Miss false q7) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q6 q5 _ _ rfl) q20)
                                                                  let q24 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (y s)) (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))
                                                                  have q29 := Oom.fuse_left _ _ _ _ _ _ q12 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                  have q30 := Oom.fuse_right _ _ _ _ _ _ q29 q5 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                  have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L (y s)) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q36 := fun (q23 : Oom.Miss false q24 → False) (q25 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (y s)) (Oom.dot
                                                                    (Int.ofNat 1) q6 Oom.dotZ))) → False) (q26 : Oom.Miss true q9) => have q34 := (fun (q28 : Oom.Holds false q24) =>
                                                                    have q33 := (Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ q26 q28 :); (q25 q33 :) :); (Oom.pivot _ _ (fun (q27 : Oom.Miss false q24) => q23 q27) q34 :)
                                                                  let q38 := Oom.V q2
                                                                  let q39 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))
                                                                  have q44 := Oom.fuse_right _ _ _ _ _ _ q12 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                  have q45 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L (y s)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                  have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q51 := fun (q37 : Oom.Miss false q39 → False) (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.ofNat 1) (Oom.L
                                                                    (y s)) Oom.dotZ))) → False) (q41 : Oom.Miss false q24) => have q49 := (fun (q43 : Oom.Holds false q39) =>
                                                                    have q48 := (Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl false _ q41 q43 :); (q40 q48 :) :); (Oom.pivot _ _ (fun (q42 : Oom.Miss false q39) => q37 q42) q49 :)
                                                                  have q52 := And.right (Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ q2))
                                                                  let q54 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) (Oom.dot (Int.negSucc 0) q38 Oom.dotZ))
                                                                  have q59 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L (y s)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                  have q60 := Oom.fuse_right _ _ _ _ _ _ q59 q38 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                  have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L q3) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q66 := fun (q53 : Oom.Miss false q54 → False) (q55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                    (y s)) Oom.dotZ))) → False) (q56 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.ofNat 1) (Oom.L (y s)) Oom.dotZ)))) =>
                                                                    have q64 := (fun (q58 : Oom.Holds false q54) => have q63 := (Oom.fuse_pos _ _ _ _ _ _ q62 rfl rfl rfl false _ q56 q58 :); (q55 q63 :) :);
                                                                    (Oom.pivot _ _ (fun (q57 : Oom.Miss false q54) => q53 q57) q64 :)
                                                                  have q68 := And.left (Oom.Laws.L_ltRow _ _ (@span_lt _ qi1 y s))
                                                                  have q69 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                  have q70 := Oom.fuse_right _ _ _ _ _ _ q69 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                  let q71 := Oom.L (2 ^ span y)
                                                                  have q72 := Oom.fuse_left _ _ _ _ _ _ q70 q71 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                  have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (y s)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                  have q75 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ span y))
                                                                  have q76 := Oom.FM.Forward.toHolds _ q9 (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl))
                                                                  have q77 := Oom.fuse_cancel _ _ _ _ _ _ q12 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 q5 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q80 := Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q76
                                                                  have q81 := Oom.fuse_left _ _ _ _ _ _ q70 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                  have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q71 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q84 := Oom.fuse_neg _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q80
                                                                  have q85 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q71 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ)))) _ q75 q84
                                                                  have q86 := Oom.fuse_cancel _ _ _ _ _ _ q77 q71 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                  have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q88 := Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q85)
                                                                  have q89 := Oom.fuse_neg _ _ _ _ _ _ q74 rfl rfl rfl true true q88
                                                                  have q90 := Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (y s)) (Oom.dot (Int.ofNat 1) q71 Oom.dotZ)))) _ q68 q89
                                                                  have q92 := fun (q1 : Nat.le q3 (y s)) => have q67 := (Oom.combine _ _ _ q66 (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q3)) (Oom.Laws.L_leRow _ _ q1) :);
                                                                    have q91 := (Oom.combine _ _ _ q36 (Oom.combine _ _ _ q51 q52 q67) q90 :); (Oom.combine _ _ _ q19 q22 q91 :)
                                                                  exact Nat.lt_of_not_ge q92)) hx hy

lemma bind₂ {α β γ : Type} [Bus α] [Bus β] [Bus γ] {a : σ → α} {b : σ → β}
    {c : σ → γ} (ha : Cost D a k) (hb : Cost D b l)
    (hc : Cost ((D.add a).add b) c n) : Cost D c (k + l + n) := by
  rw [add_assoc]; exact ha.bind ((hb.weaken _).bind hc)

section
variable {m : ℕ} {p : σ → Prop} [∀ s, Decidable (p s)]

lemma iteN (n) (fx : ∀ s, x s < 2 ^ n) (fy : ∀ s, y s < 2 ^ n)
    (hp : Cost D p k) (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if p s then x s else y s) (k + (l + m) + 4 * n) := by
  have h := (itePin hp (fin fx hx) (fin fy hy)).fin_val
  rw [width_fin, show Nat.clog 2 (2 ^ n) = n by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := Nat.clog 2 (2 ^ n)
                                                 have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                 have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 let q8 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ))
                                                 have q13 := fun (q1 : Nat.lt n q2) => have q10 := (fun (q7 : Oom.Miss true q8) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q7) :);
                                                   have q11 := (Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q10) :); (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two n)) q11 :)
                                                 have q17 := fun (q15 : Oom.Miss false q8) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Oom.C.two n))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q15)
                                                 have q18 := Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q17)
                                                 have q19 := fun (q14 : Nat.lt q2 n) => And.left (Oom.Laws.L_ltRow _ _ q14) q18
                                                 exact Nat.le_antisymm (Nat.le_of_not_gt q13) (Nat.le_of_not_gt q19))] at h
  exact h.congr (by intro s; split <;> rfl)

lemma iteNat [Finite σ] (hp : Cost D p k) (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if p s then x s else y s) (k + (l + m) + 4 * max (span x) (span y)) :=
  iteN _ (fun s => by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       let q2 := max (span x) (span y)
                       have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                       let q4 := Oom.V (Nat.clog 2 (peak x + 1))
                       have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (x s)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                       let q7 := Oom.L (2 ^ q2)
                       have q8 := Oom.fuse_cancel _ _ _ _ _ _ q6 q7 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q10 := And.left (Oom.Laws.L_ltRow _ _ (@span_lt _ qi1 x s))
                       have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                       have q12 := Oom.fuse_right _ _ _ _ _ _ q11 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                       let q13 := Oom.L (2 ^ span x)
                       have q14 := Oom.fuse_left _ _ _ _ _ _ q12 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                       have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L (x s)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q17 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ span x))
                       have q18 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                       let q19 := Oom.V (span x)
                       have q20 := Oom.fuse_cancel _ _ _ _ _ _ q18 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q22 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))) (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl))
                       have q23 := Oom.fuse_pos _ _ _ _ _ _ q21 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q22
                       have q24 := Oom.fuse_left _ _ _ _ _ _ q12 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q13 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q27 := Oom.fuse_neg _ _ _ _ _ _ q26 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q23
                       have q28 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ)))) _ q17 q27
                       have q29 := Oom.fuse_cancel _ _ _ _ _ _ q18 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q31 := Oom.fuse_pos _ _ _ _ _ _ q30 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q28)
                       have q32 := Oom.fuse_neg _ _ _ _ _ _ q16 rfl rfl rfl true true q31
                       have q33 := Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (x s)) (Oom.dot (Int.ofNat 1) q13 Oom.dotZ)))) _ q10 q32
                       have q34 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L (x s)) (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q36 := Oom.fuse_pos _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q33)
                       have q37 := Oom.fuse_right _ _ _ _ _ _ q11 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                       let q38 := Oom.V q2
                       have q39 := Oom.fuse_left _ _ _ _ _ _ q37 q38 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q42 := And.left (Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ q2))
                       have q45 := fun (q43 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) q4 Oom.dotZ)))) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
                         (@Oom.Order.step _ _ q4 q19 _ _ rfl) q43)
                       have q46 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q49 := Oom.fuse_pos _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q45)
                       have q50 := Oom.fuse_left _ _ _ _ _ _ q37 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q38 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q53 := Oom.fuse_neg _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q49
                       have q54 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 0) q19 Oom.dotZ)))) _ q42 q53
                       have q55 := Oom.fuse_cancel _ _ _ _ _ _ q46 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q54)
                       have q58 := Oom.fuse_neg _ _ _ _ _ _ q41 rfl rfl rfl false false q57
                       have q59 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q38 Oom.dotZ)))) _ (@Oom.Laws.L_powTwo_lo q2 _ rfl) q58
                       have q60 := Oom.fuse_pos _ _ _ _ _ _ q9 rfl rfl rfl false _ q36 (Oom.FM.Forward.toHolds _ _ q59)
                       have q61 := fun (q1 : Nat.le (2 ^ q2) (x s)) => Oom.Laws.L_leRow _ _ q1 q60
                       exact Nat.lt_of_not_ge q61)) (fun s => by (set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1
                                                                  let q2 := max (span x) (span y)
                                                                  let q3 := 2 ^ q2
                                                                  let q5 := Oom.V (span y)
                                                                  let q6 := Oom.V (Nat.clog 2 (peak y + 1))
                                                                  let q7 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))
                                                                  let q9 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))
                                                                  have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                  have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                  have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q5 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q19 := fun (q4 : Oom.Miss false q7 → False) (q8 : Oom.Miss true q9 → False) => have q17 := (fun (q11 : Oom.Holds false q7) =>
                                                                    have q16 := (Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl true _ Oom.miss_zero q11 :); (q8 q16 :) :); (Oom.pivot _ _ (fun (q10 : Oom.Miss false q7) => q4 q10) q17 :)
                                                                  have q22 := fun (q20 : Oom.Miss false q7) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q6 q5 _ _ rfl) q20)
                                                                  let q24 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (y s)) (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))
                                                                  have q29 := Oom.fuse_left _ _ _ _ _ _ q12 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                  have q30 := Oom.fuse_right _ _ _ _ _ _ q29 q5 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                  have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L (y s)) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q36 := fun (q23 : Oom.Miss false q24 → False) (q25 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (y s)) (Oom.dot
                                                                    (Int.ofNat 1) q6 Oom.dotZ))) → False) (q26 : Oom.Miss true q9) => have q34 := (fun (q28 : Oom.Holds false q24) =>
                                                                    have q33 := (Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ q26 q28 :); (q25 q33 :) :); (Oom.pivot _ _ (fun (q27 : Oom.Miss false q24) => q23 q27) q34 :)
                                                                  let q38 := Oom.V q2
                                                                  let q39 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))
                                                                  have q44 := Oom.fuse_right _ _ _ _ _ _ q12 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                  have q45 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L (y s)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                  have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q51 := fun (q37 : Oom.Miss false q39 → False) (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.ofNat 1) (Oom.L
                                                                    (y s)) Oom.dotZ))) → False) (q41 : Oom.Miss false q24) => have q49 := (fun (q43 : Oom.Holds false q39) =>
                                                                    have q48 := (Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl false _ q41 q43 :); (q40 q48 :) :); (Oom.pivot _ _ (fun (q42 : Oom.Miss false q39) => q37 q42) q49 :)
                                                                  have q52 := And.right (Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ q2))
                                                                  let q54 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) (Oom.dot (Int.negSucc 0) q38 Oom.dotZ))
                                                                  have q59 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L (y s)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                  have q60 := Oom.fuse_right _ _ _ _ _ _ q59 q38 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                  have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L q3) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q66 := fun (q53 : Oom.Miss false q54 → False) (q55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                    (y s)) Oom.dotZ))) → False) (q56 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.ofNat 1) (Oom.L (y s)) Oom.dotZ)))) =>
                                                                    have q64 := (fun (q58 : Oom.Holds false q54) => have q63 := (Oom.fuse_pos _ _ _ _ _ _ q62 rfl rfl rfl false _ q56 q58 :); (q55 q63 :) :);
                                                                    (Oom.pivot _ _ (fun (q57 : Oom.Miss false q54) => q53 q57) q64 :)
                                                                  have q68 := And.left (Oom.Laws.L_ltRow _ _ (@span_lt _ qi1 y s))
                                                                  have q69 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                  have q70 := Oom.fuse_right _ _ _ _ _ _ q69 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                  let q71 := Oom.L (2 ^ span y)
                                                                  have q72 := Oom.fuse_left _ _ _ _ _ _ q70 q71 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                  have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (y s)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                  have q75 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ span y))
                                                                  have q76 := Oom.FM.Forward.toHolds _ q9 (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl))
                                                                  have q77 := Oom.fuse_cancel _ _ _ _ _ _ q12 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                  have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 q5 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q80 := Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q76
                                                                  have q81 := Oom.fuse_left _ _ _ _ _ _ q70 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                  have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q71 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q84 := Oom.fuse_neg _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q80
                                                                  have q85 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q71 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ)))) _ q75 q84
                                                                  have q86 := Oom.fuse_cancel _ _ _ _ _ _ q77 q71 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                  have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                  have q88 := Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q85)
                                                                  have q89 := Oom.fuse_neg _ _ _ _ _ _ q74 rfl rfl rfl true true q88
                                                                  have q90 := Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (y s)) (Oom.dot (Int.ofNat 1) q71 Oom.dotZ)))) _ q68 q89
                                                                  have q92 := fun (q1 : Nat.le q3 (y s)) => have q67 := (Oom.combine _ _ _ q66 (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q3)) (Oom.Laws.L_leRow _ _ q1) :);
                                                                    have q91 := (Oom.combine _ _ _ q36 (Oom.combine _ _ _ q51 q52 q67) q90 :); (Oom.combine _ _ _ q19 q22 q91 :)
                                                                  exact Nat.lt_of_not_ge q92)) hp hx hy

lemma diteNat [Finite σ]
    (a : (s : σ) → p s → ℕ) (b : (s : σ) → ¬p s → ℕ)
    (hp : Cost D p k)
    (ha : Cost (D.pull Subtype.val) (fun t : {s // p s} => a t.1 t.2) l)
    (hb : Cost (D.pull Subtype.val) (fun t : {s // ¬p s} => b t.1 t.2) m) :
    Cost D (fun s => dite (p s) (a s) (b s))
      (k + (l + m) + 4 * max (span (fun t : {s // p s} => a t.1 t.2))
        (span (fun t : {s // ¬p s} => b t.1 t.2))) := by
  let f := fun t : {s // p s} => a t.1 t.2
  let g := fun t : {s // ¬p s} => b t.1 t.2
  let n := max (span f) (span g)
  have hf : ∀ t, f t < 2 ^ n := fun t => by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1
                                             let q2 := 2 ^ n
                                             have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                             let q4 := Oom.V (Nat.clog 2 (peak f + 1))
                                             have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (f t)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                             have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q9 := Oom.Laws.L_ltRow _ _ (@span_lt _ (@Subtype.finite _ qi1 p) f t)
                                             have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                             have q11 := Oom.fuse_right _ _ _ _ _ _ q10 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             let q12 := Oom.L (2 ^ span f)
                                             have q13 := Oom.fuse_left _ _ _ _ _ _ q11 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                             have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (f t)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q16 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ span f))
                                             have q17 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             let q18 := Oom.V (span f)
                                             have q19 := Oom.fuse_cancel _ _ _ _ _ _ q17 q18 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q21 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q18 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))) (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl))
                                             have q22 := Oom.fuse_pos _ _ _ _ _ _ q20 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q21
                                             have q23 := Oom.fuse_left _ _ _ _ _ _ q11 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q12 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q26 := Oom.fuse_neg _ _ _ _ _ _ q25 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q22
                                             have q27 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q18 Oom.dotZ)))) _ q16 q26
                                             have q28 := Oom.fuse_cancel _ _ _ _ _ _ q17 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q30 := Oom.fuse_pos _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q27)
                                             have q31 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl true true q30
                                             have q32 := Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (f t)) (Oom.dot (Int.ofNat 1) q12 Oom.dotZ)))) _ (And.left q9) q31
                                             have q33 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L (f t)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q35 := Oom.fuse_pos _ _ _ _ _ _ q34 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q32)
                                             have q36 := Oom.fuse_right _ _ _ _ _ _ q10 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q37 := Oom.fuse_left _ _ _ _ _ _ q36 (Oom.V n) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                             have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             let q41 := Oom.V (max (span f) (span g))
                                             have q42 := Oom.eq_le _ _ (@Eq.refl ℕ (max (span f) (span g)))
                                             have q44 := fun (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V n) (Oom.dot (Int.negSucc 0) q41 Oom.dotZ)))) => Oom.Laws.V_le _ _ q42
                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q41 _ _ _ rfl) q40)
                                             have q45 := Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ (max (span f) (span g)))
                                             have q48 := fun (q46 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q18 (Oom.dot (Int.negSucc 0) q4 Oom.dotZ)))) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl)
                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q4 q18 _ _ rfl) q46)
                                             have q49 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q18 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q52 := Oom.fuse_pos _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q48)
                                             have q53 := Oom.fuse_left _ _ _ _ _ _ q36 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q41 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q56 := Oom.fuse_neg _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q52
                                             have q57 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q41 (Oom.dot (Int.negSucc 0) q18 Oom.dotZ)))) _ (And.left q45) q56
                                             have q58 := Oom.fuse_cancel _ _ _ _ _ _ q49 q41 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q60 := Oom.fuse_pos _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q57)
                                             have q61 := Oom.fuse_left _ _ _ _ _ _ q36 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 (Oom.V n) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q64 := Oom.fuse_neg _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q60
                                             have q65 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q44 q64)
                                             have q66 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.V n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q68 := Oom.fuse_pos _ _ _ _ _ _ q67 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q65
                                             have q69 := Oom.fuse_neg _ _ _ _ _ _ q39 rfl rfl rfl false false q68
                                             have q70 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) (Oom.V n) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                               (@Eq.refl ℕ q2)) q69
                                             have q71 := Oom.fuse_pos _ _ _ _ _ _ q8 rfl rfl rfl false _ q35 (Oom.FM.Forward.toHolds _ _ q70)
                                             have q72 := fun (q1 : Nat.le q2 (f t)) => Oom.Laws.L_leRow _ _ q1 q71
                                             exact Nat.lt_of_not_ge q72)
  have hg : ∀ t, g t < 2 ^ n := fun t => by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1
                                             let q2 := 2 ^ n
                                             let q4 := Oom.V (span g)
                                             let q5 := Oom.V (Nat.clog 2 (peak g + 1))
                                             let q6 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))
                                             let q8 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q4 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ))
                                             have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                             have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q18 := fun (q3 : Oom.Miss false q6 → False) (q7 : Oom.Miss true q8 → False) => have q16 := (fun (q10 : Oom.Holds false q6) =>
                                               have q15 := (Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ Oom.miss_zero q10 :); (q7 q15 :) :); (Oom.pivot _ _ (fun (q9 : Oom.Miss false q6) => q3 q9) q16 :)
                                             have q21 := fun (q19 : Oom.Miss false q6) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q5 q4 _ _ rfl) q19)
                                             let q23 := Oom.L (g t)
                                             let q24 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.negSucc 0) q4 Oom.dotZ))
                                             have q29 := Oom.fuse_left _ _ _ _ _ _ q11 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q30 := Oom.fuse_right _ _ _ _ _ _ q29 q4 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                             have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q23 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q36 := fun (q22 : Oom.Miss false q24 → False) (q25 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ))) → False)
                                               (q26 : Oom.Miss true q8) => have q34 := (fun (q28 : Oom.Holds false q24) => have q33 := (Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ q26 q28 :); (q25 q33 :) :);
                                               (Oom.pivot _ _ (fun (q27 : Oom.Miss false q24) => q22 q27) q34 :)
                                             let q38 := Oom.V (max (span f) (span g))
                                             let q39 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 0) q4 Oom.dotZ))
                                             have q44 := Oom.fuse_right _ _ _ _ _ _ q11 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q45 := Oom.fuse_left _ _ _ _ _ _ q44 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q51 := fun (q37 : Oom.Miss false q39 → False) (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.ofNat 1) q23 Oom.dotZ))) → False)
                                               (q41 : Oom.Miss false q24) => have q49 := (fun (q43 : Oom.Holds false q39) => have q48 := (Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl false _ q41 q43 :); (q40 q48 :) :);
                                               (Oom.pivot _ _ (fun (q42 : Oom.Miss false q39) => q37 q42) q49 :)
                                             have q52 := Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ (max (span f) (span g)))
                                             let q54 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V n) (Oom.dot (Int.negSucc 0) q38 Oom.dotZ))
                                             have q59 := Oom.fuse_left _ _ _ _ _ _ q11 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q60 := Oom.fuse_right _ _ _ _ _ _ q59 q38 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.V n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q66 := fun (q53 : Oom.Miss false q54 → False) (q55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V n) (Oom.dot (Int.ofNat 1) q23 Oom.dotZ))) → False)
                                               (q56 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.ofNat 1) q23 Oom.dotZ)))) => have q64 := (fun (q58 : Oom.Holds false q54) =>
                                               have q63 := (Oom.fuse_pos _ _ _ _ _ _ q62 rfl rfl rfl false _ q56 q58 :); (q55 q63 :) :); (Oom.pivot _ _ (fun (q57 : Oom.Miss false q54) => q53 q57) q64 :)
                                             have q68 := Oom.eq_le _ _ (@Eq.refl ℕ (max (span f) (span g)))
                                             have q70 := fun (q67 : Oom.Miss false q54) => Oom.Laws.V_le _ _ q68 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q38 _ _ _ rfl) q67)
                                             let q72 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) (Oom.V n) Oom.dotZ))
                                             have q77 := Oom.fuse_right _ _ _ _ _ _ q59 (Oom.V n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q83 := fun (q71 : Oom.Miss false q72 → False) (q73 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.ofNat 1) q23 Oom.dotZ))) → False)
                                               (q74 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V n) (Oom.dot (Int.ofNat 1) q23 Oom.dotZ)))) => have q81 := (fun (q76 : Oom.Holds false q72) =>
                                               have q80 := (Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q74 q76 :); (q73 q80 :) :);
                                               (Oom.pivot _ _ (fun (q75 : Oom.Miss false q72) => q71 q75) q81 :)
                                             have q86 := @span_lt _ (@Subtype.finite _ qi1 (fun s => ¬p s)) g t
                                             have q87 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                             have q88 := Oom.fuse_right _ _ _ _ _ _ q87 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             let q89 := Oom.L (2 ^ span g)
                                             have q90 := Oom.fuse_left _ _ _ _ _ _ q88 q89 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                             have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 q23 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q93 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ span g))
                                             have q94 := Oom.FM.Forward.toHolds _ q8 (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl))
                                             have q95 := Oom.fuse_cancel _ _ _ _ _ _ q11 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 q4 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q98 := Oom.fuse_pos _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q94
                                             have q99 := Oom.fuse_left _ _ _ _ _ _ q88 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q89 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q102 := Oom.fuse_neg _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q98
                                             have q103 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q89 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ)))) _ q93 q102
                                             have q104 := Oom.fuse_cancel _ _ _ _ _ _ q95 q89 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q106 := Oom.fuse_pos _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q103)
                                             have q107 := Oom.fuse_neg _ _ _ _ _ _ q92 rfl rfl rfl true true q106
                                             have q108 := Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 (Oom.dot (Int.ofNat 1) q89 Oom.dotZ)))) _ (And.left (Oom.Laws.L_ltRow _ _ q86)) q107
                                             have q110 := fun (q1 : Nat.le q2 (g t)) => have q84 := (Oom.combine _ _ _ q83 (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q2)) (Oom.Laws.L_leRow _ _ q1) :); have q85 := (Oom.combine _ _ _ q51
                                               (And.right q52) (Oom.combine _ _ _ q66 q70 q84) :); (Oom.combine _ _ _ q18 q21 (Oom.combine _ _ _ q36 q85 q108) :)
                                             exact Nat.lt_of_not_ge q110)
  have h := (ditePin
    (fun s e => (⟨a s e, hf ⟨s, e⟩⟩ : Fin (2 ^ n)))
    (fun s e => (⟨b s e, hg ⟨s, e⟩⟩ : Fin (2 ^ n))) hp
    (fin hf ha) (fin hg hb)).fin_val
  rw [width_fin, show Nat.clog 2 (2 ^ n) = n by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := Nat.clog 2 (2 ^ n)
                                                 have q3 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two n))
                                                 have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                 let q5 := Oom.L (max (span f) (span g))
                                                 have q6 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q7 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                 let q8 := Oom.L q2
                                                 have q9 := Oom.fuse_cancel _ _ _ _ _ _ q7 q8 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                 have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q15 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_leRow n _ (@Oom.eq_le n _ rfl)))
                                                 have q16 := Oom.fuse_neg _ _ _ _ _ _ q10 rfl rfl rfl false false q15
                                                 let q18 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ))
                                                 have q21 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q22 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                 have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q8 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q26 := Oom.eq_le _ _ (@Eq.refl ℕ (max (span f) (span g)))
                                                 have q28 := fun (q25 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) (Oom.dot (Int.negSucc 0) q5 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q26
                                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q5 _ _ _ rfl) q25)
                                                 have q29 := Oom.fuse_cancel _ _ _ _ _ _ q11 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q32 := Oom.fuse_pos _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q28)
                                                 have q33 := Oom.fuse_neg _ _ _ _ _ _ q24 rfl rfl rfl true true q32
                                                 have q35 := Oom.fuse_cancel _ _ _ _ _ _ q29 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                 have q39 := fun (q1 : Nat.lt n q2) => have q20 := (fun (q17 : Oom.Miss true q18) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q8 _ _ rfl) q17) :);
                                                   have q34 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q20 q33) :); have q37 := (Oom.fuse_pos _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                   (@Eq.refl Bool true) false _ Oom.miss_zero q34 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1)
                                                                                                         (Oom.L n) Oom.dotZ)))) _ q3 q16 q37 :)
                                                 have q43 := fun (q41 : Oom.Miss false q18) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Oom.C.two n))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q8 _ _ rfl) q41)
                                                 have q44 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                 have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                 have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                 have q47 := Oom.fuse_pos _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q43)
                                                 have q48 := fun (q40 : Nat.lt q2 n) => And.left (Oom.Laws.L_ltRow _ _ q40) q47
                                                 exact Nat.le_antisymm (Nat.le_of_not_gt q39) (Nat.le_of_not_gt q48))] at h
  exact h.congr (by intro s; split <;> rfl)

end

variable [Finite σ]

lemma leNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s ≤ y s) (k + l + (16 * max (span x) (span y) + 1)) := by
  apply hx.bind₂ hy
  refine Cost.congr (x := fun s => ¬ y s < x s) ?_ ?_
  · (suffices q0 : 0 + 0 + 16 * max (span fun s => y s) (span fun s => x s) + 1 ≤ 16 * max (span x) (span y) + 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @weaken _ _ _ ℕ _ instBusNat _ _ (@last σ ℕ instBusNat D x) y
        have q2 := @ltNat _ _ _ _ _ _ qi1 (@last σ ℕ instBusNat (Deck.add D x) y) q1
        exact le (map q2 Gates.notProp) q0)); (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := max (span x) (span y)
                                               let q3 := 16 * q2 + 1
                                               let q4 := max (span y) (span x)
                                               let q5 := 0 + 0 + 16 * q4
                                               let q6 := q5 + 1
                                               have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                               have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q17 := fun (q7 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ)) → False) (q8 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) → False) => have q10 := (fun (q9 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))) => q7 q9 :);
                                                 have q16 := (fun (q11 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))) => have q15 := (Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl false _
                                                 (Oom.miss_neg false (Int.negSucc 0) rfl) q11 :); (q8 q15 :) :); (Oom.pivot _ _ q10 q16 :)
                                               let q19 := Oom.V (span x)
                                               let q20 := Oom.V (Nat.clog 2 (peak x + 1))
                                               let q21 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q20 Oom.dotZ))
                                               let q23 := Oom.dot (Int.negSucc 15) q20 Oom.dotZ
                                               let q24 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 16) q19 q23)
                                               have q28 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 16) (Int.ofNat 1)
                                               have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q20 (Int.negSucc 15) (Int.ofNat 1) rfl
                                               have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q19 (Int.ofNat 16) (Int.negSucc 0) rfl
                                               have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q33 := Oom.fuse_left _ _ _ _ _ _ q28 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q20 (Int.negSucc 15) (Int.ofNat 1) rfl
                                               have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q19 (Int.ofNat 16) (Int.negSucc 0) rfl
                                               have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q41 := fun (q18 : Oom.Miss false q21 → False) (q22 : Oom.Miss false q24 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) → Oom.Miss false
                                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 16) q19 (Oom.dot (Int.negSucc 15) q20 (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)))) → False) (q25 : Oom.Miss false (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ))) => have q37 := (Oom.weaken false false (Int.negSucc 0) (Int.ofNat 0) (Oom.dot (Int.negSucc 0)
                                                 (Oom.V 1) Oom.dotZ) rfl q25 :); have q39 := (fun (q27 : Oom.Holds false q21) => have q32 := (Oom.fuse_pos _ _ _ _ _ _ q31 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q27 :);
                                                 have q38 := (Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl false _ q37 q27 :); (q22 q32 q25 q38 :) :); (Oom.pivot _ _ (fun (q26 : Oom.Miss false q21) => q18 q26) q39 :)
                                               let q43 := Oom.V (Nat.clog 2 (peak y + 1))
                                               let q44 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 16) q43 q23)
                                               let q46 := Oom.dot (Int.ofNat 16) q19 (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)
                                               have q52 := Oom.fuse_nil (Int.ofNat 16) (Int.ofNat 16) (Int.ofNat 16)
                                               have q53 := Oom.fuse_left _ _ _ _ _ _ q52 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q54 := Oom.fuse_right _ _ _ _ _ _ q53 q20 (Int.negSucc 15) (Int.negSucc 15) rfl
                                               have q55 := Oom.fuse_left _ _ _ _ _ _ q54 q19 (Int.ofNat 16) (Int.ofNat 16) rfl
                                               have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q43 (Int.negSucc 15) (Int.ofNat 16) rfl
                                               have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q61 := fun (q42 : Oom.Miss false q24 → Oom.Miss false q44 → False) (q45 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) → Oom.Miss false
                                                 (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 15) q43 q46)) → False) (q47 : Oom.Miss false q24) (q48 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                 (Oom.V 1) Oom.dotZ))) (q49 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 16) q19 (Oom.dot (Int.negSucc 15) q20 (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ))))) =>
                                                 have q59 := (fun (q51 : Oom.Holds false q44) => have q58 := (Oom.fuse_pos _ _ _ _ _ _ q57 rfl rfl rfl false _ q49 q51 :); (q45 q48 q58 :) :);
                                                 (Oom.pivot _ _ (fun (q50 : Oom.Miss false q44) => q42 q47 q50) q59 :)
                                               let q63 := Oom.V (span y)
                                               let q64 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 16) q63 q23)
                                               have q70 := Oom.fuse_nil (Int.ofNat 16) (Int.ofNat 1) (Int.ofNat 1)
                                               have q71 := Oom.fuse_right _ _ _ _ _ _ q70 q20 (Int.negSucc 15) (Int.negSucc 15) rfl
                                               have q72 := Oom.fuse_left _ _ _ _ _ _ q71 q43 (Int.ofNat 1) (Int.ofNat 16) rfl
                                               have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 q63 (Int.negSucc 0) (Int.ofNat 16) rfl
                                               have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q78 := fun (q62 : Oom.Miss false q64 → Oom.Miss false q24 → False) (q65 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q63 (Oom.dot
                                                 (Int.ofNat 1) q43 Oom.dotZ))) → False) (q66 : Oom.Miss false q24) (q67 : Oom.Miss false q44) => have q76 := (fun (q69 : Oom.Holds false q64) =>
                                                 have q75 := (Oom.fuse_pos _ _ _ _ _ _ q74 rfl rfl rfl false _ q67 q69 :); (q65 q75 :) :); (Oom.pivot _ _ (fun (q68 : Oom.Miss false q64) => q62 q68 q66) q76 :)
                                               let q80 := Oom.V q4
                                               let q81 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 16) q80 q23)
                                               have q87 := Oom.fuse_left _ _ _ _ _ _ q71 q63 (Int.ofNat 1) (Int.ofNat 16) rfl
                                               have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q80 (Int.negSucc 0) (Int.ofNat 16) rfl
                                               have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q91 := Oom.fuse_left _ _ _ _ _ _ q71 q19 (Int.ofNat 1) (Int.ofNat 16) rfl
                                               have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 q80 (Int.negSucc 0) (Int.ofNat 16) rfl
                                               have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q97 := fun (q79 : Oom.Miss false q81 → False) (q82 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.ofNat 1) q63 Oom.dotZ))) → Oom.Miss false
                                                 (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ))) → False) (q83 : Oom.Miss false q64) (q84 : Oom.Miss false q24) => have q95 := (fun
                                                 (q86 : Oom.Holds false q81) => have q90 := (Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q83 q86 :);
                                                 have q94 := (Oom.fuse_pos _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q84 q86 :); (q82 q90 q94 :) :);
                                                 (Oom.pivot _ _ (fun (q85 : Oom.Miss false q81) => q79 q85) q95 :)
                                               let q99 := Oom.V q6
                                               let q100 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q99 (Oom.dot (Int.ofNat 16) q80 Oom.dotZ))
                                               have q105 := Oom.fuse_left _ _ _ _ _ _ q12 q20 (Int.negSucc 15) (Int.negSucc 15) rfl
                                               have q106 := Oom.fuse_right _ _ _ _ _ _ q105 q80 (Int.ofNat 16) (Int.ofNat 16) rfl
                                               have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 q99 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q112 := fun (q98 : Oom.Miss false q100 → False) (q101 : Oom.Miss false (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) q99 q23)) → False) (q102 : Oom.Miss false q81) =>
                                                 have q110 := (fun (q104 : Oom.Holds false q100) => have q109 := (Oom.fuse_pos _ _ _ _ _ _ q108 rfl rfl rfl false _ q102 q104 :); (q101 q109 :) :);
                                                 (Oom.pivot _ _ (fun (q103 : Oom.Miss false q100) => q98 q103) q110 :)
                                               have q113 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                               have q114 := Oom.fuse_left _ _ _ _ _ _ q113 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q115 := Oom.fuse_right _ _ _ _ _ _ q114 q80 (Int.ofNat 16) (Int.negSucc 15) rfl
                                               let q116 := Oom.V q5
                                               have q117 := Oom.fuse_left _ _ _ _ _ _ q115 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q99 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q120 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q80 (Int.negSucc 15) (Int.ofNat 16) rfl
                                               have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 q116 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q124 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q126 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                                               have q127 := Oom.fuse_pos _ _ _ _ _ _ q125 rfl rfl rfl true _ Oom.miss_zero q126
                                               let q129 := Oom.V (16 * q4)
                                               have q131 := fun (q128 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q116 (Oom.dot (Int.ofNat 1) q129 (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0)) Oom.dotZ))))) =>
                                                 Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q116 _ _ _ (@Oom.Order.step _ _ _ q129 _ _ rfl) rfl) q128)
                                               have q132 := Oom.fuse_left _ _ _ _ _ _ q113 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q133 := Oom.fuse_right _ _ _ _ _ _ q132 q80 (Int.ofNat 16) (Int.negSucc 15) rfl
                                               have q134 := Oom.fuse_left _ _ _ _ _ _ q133 q129 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q135 := Oom.fuse_cancel _ _ _ _ _ _ q134 q116 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q137 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q80 (Int.negSucc 15) (Int.ofNat 16) rfl
                                               have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 q129 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q143 := fun (q141 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0)) (Oom.dot (Int.ofNat 2) (Oom.V 0) Oom.dotZ)))) => Oom.Laws.V_add_up _ _ _ rfl
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q141)
                                               have q144 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                               have q145 := Oom.fuse_left _ _ _ _ _ _ q144 (Oom.V 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                                               have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 (Oom.V (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q148 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q150 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 0)))
                                               have q151 := Oom.fuse_pos _ _ _ _ _ _ q149 rfl rfl rfl true _ Oom.miss_zero q150
                                               have q152 := Oom.fuse_neg _ _ _ _ _ _ q147 rfl rfl rfl false false q151
                                               have q153 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q143 q152)
                                               have q154 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q156 := Oom.fuse_pos _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q153
                                               have q157 := Oom.fuse_pos _ _ _ _ _ _ q140 rfl rfl rfl true _ q156 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_mul_l_up q4 _ _ rfl 16 rfl))
                                               have q158 := Oom.fuse_neg _ _ _ _ _ _ q136 rfl rfl rfl false false q157
                                               have q159 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q131 q158)
                                               have q160 := Oom.fuse_pos _ _ _ _ _ _ q123 rfl rfl rfl true _ q127 q159
                                               have q161 := Oom.fuse_neg _ _ _ _ _ _ q119 rfl rfl rfl false false q160
                                               have q162 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q99 (Oom.dot (Int.ofNat 1) q116 (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _
                                                 (Oom.Laws.V_add_up _ _ _ (@Eq.refl ℕ q6)) q161
                                               let q164 := Oom.V q3
                                               let q165 := Oom.dot (Int.negSucc 0) q164 Oom.dotZ
                                               have q168 := Oom.fuse_right _ _ _ _ _ _ q113 q20 (Int.negSucc 15) (Int.ofNat 16) rfl
                                               have q169 := Oom.fuse_left _ _ _ _ _ _ q168 q164 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q99 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q172 := Oom.fuse_left _ _ _ _ _ _ q113 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q173 := Oom.fuse_right _ _ _ _ _ _ q172 q20 (Int.negSucc 15) (Int.ofNat 16) rfl
                                               let q174 := Oom.V (16 * q2)
                                               have q175 := Oom.fuse_left _ _ _ _ _ _ q173 q174 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q164 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q178 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q179 := Oom.fuse_cancel _ _ _ _ _ _ q178 q20 (Int.ofNat 16) (Int.negSucc 15) rfl
                                               have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q174 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q182 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 16)
                                               have q183 := Oom.fuse_right _ _ _ _ _ _ q182 q20 (Int.negSucc 15) (Int.ofNat 1) rfl
                                               let q184 := Oom.V q2
                                               have q185 := Oom.fuse_left _ _ _ _ _ _ q183 q184 (Int.negSucc 15) (Int.negSucc 0) rfl
                                               have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 q174 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q188 := And.left (Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ q2))
                                               have q189 := Oom.fuse_right _ _ _ _ _ _ q113 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q190 := Oom.fuse_left _ _ _ _ _ _ q189 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q191 := Oom.fuse_cancel _ _ _ _ _ _ q190 q184 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q195 := fun (q193 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) q20 Oom.dotZ)))) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q20 q19 _ _ rfl) q193)
                                               have q196 := Oom.fuse_cancel _ _ _ _ _ _ q12 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q199 := Oom.fuse_pos _ _ _ _ _ _ q198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q195)
                                               have q200 := Oom.fuse_neg _ _ _ _ _ _ q192 rfl rfl rfl false false q199
                                               have q201 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q184 (Oom.dot (Int.negSucc 0) q19 Oom.dotZ)))) _ q188 q200
                                               have q202 := Oom.fuse_cancel _ _ _ _ _ _ q196 q184 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q204 := Oom.fuse_pos _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q201)
                                               have q205 := Oom.fuse_neg _ _ _ _ _ _ q187 rfl rfl rfl false false q204
                                               let q206 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q174 (Oom.dot (Int.negSucc 15) q184 Oom.dotZ))
                                               have q207 := Oom.FM.Forward.lift1 (Oom.Miss false q206) _ (@Oom.Laws.V_mul_l_lo q2 _ _ rfl 16 rfl) q205
                                               have q208 := Oom.fuse_pos _ _ _ _ _ _ q181 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q13 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1))))) (Oom.FM.Forward.toHolds _ _ q207)
                                               have q209 := Oom.fuse_neg _ _ _ _ _ _ q177 rfl rfl rfl false false q208
                                               let q210 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q164 (Oom.dot (Int.negSucc 0) q174 (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)))
                                               have q211 := Oom.FM.Forward.lift1 (Oom.Miss false q210) _ (@Oom.Laws.V_add_lo _ _ q3 rfl) q209
                                               have q212 := Oom.fuse_cancel _ _ _ _ _ _ q12 q20 (Int.ofNat 16) (Int.negSucc 15) rfl
                                               have q213 := Oom.fuse_cancel _ _ _ _ _ _ q212 q164 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q215 := Oom.fuse_pos _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q211)
                                               have q216 := Oom.fuse_neg _ _ _ _ _ _ q171 rfl rfl rfl false false q215
                                               let q221 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q63 (Oom.dot (Int.negSucc 0) q43 Oom.dotZ))
                                               have q227 := Oom.fuse_left _ _ _ _ _ _ q33 q19 (Int.ofNat 16) (Int.ofNat 16) rfl
                                               have q228 := Oom.fuse_right _ _ _ _ _ _ q227 q43 (Int.negSucc 0) (Int.negSucc 15) rfl
                                               have q229 := Oom.fuse_cancel _ _ _ _ _ _ q228 q63 (Int.negSucc 15) (Int.ofNat 1) rfl
                                               have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q234 := fun (q220 : Oom.Miss false q221 → False) (q222 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) → Oom.Miss false (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 15) q63 q46)) → False) (q223 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)))
                                                 (q224 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 15) q43 q46))) => have q232 := (fun (q226 : Oom.Holds false q221) =>
                                                 have q231 := (Oom.fuse_pos _ _ _ _ _ _ q230 rfl rfl rfl false _ q224 q226 :); (q222 q223 q231 :) :); (Oom.pivot _ _ (fun (q225 : Oom.Miss false q221) => q220 q225) q232 :)
                                               have q237 := fun (q235 : Oom.Miss false q221) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q43 q63 _ _ rfl) q235)
                                               let q239 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q184 (Oom.dot (Int.negSucc 0) q63 Oom.dotZ))
                                               let q241 := Oom.dot (Int.ofNat 16) q63 (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)
                                               have q246 := Oom.fuse_cancel _ _ _ _ _ _ q33 q63 (Int.ofNat 16) (Int.negSucc 0) rfl
                                               have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 q184 (Int.negSucc 15) (Int.ofNat 1) rfl
                                               have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q250 := Oom.fuse_right _ _ _ _ _ _ q227 q63 (Int.negSucc 0) (Int.negSucc 15) rfl
                                               have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 q184 (Int.negSucc 15) (Int.ofNat 1) rfl
                                               have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q256 := fun (q238 : Oom.Miss false q239 → False) (q240 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 15) q184 q241)) → Oom.Miss false (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 15) q184 q46)) → False) (q242 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)))
                                                 (q243 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 15) q63 q46))) => have q254 := (fun (q245 : Oom.Holds false q239) => have q249 := (Oom.fuse_pos _ _ _ _ _ _ q248
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q242 q245 :); have q253 := (Oom.fuse_pos _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) false _ q243 q245 :); (q240 q249 q253 :) :); (Oom.pivot _ _ (fun (q244 : Oom.Miss false q239) => q238 q244) q254 :)
                                               have q257 := And.right (Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ q2))
                                               have q264 := Oom.fuse_left _ _ _ _ _ _ q178 q63 (Int.ofNat 16) (Int.ofNat 16) rfl
                                               have q265 := Oom.fuse_right _ _ _ _ _ _ q264 q184 (Int.negSucc 15) (Int.negSucc 15) rfl
                                               have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 q174 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q269 := Oom.fuse_left _ _ _ _ _ _ q178 q19 (Int.ofNat 16) (Int.ofNat 16) rfl
                                               have q270 := Oom.fuse_right _ _ _ _ _ _ q269 q184 (Int.negSucc 15) (Int.negSucc 15) rfl
                                               have q271 := Oom.fuse_cancel _ _ _ _ _ _ q270 q174 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q276 := fun (q258 : Oom.Miss false q206 → False) (q259 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q174 q241)) → Oom.Miss false (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q174 q46)) → False) (q260 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 15) q184 q241))) (q261 : Oom.Miss false
                                                 (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 15) q184 q46))) => have q274 := (fun (q263 : Oom.Holds false q206) =>
                                                 have q268 := (Oom.fuse_pos _ _ _ _ _ _ q267 rfl rfl rfl false _ q260 q263 :); have q273 := (Oom.fuse_pos _ _ _ _ _ _ q272 rfl rfl rfl false _ q261 q263 :); (q259 q268 q273 :) :);
                                                 (Oom.pivot _ _ (fun (q262 : Oom.Miss false q206) => q258 q262) q274 :)
                                               have q283 := Oom.fuse_right _ _ _ _ _ _ q12 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q284 := Oom.fuse_left _ _ _ _ _ _ q283 q63 (Int.ofNat 16) (Int.ofNat 16) rfl
                                               have q285 := Oom.fuse_right _ _ _ _ _ _ q284 q174 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q286 := Oom.fuse_cancel _ _ _ _ _ _ q285 q164 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q289 := Oom.fuse_left _ _ _ _ _ _ q283 q19 (Int.ofNat 16) (Int.ofNat 16) rfl
                                               have q290 := Oom.fuse_right _ _ _ _ _ _ q289 q174 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 q164 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q296 := fun (q277 : Oom.Miss false q210 → False) (q278 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q164 (Oom.dot
                                                 (Int.ofNat 16) q63 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q164 (Oom.dot (Int.ofNat 16) q19 Oom.dotZ))) → False) (q279 : Oom.Miss false (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q174 q241))) (q280 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q174 q46))) => have q294 := (fun
                                                 (q282 : Oom.Holds false q210) => have q288 := (Oom.fuse_pos _ _ _ _ _ _ q287 rfl rfl rfl false _ q279 q282 :); have q293 := (Oom.fuse_pos _ _ _ _ _ _ q292 rfl rfl rfl false _ q280 q282 :);
                                                 (q278 q288 q293 :) :); (Oom.pivot _ _ (fun (q281 : Oom.Miss false q210) => q277 q281) q294 :)
                                               let q298 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 16) q80 q165)
                                               have q304 := Oom.fuse_left _ _ _ _ _ _ q70 q63 (Int.ofNat 1) (Int.ofNat 16) rfl
                                               have q305 := Oom.fuse_right _ _ _ _ _ _ q304 q164 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q80 (Int.negSucc 0) (Int.ofNat 16) rfl
                                               have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q309 := Oom.fuse_left _ _ _ _ _ _ q70 q19 (Int.ofNat 1) (Int.ofNat 16) rfl
                                               have q310 := Oom.fuse_right _ _ _ _ _ _ q309 q164 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 q80 (Int.negSucc 0) (Int.ofNat 16) rfl
                                               have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q316 := fun (q297 : Oom.Miss false q298 → False) (q299 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.ofNat 1) q63 Oom.dotZ))) → Oom.Miss false
                                                 (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ))) → False) (q300 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q164 (Oom.dot (Int.ofNat 16) q63 Oom.dotZ)))) (q301 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q164 (Oom.dot (Int.ofNat 16) q19 Oom.dotZ)))) =>
                                                 have q314 := (fun (q303 : Oom.Holds false q298) => have q308 := (Oom.fuse_pos _ _ _ _ _ _ q307 rfl rfl rfl false _ q300 q303 :);
                                                 have q313 := (Oom.fuse_pos _ _ _ _ _ _ q312 rfl rfl rfl false _ q301 q303 :); (q299 q308 q313 :) :); (Oom.pivot _ _ (fun (q302 : Oom.Miss false q298) => q297 q302) q314 :)
                                               have q322 := Oom.fuse_left _ _ _ _ _ _ q12 q164 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q323 := Oom.fuse_right _ _ _ _ _ _ q322 q80 (Int.ofNat 16) (Int.ofNat 16) rfl
                                               have q324 := Oom.fuse_cancel _ _ _ _ _ _ q323 q99 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q325 := Oom.fuse_both _ _ _ _ _ _ q324 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q329 := fun (q317 : Oom.Miss false q100 → False) (q318 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q99 q165)) → False) (q319 : Oom.Miss false q298) =>
                                                 have q327 := (fun (q321 : Oom.Holds false q100) => have q326 := (Oom.fuse_pos _ _ _ _ _ _ q325 rfl rfl rfl false _ q319 q321 :); (q318 q326 :) :);
                                                 (Oom.pivot _ _ (fun (q320 : Oom.Miss false q100) => q317 q320) q327 :)
                                               have q336 := fun (q1 : Nat.lt q3 q6) => have q167 := (fun (q163 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q99 q165))) => Oom.Laws.V_lt _ _ q1
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q164 q99 _ q165 rfl) q163) :); have q217 := (Oom.combine _ _ _ q112 q162 (Oom.FM.Forward.lift1 _ _ q167 q216) :);
                                                 have q218 := (Oom.combine _ _ _ q97 q217 (Oom.Laws.V_max_up _ _ _ (@Eq.refl ℕ q4)) :); have q219 := (Oom.combine _ _ _ q78 q218 (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl)) :);
                                                 have q330 := (Oom.combine _ _ _ q316 (Oom.combine _ _ _ q329 q162 q167) (Oom.Laws.V_max_up _ _ _ (@Eq.refl ℕ q4)) :); have q331 := (Oom.combine _ _ _ q296
                                                 (@Oom.Laws.V_add_lo _ _ q3 rfl) q330 :); have q332 := (Oom.combine _ _ _ q276 (@Oom.Laws.V_mul_l_lo q2 _ _ rfl 16 rfl) q331 :); have q333 := (Oom.combine _ _ _ q234 q237
                                                 (Oom.combine _ _ _ q256 q257 q332) :); have q334 := (Oom.combine _ _ _ q41 (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl)) (Oom.combine _ _ _ q61 q219 q333) :);
                                                 (Oom.combine _ _ _ q17 (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1))) q334 :)
                                               exact Nat.le_of_not_gt q336)
  · simp

lemma eqNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => x s = y s) (k + l + 64 * (1 + max (span x) (span y))) := by
  apply hx.bind₂ hy
  refine Cost.congr (x := fun s => x s ≤ y s ∧ y s ≤ x s) ?_ ?_
  · (suffices q0 : 0 + 0 + (16 * max (span fun s => x s) (span fun s => y s) + 1) + (0 + 0 + (16 * max (span fun s => y s) (span fun s => x s) + 1)) + 1 ≤ 64 * (1 + max (span x) (span y)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @weaken _ _ _ ℕ _ instBusNat _ _ (@last σ ℕ instBusNat D x) y
        have q2 := @leNat _ _ _ _ _ _ qi1 q1 (@last σ ℕ instBusNat (Deck.add D x) y)
        have q3 := @leNat _ _ _ _ _ _ qi1 (@last σ ℕ instBusNat (Deck.add D x) y) q1
        exact le (map (pair q2 q3) Gates.andProp) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := max (span x) (span y)
                                                         let q3 := 1 + q2
                                                         let q4 := 64 * q3
                                                         let q5 := 16 * q2 + 1
                                                         let q6 := 0 + 0 + q5
                                                         let q7 := max (span y) (span x)
                                                         let q8 := 16 * q7 + 1
                                                         let q9 := 0 + 0 + q8
                                                         let q10 := q6 + q9
                                                         let q11 := q10 + 1
                                                         have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 16) (Int.ofNat 31)
                                                         have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L 1) (Int.negSucc 15) (Int.ofNat 1) rfl
                                                         have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.negSucc 30) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                         have q22 := fun (q12 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q13 : Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU
                                                           (Oom.dot (Int.negSucc 15) (Oom.L 1) Oom.dotZ)) → False) => have q15 := (fun (q14 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) =>
                                                           q12 q14 :); have q21 := (fun (q16 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) =>
                                                           have q20 := (Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q16 :); (q13 q20 :) :); (Oom.pivot _ _ q15 q21 :)
                                                         have q23 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                                         let q25 := peak x + 1
                                                         let q26 := Oom.L q25
                                                         let q27 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))
                                                         have q32 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 16) (Int.ofNat 1)
                                                         have q33 := Oom.fuse_right _ _ _ _ _ _ q32 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 15) rfl
                                                         have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q26 (Int.negSucc 15) (Int.ofNat 1) rfl
                                                         have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.negSucc 30) (Int.ofNat 0) (Int.negSucc 30) rfl
                                                         have q39 := fun (q24 : Oom.Miss false q27 → False) (q28 : Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.negSucc 15) q26 Oom.dotZ)) → False) (q29 : Oom.Miss false
                                                           (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.negSucc 15) (Oom.L 1) Oom.dotZ))) => have q37 := (fun (q31 : Oom.Holds false q27) =>
                                                           have q36 := (Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl false _ q29 q31 :); (q28 q36 :) :); (Oom.pivot _ _ (fun (q30 : Oom.Miss false q27) => q24 q30) q37 :)
                                                         have q40 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q25))
                                                         let q42 := Oom.V (Nat.clog 2 q25)
                                                         let q43 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q42 (Oom.dot (Int.negSucc 0) q26 Oom.dotZ))
                                                         let q45 := Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.negSucc 15) q42 Oom.dotZ)
                                                         have q49 := Oom.fuse_right _ _ _ _ _ _ q32 q26 (Int.negSucc 0) (Int.negSucc 15) rfl
                                                         have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q42 (Int.negSucc 15) (Int.ofNat 1) rfl
                                                         have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.negSucc 30) (Int.ofNat 0) (Int.negSucc 30) (@Eq.refl ℤ (Int.negSucc 30))
                                                         have q55 := fun (q41 : Oom.Miss false q43 → False) (q44 : Oom.Miss false q45 → False) (q46 : Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot
                                                           (Int.negSucc 15) q26 Oom.dotZ))) => have q53 := (fun (q48 : Oom.Holds false q43) => have q52 := (Oom.fuse_pos _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                           (@Eq.refl Bool true) false _ q46 q48 :); (q44 q52 :) :); (Oom.pivot _ _ (fun (q47 : Oom.Miss false q43) => q41 q47) q53 :)
                                                         let q57 := Oom.V (span x)
                                                         let q58 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q57 (Oom.dot (Int.ofNat 1) q42 Oom.dotZ))
                                                         let q60 := Oom.dot (Int.negSucc 23) q42 Oom.dotZ
                                                         let q61 := Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.ofNat 8) q57 q60)
                                                         have q65 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8) (Int.ofNat 1)
                                                         have q66 := Oom.fuse_both _ _ _ _ _ _ q65 q42 (Int.negSucc 23) (Int.ofNat 1) (Int.negSucc 15) rfl
                                                         have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q57 (Int.ofNat 8) (Int.negSucc 0) rfl
                                                         have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.negSucc 30) (Int.ofNat 0) (Int.negSucc 30) (@Eq.refl ℤ (Int.negSucc 30))
                                                         have q70 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                                                         have q71 := Oom.fuse_both _ _ _ _ _ _ q70 q42 (Int.negSucc 17) (Int.ofNat 1) (Int.negSucc 15) rfl
                                                         have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 q57 (Int.ofNat 2) (Int.negSucc 0) rfl
                                                         have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.negSucc 30) (Int.ofNat 0) (Int.negSucc 30) (@Eq.refl ℤ (Int.negSucc 30))
                                                         have q77 := fun (q56 : Oom.Miss false q58 → False) (q59 : Oom.Miss false q61 → Oom.Miss false q45 → Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.ofNat 2) q57
                                                           (Oom.dot (Int.negSucc 17) q42 Oom.dotZ))) → False) (q62 : Oom.Miss false q45) => have q75 := (fun (q64 : Oom.Holds false q58) =>
                                                           have q69 := (Oom.fuse_pos _ _ _ _ _ _ q68 rfl rfl rfl false _ q62 q64 :); have q74 := (Oom.fuse_pos _ _ _ _ _ _ q73 rfl rfl rfl false _ q62 q64 :); (q59 q69 q62 q74 :) :);
                                                           (Oom.pivot _ _ (fun (q63 : Oom.Miss false q58) => q56 q63) q75 :)
                                                         let q79 := Oom.V (Nat.clog 2 (peak y + 1))
                                                         let q80 := Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.ofNat 8) q79 q60)
                                                         let q82 := Oom.dot (Int.ofNat 8) q57 Oom.dotZ
                                                         have q88 := Oom.fuse_nil (Int.ofNat 8) (Int.ofNat 16) (Int.ofNat 24)
                                                         have q89 := Oom.fuse_right _ _ _ _ _ _ q88 q42 (Int.negSucc 23) (Int.negSucc 15) rfl
                                                         have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 q79 (Int.negSucc 15) (Int.ofNat 8) rfl
                                                         have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.negSucc 30) (Int.negSucc 30) (Int.negSucc 30) (@Eq.refl ℤ (Int.negSucc 743))
                                                         have q93 := Oom.fuse_nil (Int.ofNat 8) (Int.ofNat 24) (Int.ofNat 32)
                                                         have q94 := Oom.fuse_right _ _ _ _ _ _ q93 q42 (Int.negSucc 23) (Int.negSucc 17) rfl
                                                         have q95 := Oom.fuse_left _ _ _ _ _ _ q94 q57 (Int.ofNat 8) (Int.ofNat 2) rfl
                                                         have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 q79 (Int.negSucc 23) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.negSucc 30) (Int.negSucc 30) (Int.negSucc 30) rfl
                                                         have q101 := fun (q78 : Oom.Miss false q61 → Oom.Miss false q80 → False) (q81 : Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot
                                                           (Int.negSucc 15) q79 Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.negSucc 23) q79 q82)) → False) (q83 : Oom.Miss false q61)
                                                           (q84 : Oom.Miss false q45) (q85 : Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.ofNat 2) q57 (Oom.dot (Int.negSucc 17) q42 Oom.dotZ)))) => have q99 := (fun
                                                           (q87 : Oom.Holds false q80) => have q92 := (Oom.fuse_pos _ _ _ _ _ _ q91 rfl rfl rfl false _ q84 q87 :); have q98 := (Oom.fuse_pos _ _ _ _ _ _ q97 rfl rfl rfl false _ q85 q87 :);
                                                           (q81 q92 q98 :) :); (Oom.pivot _ _ (fun (q86 : Oom.Miss false q80) => q78 q83 q86) q99 :)
                                                         let q103 := Oom.V (span y)
                                                         let q104 := Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.ofNat 8) q103 q60)
                                                         have q111 := Oom.fuse_nil (Int.ofNat 8) (Int.ofNat 1) (Int.ofNat 1)
                                                         have q112 := Oom.fuse_right _ _ _ _ _ _ q111 q42 (Int.negSucc 23) (Int.negSucc 23) rfl
                                                         have q113 := Oom.fuse_left _ _ _ _ _ _ q112 q79 (Int.ofNat 1) (Int.ofNat 8) rfl
                                                         have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q103 (Int.negSucc 0) (Int.ofNat 8) rfl
                                                         have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.negSucc 30) (Int.negSucc 30) rfl
                                                         have q118 := fun (q102 : Oom.Miss false q104 → Oom.Miss false q61 → False) (q105 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q103 (Oom.dot
                                                           (Int.ofNat 1) q79 Oom.dotZ))) → False) (q106 : Oom.Miss false q61) (q107 : Oom.Miss false q80) => have q109 := (fun (q108 : Oom.Miss false q104) => q102 q108 q106 :);
                                                           have q117 := (fun (q110 : Oom.Holds false q104) => have q116 := (Oom.fuse_pos _ _ _ _ _ _ q115 rfl rfl rfl false _ q107 q110 :); (q105 q116 :) :); (Oom.pivot _ _ q109 q117 :)
                                                         let q120 := Oom.V q2
                                                         let q121 := Oom.dot (Int.negSucc 0) q42 Oom.dotZ
                                                         let q122 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q120 q121)
                                                         have q128 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 24) (Int.ofNat 1)
                                                         have q129 := Oom.fuse_right _ _ _ _ _ _ q128 q42 (Int.negSucc 0) (Int.negSucc 23) rfl
                                                         have q130 := Oom.fuse_left _ _ _ _ _ _ q129 q103 (Int.ofNat 8) (Int.ofNat 8) rfl
                                                         have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q120 (Int.negSucc 23) (Int.ofNat 1) rfl
                                                         have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.negSucc 30) (Int.ofNat 0) (Int.negSucc 30) rfl
                                                         have q134 := Oom.fuse_left _ _ _ _ _ _ q129 q57 (Int.ofNat 8) (Int.ofNat 8) rfl
                                                         have q135 := Oom.fuse_cancel _ _ _ _ _ _ q134 q120 (Int.negSucc 23) (Int.ofNat 1) rfl
                                                         have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.negSucc 30) (Int.ofNat 0) (Int.negSucc 30) (@Eq.refl ℤ (Int.negSucc 30))
                                                         have q140 := fun (q119 : Oom.Miss false q122 → False) (q123 : Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.negSucc 23) q120 (Oom.dot
                                                           (Int.ofNat 8) q103 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.negSucc 23) q120 q82)) → False) (q124 : Oom.Miss false q104)
                                                           (q125 : Oom.Miss false q61) => have q138 := (fun (q127 : Oom.Holds false q122) => have q133 := (Oom.fuse_pos _ _ _ _ _ _ q132 rfl rfl rfl false _ q124 q127 :);
                                                           have q137 := (Oom.fuse_pos _ _ _ _ _ _ q136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q125 q127 :); (q123 q133 q137 :) :);
                                                           (Oom.pivot _ _ (fun (q126 : Oom.Miss false q122) => q119 q126) q138 :)
                                                         have q141 := And.left (Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ q2))
                                                         have q142 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                         have q143 := Oom.fuse_right _ _ _ _ _ _ q142 q42 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q144 := Oom.fuse_left _ _ _ _ _ _ q143 q57 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 q120 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q147 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                         have q148 := Oom.fuse_cancel _ _ _ _ _ _ q147 q42 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 q57 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q153 := fun (q151 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q57 q121))) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                           (@Oom.Order.step _ _ q42 q57 _ q121 rfl) q151)
                                                         have q154 := Oom.fuse_pos _ _ _ _ _ _ q150 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q153)
                                                         have q155 := Oom.fuse_neg _ _ _ _ _ _ q146 rfl rfl rfl false false q154
                                                         have q156 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q120 (Oom.dot (Int.negSucc 0) q57 Oom.dotZ)))) _ q141 q155
                                                         let q158 := Oom.V q7
                                                         let q159 := Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.ofNat 8) q158 (Oom.dot (Int.negSucc 23) q120 Oom.dotZ))
                                                         have q165 := Oom.fuse_left _ _ _ _ _ _ q111 q103 (Int.ofNat 1) (Int.ofNat 8) rfl
                                                         have q166 := Oom.fuse_right _ _ _ _ _ _ q165 q120 (Int.negSucc 23) (Int.negSucc 23) rfl
                                                         have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 q158 (Int.negSucc 0) (Int.ofNat 8) rfl
                                                         have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.negSucc 30) (Int.negSucc 30) (@Eq.refl ℤ (Int.negSucc 30))
                                                         have q170 := Oom.fuse_left _ _ _ _ _ _ q111 q57 (Int.ofNat 1) (Int.ofNat 8) rfl
                                                         have q171 := Oom.fuse_right _ _ _ _ _ _ q170 q120 (Int.negSucc 23) (Int.negSucc 23) rfl
                                                         have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 q158 (Int.negSucc 0) (Int.ofNat 8) rfl
                                                         have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.negSucc 30) (Int.negSucc 30) (@Eq.refl ℤ (Int.negSucc 30))
                                                         have q177 := fun (q157 : Oom.Miss false q159 → False) (q160 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q158 (Oom.dot
                                                           (Int.ofNat 1) q103 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q158 (Oom.dot (Int.ofNat 1) q57 Oom.dotZ))) → False) (q161 : Oom.Miss false
                                                           (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.negSucc 23) q120 (Oom.dot (Int.ofNat 8) q103 Oom.dotZ)))) (q162 : Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot
                                                           (Int.negSucc 23) q120 q82))) => have q175 := (fun (q164 : Oom.Holds false q159) => have q169 := (Oom.fuse_pos _ _ _ _ _ _ q168 rfl rfl rfl false _ q161 q164 :);
                                                           have q174 := (Oom.fuse_pos _ _ _ _ _ _ q173 rfl rfl rfl false _ q162 q164 :); (q160 q169 q174 :) :); (Oom.pivot _ _ (fun (q163 : Oom.Miss false q159) => q157 q163) q175 :)
                                                         let q179 := Oom.V q11
                                                         let q180 := Oom.dot (Int.ofNat 16) q120 Oom.dotZ
                                                         let q181 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q179 (Oom.dot (Int.ofNat 16) q158 q180))
                                                         have q186 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                                         have q187 := Oom.fuse_both _ _ _ _ _ _ q186 q120 (Int.negSucc 63) (Int.ofNat 16) (Int.negSucc 23) rfl
                                                         have q188 := Oom.fuse_right _ _ _ _ _ _ q187 q158 (Int.ofNat 16) (Int.ofNat 8) rfl
                                                         have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 q179 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.negSucc 64) (Int.ofNat 3) (Int.negSucc 30) rfl
                                                         have q194 := fun (q178 : Oom.Miss false q181 → False) (q182 : Oom.Miss false (Oom.dot (Int.negSucc 64) Oom.dotU (Oom.dot (Int.ofNat 1) q179 (Oom.dot
                                                           (Int.negSucc 63) q120 Oom.dotZ))) → False) (q183 : Oom.Miss false q159) => have q192 := (fun (q185 : Oom.Holds false q181) =>
                                                           have q191 := (Oom.fuse_pos _ _ _ _ _ _ q190 rfl rfl rfl false _ q183 q185 :); (q182 q191 :) :); (Oom.pivot _ _ (fun (q184 : Oom.Miss false q181) => q178 q184) q192 :)
                                                         have q195 := Oom.fuse_left _ _ _ _ _ _ q142 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q196 := Oom.fuse_right _ _ _ _ _ _ q195 q120 (Int.ofNat 16) (Int.negSucc 15) rfl
                                                         have q197 := Oom.fuse_right _ _ _ _ _ _ q196 q158 (Int.ofNat 16) (Int.negSucc 15) rfl
                                                         let q198 := Oom.V q10
                                                         have q199 := Oom.fuse_left _ _ _ _ _ _ q197 q198 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                         have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) rfl
                                                         have q202 := Oom.fuse_left _ _ _ _ _ _ q147 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q120 (Int.negSucc 15) (Int.ofNat 16) rfl
                                                         have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q158 (Int.negSucc 15) (Int.ofNat 16) rfl
                                                         have q205 := Oom.fuse_cancel _ _ _ _ _ _ q204 q198 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q206 := Oom.fuse_both _ _ _ _ _ _ q205 Oom.dotU (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
                                                         have q207 := Oom.fuse_cancel _ _ _ _ _ _ q147 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                         have q209 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                                                         have q210 := Oom.fuse_pos _ _ _ _ _ _ q208 rfl rfl rfl true _ Oom.miss_zero q209
                                                         let q212 := Oom.V q9
                                                         let q213 := Oom.V q6
                                                         have q215 := fun (q211 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q198 (Oom.dot (Int.ofNat 1) q212 (Oom.dot (Int.ofNat 1) q213 Oom.dotZ))))) =>
                                                           Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q198 _ _ _ (@Oom.Order.step _ _ q213 q212 _ _ rfl) rfl) q211)
                                                         have q216 := Oom.fuse_right _ _ _ _ _ _ q142 q120 (Int.ofNat 16) (Int.negSucc 15) rfl
                                                         have q217 := Oom.fuse_left _ _ _ _ _ _ q216 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q218 := Oom.fuse_right _ _ _ _ _ _ q217 q158 (Int.ofNat 16) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
                                                         have q219 := Oom.fuse_left _ _ _ _ _ _ q218 q212 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                         have q220 := Oom.fuse_cancel _ _ _ _ _ _ q219 q198 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) rfl
                                                         have q222 := Oom.fuse_left _ _ _ _ _ _ q147 q120 (Int.negSucc 15) (Int.negSucc 15) rfl
                                                         have q223 := Oom.fuse_left _ _ _ _ _ _ q222 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 q158 (Int.negSucc 15) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q225 := Oom.fuse_cancel _ _ _ _ _ _ q224 q212 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         let q228 := Oom.V q5
                                                         have q230 := fun (q227 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q213 (Oom.dot (Int.ofNat 1) q228 (Oom.dot (Int.ofNat 1) (Oom.V
                                                           (0 + 0)) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q213 _ _ _ (@Oom.Order.step _ _ _ q228 _ _ rfl) rfl) q227)
                                                         have q231 := Oom.fuse_left _ _ _ _ _ _ q216 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q232 := Oom.fuse_left _ _ _ _ _ _ q231 q228 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                         have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 q213 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                         have q235 := Oom.fuse_cancel _ _ _ _ _ _ q147 q120 (Int.negSucc 15) (Int.ofNat 16) rfl
                                                         have q236 := Oom.fuse_left _ _ _ _ _ _ q235 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q237 := Oom.fuse_cancel _ _ _ _ _ _ q236 q228 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q241 := fun (q239 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0)) (Oom.dot (Int.ofNat 2) (Oom.V 0) Oom.dotZ)))) =>
                                                           Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q239)
                                                         have q242 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                         have q243 := Oom.fuse_left _ _ _ _ _ _ q242 (Oom.V 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                                                         have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 (Oom.V (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q246 := Oom.fuse_cancel _ _ _ _ _ _ q147 (Oom.V 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q248 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 0)))
                                                         have q249 := Oom.fuse_pos _ _ _ _ _ _ q247 rfl rfl rfl true _ Oom.miss_zero q248
                                                         have q250 := Oom.fuse_neg _ _ _ _ _ _ q245 rfl rfl rfl false false q249
                                                         have q251 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q241 q250)
                                                         have q252 := Oom.fuse_cancel _ _ _ _ _ _ q147 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                         have q254 := Oom.fuse_pos _ _ _ _ _ _ q253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q251
                                                         let q255 := Oom.V (16 * q2)
                                                         have q256 := Oom.fuse_left _ _ _ _ _ _ q196 q255 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 q228 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                         have q259 := Oom.fuse_cancel _ _ _ _ _ _ q203 q255 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                         have q261 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q255 q180)) (@Oom.Laws.V_mul_l_up q2 _ _ rfl 16 rfl)
                                                         have q262 := Oom.fuse_pos _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q210 q261
                                                         have q263 := Oom.fuse_neg _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q262
                                                         have q264 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q228 (Oom.dot (Int.ofNat 1) q255 (Oom.dot (Int.ofNat 1)
                                                           (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ q5 rfl) q263
                                                         have q265 := Oom.fuse_pos _ _ _ _ _ _ q238 rfl rfl rfl true _ q254 (Oom.FM.Forward.toHolds _ _ q264)
                                                         have q266 := Oom.fuse_neg _ _ _ _ _ _ q234 rfl rfl rfl false false q265
                                                         have q267 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q230 q266)
                                                         have q268 := Oom.fuse_cancel _ _ _ _ _ _ q235 q213 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q270 := Oom.fuse_pos _ _ _ _ _ _ q269 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q267
                                                         let q272 := Oom.V q8
                                                         have q274 := fun (q271 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q212 (Oom.dot (Int.ofNat 1) q272 (Oom.dot (Int.ofNat 1) (Oom.V
                                                           (0 + 0)) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q212 _ _ _ (@Oom.Order.step _ _ _ q272 _ _ rfl) rfl) q271)
                                                         have q275 := Oom.fuse_left _ _ _ _ _ _ q142 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q276 := Oom.fuse_right _ _ _ _ _ _ q275 q158 (Int.ofNat 16) (Int.negSucc 15) rfl
                                                         have q277 := Oom.fuse_left _ _ _ _ _ _ q276 q272 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                         have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 q212 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q280 := Oom.fuse_left _ _ _ _ _ _ q147 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 q158 (Int.negSucc 15) (Int.ofNat 16) rfl
                                                         have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 q272 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q284 := Oom.fuse_right _ _ _ _ _ _ q195 q158 (Int.ofNat 16) (Int.negSucc 15) rfl
                                                         let q285 := Oom.V (16 * q7)
                                                         have q286 := Oom.fuse_left _ _ _ _ _ _ q284 q285 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q287 := Oom.fuse_cancel _ _ _ _ _ _ q286 q272 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                         have q289 := Oom.fuse_cancel _ _ _ _ _ _ q202 q158 (Int.negSucc 15) (Int.ofNat 16) rfl
                                                         have q290 := Oom.fuse_cancel _ _ _ _ _ _ q289 q285 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                         have q292 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q285 (Oom.dot (Int.ofNat 16) q158 Oom.dotZ))) (@Oom.Laws.V_mul_l_up q7 _ _ rfl 16 rfl)
                                                         have q293 := Oom.fuse_pos _ _ _ _ _ _ q291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q210 q292
                                                         have q294 := Oom.fuse_neg _ _ _ _ _ _ q288 rfl rfl rfl false false q293
                                                         have q295 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q272 (Oom.dot (Int.ofNat 1) q285 (Oom.dot (Int.ofNat 1)
                                                           (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ q8 rfl) q294
                                                         have q296 := Oom.fuse_pos _ _ _ _ _ _ q283 rfl rfl rfl true _ q254 (Oom.FM.Forward.toHolds _ _ q295)
                                                         have q297 := Oom.fuse_neg _ _ _ _ _ _ q279 rfl rfl rfl false false q296
                                                         have q298 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q274 q297)
                                                         have q299 := Oom.fuse_pos _ _ _ _ _ _ q226 rfl rfl rfl true _ q270 q298
                                                         have q300 := Oom.fuse_neg _ _ _ _ _ _ q221 rfl rfl rfl false false q299
                                                         have q301 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q215 q300)
                                                         have q302 := Oom.fuse_pos _ _ _ _ _ _ q206 rfl rfl rfl true _ q210 q301
                                                         have q303 := Oom.fuse_neg _ _ _ _ _ _ q201 rfl rfl rfl false false q302
                                                         have q304 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q179 (Oom.dot (Int.ofNat 1) q198 (Oom.dot (Int.ofNat 1)
                                                           (Oom.V 1) Oom.dotZ))))) _ (Oom.Laws.V_add_up _ _ _ (@Eq.refl ℕ q11)) q303
                                                         let q306 := Oom.V q4
                                                         have q309 := Oom.fuse_right _ _ _ _ _ _ q142 q120 (Int.negSucc 63) (Int.ofNat 64) rfl
                                                         have q310 := Oom.fuse_left _ _ _ _ _ _ q309 q306 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 q179 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.negSucc 0) (Int.negSucc 64) (Int.ofNat 64) (@Eq.refl ℤ (Int.ofNat 64))
                                                         have q313 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ q4) _ (@Eq.refl ℕ 64)
                                                         have q314 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 64)
                                                         have q315 := Oom.fuse_right _ _ _ _ _ _ q314 q120 (Int.negSucc 63) (Int.ofNat 1) rfl
                                                         let q316 := Oom.V q3
                                                         have q317 := Oom.fuse_left _ _ _ _ _ _ q315 q316 (Int.negSucc 63) (Int.negSucc 0) rfl
                                                         have q318 := Oom.fuse_cancel _ _ _ _ _ _ q317 q306 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q319 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.ofNat 0) (Int.negSucc 63) (Int.ofNat 1) rfl
                                                         have q322 := fun (q320 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q316 (Oom.dot (Int.negSucc 0) q120 (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ))))) =>
                                                           Oom.Laws.V_add_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q316 _ _ _ (@Oom.Order.step _ _ _ q120 _ _ rfl) rfl) q320)
                                                         have q323 := Oom.fuse_left _ _ _ _ _ _ q142 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q324 := Oom.fuse_cancel _ _ _ _ _ _ q323 q120 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                         have q325 := Oom.fuse_cancel _ _ _ _ _ _ q324 q316 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                         have q326 := Oom.fuse_both _ _ _ _ _ _ q325 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                         have q327 := Oom.fuse_cancel _ _ _ _ _ _ q147 (Oom.V 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                         have q329 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                                                         have q330 := Oom.fuse_pos _ _ _ _ _ _ q328 rfl rfl rfl true _ Oom.miss_zero q329
                                                         have q331 := Oom.fuse_neg _ _ _ _ _ _ q326 rfl rfl rfl false false q330
                                                         have q332 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q322 q331)
                                                         have q333 := Oom.fuse_cancel _ _ _ _ _ _ q147 q120 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                         have q334 := Oom.fuse_cancel _ _ _ _ _ _ q333 q316 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q336 := Oom.fuse_pos _ _ _ _ _ _ q335 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q332
                                                         have q337 := Oom.fuse_neg _ _ _ _ _ _ q319 rfl rfl rfl false false q336
                                                         have q338 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q306 (Oom.dot (Int.negSucc 63) q316 Oom.dotZ)))) _ q313 q337
                                                         have q339 := Oom.fuse_cancel _ _ _ _ _ _ q147 q120 (Int.ofNat 64) (Int.negSucc 63) rfl
                                                         have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q306 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                         have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 64) (Int.negSucc 63) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                         have q342 := Oom.fuse_pos _ _ _ _ _ _ q341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q338)
                                                         have q343 := Oom.fuse_neg _ _ _ _ _ _ q312 rfl rfl rfl false false q342
                                                         let q348 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q103 (Oom.dot (Int.negSucc 0) q79 Oom.dotZ))
                                                         have q354 := Oom.fuse_right _ _ _ _ _ _ q32 q79 (Int.negSucc 0) (Int.negSucc 15) rfl
                                                         have q355 := Oom.fuse_cancel _ _ _ _ _ _ q354 q103 (Int.negSucc 15) (Int.ofNat 1) rfl
                                                         have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.negSucc 30) (Int.ofNat 0) (Int.negSucc 30) (@Eq.refl ℤ (Int.negSucc 30))
                                                         have q358 := Oom.fuse_left _ _ _ _ _ _ q128 q57 (Int.ofNat 8) (Int.ofNat 8) rfl
                                                         have q359 := Oom.fuse_right _ _ _ _ _ _ q358 q79 (Int.negSucc 0) (Int.negSucc 23) rfl
                                                         have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 q103 (Int.negSucc 23) (Int.ofNat 1) rfl
                                                         have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.negSucc 30) (Int.ofNat 0) (Int.negSucc 30) (@Eq.refl ℤ (Int.negSucc 30))
                                                         have q365 := fun (q347 : Oom.Miss false q348 → False) (q349 : Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.negSucc 15) q103 Oom.dotZ)) → Oom.Miss false (Oom.dot
                                                           (Int.negSucc 30) Oom.dotU (Oom.dot (Int.negSucc 23) q103 q82)) → False) (q350 : Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.negSucc 15) q79 Oom.dotZ)))
                                                           (q351 : Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.negSucc 23) q79 q82))) => have q363 := (fun (q353 : Oom.Holds false q348) =>
                                                           have q357 := (Oom.fuse_pos _ _ _ _ _ _ q356 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q350 q353 :);
                                                           have q362 := (Oom.fuse_pos _ _ _ _ _ _ q361 rfl rfl rfl false _ q351 q353 :); (q349 q357 q362 :) :); (Oom.pivot _ _ (fun (q352 : Oom.Miss false q348) => q347 q352) q363 :)
                                                         have q368 := fun (q366 : Oom.Miss false q348) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q79 q103 _ _ rfl) q366)
                                                         let q370 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q120 (Oom.dot (Int.negSucc 0) q103 Oom.dotZ))
                                                         have q376 := Oom.fuse_both _ _ _ _ _ _ q128 q103 (Int.ofNat 8) (Int.negSucc 0) (Int.negSucc 15) rfl
                                                         have q377 := Oom.fuse_cancel _ _ _ _ _ _ q376 q120 (Int.negSucc 23) (Int.ofNat 1) rfl
                                                         have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.negSucc 30) (Int.ofNat 0) (Int.negSucc 30) rfl
                                                         have q380 := Oom.fuse_right _ _ _ _ _ _ q358 q103 (Int.negSucc 0) (Int.negSucc 23) rfl
                                                         have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 q120 (Int.negSucc 23) (Int.ofNat 1) rfl
                                                         have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.negSucc 30) (Int.ofNat 0) (Int.negSucc 30) (@Eq.refl ℤ (Int.negSucc 30))
                                                         have q386 := fun (q369 : Oom.Miss false q370 → False) (q371 : Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.negSucc 23) q120 (Oom.dot
                                                           (Int.ofNat 8) q103 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.negSucc 23) q120 q82)) → False) (q372 : Oom.Miss false (Oom.dot
                                                           (Int.negSucc 30) Oom.dotU (Oom.dot (Int.negSucc 15) q103 Oom.dotZ))) (q373 : Oom.Miss false (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.negSucc 23) q103 q82))) =>
                                                           have q384 := (fun (q375 : Oom.Holds false q370) => have q379 := (Oom.fuse_pos _ _ _ _ _ _ q378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q372 q375 :);
                                                           have q383 := (Oom.fuse_pos _ _ _ _ _ _ q382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q373 q375 :); (q371 q379 q383 :) :);
                                                           (Oom.pivot _ _ (fun (q374 : Oom.Miss false q370) => q369 q374) q384 :)
                                                         have q387 := And.right (Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ q2))
                                                         have q392 := fun (q1 : Nat.lt q4 q11) => have q308 := (fun (q305 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q179 (Oom.dot
                                                           (Int.negSucc 0) q306 Oom.dotZ)))) => Oom.Laws.V_lt _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q306 q179 _ _ rfl) q305) :); have q344 := (Oom.combine _ _ _ q194 q304
                                                           (Oom.FM.Forward.lift1 _ _ q308 q343) :); have q345 := (Oom.combine _ _ _ q177 q344 (Oom.Laws.V_max_up _ _ _ (@Eq.refl ℕ q7)) :); have q346 := (Oom.combine _ _ _ q118
                                                           (Oom.combine _ _ _ q140 q156 q345) (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl)) :); have q388 := (Oom.combine _ _ _ q365 q368 (Oom.combine _ _ _ q386 q387 q345) :);
                                                           have q389 := (Oom.combine _ _ _ q77 (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl)) (Oom.combine _ _ _ q101 q346 q388) :); have q390 := (Oom.combine _ _ _ q55
                                                           (@Oom.Laws.V_clog_lo q25 _ rfl) q389 :); (Oom.combine _ _ _ q22 q23 (Oom.combine _ _ _ q39 q40 q390) :)
                                                         exact Nat.le_of_not_gt q392)
  · intro; simp only [le_antisymm_iff]

lemma minNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => min (x s) (y s)) (k + l + 32 * max (span x) (span y)) := by
  apply hx.bind₂ hy
  refine Cost.congr (x := fun s => if x s < y s then x s else y s) ?_ ?_
  · (suffices q0 : 0 + 0 + 16 * max (span fun s => x s) (span fun s => y s) + (0 + 0) + 4 * max (span fun s => x s) (span fun s => y s) ≤ 32 * max (span x) (span y) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @weaken _ _ _ ℕ _ instBusNat _ _ (@last σ ℕ instBusNat D x) y
        have q2 := @ltNat _ _ _ _ _ _ qi1 q1 (@last σ ℕ instBusNat (Deck.add D x) y)
        have q3 := @iteNat _ _ _ _ _ _ _ _ _ qi1 q2 q1 (@last σ ℕ instBusNat (Deck.add D x) y)
        exact le q3 q0)); (set_option backward.isDefEq.respectTransparency false in
                           let q2 := max (span x) (span y)
                           let q3 := 0 + 0 + 16 * q2
                           let q4 := q3 + (0 + 0)
                           let q5 := q4 + 4 * q2
                           let q7 := Oom.L (Nat.clog 2 (peak x + 1))
                           let q8 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 Oom.dotZ)
                           let q10 := Oom.dot (Int.negSucc 0) q7 Oom.dotZ
                           have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                           have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q19 := fun (q6 : Oom.Miss false q8 → False) (q9 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q10) → False) => have q17 := (fun (q12 : Oom.Holds false q8) => have q16 := (Oom.fuse_pos _ _ _ _ _ _ q15
                             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q12 :); (q9 q16 :) :); (Oom.pivot _ _ (fun (q11 : Oom.Miss false q8) => q6 q11) q17 :)
                           let q21 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (span x)) Oom.dotZ)
                           have q26 := Oom.fuse_left _ _ _ _ _ _ q13 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L (span x)) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q32 := fun (q20 : Oom.Miss false q21 → False) (q22 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (span x)) (Oom.dot (Int.ofNat 1) q7 Oom.dotZ))) → False)
                             (q23 : Oom.Miss false q8) => have q30 := (fun (q25 : Oom.Holds false q21) => have q29 := (Oom.fuse_pos _ _ _ _ _ _ q28 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q23 q25 :);
                             (q22 q29 :) :); (Oom.pivot _ _ (fun (q24 : Oom.Miss false q21) => q20 q24) q30 :)
                           let q34 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (peak y + 1))) Oom.dotZ)
                           let q36 := Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (peak y + 1))) Oom.dotZ
                           have q43 := fun (q33 : Oom.Miss false q21 → Oom.Miss false q34 → False) (q35 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q36) → False) (q37 : Oom.Miss false q21) => have q41 := (fun
                             (q39 : Oom.Holds false q34) => q35 (@Oom.fuse_pos _ _ _ _ q34 _ (@Oom.fuse_both _ _ _ q36 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q13 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q39) :); (Oom.pivot _ _ (fun (q38 : Oom.Miss false q34) => q33 q37 q38) q41 :)
                           let q45 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (span y)) Oom.dotZ)
                           have q51 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L (Nat.clog 2 (peak y + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L (span y)) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q57 := fun (q44 : Oom.Miss false q21 → Oom.Miss false q45 → False) (q46 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (span y)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2
                             (peak y + 1))) Oom.dotZ))) → False) (q47 : Oom.Miss false q21) (q48 : Oom.Miss false q34) => have q55 := (fun (q50 : Oom.Holds false q45) => have q54 := (Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true)
                             (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q48 q50 :); (q46 q54 :) :); (Oom.pivot _ _ (fun (q49 : Oom.Miss false q45) => q44 q47 q49) q55 :)
                           let q59 := Oom.L q2
                           let q60 := Oom.dot (Int.ofNat 1) q59 Oom.dotZ
                           let q61 := Oom.dot (Int.ofNat 0) Oom.dotU q60
                           have q67 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L (span x)) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q71 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L (span y)) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q77 := fun (q58 : Oom.Miss false q61 → False) (q62 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q59 (Oom.dot (Int.ofNat 1) (Oom.L (span x)) Oom.dotZ))) → Oom.Miss false (Oom.dot
                             (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q59 (Oom.dot (Int.ofNat 1) (Oom.L (span y)) Oom.dotZ))) → False) (q63 : Oom.Miss false q21) (q64 : Oom.Miss false q45) => have q75 := (fun
                             (q66 : Oom.Holds false q61) => have q70 := (Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q63 q66 :); have q74 := (Oom.fuse_pos _ _ _ _ _ _ q73
                             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q64 q66 :); (q62 q70 q74 :) :); (Oom.pivot _ _ (fun (q65 : Oom.Miss false q61) => q58 q65) q75 :)
                           have q86 := fun (q78 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ)) → False) (q79 : Oom.Miss false q61 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                             (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)) → False) (q80 : Oom.Miss false q61) => have q82 := (fun (q81 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                             (0 + 0)) Oom.dotZ))) => q78 q81 :); have q85 := (fun (q83 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) => q79 q80 (@Oom.fuse_pos _ _ _ _ _ _
                             (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q13 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false
                             (Int.negSucc 0) rfl) q83) :); (Oom.pivot _ _ q82 q85 :)
                           have q87 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                           have q88 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                           have q89 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q92 := Oom.fuse_neg _ _ _ _ _ _ q91 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q13 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                             (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl)))
                           have q93 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q95 := Oom.fuse_pos _ _ _ _ _ _ q94 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                           have q96 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q95
                           have q97 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q87) q92 q96
                           let q99 := Oom.L (16 * q2)
                           let q100 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q99 Oom.dotZ)
                           let q102 := Oom.dot (Int.ofNat 1) q99 Oom.dotZ
                           have q110 := fun (q98 : Oom.Miss false q100 → Oom.Miss false q61 → False) (q101 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q102) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                             (0 + 0)) Oom.dotZ)) → Oom.Miss false q61 → False) (q103 : Oom.Miss false q61) (q104 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))) => have q106 := (fun
                             (q105 : Oom.Miss false q100) => q98 q105 q103 :); have q109 := (fun (q107 : Oom.Holds false q100) => q101 (@Oom.fuse_pos _ _ _ _ q100 _ (@Oom.fuse_both _ _ _ q102 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q13 q99 _ _
                             (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q107) q104 q103 :); (Oom.pivot _ _ q106 q109 :)
                           have q111 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (16 * q2))
                           let q113 := Oom.L q3
                           let q114 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q113 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))
                           let q116 := Oom.dot (Int.ofNat 1) q113 Oom.dotZ
                           have q123 := Oom.fuse_right _ _ _ _ _ _ q13 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q113 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q128 := fun (q112 : Oom.Miss false q114 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q102) → False) (q115 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                             (0 + 0)) Oom.dotZ)) → Oom.Miss false q61 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q116) → False) (q117 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q102)) (q118 : Oom.Miss false (Oom.dot
                             (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))) (q119 : Oom.Miss false q61) => have q121 := (fun (q120 : Oom.Miss false q114) => q112 q120 q117 :); have q127 := (fun
                             (q122 : Oom.Holds false q114) => have q126 := (Oom.fuse_pos _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q118 q122 :); (q115 q118 q119 q126 :) :);
                             (Oom.pivot _ _ q121 q127 :)
                           have q129 := And.left (And.right (@Oom.Laws.L_add_up _ _ q3 rfl))
                           let q131 := Oom.L q4
                           let q132 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q131 q116)
                           let q134 := Oom.dot (Int.ofNat 1) q131 Oom.dotZ
                           let q135 := Oom.dot (Int.ofNat 0) Oom.dotU q134
                           have q142 := Oom.fuse_right _ _ _ _ _ _ q13 q113 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q131 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q147 := fun (q130 : Oom.Miss false q132 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)) → False) (q133 : Oom.Miss false q61 → Oom.Miss false q135 → False)
                             (q136 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))) (q137 : Oom.Miss false q61) (q138 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q116)) =>
                             have q140 := (fun (q139 : Oom.Miss false q132) => q130 q139 q136 :); have q146 := (fun (q141 : Oom.Holds false q132) => have q145 := (Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) false _ q138 q141 :); (q133 q137 q145 :) :); (Oom.pivot _ _ q140 q146 :)
                           have q148 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                           let q150 := Oom.L (4 * q2)
                           let q151 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q150 Oom.dotZ)
                           let q153 := Oom.dot (Int.ofNat 1) q150 Oom.dotZ
                           have q161 := fun (q149 : Oom.Miss false q151 → Oom.Miss false q61 → False) (q152 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q153) → Oom.Miss false q135 → False) (q154 : Oom.Miss false q61)
                             (q155 : Oom.Miss false q135) => have q157 := (fun (q156 : Oom.Miss false q151) => q149 q156 q154 :); have q160 := (fun (q158 : Oom.Holds false q151) => q152 (@Oom.fuse_pos _ _ _ _ q151 _
                             (@Oom.fuse_both _ _ _ q153 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q13 q150 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false
                             (Int.negSucc 0) rfl) q158) q155 :); (Oom.pivot _ _ q157 q160 :)
                           have q162 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4 * q2)))
                           let q164 := Oom.L q5
                           let q165 := Oom.dot (Int.negSucc 0) q164 q134
                           let q166 := Oom.dot (Int.ofNat 0) Oom.dotU q165
                           have q173 := Oom.fuse_right _ _ _ _ _ _ q13 q131 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q164 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q178 := fun (q163 : Oom.Miss false q166 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q153) → False) (q167 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q164 Oom.dotZ)) → False)
                             (q168 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q153)) (q169 : Oom.Miss false q135) => have q171 := (fun (q170 : Oom.Miss false q166) => q163 q170 q168 :); have q177 := (fun
                             (q172 : Oom.Holds false q166) => have q176 := (Oom.fuse_pos _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q169 q172 :); (q167 q176 :) :); (Oom.pivot _ _ q171 q177 :)
                           have q179 := And.left (And.right (@Oom.Laws.L_add_up q4 _ q5 rfl))
                           let q186 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (span y)) q36)
                           have q191 := Oom.fuse_right _ _ _ _ _ _ q13 (Oom.L (Nat.clog 2 (peak y + 1))) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 (Oom.L (span y)) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q197 := fun (q185 : Oom.Miss false q186 → False) (q187 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (span y)) Oom.dotZ)) → False) (q188 : Oom.Miss false (Oom.dot
                             (Int.negSucc 0) Oom.dotU q36)) => have q195 := (fun (q190 : Oom.Holds false q186) => have q194 := (Oom.fuse_pos _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) false _ q188 q190 :); (q187 q194 :) :); (Oom.pivot _ _ (fun (q189 : Oom.Miss false q186) => q185 q189) q195 :)
                           have q200 := fun (q198 : Oom.Miss false q186) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ q36 rfl) q198)
                           let q202 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q59 (Oom.dot (Int.negSucc 0) (Oom.L (span y)) Oom.dotZ))
                           let q204 := Oom.dot (Int.negSucc 0) q59 Oom.dotZ
                           let q205 := Oom.dot (Int.negSucc 0) Oom.dotU q204
                           have q209 := Oom.fuse_right _ _ _ _ _ _ q13 (Oom.L (span y)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q210 := Oom.fuse_cancel _ _ _ _ _ _ q209 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q215 := fun (q201 : Oom.Miss false q202 → False) (q203 : Oom.Miss false q205 → False) (q206 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (span y)) Oom.dotZ))) =>
                             have q213 := (fun (q208 : Oom.Holds false q202) => have q212 := (Oom.fuse_pos _ _ _ _ _ _ q211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q206 q208 :); (q203 q212 :) :);
                             (Oom.pivot _ _ (fun (q207 : Oom.Miss false q202) => q201 q207) q213 :)
                           have q216 := And.right (Oom.Laws.L_max_lo _ _ _ (@Eq.refl ℕ q2))
                           have q225 := fun (q217 : Oom.Miss false (Oom.dot (Int.negSucc 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 32) Oom.dotZ)) → False) (q218 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0)
                             (Oom.L 32) Oom.dotZ)) → Oom.Miss false q205 → False) (q219 : Oom.Miss false q205) => have q221 := (fun (q220 : Oom.Miss false (Oom.dot (Int.negSucc 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 32) Oom.dotZ))) =>
                             q217 q220 :); have q224 := (fun (q222 : Oom.Holds false (Oom.dot (Int.negSucc 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 32) Oom.dotZ))) => q218 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                             (@Oom.fuse_cancel _ _ _ _ _ _ q13 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero q222) q219 :);
                             (Oom.pivot _ _ q221 q224 :)
                           have q226 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 32) 5 (@Eq.refl Bool true)
                           let q228 := Oom.L (32 * q2)
                           let q229 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q228 (Oom.dot (Int.negSucc 0) (Oom.L 32) q204))
                           have q237 := Oom.fuse_cancel _ _ _ _ _ _ q13 q59 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q238 := Oom.fuse_right _ _ _ _ _ _ q237 (Oom.L 32) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 q228 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                           have q243 := fun (q227 : Oom.Miss false q229 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 32) Oom.dotZ)) → Oom.Miss false q205 → False) (q230 : Oom.Miss true (Oom.dot
                             (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q228 q60)) → False) (q231 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 32) Oom.dotZ))) (q232 : Oom.Miss false q205) =>
                             have q234 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 5) (Oom.dot (Int.negSucc 0) (Oom.L 32) Oom.dotZ) rfl q231 :); have q235 := (fun (q233 : Oom.Miss false q229) => q227 q233 q234 q232 :);
                             have q242 := (fun (q236 : Oom.Holds false q229) => have q241 := (Oom.fuse_pos _ _ _ _ _ _ q240 rfl rfl rfl true _ q231 q236 :); (q230 q241 :) :); (Oom.pivot _ _ q235 q242 :)
                           let q245 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q164 q60)
                           have q250 := Oom.fuse_right _ _ _ _ _ _ q13 q59 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q251 := Oom.fuse_left _ _ _ _ _ _ q250 q228 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q252 := Oom.fuse_cancel _ _ _ _ _ _ q251 q164 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                           have q257 := fun (q244 : Oom.Miss false q245 → False) (q246 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q164 (Oom.dot (Int.negSucc 0) q228 Oom.dotZ))) → False) (q247 : Oom.Miss true
                             (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q228 q60))) => have q255 := (fun (q249 : Oom.Holds false q245) => have q254 := (Oom.fuse_pos _ _ _ _ _ _ q253 rfl rfl rfl true _ q247 q249 :);
                             (q246 q254 :) :); (Oom.pivot _ _ (fun (q248 : Oom.Miss false q245) => q244 q248) q255 :)
                           have q258 := Oom.fuse_right _ _ _ _ _ _ q88 q59 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q259 := Oom.fuse_left _ _ _ _ _ _ q258 q131 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q164 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                           have q262 := And.right (And.right (@Oom.Laws.L_add_up _ _ q3 rfl))
                           have q263 := Oom.fuse_cancel _ _ _ _ _ _ q88 q59 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q264 := Oom.fuse_left _ _ _ _ _ _ q263 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q99 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                           have q267 := Oom.fuse_neg _ _ _ _ _ _ q266 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q13 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                             (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 16 rfl 4 (@Eq.refl Bool true))))
                           have q268 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                           have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 (Oom.L (Nat.clog 2 (peak x))) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.negSucc 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q271 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (Nat.clog 2 (peak x)))
                           have q272 := Oom.fuse_pos _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q271
                           have q275 := fun (q273 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (peak x))) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.C.addL (peak x) 1)
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q7 _ _ rfl) q273)
                           have q276 := Oom.fuse_right _ _ _ _ _ _ q13 (Oom.L (Nat.clog 2 (peak x))) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q277 := Oom.fuse_cancel _ _ _ _ _ _ q276 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                           have q279 := Oom.fuse_pos _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q272 (Oom.FM.Forward.toHolds _ _ q275)
                           have q280 := And.left (Oom.Laws.L_max_lo _ _ _ (@Eq.refl ℕ q2))
                           have q281 := Oom.fuse_right _ _ _ _ _ _ q88 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q282 := Oom.fuse_left _ _ _ _ _ _ q281 (Oom.L (span x)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 q59 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q287 := fun (q285 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (span x)) q10))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.step _ _ q7 _ _ q10 rfl) q285)
                           have q288 := Oom.fuse_cancel _ _ _ _ _ _ q13 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 (Oom.L (span x)) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q291 := Oom.fuse_pos _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q287)
                           have q292 := Oom.fuse_neg _ _ _ _ _ _ q284 rfl rfl rfl false false q291
                           have q293 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q59 (Oom.dot (Int.negSucc 0) (Oom.L (span x)) Oom.dotZ)))) _ q280 q292
                           have q294 := Oom.fuse_right _ _ _ _ _ _ q13 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) rfl
                           have q297 := Oom.fuse_pos _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q279 (Oom.FM.Forward.toHolds _ _ q293)
                           have q298 := Oom.fuse_cancel _ _ _ _ _ _ q258 q99 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) rfl
                           have q300 := Oom.fuse_neg _ _ _ _ _ _ q299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q297
                           have q301 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q99 (Oom.dot (Int.ofNat 1) (Oom.L 16) q60)))) (Oom.Miss false q100) _ (And.left q111) q267 q300
                           have q302 := Oom.fuse_cancel _ _ _ _ _ _ q13 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q303 := Oom.fuse_cancel _ _ _ _ _ _ q302 q99 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                           have q305 := Oom.fuse_pos _ _ _ _ _ _ q304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q301)
                           have q306 := Oom.fuse_left _ _ _ _ _ _ q258 q99 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q307 := Oom.fuse_cancel _ _ _ _ _ _ q306 q113 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                           have q309 := Oom.fuse_neg _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q305
                           have q310 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q312 := Oom.fuse_pos _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q97)
                           have q313 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q113 q60))) _ q312
                           have q314 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q113 q102))) _ _ q262 q309 q313
                           have q315 := Oom.fuse_cancel _ _ _ _ _ _ q302 q113 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                           have q317 := Oom.fuse_pos _ _ _ _ _ _ q316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q314)
                           have q318 := Oom.fuse_left _ _ _ _ _ _ q258 q113 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q319 := Oom.fuse_cancel _ _ _ _ _ _ q318 q131 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                           have q321 := Oom.fuse_neg _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q317
                           have q322 := Oom.FM.Forward.lift2 (Oom.Miss false q132) _ _ (And.left q148) q321 (@Oom.FM.Forward.constImp _ _ q312)
                           have q323 := Oom.fuse_cancel _ _ _ _ _ _ q302 q131 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                           have q325 := Oom.fuse_pos _ _ _ _ _ _ q324 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q322)
                           have q326 := Oom.fuse_neg _ _ _ _ _ _ q261 rfl rfl rfl false false q325
                           have q327 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                           have q328 := Oom.fuse_cancel _ _ _ _ _ _ q327 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 q150 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.negSucc 3) (Int.ofNat 2) (Int.negSucc 0) rfl
                           have q331 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4 * q2)))
                           have q332 := Oom.fuse_left _ _ _ _ _ _ q263 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q150 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q334 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                           have q335 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                           have q337 := Oom.fuse_pos _ _ _ _ _ _ q336 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 rfl 2 (@Eq.refl Bool true)))
                           have q338 := Oom.fuse_neg _ _ _ _ _ _ q334 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q337
                           have q339 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                           have q340 := Oom.fuse_cancel _ _ _ _ _ _ q327 (Oom.L (Nat.clog 2 (peak x))) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q342 := Oom.fuse_pos _ _ _ _ _ _ q341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q271
                           have q343 := Oom.fuse_pos _ _ _ _ _ _ q339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q342 (Oom.FM.Forward.toHolds _ _ q275)
                           have q344 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                           have q345 := Oom.fuse_pos _ _ _ _ _ _ q344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q343 (Oom.FM.Forward.toHolds _ _ q293)
                           have q346 := Oom.fuse_cancel _ _ _ _ _ _ q258 q150 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
                           have q348 := Oom.fuse_neg _ _ _ _ _ _ q347 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q345
                           have q349 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q150 (Oom.dot (Int.ofNat 1) (Oom.L 4) q60)))) (Oom.Miss false q151) _ q331 q338 q348
                           have q350 := Oom.fuse_pos _ _ _ _ _ _ q330 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q349)
                           have q351 := Oom.fuse_left _ _ _ _ _ _ q258 q150 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 q164 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                           have q354 := Oom.fuse_neg _ _ _ _ _ _ q353 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q350
                           have q355 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU q165)) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q164 q153))) _ (And.left
                             (@Oom.Laws.L_add_up q4 _ q5 rfl)) q326 q354
                           let q364 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q59 q10)
                           have q372 := fun (q363 : Oom.Miss false q364 → False) (q365 : Oom.Miss false q205 → False) (q366 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q10)) => have q370 := (fun (q368 : Oom.Holds false q364) => q365
                             (@Oom.fuse_pos _ _ _ q205 q364 _ (@Oom.fuse_both _ _ _ q204 _ q10 q295 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q366 q368) :);
                             (Oom.pivot _ _ (fun (q367 : Oom.Miss false q364) => q363 q367) q370 :)
                           have q374 := fun (q1 : Nat.lt (32 * q2) q5) => have q180 := (Oom.combine _ _ _ q178 q179 (And.right (@Oom.Laws.L_ltRow _ q5 q1)) :); have q181 := (Oom.combine _ _ _ q147 (And.left q148) (Oom.combine _ _ _ q161
                             (And.right q162) q180) :); have q182 := (Oom.combine _ _ _ q110 (And.right (And.right q111)) (Oom.combine _ _ _ q128 q129 q181) :); have q183 := (Oom.combine _ _ _ q77 (Oom.combine _ _ _ q86 q97 q182)
                             (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q2)) :); have q184 := (Oom.combine _ _ _ q57 q183 (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) :); have q358 := (fun (q356 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
                             (Oom.dot (Int.ofNat 1) q164 (Oom.dot (Int.negSucc 0) q228 Oom.dotZ)))) => And.left (@Oom.Laws.L_ltRow _ q5 q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q228 q164 _ _ rfl) q356) :);
                             have q359 := (Oom.combine _ _ _ q243 (@Oom.Laws.L_mulRow_lo _ q2 _ rfl) (Oom.combine _ _ _ q257 q355 q358) :); have q360 := (Oom.combine _ _ _ q215 q216 (Oom.combine _ _ _ q225 q226 q359) :);
                             have q361 := (Oom.combine _ _ _ q43 q184 (Oom.combine _ _ _ q197 q200 q360) :); have q362 := (Oom.combine _ _ _ q32 q361 (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) :); have q373 := (Oom.combine _ _ _ q372 q293
                             (Oom.combine _ _ _ q225 q226 q359) :); (Oom.combine _ _ _ q19 q362 q373 :)
                           exact Nat.le_of_not_gt q374)
  · intro; split <;> omega

lemma maxNat (hx : Cost D x k) (hy : Cost D y l) :
    Cost D (fun s => max (x s) (y s)) (k + l + 32 * max (span x) (span y)) := by
  apply hx.bind₂ hy
  refine Cost.congr (x := fun s => if x s < y s then y s else x s) ?_ ?_
  · (suffices q0 : 0 + 0 + 16 * max (span fun s => x s) (span fun s => y s) + (0 + 0) + 4 * max (span fun s => y s) (span fun s => x s) ≤ 32 * max (span x) (span y) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @weaken _ _ _ ℕ _ instBusNat _ _ (@last σ ℕ instBusNat D x) y
        have q2 := @ltNat _ _ _ _ _ _ qi1 q1 (@last σ ℕ instBusNat (Deck.add D x) y)
        have q3 := @iteNat _ _ _ _ _ _ _ _ _ qi1 q2 (@last σ ℕ instBusNat (Deck.add D x) y) q1
        exact le q3 q0)); (set_option backward.isDefEq.respectTransparency false in
                           let q2 := max (span x) (span y)
                           let q3 := 0 + 0 + 16 * q2
                           let q4 := q3 + (0 + 0)
                           let q5 := max (span y) (span x)
                           let q6 := q4 + 4 * q5
                           let q8 := Oom.L (Nat.clog 2 (peak x + 1))
                           let q9 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 Oom.dotZ)
                           let q11 := Oom.dot (Int.negSucc 0) q8 Oom.dotZ
                           let q12 := Oom.dot (Int.negSucc 0) Oom.dotU q11
                           have q15 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                           have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q21 := fun (q7 : Oom.Miss false q9 → False) (q10 : Oom.Miss false q12 → False) => have q19 := (fun (q14 : Oom.Holds false q9) => have q18 := (Oom.fuse_pos _ _ _ _ _ _ q17 (@Eq.refl Bool true)
                             (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q14 :); (q10 q18 :) :); (Oom.pivot _ _ (fun (q13 : Oom.Miss false q9) => q7 q13) q19 :)
                           let q23 := Oom.dot (Int.ofNat 1) (Oom.L (span x)) Oom.dotZ
                           let q24 := Oom.dot (Int.ofNat 0) Oom.dotU q23
                           have q29 := Oom.fuse_left _ _ _ _ _ _ q15 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.L (span x)) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q35 := fun (q22 : Oom.Miss false q24 → False) (q25 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (span x)) (Oom.dot (Int.ofNat 1) q8 Oom.dotZ))) → False)
                             (q26 : Oom.Miss false q9) => have q33 := (fun (q28 : Oom.Holds false q24) => have q32 := (Oom.fuse_pos _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q26 q28 :);
                             (q25 q32 :) :); (Oom.pivot _ _ (fun (q27 : Oom.Miss false q24) => q22 q27) q33 :)
                           let q37 := Oom.L (Nat.clog 2 (peak y + 1))
                           let q38 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 Oom.dotZ)
                           let q40 := Oom.dot (Int.negSucc 0) q37 Oom.dotZ
                           have q45 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.L (span x)) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                           have q52 := fun (q36 : Oom.Miss false q24 → Oom.Miss false q38 → False) (q39 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q40) → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q37 q23)) → False) (q41 : Oom.Miss false q24) => have q44 := (Oom.weaken true false (Int.negSucc 1) (Int.ofNat 0) q23 rfl q41 :); have q50 := (fun (q43 : Oom.Holds false q38) =>
                             have q48 := (Oom.fuse_pos _ _ _ _ _ _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q44 q43 :); (q39 (@Oom.fuse_pos _ _ _ _ q38 _ (@Oom.fuse_both _ _ _ q40 _ _
                             (@Oom.fuse_cancel _ _ _ _ _ _ q15 q37 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q43) q48 :) :);
                             (Oom.pivot _ _ (fun (q42 : Oom.Miss false q38) => q36 q41 q42) q50 :)
                           let q54 := Oom.L (span y)
                           let q55 := Oom.dot (Int.ofNat 1) q54 Oom.dotZ
                           let q56 := Oom.dot (Int.ofNat 0) Oom.dotU q55
                           have q62 := Oom.fuse_left _ _ _ _ _ _ q15 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q68 := fun (q53 : Oom.Miss false q56 → Oom.Miss false q24 → False) (q57 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 (Oom.dot (Int.ofNat 1) q37 Oom.dotZ))) → False)
                             (q58 : Oom.Miss false q24) (q59 : Oom.Miss false q38) => have q66 := (fun (q61 : Oom.Holds false q56) => have q65 := (Oom.fuse_pos _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) false _ q59 q61 :); (q57 q65 :) :); (Oom.pivot _ _ (fun (q60 : Oom.Miss false q56) => q53 q60 q58) q66 :)
                           let q70 := Oom.L q2
                           let q71 := Oom.dot (Int.ofNat 1) q70 Oom.dotZ
                           let q72 := Oom.dot (Int.ofNat 0) Oom.dotU q71
                           let q74 := Oom.dot (Int.negSucc 0) q70 q23
                           let q75 := Oom.dot (Int.negSucc 0) q70 q55
                           have q81 := Oom.fuse_left _ _ _ _ _ _ q15 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q87 := fun (q69 : Oom.Miss false q72 → Oom.Miss false q56 → Oom.Miss false q24 → False) (q73 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q74) → Oom.Miss false (Oom.dot
                             (Int.ofNat 0) Oom.dotU q75) → False) (q76 : Oom.Miss false q56) (q77 : Oom.Miss false q24) => have q79 := (fun (q78 : Oom.Miss false q72) => q69 q78 q76 q77 :); have q86 := (fun (q80 : Oom.Holds false q72) =>
                             have q84 := (Oom.fuse_pos _ _ _ _ _ _ q83 rfl rfl rfl false _ q76 q80 :); (q73 (@Oom.fuse_pos _ _ _ _ q72 q24 (@Oom.fuse_both _ _ _ q74 q71 q23 (@Oom.fuse_cancel _ _ _ q23 _ q23 q45 q70 _ _ (@Eq.refl ℤ
                             (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q77 q80) q84 :) :); (Oom.pivot _ _ q79 q86 :)
                           have q98 := fun (q88 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ)) → False) (q89 : Oom.Miss false q72 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                             (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)) → Oom.Miss false q56 → Oom.Miss false q24 → False) (q90 : Oom.Miss false q72) (q91 : Oom.Miss false q56) (q92 : Oom.Miss false q24) => have q94 := (fun
                             (q93 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) => q88 q93 :); have q97 := (fun (q95 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                             (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) => q89 q90 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q15 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q95) q91 q92 :); (Oom.pivot _ _ q94 q97 :)
                           have q99 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                           have q100 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                           have q101 := Oom.fuse_left _ _ _ _ _ _ q100 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q104 := Oom.fuse_neg _ _ _ _ _ _ q103 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q15 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                             (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl)))
                           have q105 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q107 := Oom.fuse_pos _ _ _ _ _ _ q106 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                           have q108 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q107
                           have q109 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q99) q104 q108
                           let q111 := Oom.L (16 * q2)
                           let q112 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q111 Oom.dotZ)
                           let q114 := Oom.dot (Int.ofNat 1) q111 Oom.dotZ
                           have q124 := fun (q110 : Oom.Miss false q112 → Oom.Miss false q72 → False) (q113 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q114) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
                             (Oom.L (0 + 0)) Oom.dotZ)) → Oom.Miss false q56 → Oom.Miss false q24 → False) (q115 : Oom.Miss false q72) (q116 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)))
                             (q117 : Oom.Miss false q56) (q118 : Oom.Miss false q24) => have q120 := (fun (q119 : Oom.Miss false q112) => q110 q119 q115 :); have q123 := (fun (q121 : Oom.Holds false q112) => q113
                             (@Oom.fuse_pos _ _ _ _ q112 _ (@Oom.fuse_both _ _ _ q114 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q15 q111 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
                             (Oom.miss_neg false (Int.negSucc 0) rfl) q121) q116 q117 q118 :); (Oom.pivot _ _ q120 q123 :)
                           have q125 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (16 * q2))
                           let q127 := Oom.L q3
                           let q128 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q127 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))
                           let q130 := Oom.dot (Int.ofNat 1) q127 Oom.dotZ
                           have q138 := Oom.fuse_right _ _ _ _ _ _ q15 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 q127 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q143 := fun (q126 : Oom.Miss false q128 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q114) → False) (q129 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                             (0 + 0)) Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q130) → Oom.Miss false q56 → Oom.Miss false q24 → False) (q131 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q114)) (q132 : Oom.Miss false
                             (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))) (q133 : Oom.Miss false q56) (q134 : Oom.Miss false q24) => have q136 := (fun (q135 : Oom.Miss false q128) => q126 q135 q131 :);
                             have q142 := (fun (q137 : Oom.Holds false q128) => have q141 := (Oom.fuse_pos _ _ _ _ _ _ q140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q132 q137 :);
                             (q129 q132 q141 q133 q134 :) :); (Oom.pivot _ _ q136 q142 :)
                           have q144 := And.left (And.right (@Oom.Laws.L_add_up _ _ q3 rfl))
                           let q146 := Oom.L q4
                           let q147 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q146 q130)
                           let q149 := Oom.dot (Int.ofNat 1) q146 Oom.dotZ
                           let q150 := Oom.dot (Int.ofNat 0) Oom.dotU q149
                           have q158 := Oom.fuse_right _ _ _ _ _ _ q15 q127 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q146 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q163 := fun (q145 : Oom.Miss false q147 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)) → False)
                             (q148 : Oom.Miss false q150 → Oom.Miss false q56 → Oom.Miss false q24 → False) (q151 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))) (q152 : Oom.Miss false
                             (Oom.dot (Int.ofNat 0) Oom.dotU q130)) (q153 : Oom.Miss false q56) (q154 : Oom.Miss false q24) => have q156 := (fun (q155 : Oom.Miss false q147) => q145 q155 q151 :); have q162 := (fun
                             (q157 : Oom.Holds false q147) => have q161 := (Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q152 q157 :); (q148 q161 q153 q154 :) :);
                             (Oom.pivot _ _ q156 q162 :)
                           have q164 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                           let q166 := Oom.L q5
                           let q167 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q166 Oom.dotZ)
                           have q177 := fun (q165 : Oom.Miss false q167 → Oom.Miss false q150 → False) (q168 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q166 q55)) → Oom.Miss false (Oom.dot
                             (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q166 q23)) → False) (q169 : Oom.Miss false q150) (q170 : Oom.Miss false q56) (q171 : Oom.Miss false q24) => have q173 := (fun (q172 : Oom.Miss false q167) =>
                             q165 q172 q169 :); have q176 := (fun (q174 : Oom.Holds false q167) => q168 (@Oom.fuse_pos _ _ _ _ q167 q56 (@Oom.fuse_both _ _ _ _ _ q55 (@Oom.fuse_cancel _ _ _ q55 _ q55 q81 q166 _ _ (@Eq.refl ℤ
                             (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q170 q174) (@Oom.fuse_pos _ _ _ _ q167 q24 (@Oom.fuse_both _ _ _ _ _ q23
                             (@Oom.fuse_cancel _ _ _ q23 _ q23 q45 q166 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q171 q174) :);
                             (Oom.pivot _ _ q173 q176 :)
                           let q179 := Oom.L (4 * q5)
                           let q180 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q179 Oom.dotZ)
                           have q189 := fun (q178 : Oom.Miss false q180 → Oom.Miss false q167 → False) (q181 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q179 Oom.dotZ)) → Oom.Miss false q150 → False)
                             (q182 : Oom.Miss false q167) (q183 : Oom.Miss false q150) => have q185 := (fun (q184 : Oom.Miss false q180) => q178 q184 q182 :); have q188 := (fun (q186 : Oom.Holds false q180) => q181
                             (@Oom.fuse_pos _ _ _ _ q180 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q15 q179 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
                             (Oom.miss_neg false (Int.negSucc 0) rfl) q186) q183 :); (Oom.pivot _ _ q185 q188 :)
                           have q190 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4 * q5)))
                           let q192 := Oom.L q6
                           let q193 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q192 q149)
                           have q200 := Oom.fuse_right _ _ _ _ _ _ q15 q146 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q192 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q205 := fun (q191 : Oom.Miss false q193 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q179 Oom.dotZ)) → False) (q194 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                             (Int.ofNat 1) q192 Oom.dotZ)) → False) (q195 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q179 Oom.dotZ))) (q196 : Oom.Miss false q150) => have q198 := (fun
                             (q197 : Oom.Miss false q193) => q191 q197 q195 :); have q204 := (fun (q199 : Oom.Holds false q193) => have q203 := (Oom.fuse_pos _ _ _ _ _ _ q202 (@Eq.refl Bool true) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) false _ q196 q199 :); (q194 q203 :) :); (Oom.pivot _ _ q198 q204 :)
                           have q206 := And.left (And.right (@Oom.Laws.L_add_up q4 _ q6 rfl))
                           let q214 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q54 q40)
                           have q220 := Oom.fuse_right _ _ _ _ _ _ q15 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q224 := Oom.fuse_right _ _ _ _ _ _ q45 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q225 := Oom.fuse_cancel _ _ _ _ _ _ q224 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                           have q230 := fun (q213 : Oom.Miss false q214 → False) (q215 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q54 q23)) → False) (q216 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q40)) (q217 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) q37 q23))) => have q228 := (fun
                             (q219 : Oom.Holds false q214) => have q223 := (Oom.fuse_pos _ _ _ _ _ _ q222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q216 q219 :); have q227 := (Oom.fuse_pos _ _ _ _ _ _ q226
                             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q217 q219 :); (q215 q223 q227 :) :); (Oom.pivot _ _ (fun (q218 : Oom.Miss false q214) => q213 q218) q228 :)
                           have q233 := fun (q231 : Oom.Miss false q214) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q37 q54 _ q40 rfl) q231)
                           let q235 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q70 (Oom.dot (Int.negSucc 0) q54 Oom.dotZ))
                           let q237 := Oom.dot (Int.negSucc 0) q70 Oom.dotZ
                           let q238 := Oom.dot (Int.negSucc 0) Oom.dotU q237
                           have q243 := Oom.fuse_right _ _ _ _ _ _ q15 q54 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q247 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                           have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 q54 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q249 := Oom.fuse_cancel _ _ _ _ _ _ q248 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q252 := Oom.fuse_right _ _ _ _ _ _ q45 q54 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q253 := Oom.fuse_cancel _ _ _ _ _ _ q252 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                           have q258 := fun (q234 : Oom.Miss false q235 → False) (q236 : Oom.Miss false q238 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU q75) → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU q74) → False)
                             (q239 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 Oom.dotZ))) (q240 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) q54 q23))) => have q256 := (fun
                             (q242 : Oom.Holds false q235) => have q246 := (Oom.fuse_pos _ _ _ _ _ _ q245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q239 q242 :);
                             have q251 := (Oom.fuse_pos _ _ _ _ _ _ q250 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q242 :); have q255 := (Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) true _ q240 q242 :); (q236 q246 q251 q255 :) :); (Oom.pivot _ _ (fun (q241 : Oom.Miss false q235) => q234 q241) q256 :)
                           have q259 := And.right (Oom.Laws.L_max_lo _ _ _ (@Eq.refl ℕ q2))
                           let q262 := Oom.dot (Int.negSucc 0) (Oom.L 32) q237
                           have q269 := Oom.fuse_left _ _ _ _ _ _ q15 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q270 := Oom.fuse_cancel _ _ _ _ _ _ q269 (Oom.L 32) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 0) (Int.negSucc 4) (Int.negSucc 4) rfl
                           have q274 := Oom.fuse_left _ _ _ _ _ _ q81 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 (Oom.L 32) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 3) (Int.negSucc 4) (Int.negSucc 1) rfl
                           have q278 := Oom.fuse_left _ _ _ _ _ _ q45 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q279 := Oom.fuse_cancel _ _ _ _ _ _ q278 (Oom.L 32) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.ofNat 3) (Int.negSucc 4) (Int.negSucc 1) rfl
                           have q284 := fun (q260 : Oom.Miss false (Oom.dot (Int.negSucc 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 32) Oom.dotZ)) → False) (q261 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0)
                             (Oom.L 32) Oom.dotZ)) → Oom.Miss false q238 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q262) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 32) q75)) → Oom.Miss true
                             (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 32) q74)) → False) (q263 : Oom.Miss false q238) (q264 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU q75)) (q265 : Oom.Miss true (Oom.dot
                             (Int.negSucc 1) Oom.dotU q74)) => have q267 := (fun (q266 : Oom.Miss false (Oom.dot (Int.negSucc 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 32) Oom.dotZ))) => q260 q266 :); have q272 := (Oom.weaken true false
                             (Int.negSucc 4) (Int.negSucc 0) q237 rfl q263 :); have q283 := (fun (q268 : Oom.Holds false (Oom.dot (Int.negSucc 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 32) Oom.dotZ))) =>
                             have q273 := (Oom.fuse_pos _ _ _ _ _ _ q271 rfl rfl rfl true _ q272 q268 :); have q277 := (Oom.fuse_pos _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q264 q268 :);
                             have q281 := (Oom.fuse_pos _ _ _ _ _ _ q280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q265 q268 :); (q261 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                             (@Oom.fuse_cancel _ _ _ _ _ _ q15 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) _ _ Oom.miss_zero q268) q263 q273 q277 q281 :) :); (Oom.pivot _ _ q267 q283 :)
                           have q285 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 32) 5 (@Eq.refl Bool true)
                           let q287 := Oom.L (32 * q2)
                           let q288 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q287 q262)
                           let q290 := Oom.dot (Int.negSucc 0) q287 Oom.dotZ
                           let q291 := Oom.dot (Int.ofNat 0) Oom.dotU q290
                           let q292 := Oom.dot (Int.negSucc 0) q287 q55
                           let q293 := Oom.dot (Int.ofNat 3) Oom.dotU q292
                           let q294 := Oom.dot (Int.negSucc 0) q287 q23
                           let q295 := Oom.dot (Int.ofNat 3) Oom.dotU q294
                           have q305 := Oom.fuse_cancel _ _ _ _ _ _ q15 q70 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q306 := Oom.fuse_right _ _ _ _ _ _ q305 (Oom.L 32) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q307 := Oom.fuse_cancel _ _ _ _ _ _ q306 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                           have q310 := Oom.fuse_right _ _ _ _ _ _ q15 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q311 := Oom.fuse_right _ _ _ _ _ _ q310 (Oom.L 32) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q312 := Oom.fuse_cancel _ _ _ _ _ _ q311 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q315 := Oom.fuse_right _ _ _ _ _ _ q81 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q316 := Oom.fuse_right _ _ _ _ _ _ q315 (Oom.L 32) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                           have q320 := Oom.fuse_right _ _ _ _ _ _ q45 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q321 := Oom.fuse_right _ _ _ _ _ _ q320 (Oom.L 32) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q287 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                           have q326 := fun (q286 : Oom.Miss false q288 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 32) Oom.dotZ)) → Oom.Miss false q238 → False) (q289 : Oom.Miss true (Oom.dot
                             (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q287 q71)) → Oom.Miss true q291 → Oom.Miss true q293 → Oom.Miss true q295 → False) (q296 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0)
                             (Oom.L 32) Oom.dotZ))) (q297 : Oom.Miss false q238) (q298 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q262)) (q299 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 32) q75)))
                             (q300 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 32) q74))) => have q302 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 5) (Oom.dot (Int.negSucc 0)
                             (Oom.L 32) Oom.dotZ) rfl q296 :); have q303 := (fun (q301 : Oom.Miss false q288) => q286 q301 q302 q297 :); have q325 := (fun (q304 : Oom.Holds false q288) =>
                             have q309 := (Oom.fuse_pos _ _ _ _ _ _ q308 rfl rfl rfl true _ q296 q304 :); have q314 := (Oom.fuse_pos _ _ _ _ _ _ q313 rfl rfl rfl true _ q298 q304 :);
                             have q319 := (Oom.fuse_pos _ _ _ _ _ _ q318 rfl rfl rfl true _ q299 q304 :); have q324 := (Oom.fuse_pos _ _ _ _ _ _ q323 rfl rfl rfl true _ q300 q304 :); (q289 q309 q314 q319 q324 :) :);
                             (Oom.pivot _ _ q303 q325 :)
                           let q328 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q146 q71)
                           let q330 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q146 q290)
                           have q337 := Oom.fuse_right _ _ _ _ _ _ q15 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q338 := Oom.fuse_left _ _ _ _ _ _ q337 q287 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q339 := Oom.fuse_cancel _ _ _ _ _ _ q338 q146 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q340 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                           have q344 := fun (q327 : Oom.Miss false q328 → False) (q329 : Oom.Miss true q330 → Oom.Miss true q291 → Oom.Miss true q293 → Oom.Miss true q295 → False) (q331 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU
                             (Oom.dot (Int.negSucc 0) q287 q71))) (q332 : Oom.Miss true q291) (q333 : Oom.Miss true q293) (q334 : Oom.Miss true q295) => have q342 := (fun (q336 : Oom.Holds false q328) =>
                             have q341 := (Oom.fuse_pos _ _ _ _ _ _ q340 rfl rfl rfl true _ q331 q336 :); (q329 q341 q332 q333 q334 :) :); (Oom.pivot _ _ (fun (q335 : Oom.Miss false q328) => q327 q335) q342 :)
                           have q345 := Oom.fuse_right _ _ _ _ _ _ q100 q70 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q346 := Oom.fuse_left _ _ _ _ _ _ q345 q127 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q347 := Oom.fuse_cancel _ _ _ _ _ _ q346 q146 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                           have q349 := And.right (And.right (@Oom.Laws.L_add_up _ _ q3 rfl))
                           have q350 := Oom.fuse_cancel _ _ _ _ _ _ q100 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q351 := Oom.fuse_left _ _ _ _ _ _ q350 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 q111 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                           have q354 := Oom.fuse_neg _ _ _ _ _ _ q353 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q15 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                             (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 16 rfl 4 (@Eq.refl Bool true))))
                           have q355 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                           have q356 := Oom.fuse_cancel _ _ _ _ _ _ q355 (Oom.L (Nat.clog 2 (peak x))) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.negSucc 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q358 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (Nat.clog 2 (peak x)))
                           have q359 := Oom.fuse_pos _ _ _ _ _ _ q357 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q358
                           have q362 := fun (q360 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (peak x))) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.C.addL (peak x) 1)
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q8 _ _ rfl) q360)
                           have q363 := Oom.fuse_right _ _ _ _ _ _ q15 (Oom.L (Nat.clog 2 (peak x))) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q364 := Oom.fuse_cancel _ _ _ _ _ _ q363 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                           have q366 := Oom.fuse_pos _ _ _ _ _ _ q365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q359 (Oom.FM.Forward.toHolds _ _ q362)
                           have q367 := And.left (Oom.Laws.L_max_lo _ _ _ (@Eq.refl ℕ q2))
                           have q368 := Oom.fuse_right _ _ _ _ _ _ q100 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q369 := Oom.fuse_left _ _ _ _ _ _ q368 (Oom.L (span x)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q370 := Oom.fuse_cancel _ _ _ _ _ _ q369 q70 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           let q373 := Oom.dot (Int.ofNat 1) (Oom.L (span x)) q11
                           have q375 := fun (q372 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q373)) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ q373 (@Oom.Order.step _ _ q8 _ _ q11 rfl) q372)
                           have q376 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q377 := Oom.fuse_cancel _ _ _ _ _ _ q376 (Oom.L (span x)) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q379 := Oom.fuse_pos _ _ _ _ _ _ q378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q375)
                           have q380 := Oom.fuse_neg _ _ _ _ _ _ q371 rfl rfl rfl false false q379
                           have q381 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q70 (Oom.dot (Int.negSucc 0) (Oom.L (span x)) Oom.dotZ)))) _ q367 q380
                           have q382 := Oom.fuse_right _ _ _ _ _ _ q15 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q383 := Oom.fuse_cancel _ _ _ _ _ _ q382 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q384 := Oom.fuse_both _ _ _ _ _ _ q383 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) rfl
                           have q385 := Oom.fuse_pos _ _ _ _ _ _ q384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q366 (Oom.FM.Forward.toHolds _ _ q381)
                           have q386 := Oom.fuse_cancel _ _ _ _ _ _ q345 q111 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) rfl
                           have q388 := Oom.fuse_neg _ _ _ _ _ _ q387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q385
                           have q389 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q111 (Oom.dot (Int.ofNat 1) (Oom.L 16) q71)))) (Oom.Miss false q112) _ (And.left q125) q354 q388
                           have q390 := Oom.fuse_cancel _ _ _ _ _ _ q15 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 q111 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                           have q393 := Oom.fuse_pos _ _ _ _ _ _ q392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q389)
                           have q394 := Oom.fuse_left _ _ _ _ _ _ q345 q111 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q395 := Oom.fuse_cancel _ _ _ _ _ _ q394 q127 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q396 := Oom.fuse_both _ _ _ _ _ _ q395 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                           have q397 := Oom.fuse_neg _ _ _ _ _ _ q396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q393
                           have q398 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q400 := Oom.fuse_pos _ _ _ _ _ _ q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q109)
                           have q401 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q127 q71))) _ q400
                           have q402 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q127 q114))) _ _ q349 q397 q401
                           have q403 := Oom.fuse_cancel _ _ _ _ _ _ q390 q127 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                           have q405 := Oom.fuse_pos _ _ _ _ _ _ q404 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q402)
                           have q406 := Oom.fuse_neg _ _ _ _ _ _ q348 rfl rfl rfl false false q405
                           have q407 := Oom.FM.Forward.lift2 (Oom.Miss false q147) _ _ (And.left q164) q406 (@Oom.FM.Forward.constImp _ _ q400)
                           have q417 := Oom.fuse_left _ _ _ _ _ _ q81 q287 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q418 := Oom.fuse_cancel _ _ _ _ _ _ q417 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q419 := Oom.fuse_both _ _ _ _ _ _ q418 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
                           have q421 := Oom.fuse_left _ _ _ _ _ _ q45 q287 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q422 := Oom.fuse_cancel _ _ _ _ _ _ q421 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q423 := Oom.fuse_both _ _ _ _ _ _ q422 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
                           have q426 := fun (q408 : Oom.Miss false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ)) → False) (q409 : Oom.Miss true q330 → Oom.Miss true q291 → Oom.Miss true (Oom.dot
                             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q292)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q294)) → False) (q410 : Oom.Miss true q330)
                             (q411 : Oom.Miss true q291) (q412 : Oom.Miss true q293) (q413 : Oom.Miss true q295) => have q415 := (fun (q414 : Oom.Miss false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))) =>
                             q408 q414 :); have q425 := (fun (q416 : Oom.Holds false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))) => have q420 := (Oom.fuse_pos _ _ _ _ _ _ q419 (@Eq.refl Bool true)
                             (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q412 q416 :); have q424 := (Oom.fuse_pos _ _ _ _ _ _ q423 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q413 q416 :);
                             (q409 q410 q411 q420 q424 :) :); (Oom.pivot _ _ q415 q425 :)
                           have q427 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 4) 2 (@Eq.refl Bool true)
                           let q429 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q166 (Oom.dot (Int.ofNat 1) (Oom.L 4) q290))
                           have q438 := Oom.fuse_right _ _ _ _ _ _ q81 q287 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q439 := Oom.fuse_right _ _ _ _ _ _ q438 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q440 := Oom.fuse_cancel _ _ _ _ _ _ q439 q166 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q441 := Oom.fuse_both _ _ _ _ _ _ q440 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q443 := Oom.fuse_right _ _ _ _ _ _ q45 q287 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q444 := Oom.fuse_right _ _ _ _ _ _ q443 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q445 := Oom.fuse_cancel _ _ _ _ _ _ q444 q166 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q446 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q449 := fun (q428 : Oom.Miss true q330 → Oom.Miss true q429 → Oom.Miss true q291 → False) (q430 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q166 q55)) → Oom.Miss false (Oom.dot
                             (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q166 q23)) → False) (q431 : Oom.Miss true q330) (q432 : Oom.Miss true q291) (q433 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1)
                             (Oom.L 4) q292))) (q434 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q294))) => have q436 := (fun (q435 : Oom.Miss true q429) => q428 q431 q435 q432 :); have q448 := (fun
                             (q437 : Oom.Holds true q429) => have q442 := (Oom.fuse_pos _ _ _ _ _ _ q441 rfl rfl rfl false _ q433 q437 :); have q447 := (Oom.fuse_pos _ _ _ _ _ _ q446 rfl rfl rfl false _ q434 q437 :); (q430 q442 q447 :) :);
                             (Oom.pivot _ _ q436 q448 :)
                           let q451 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q179 q290)
                           have q459 := Oom.fuse_right _ _ _ _ _ _ q15 q287 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q460 := Oom.fuse_left _ _ _ _ _ _ q459 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q461 := Oom.fuse_left _ _ _ _ _ _ q460 q166 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q462 := Oom.fuse_cancel _ _ _ _ _ _ q461 q179 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q465 := Oom.fuse_cancel _ _ _ _ _ _ q459 q179 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                           have q469 := fun (q450 : Oom.Miss true q330 → Oom.Miss true q451 → False) (q452 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q179 (Oom.dot (Int.ofNat 1) q166 (Oom.dot (Int.ofNat 1)
                             (Oom.L 4) Oom.dotZ)))) → Oom.Miss false q180 → False) (q453 : Oom.Miss true q330) (q454 : Oom.Miss true q429) (q455 : Oom.Miss true q291) => have q457 := (fun (q456 : Oom.Miss true q451) => q450 q453 q456 :);
                             have q468 := (fun (q458 : Oom.Holds true q451) => have q464 := (Oom.fuse_pos _ _ _ _ _ _ q463 rfl rfl rfl false _ q454 q458 :); have q467 := (Oom.fuse_pos _ _ _ _ _ _ q466 (@Eq.refl Bool true)
                             (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q455 q458 :); (q452 q464 q467 :) :); (Oom.pivot _ _ q457 q468 :)
                           let q471 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q192 q290)
                           have q477 := Oom.fuse_left _ _ _ _ _ _ q459 q146 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q478 := Oom.fuse_cancel _ _ _ _ _ _ q477 q192 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q479 := Oom.fuse_both _ _ _ _ _ _ q478 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q481 := Oom.fuse_left _ _ _ _ _ _ q459 q179 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q482 := Oom.fuse_cancel _ _ _ _ _ _ q481 q192 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q483 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q487 := fun (q470 : Oom.Miss true q471 → False) (q472 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q192 q149)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q192 (Oom.dot (Int.ofNat 1) q179 Oom.dotZ))) → False) (q473 : Oom.Miss true q330) (q474 : Oom.Miss true q451) => have q485 := (fun (q476 : Oom.Holds true q471) =>
                             have q480 := (Oom.fuse_pos _ _ _ _ _ _ q479 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q473 q476 :); have q484 := (Oom.fuse_pos _ _ _ _ _ _ q483 (@Eq.refl Bool true)
                             (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q474 q476 :); (q472 q480 q484 :) :); (Oom.pivot _ _ (fun (q475 : Oom.Miss true q471) => q470 q475) q485 :)
                           have q495 := fun (q492 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q179 (Oom.dot (Int.ofNat 1) q166 (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ))))) (q493 : Oom.Miss false q180) =>
                             And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4 * q5))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q179 _ _ _ (@Oom.Order.step _ _ _ q166 _ _ rfl) rfl) q492) q493
                           let q503 := Oom.dot (Int.negSucc 1) Oom.dotU q373
                           have q509 := Oom.fuse_cancel _ _ _ _ _ _ q247 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q510 := Oom.fuse_cancel _ _ _ _ _ _ q509 (Oom.L (span x)) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q511 := Oom.fuse_both _ _ _ _ _ _ q510 Oom.dotU (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
                           have q514 := fun (q502 : Oom.Miss false q12 → Oom.Miss true q503 → False) (q504 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (span x)) (Oom.dot
                             (Int.ofNat 1) q8 Oom.dotZ))) → False) (q505 : Oom.Miss false q12) => have q507 := (fun (q506 : Oom.Miss true q503) => q502 q505 q506 :); have q513 := (fun (q508 : Oom.Holds true q503) =>
                             have q512 := (Oom.fuse_pos _ _ _ _ _ _ q511 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q508 :); (q504 q512 :) :); (Oom.pivot _ _ q507 q513 :)
                           let q516 := Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) q37 q11)
                           have q524 := Oom.fuse_left _ _ _ _ _ _ q382 (Oom.L (span x)) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q525 := Oom.fuse_cancel _ _ _ _ _ _ q524 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q526 := Oom.fuse_both _ _ _ _ _ _ q525 Oom.dotU (Int.negSucc 1) (Int.negSucc 1) (Int.negSucc 3) rfl
                           have q529 := Oom.fuse_cancel _ _ _ _ _ _ q382 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 2) rfl
                           have q533 := fun (q515 : Oom.Miss false q12 → Oom.Miss true q503 → Oom.Miss true q516 → False) (q517 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q40) → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU
                             (Oom.dot (Int.negSucc 0) q37 q23)) → False) (q518 : Oom.Miss false q12) (q519 : Oom.Miss true q503) => have q521 := (fun (q520 : Oom.Miss true q516) => q515 q518 q519 q520 :); have q523 := (Oom.weaken true true
                             (Int.negSucc 3) (Int.negSucc 1) q373 rfl q519 :); have q528 := (Oom.weaken true false (Int.negSucc 2) (Int.negSucc 0) q11 rfl q518 :); have q532 := (fun (q522 : Oom.Holds true q516) =>
                             have q527 := (Oom.fuse_pos _ _ _ _ _ _ q526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q523 q522 :); have q531 := (Oom.fuse_pos _ _ _ _ _ _ q530 (@Eq.refl Bool true)
                             (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q528 q522 :); (q517 q531 q527 :) :); (Oom.pivot _ _ q521 q532 :)
                           let q535 := Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) q54 q11)
                           have q543 := Oom.fuse_left _ _ _ _ _ _ q382 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q544 := Oom.fuse_cancel _ _ _ _ _ _ q543 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q545 := Oom.fuse_both _ _ _ _ _ _ q544 Oom.dotU (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                           have q548 := fun (q534 : Oom.Miss false q12 → Oom.Miss true q535 → Oom.Miss true q503 → False) (q536 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 (Oom.dot
                             (Int.ofNat 1) q37 Oom.dotZ))) → False) (q537 : Oom.Miss false q12) (q538 : Oom.Miss true q503) (q539 : Oom.Miss true q516) => have q541 := (fun (q540 : Oom.Miss true q535) => q534 q537 q540 q538 :);
                             have q547 := (fun (q542 : Oom.Holds true q535) => have q546 := (Oom.fuse_pos _ _ _ _ _ _ q545 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q539 q542 :); (q536 q546 :) :);
                             (Oom.pivot _ _ q541 q547 :)
                           let q550 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q70 q11)
                           have q557 := Oom.fuse_both _ _ _ _ _ _ q383 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q559 := Oom.fuse_left _ _ _ _ _ _ q382 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q560 := Oom.fuse_cancel _ _ _ _ _ _ q559 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q561 := Oom.fuse_both _ _ _ _ _ _ q560 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                           have q566 := fun (q549 : Oom.Miss false q550 → False) (q551 : Oom.Miss false q238 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU q75) → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU q74) → False)
                             (q552 : Oom.Miss false q12) (q553 : Oom.Miss true q535) (q554 : Oom.Miss true q503) => have q564 := (fun (q556 : Oom.Holds false q550) => have q558 := (Oom.fuse_pos _ _ _ _ _ _ q557 (@Eq.refl Bool true)
                             (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q552 q556 :); have q562 := (Oom.fuse_pos _ _ _ _ _ _ q561 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q553 q556 :); (q551 q558 q562
                             (@Oom.fuse_pos _ _ _ _ q550 q503 (@Oom.fuse_both _ _ _ q74 _ q373 (@Oom.fuse_cancel _ _ _ q23 q11 q373 q524 q70 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1))) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q554 q556) :) :); (Oom.pivot _ _ (fun (q555 : Oom.Miss false q550) => q549 q555) q564 :)
                           have q571 := fun (q1 : Nat.lt (32 * q2) q6) => have q207 := (Oom.combine _ _ _ q205 q206 (And.right (@Oom.Laws.L_ltRow _ q6 q1)) :); have q208 := (Oom.combine _ _ _ q177 (Oom.combine _ _ _ q189
                             (And.right q190) q207) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q5)) :); have q209 := (Oom.combine _ _ _ q143 q144 (Oom.combine _ _ _ q163 (And.left q164) q208) :); have q210 := (Oom.combine _ _ _ q124 (And.right
                             (And.right q125)) q209 :); have q211 := (Oom.combine _ _ _ q87 (Oom.combine _ _ _ q98 q109 q210) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q2)) :); have q212 := (Oom.combine _ _ _ q68 q211 (@Oom.Laws.L_leRow _ _
                             (@Oom.eq_le _ _ rfl)) :); have q490 := (fun (q488 : Oom.Miss true q471) => And.left (@Oom.Laws.L_ltRow _ q6 q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q287 q192 _ q290 rfl) q488) :);
                             have q491 := (Oom.combine _ _ _ q487 q490 (And.left (@Oom.Laws.L_add_up q4 _ q6 rfl)) :); have q496 := (Oom.combine _ _ _ q449 (Oom.combine _ _ _ q469 q491 q495) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q5)) :);
                             have q497 := (Oom.combine _ _ _ q344 q407 (Oom.combine _ _ _ q426 q427 q496) :); have q498 := (Oom.combine _ _ _ q326 (@Oom.Laws.L_mulRow_lo _ q2 _ rfl) q497 :); have q499 := (Oom.combine _ _ _ q258 q259
                             (Oom.combine _ _ _ q284 q285 q498) :); have q500 := (Oom.combine _ _ _ q52 q212 (Oom.combine _ _ _ q230 q233 q499) :); have q501 := (Oom.combine _ _ _ q35 q500 (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) :);
                             have q567 := (Oom.combine _ _ _ q566 q381 (Oom.combine _ _ _ q284 q285 q498) :); have q568 := (Oom.combine _ _ _ q548 q567 (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) :);
                             have q569 := (Oom.combine _ _ _ q533 q568 (Oom.combine _ _ _ q230 q233 q499) :); have q570 := (Oom.combine _ _ _ q514 q569 (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) :); (Oom.combine _ _ _ q21 q501 q570 :)
                           exact Nat.le_of_not_gt q571)
  · intro; split <;> omega


lemma succNat (hx : Cost D x k) :
    Cost D (fun s => Nat.succ (x s)) (k + 16 * max (span x) 1) := by
  apply addN (x := x) (y := fun _ => 1) _ (fun s => by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1
                                                        let q2 := 2 ^ max (span x) 1
                                                        have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                        let q4 := Oom.V (Nat.clog 2 (peak x + 1))
                                                        have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (x s)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                        let q7 := Oom.L q2
                                                        have q8 := Oom.fuse_cancel _ _ _ _ _ _ q6 q7 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q10 := And.left (Oom.Laws.L_ltRow _ _ (@span_lt _ qi1 x s))
                                                        have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                        have q12 := Oom.fuse_right _ _ _ _ _ _ q11 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        let q13 := Oom.L (2 ^ span x)
                                                        have q14 := Oom.fuse_left _ _ _ _ _ _ q12 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                        have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L (x s)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q17 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ span x))
                                                        have q18 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        let q19 := Oom.V (span x)
                                                        have q20 := Oom.fuse_cancel _ _ _ _ _ _ q18 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q22 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))) (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl))
                                                        have q23 := Oom.fuse_pos _ _ _ _ _ _ q21 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q22
                                                        have q24 := Oom.fuse_left _ _ _ _ _ _ q12 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q13 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q27 := Oom.fuse_neg _ _ _ _ _ _ q26 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q23
                                                        have q28 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ)))) _ q17 q27
                                                        have q29 := Oom.fuse_cancel _ _ _ _ _ _ q18 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q31 := Oom.fuse_pos _ _ _ _ _ _ q30 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q28)
                                                        have q32 := Oom.fuse_neg _ _ _ _ _ _ q16 rfl rfl rfl true true q31
                                                        have q33 := Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (x s)) (Oom.dot (Int.ofNat 1) q13 Oom.dotZ)))) _ q10 q32
                                                        have q34 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L (x s)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q36 := Oom.fuse_pos _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q33)
                                                        have q37 := Oom.fuse_right _ _ _ _ _ _ q11 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        let q38 := Oom.V (max (span x) 1)
                                                        have q39 := Oom.fuse_left _ _ _ _ _ _ q37 q38 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q42 := Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ (max (span x) 1))
                                                        have q45 := fun (q43 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) q4 Oom.dotZ)))) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl)
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q4 q19 _ _ rfl) q43)
                                                        have q46 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q49 := Oom.fuse_pos _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q45)
                                                        have q50 := Oom.fuse_left _ _ _ _ _ _ q37 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q38 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q53 := Oom.fuse_neg _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q49
                                                        have q54 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 0) q19 Oom.dotZ)))) _ (And.left q42) q53
                                                        have q55 := Oom.fuse_cancel _ _ _ _ _ _ q46 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q54)
                                                        have q58 := Oom.fuse_neg _ _ _ _ _ _ q41 rfl rfl rfl false false q57
                                                        have q59 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q38 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                                          (@Eq.refl ℕ q2)) q58
                                                        have q60 := Oom.fuse_pos _ _ _ _ _ _ q9 rfl rfl rfl false _ q36 (Oom.FM.Forward.toHolds _ _ q59)
                                                        have q61 := fun (q1 : Nat.le q2 (x s)) => Oom.Laws.L_leRow _ _ q1 q60
                                                        exact Nat.lt_of_not_ge q61))
    (fun s => by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := 2 ^ max (span x) 1
                  have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                  have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                  have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                  have q8 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                  have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                  have q10 := Oom.fuse_pos _ _ _ _ _ _ q9 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 rfl))
                  have q11 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl false false q10
                  have q12 := Oom.Laws.V_max_lo _ _ _ (@Eq.refl ℕ (max (span x) 1))
                  have q13 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                  have q15 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                  have q16 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ Oom.miss_zero q15
                  have q17 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                  let q18 := Oom.V (max (span x) 1)
                  have q19 := Oom.fuse_cancel _ _ _ _ _ _ q17 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q21 := Oom.fuse_neg _ _ _ _ _ _ q20 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q16
                  have q22 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q18 (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)))) _ (And.right q12) q21
                  have q23 := Oom.fuse_cancel _ _ _ _ _ _ q7 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                  have q25 := Oom.fuse_pos _ _ _ _ _ _ q24 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q22)
                  have q26 := Oom.fuse_left _ _ _ _ _ _ q3 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                  have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) rfl
                  have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                  have q29 := Oom.fuse_neg _ _ _ _ _ _ q28 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q25
                  have q30 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) q18 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q2)) q29
                  have q31 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                  have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                  have q33 := Oom.fuse_pos _ _ _ _ _ _ q32 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q30)
                  have q35 := fun (q1 : Nat.le q2 1) => Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _
                    (Oom.Laws.L_leRow _ _ q1) q11 q33
                  exact Nat.lt_of_not_ge q35)) hx (const _ _)

end Cost

/-- Bit vector. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- Take low n bits in little endian order. -/
def bits (n : ℕ) (x : ℕ) : Bits n := fun i => x.testBit i

lemma card_bits : Nat.card (Bits n) = 2 ^ n := by
  unfold Bits; rw [Nat.card_fun, Oom.card_bool, Nat.card_fin]

def bitsEquiv (n : ℕ) : Fin (2 ^ n) ≃ Bits n :=
  Equiv.ofBijective (fun x => bits n x.val) (by
    have hc : Nat.card (Fin (2 ^ n)) = Nat.card (Bits n) := by (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 := 2 ^ n
                                                                let q3 := Nat.card (Fin q2)
                                                                have q4 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q2))
                                                                have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                have q6 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                let q7 := Oom.L q2
                                                                have q8 := Oom.fuse_left _ _ _ _ _ _ q6 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                let q9 := Oom.L q3
                                                                have q10 := Oom.fuse_cancel _ _ _ _ _ _ q8 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                have q16 := Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powTwo_up n q2 rfl))
                                                                have q17 := Oom.fuse_neg _ _ _ _ _ _ q11 rfl rfl rfl false false q16
                                                                let q19 := Oom.L (Nat.card (Fin n → Bool))
                                                                have q22 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q23 := Oom.fuse_left _ _ _ _ _ _ q22 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                have q28 := fun (q26 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) q7 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                                  (Oom.eq_bwd _ _ (@card_bits n))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q7 q19 _ _ rfl) q26)
                                                                have q29 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                have q32 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) (Oom.V n) Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                                  (@Eq.refl ℕ q2))
                                                                have q33 := Oom.fuse_pos _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q32
                                                                have q34 := Oom.fuse_left _ _ _ _ _ _ q22 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                have q37 := Oom.fuse_neg _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q33
                                                                have q38 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q28 q37)
                                                                have q39 := Oom.fuse_cancel _ _ _ _ _ _ q29 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                have q41 := Oom.fuse_pos _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q38
                                                                have q42 := Oom.fuse_neg _ _ _ _ _ _ q25 rfl rfl rfl true true q41
                                                                have q44 := Oom.fuse_cancel _ _ _ _ _ _ q29 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                have q48 := fun (q1 : Nat.lt (Nat.card (Fin n → Bool)) q3) => have q21 := (fun (q18 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot
                                                                  (Int.negSucc 0) q19 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q19 q9 _ _ rfl) q18) :);
                                                                  have q43 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q21 q42) :); have q46 := (Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                  (@Eq.refl Bool true) false _ Oom.miss_zero q43 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q9 (Oom.dot
                                                                                                                        (Int.ofNat 1) q7 Oom.dotZ)))) _ q4 q17 q46 :)
                                                                have q50 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@card_bits n))
                                                                have q56 := fun (q54 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) q7 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                                  (Oom.eq_bwd _ _ (Nat.card_fin q2))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q7 q9 _ _ rfl) q54)
                                                                have q57 := Oom.fuse_cancel _ _ _ _ _ _ q34 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                have q59 := Oom.fuse_neg _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q33
                                                                have q60 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q56 q59)
                                                                have q61 := Oom.fuse_pos _ _ _ _ _ _ q45 rfl rfl rfl true _ Oom.miss_zero q60
                                                                have q62 := Oom.fuse_left _ _ _ _ _ _ q22 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                have q65 := Oom.fuse_neg _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q61
                                                                have q68 := Oom.fuse_cancel _ _ _ _ _ _ q8 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                have q70 := Oom.fuse_neg _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q16
                                                                have q72 := fun (q49 : Nat.lt q3 (Nat.card (Fin n → Bool))) => have q53 := (fun (q51 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot
                                                                  (Int.negSucc 0) q9 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q49) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q9 q19 _ _ rfl) q51) :);
                                                                  have q66 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q53 q65) :); have q67 := (Oom.fuse_pos _ _ _ _ _ _ q40 rfl rfl rfl false _ Oom.miss_zero q66 :);
                                                                  (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q7 Oom.dotZ)))) _ q50 q70 q67 :)
                                                                exact Nat.le_antisymm (Nat.le_of_not_gt q48) (Nat.le_of_not_gt q72))
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, hc⟩
    intro x y h
    exact ext_low_fin x y n (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := Nat.clog 2 (2 ^ n)
                                 have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                 have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q12 := fun (q1 : Nat.lt n q2) => have q9 := (fun (q7 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ)))) => And.left
                                   (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q7) :); have q10 := (Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl false _ Oom.miss_zero
                                   (Oom.FM.Forward.toHolds _ _ q9) :); (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two n)) q10 :)
                                 exact Nat.le_of_not_gt q12)) (congrFun h))

/-- Decode natural number. -/
def ofBits (b : Bits n) : ℕ := ((bitsEquiv n).symm b).val

lemma ofBits_lt (b : Bits n) : ofBits b < 2 ^ n :=
  ((bitsEquiv n).symm b).isLt

@[simp] lemma bits_ofBits (b : Bits n) : bits n (ofBits b) = b :=
  (bitsEquiv n).apply_symm_apply b

lemma ofBits_bits (x : ℕ) (h : x < 2 ^ n) : ofBits (bits n x) = x :=
  congrArg Fin.val ((bitsEquiv n).symm_apply_apply ⟨x, h⟩)

lemma ofBits_bits_mod (x n : ℕ) : ofBits (bits n x) = x % 2 ^ n := by
  have h : bits n x = bits n (x % 2 ^ n) := by
    funext i; simp [bits, Nat.testBit_mod_two_pow]
  rw [h, ofBits_bits _ (Nat.mod_lt _ (by positivity))]

lemma Gates.toBits : Gates (bits n) 0 :=
  Makes.sub (by rintro _ ⟨⟨i, _⟩, rfl⟩; exact ⟨i.val, rfl⟩)

lemma Gates.fromBits : Gates (@ofBits n) 0 := by
  apply Makes.free
  rintro _ ⟨(i : ℕ), rfl⟩
  rcases lt_or_ge i n with hl | hg
  · let j : Fin n := ⟨i, hl⟩
    exact .inl ⟨⟨j, ()⟩, funext (fun b => (congrFun (bits_ofBits b) j).symm)⟩
  · exact .inr ⟨false, funext (fun b => (Nat.testBit_lt_two_pow (by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                     have q3 := Oom.fuse_right _ _ _ _ _ _ q2 (Oom.V n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (2 ^ n)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L (ofBits b)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                     have q8 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (2 ^ n)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q11 := Oom.fuse_pos _ _ _ _ _ _ q10 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powTwo_up n _ rfl))
                                                                     have q12 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl true true q11
                                                                     have q13 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q14 := Oom.fuse_right _ _ _ _ _ _ q13 (Oom.V i) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L (ofBits b)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q19 := fun (q17 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V i) (Oom.dot (Int.negSucc 0) (Oom.V n) Oom.dotZ)))) =>
                                                                       Oom.Laws.V_le _ _ hg (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q17)
                                                                     have q20 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V i) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q23 := Oom.fuse_pos _ _ _ _ _ _ q22 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q19)
                                                                     have q27 := Oom.fuse_right _ _ _ _ _ _ q2 (Oom.V i) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q28 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.L (2 ^ i)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                     have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L (ofBits b)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                     have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                     have q31 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V i) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                     have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 (Oom.L (2 ^ i)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                     have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                     have q34 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ i)) (Oom.dot (Int.negSucc 0) (Oom.V i) Oom.dotZ)))
                                                                       (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ i)))
                                                                     have q35 := Oom.fuse_pos _ _ _ _ _ _ q33 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q34
                                                                     have q36 := Oom.fuse_neg _ _ _ _ _ _ q30 rfl rfl rfl false false q35
                                                                     have q40 := fun (q1 : Nat.le (2 ^ i) (ofBits b)) => have q26 := (fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (ofBits b))
                                                                       (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ i)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q24) :);
                                                                       have q37 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q26 q36) :); have q38 := (Oom.fuse_pos _ _ _ _ _ _ q16 rfl rfl rfl true _ q23 q37 :);
                                                                       (Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (ofBits b)) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ n)) Oom.dotZ)))) _
                                                                          (And.left (Oom.Laws.L_ltRow _ _ (@ofBits_lt n b))) q12 q38 :)
                                                                     exact Nat.lt_of_not_ge q40))).symm)⟩

instance : Ready (Fin n) := by
  by_cases he : Nat.clog 2 n = 0
  · have : IsEmpty (Pin (Fin n)) := by
      change IsEmpty (Fin (Nat.clog 2 n))
      rw [he]
      infer_instance
    exact Ready.empty
  have hn : n ≠ 0 := by rintro rfl; exact he (by simp)
  apply Ready.of_test
  rw [width_fin]
  have hv (u : Bits (Nat.clog 2 n)) :
      (¬ n - 1 < ofBits u) ↔ Valid (Fin n) u := by
    constructor
    · exact fun h => ⟨⟨ofBits u, by omega⟩, bits_ofBits u⟩
    · rintro ⟨i, rfl⟩
      change ¬ _ < ofBits (bits _ i.val)
      rw [ofBits_bits _ (by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                             have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L i.val) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q5 := Oom.fuse_both _ _ _ _ _ _ q4 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             let q7 := Oom.L (2 ^ Nat.clog 2 n)
                             have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                             have q11 := Oom.fuse_right _ _ _ _ _ _ q10 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q12 := Oom.fuse_left _ _ _ _ _ _ q11 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L i.val) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q15 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ Nat.clog 2 n))
                             have q16 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V (Nat.clog 2 n)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q19 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.V (Nat.clog 2 n)) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q21 := Oom.Laws.V_clog_lo _ _ (@Eq.refl ℕ (Nat.clog 2 n))
                             have q22 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (Nat.clog 2 n)) (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ))) q21
                             have q23 := Oom.fuse_pos _ _ _ _ _ _ q20 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q22
                             have q24 := Oom.fuse_neg _ _ _ _ _ _ q18 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q23
                             have q25 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) (Oom.V (Nat.clog 2 n)) Oom.dotZ)))) _ q15 q24
                             have q26 := Oom.fuse_cancel _ _ _ _ _ _ q3 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q28 := Oom.fuse_pos _ _ _ _ _ _ q27 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q25)
                             have q29 := Oom.fuse_neg _ _ _ _ _ _ q14 rfl rfl rfl false false q28
                             have q33 := fun (q1 : Nat.le (2 ^ Nat.clog 2 n) i.val) => have q9 := (fun (q6 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L i.val) (Oom.dot (Int.negSucc 0) q7 Oom.dotZ)))) =>
                               Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q7 _ _ _ rfl) q6) :); have q30 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q9 q29) :);
                               have q31 := (Oom.fuse_pos _ _ _ _ _ _ q5 rfl rfl rfl true _ Oom.miss_zero q30 :); (And.left (Oom.Laws.L_ltRow _ _ (@Oom.fin_lt n i)) q31 :)
                             exact Nat.lt_of_not_ge q33))]
      omega
  have c : Cost (.own (Bits (Nat.clog 2 n))) (fun u => n - 1 < ofBits u)
      (16 * Nat.clog 2 n) := by
    have hp : n ≤ 2 ^ Nat.clog 2 n := by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                          have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                          let q4 := Oom.L (2 ^ Nat.clog 2 n)
                                          have q5 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                          have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                          have q7 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ Nat.clog 2 n))
                                          have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                          have q9 := Oom.fuse_right _ _ _ _ _ _ q8 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                          have q10 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.V (Nat.clog 2 n)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                          have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                                          have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                          have q13 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                            (@Oom.fuse_cancel _ _ _ _ _ _ q3 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_clog_lo n _ rfl)))
                                          have q14 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) (Oom.V (Nat.clog 2 n)) Oom.dotZ)))) _ q7 q13
                                          have q15 := Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q14)
                                          have q16 := fun (q1 : Nat.lt (2 ^ Nat.clog 2 n) n) => And.left (Oom.Laws.L_ltRow _ _ q1) q15
                                          exact Nat.le_of_not_gt q16)
    simpa using Cost.ltN (Nat.clog 2 n) (x := fun _ => n - 1)
      (fun _ => by omega) ofBits_lt (Cost.const _ _) Gates.fromBits
  exact ((c.map Gates.notProp).congr (fun u => propext (hv u))).le (by omega)

end OAI.NumberTheory.HeckeWeil.Flats
