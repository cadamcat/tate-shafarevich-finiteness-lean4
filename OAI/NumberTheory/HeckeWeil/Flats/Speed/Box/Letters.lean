-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Pins
public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Code

/-!
# Query bookkeeping

Optional tag queries, their satisfaction and count.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

variable {n w : ℕ} {I J : Type}

def Good (q : Query n w) : Prop := (called q).Valid
@[simp] lemma good_none : Good (n := n) (w := w) none := Call.valid_idle
@[simp] lemma good_some (q : Call n w) : Good (some q) ↔ q.Valid := Iff.rfl

def Pass (q : I → Query n w) := ∀ i, Good (q i)

def uses (q : I → Query n w) := pop (fun i => (q i).isSome)

lemma uses_eq [Fintype I] (q : I → Query n w) :
    uses q = ∑ i, if (q i).isSome then 1 else 0 := by
  simp only [uses, pop_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

lemma weight_eq [Fintype I] (z : SignType) (q : I → Query n w) :
    weight (z, q) = (z : ℚ) * check (Pass q) := by
  rw [weight, Pass, ← check_prod, cast_sign_prod]
  simp [check_cast, valid, Call.eval, Good]

def concat (q : I → Query n w) (r : J → Query n w) :
    I ⊕ J → Query n w := weld (fun _ => _) q r

lemma pass_concat (q : I → Query n w) (r : J → Query n w) :
    Pass (concat q r) ↔ Pass q ∧ Pass r :=
  ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩,
    by
      rintro ⟨a, b⟩ (i | j)
      · exact a i
      · exact b j⟩

lemma uses_concat [Finite I] [Finite J] (q : I → Query n w) (r : J → Query n w) :
    uses (concat q r) = uses q + uses r := by
  cases nonempty_fintype I
  cases nonempty_fintype J
  rw [uses_eq, Fintype.sum_sum_type, uses_eq, uses_eq]
  rfl

lemma pass_unit (q : Query n w) : Pass (fun _ : Unit => q) ↔ Good q :=
  ⟨fun h => h (), fun h _ => h⟩

lemma uses_unit (q : Call n w) : uses (fun _ : Unit => some q) = 1 := by simp [uses_eq]

lemma pass_pi (q : I → J → Query n w) :
    Pass (fun p : I × J => q p.1 p.2) ↔ ∀ i, Pass (q i) :=
  ⟨fun h i j => h (i, j), fun h p => h p.1 p.2⟩

lemma uses_pi [Fintype I] [Finite J] (q : I → J → Query n w) :
    uses (fun p : I × J => q p.1 p.2) = ∑ i, uses (q i) := by
  cases nonempty_fintype J
  simp only [uses_eq, Fintype.sum_prod_type]

variable {α : Type} [Bus α] [Finite (Pin α)]

def letter (h : width α ≤ w) (tag : Fin n → Fin n) (x y : Fin n → α) :
    Query n w :=
  some ⟨tag, fun i => enc h (x i), fun i => enc h (y i)⟩

lemma good_letter (h : width α ≤ w) (tag : Fin n → Fin n) (x y : Fin n → α) :
    Good (letter h tag x y) ↔ Function.Bijective tag ∧ ∀ i, y (tag i) = x i := by
  simp only [letter, good_some, Call.Valid, (enc_injective h).eq_iff]

section Extend
variable [Finite I] {p : ℕ}

def widen (q : I → Query n w) (j : Fin p) : Query n w :=
  if h : j.val < Nat.card I then q ((Finite.equivFin I).symm ⟨j.val, h⟩) else none

lemma widen_gates :
    Gates (widen (p := p) (I := I) (n := n) (w := w)) 0 := by
  unfold widen; (suffices q0 : (tally fun (i : Fin p) => if h : i.val < Nat.card I then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat (nat_lit 0) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    have q6 := @Cost.const (I → Query n w) (Query n w) instBusOption (Deck.own (I → Query n w)) none
                    have q8 := fun (q1 : Fin p) => have q4 := (fun (q2 : q1.val < Nat.card I) => @Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (I → Query n w) instBusForall) (DFunLike.coe (Equiv.symm (Finite.equivFin I)) ⟨q1.val, q2⟩) :);
                      (Cost.staticD _ _ _ _ _ q4 (fun (q5 : ¬q1.val < Nat.card I) => q6) :)
                    have q9 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin p) (Fin.fintype p)) _ _ _ _ q8
                    exact Cost.le q9 q0)); (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := @Finite.of_fintype (Fin p) (Fin.fintype p)
                                            let q3 := tally fun (i : Fin p) => if h : i.val < Nat.card I then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
                                            have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                            let q5 := @Oom.L (@Finset.sum (Fin p) ℕ _ (@Finset.univ (Fin p) (Fintype.ofFinite (Fin p))) (fun i => if h : i.val < Nat.card I then 0 else 0))
                                            have q6 := Oom.fuse_left _ _ _ _ _ _ q4 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                            have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                            let q9 := peak fun (i : Fin p) => if h : i.val < Nat.card I then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
                                            have q10 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin p) * q9))
                                            have q18 := fun (q11 : Fin p) => have q12 := (@dite_up (q11.val < Nat.card I) (Nat.decLt q11.val (Nat.card I)) (fun h => 0) (fun h => 0) :); have q14 := (fun (q13 : PLift
                                              (q11.val < Nat.card I)) => Nat.le_refl 0 :); have q16 := (fun (q15 : PLift ¬q11.val < Nat.card I) => Nat.le_refl 0 :); have q17 := (Oom.Push.maxi _ _ _ _ (peak_le q14) (peak_le q16) :);
                                              (Nat.le_trans q12 q17 :)
                                            have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                            have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                            have q22 := Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                            have q23 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 (Oom.L (max 0 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q26 := Oom.fuse_neg _ _ _ _ _ _ q25 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q22
                                            have q27 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                              (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max 0 0))) q26 q26
                                            have q28 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                            have q30 := Oom.fuse_pos _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q27)
                                            have q31 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 (Oom.L q9) (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                            have q34 := Oom.fuse_neg _ _ _ _ _ _ q33 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q30
                                            have q35 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q9) (Oom.dot (Int.ofNat 1) (Oom.L (max 0 0)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                              (peak_le q18)) q34
                                            have q36 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L q9) (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q38 := Oom.fuse_pos _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q35)
                                            let q39 := Oom.L (Nat.card (Fin p) * q9)
                                            let q40 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q39 Oom.dotZ)
                                            have q41 := Oom.FM.Forward.constImp (Oom.Miss false q40) _ q38
                                            have q42 := Oom.FM.Forward.lift2 (Oom.Miss false q40) _ _ (And.right (And.right q10)) (@Oom.FM.Forward.trivialImp _) q41
                                            have q43 := Oom.fuse_cancel _ _ _ _ _ _ q19 q39 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                            have q45 := Oom.fuse_pos _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q42)
                                            have q46 := Oom.fuse_left _ _ _ _ _ _ q4 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
                                            have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                            have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                            have q49 := Oom.fuse_neg _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q45
                                            have q50 := @Oom.sum_bound (Fin p) (Fintype.ofFinite (Fin p)) (fun i => if h : i.val < Nat.card I then 0 else 0)
                                            have q51 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) q39 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q50) q49
                                            have q52 := Oom.fuse_cancel _ _ _ _ _ _ q19 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                            have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                            have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q51)
                                            have q55 := Oom.fuse_neg _ _ _ _ _ _ q8 rfl rfl rfl false false q54
                                            have q57 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L q3) (Int.negSucc 0) (Int.ofNat 1) rfl
                                            have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                            have q61 := fun (q1 : Nat.lt 0 q3) => have q56 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q59 := (Oom.fuse_pos _ _ _ _ _ _ q58 (@Eq.refl Bool true)
                                              (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q56 :);
                                              (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) q5 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q3 _
                                                 (@Oom.eq_le q3 _ rfl)) q55 q59 :)
                                            exact Nat.le_of_not_gt q61)

lemma pass_widen (q : I → Query n w) (h : Nat.card I ≤ p) :
    Pass (widen (p := p) q) ↔ Pass q := by
  constructor
  · intro g i
    simpa [widen] using g ((Finite.equivFin I i).castLE h)
  · intro g i
    unfold widen
    split
    · exact g _
    · exact good_none

lemma uses_widen (q : I → Query n w) (h : Nat.card I ≤ p) :
    uses (widen (p := p) q) = uses q := by
  cases nonempty_fintype I
  rw [uses_eq, uses_eq]
  symm
  apply Fintype.sum_of_injective (fun i => (Finite.equivFin I i).castLE h)
    (Fin.castLE_injective h |>.comp (Finite.equivFin I).injective)
  · intro j out
    have : ¬ j.val < Nat.card I := by
      intro e
      exact out ⟨(Finite.equivFin I).symm ⟨j.val, e⟩, by simp⟩
    rw [widen, dif_neg this]
    simp
  · intro i
    have : ((Finite.equivFin I i).castLE h).val < Nat.card I := (Finite.equivFin I i).isLt
    rw [widen, dif_pos this]
    simp

end Extend

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
