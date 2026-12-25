-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire.Basic

/-!
# Circuit cost of validation; subtype and Option encodings

Some interface types we'll need as guess types. When compiling a proof
of circuit cost into an actual gadget, we'll want validation of encodings.
`Ready` specifies cheap validity testing (a strengthened form inductive through
products and Option). Thus e.g. we can build a guess bus out of various Ready
buses, validate the whole, and default if validation fails.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

/-- Validation of a bus encoding. -/
def Valid (α : Type) [Bus α] (u : Pin α → Bool) : Prop :=
  u ∈ Set.range (send (α := α))

def updated (α : Type) [Bus α] (u : Pin α → Bool) (p : Prop × Prop) : Prop × Prop :=
  (p.1 ∧ Valid α u, p.2 ∧ ∀ i, u i = false)

/-- Buses admitting linear gate cost validation, for use where a bus value is
to be *guessed*. Typically use with finite Pin. Strengthened for induction:
maintain two accumulator flags, validity and all-false. -/
class Ready (α : Type) [Bus α] : Prop where
  step : Gates (fun p : _ × _ => updated α p.1 p.2) (1024 * width α)

variable {σ ι α β : Type} [Bus α] [Bus β] {D : Deck σ} {k : ℕ}


lemma Ready.test [Ready α] :
    Gates (Valid α) (1024 * width α) := by
  have h : Gates (fun u => (updated α u (True, True)).1) (1024 * width α) := by (suffices q0 : 0 + 0 + 1024 * width α ≤ 1024 * width α from (by
                                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                                    rename_i qi1 qi2
                                                                                    have q1 := @Cost.const (Pin α → Bool) (Prop × Prop) instBusProd (Deck.own (Pin α → Bool)) (True, True)
                                                                                    have q2 := @Cost.pair _ _ _ _ _ _ _ _ (fun s => s) _ (@Cost.own (Pin α → Bool) instBusForall) q1
                                                                                    exact Cost.le (Cost.fst (Cost.map q2 (@step _ _ qi2))) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                                  rename_i qi1 _
                                                                                                                                                  let q2 := 1024 * width α
                                                                                                                                                  let q3 := 0 + 0 + q2
                                                                                                                                                  have q4 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                                                                                                                                                  have q5 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                                                                                                                  have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                                                                                  have q7 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                                                  have q8 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                                                  have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.negSucc 0)
                                                                                                                                                    (Int.ofNat 1) rfl
                                                                                                                                                  have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                                                                                  have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                                                  have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 1) (Int.negSucc 0)
                                                                                                                                                    (Int.ofNat 0) rfl
                                                                                                                                                  have q13 := Oom.fuse_pos _ _ _ _ _ _ q12 rfl rfl rfl true _ Oom.miss_zero
                                                                                                                                                    (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                                                                                                                  have q14 := Oom.fuse_neg _ _ _ _ _ _ q9 rfl rfl rfl false false q13
                                                                                                                                                  have q15 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.negSucc 0)
                                                                                                                                                    (Int.negSucc 0) rfl
                                                                                                                                                  have q16 := Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl false _ (Oom.miss_neg false
                                                                                                                                                    (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                                                                                                                  have q17 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                                                                                    (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q16
                                                                                                                                                  have q18 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                                                                                                                    (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                                                                                                                    (And.right q5) q14 q17
                                                                                                                                                  have q19 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                                                  have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.negSucc 0)
                                                                                                                                                    (Int.negSucc 0) rfl
                                                                                                                                                  have q21 := Oom.fuse_pos _ _ _ _ _ _ q20 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                                    (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                                                                                                    (Oom.FM.Forward.toHolds _ _ q18)
                                                                                                                                                  let q22 := Oom.L q3
                                                                                                                                                  let q23 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.ofNat 1)
                                                                                                                                                    (Oom.L q2) Oom.dotZ))
                                                                                                                                                  have q24 := Oom.FM.Forward.constImp (Oom.Miss false q23) _ q21
                                                                                                                                                  have q28 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                                                  have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                                                                  have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0)
                                                                                                                                                    (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                                                                  have q33 := fun (q1 : Nat.lt q2 q3) => have q27 := (fun (q25 : Oom.Miss true (Oom.dot
                                                                                                                                                    (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q22 (Oom.dot (Int.negSucc 0)
                                                                                                                                                    (Oom.L q2) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                                                                                                                                                    (@Oom.Order.step _ _ _ q22 _ _ rfl) q25) :); have q31 := (Oom.fuse_pos _ _ _ _ _ _ q30
                                                                                                                                                    (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero
                                                                                                                                                    (Oom.FM.Forward.toHolds _ _ q27) :);
                                                                                                                                                    (Oom.FM.Forward.lift2 (Oom.Miss false q23) _ _ (And.right q4) (@Oom.FM.Forward.trivialImp _) q24 q31 :)
                                                                                                                                                  exact Nat.le_of_not_gt q33)
  simpa [updated] using h

lemma tally_zero [Finite ι] : tally (fun _ : ι => 0) = 0 := by
  cases nonempty_fintype ι
  simp [tally_eq]

lemma Ready.empty [IsEmpty (Pin α)] : Ready α := by
  constructor
  by_cases h : Nonempty α
  · have hv u : Valid α u := ⟨h.some, Subsingleton.elim ..⟩
    rw [show updated α = fun _ p => p by funext u p; simp [updated, hv]]
    (suffices q0 : 0 ≤ 1024 * width α from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        have q1 := @Cost.own ((Pin α → Bool) × Prop × Prop) instBusProd
        exact Cost.le (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q1) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1 _
                                                                       have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                       have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                       have q4 := Oom.fuse_both _ _ _ _ _ _ q3 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                       have q7 := fun (q1 : Nat.lt (1024 * width α) 0) => have q5 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :);
                                                                         have q6 := (Oom.fuse_pos _ _ _ _ _ _ q4 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5 :); (Oom.Laws.L_zeroRow _ rfl q6 :)
                                                                       exact Nat.le_of_not_gt q7)
  · have hv u : ¬Valid α u := by rintro ⟨a, _⟩; exact h ⟨a⟩
    rw [show updated α = fun _ p => (False, p.2) by funext u p; simp [updated, hv]]
    (suffices q0 : 0 + 0 ≤ 1024 * width α from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        have q1 := @Cost.const ((Pin α → Bool) × Prop × Prop) Prop instBusProp (Deck.own ((Pin α → Bool) × Prop × Prop)) False
        have q2 := @Cost.own ((Pin α → Bool) × Prop × Prop) instBusProd
        have q3 := Cost.snd (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q2)
        exact Cost.le (Cost.pair q1 q3) q0)); (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 _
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
                                               have q20 := fun (q1 : Nat.lt (1024 * width α) (0 + 0)) => have q15 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q18 := (Oom.fuse_pos _ _ _ _ _ _ q17
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q15 :);
                                                 (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q2) q11 q14 q18 :)
                                               exact Nat.le_of_not_gt q20)

lemma Ready.of_test [Finite (Pin α)]
    (h : Gates (Valid α) (64 * width α)) : Ready α := by
  cases isEmpty_or_nonempty (Pin α)
  · exact .empty
  have hp : 1 ≤ width α := Nat.card_pos
  constructor
  unfold updated
  (suffices q0 : OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 64) * width α) + OfNat.ofNat (nat_lit 1) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Pin α) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + Nat.card (Pin α)) + OfNat.ofNat (nat_lit 1)) ≤ OfNat.ofNat (nat_lit 1024) * width α from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _
      have q1 := @Cost.own ((Pin α → Bool) × Prop × Prop) instBusProd
      have q2 := Cost.fst (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q1)
      have q3 := Cost.map (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q1) h
      have q4 := Cost.snd (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q1)
      have q7 := @Cost.const ((Pin α → Bool) × Prop × Prop) Bool instBusBool (Deck.own ((Pin α → Bool) × Prop × Prop)) false
      have q9 := fun (q5 : Pin α) => have q6 := (Cost.eval (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q1) q5 :); (Cost.map (Cost.pair q6 q7) (@Gates.eq_pin _ _ instFinitePinBool) :)
      have q10 := Cost.map (@Cost.lam _ _ _ qi2 _ _ _ _ q9) (@Gates.allFin _ qi2)
      have q11 := Cost.pair (Cost.map (Cost.pair q2 q3) Gates.andProp) (Cost.map (Cost.pair q4 q10) Gates.andProp)
      exact Cost.le q11 q0)); (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 qi2 _
                               let q2 := 64 * width α
                               let q3 := 0 + (0 + q2)
                               let q4 := q3 + 1
                               let q5 := tally fun (i : Pin α) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool
                               let q6 := q5 + Nat.card (Pin α)
                               let q7 := 0 + q6
                               let q8 := q7 + 1
                               let q9 := q4 + q8
                               have q10 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
                               let q11 := Oom.L q9
                               have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                               let q13 := Oom.L (width α)
                               have q14 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                               let q15 := Oom.L q4
                               have q16 := Oom.fuse_left _ _ _ _ _ _ q14 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q11 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.negSucc 6) rfl
                               have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                               have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                               have q23 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                               have q24 := And.right (And.right (@Oom.Laws.L_add_up _ _ q3 rfl))
                               have q25 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + q2)))
                               have q26 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2))
                               have q27 := Oom.fuse_cancel _ _ _ _ _ _ q12 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q28 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                               let q29 := Oom.L q2
                               have q30 := Oom.fuse_cancel _ _ _ _ _ _ q28 q29 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                               have q32 := Oom.fuse_neg _ _ _ _ _ _ q31 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q19 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                 (Int.ofNat 0))) rfl rfl rfl _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 64 rfl 6 rfl)))
                               have q33 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 7)
                               have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q38 := fun (q36 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ hp (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ _ q13 _ _ rfl) q36)
                               have q39 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q42 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q44 := Oom.fuse_pos _ _ _ _ _ _ q43 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                               have q45 := Oom.fuse_neg _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q44
                               have q46 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q38 q45)
                               have q47 := Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q46
                               have q48 := Oom.fuse_cancel _ _ _ _ _ _ q14 q29 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.negSucc 0) (Int.ofNat 6) (Int.negSucc 6) rfl
                               have q50 := Oom.fuse_neg _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q47
                               let q51 := Oom.dot (Int.ofNat 1) q13 Oom.dotZ
                               have q52 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q29 (Oom.dot (Int.ofNat 1) (Oom.L 64) q51)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                 (Oom.dot (Int.negSucc 0) q29 Oom.dotZ))) _ q26 q32 q50
                               have q53 := Oom.fuse_cancel _ _ _ _ _ _ q20 q29 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                               have q55 := Oom.fuse_pos _ _ _ _ _ _ q54 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q52)
                               have q56 := Oom.fuse_left _ _ _ _ _ _ q14 q29 (Int.ofNat 1) (Int.ofNat 1) rfl
                               let q57 := Oom.L (0 + q2)
                               have q58 := Oom.fuse_cancel _ _ _ _ _ _ q56 q57 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                               have q60 := Oom.fuse_neg _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q55
                               have q61 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q63 := Oom.fuse_pos _ _ _ _ _ _ q62 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                               have q64 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q57 q51))) _ q63
                               have q65 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q57 (Oom.dot (Int.ofNat 1) q29 Oom.dotZ)))) _ _ (And.right q25) q60 q64
                               have q66 := Oom.fuse_cancel _ _ _ _ _ _ q20 q57 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                               have q68 := Oom.fuse_pos _ _ _ _ _ _ q67 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q65)
                               have q69 := Oom.fuse_left _ _ _ _ _ _ q14 q57 (Int.ofNat 1) (Int.ofNat 1) rfl
                               let q70 := Oom.L q3
                               have q71 := Oom.fuse_cancel _ _ _ _ _ _ q69 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                               have q73 := Oom.fuse_neg _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q68
                               have q74 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q70 (Oom.dot (Int.ofNat 1) q57 Oom.dotZ)))) _ _ q24 q73 (@Oom.FM.Forward.constImp _ _ q63)
                               have q75 := Oom.fuse_cancel _ _ _ _ _ _ q20 q70 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                               have q77 := Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q74)
                               have q78 := Oom.fuse_left _ _ _ _ _ _ q14 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                               have q81 := Oom.fuse_neg _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q77
                               have q82 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q83 := Oom.fuse_right _ _ _ _ _ _ q82 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                               have q86 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 6)
                               have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q89 := Oom.fuse_pos _ _ _ _ _ _ q88 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                               have q90 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
                               have q93 := Oom.fuse_pos _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q89 q46
                               have q94 := Oom.fuse_neg _ _ _ _ _ _ q85 rfl rfl rfl false false q93
                               have q95 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.ofNat 1) q70 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q15 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q23 q81 q94
                               have q96 := Oom.fuse_pos _ _ _ _ _ _ q22 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q95)
                               have q97 := Oom.fuse_neg _ _ _ _ _ _ q18 rfl rfl rfl false false q96
                               have q98 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                               have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                               let q100 := Oom.L q8
                               have q101 := Oom.fuse_cancel _ _ _ _ _ _ q99 q100 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.negSucc 6) (Int.ofNat 3) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 3))
                               have q103 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
                               have q104 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
                               have q105 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q6))
                               let q107 := peak fun (i : Pin α) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool
                               let q108 := Oom.L (Nat.card (Pin α) * q107)
                               let q109 := Oom.L q107
                               have q112 := fun (q106 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q108 (Oom.dot (Int.ofNat 1) q109 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Pin α))) Oom.dotZ)))))
                                 (q110 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q108 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q107 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q108 _ _ _
                                 (@Oom.Order.step _ _ _ q109 _ _ rfl) rfl) q106) q110
                               have q113 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.L (Nat.card (Pin α))) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q114 := Oom.fuse_left _ _ _ _ _ _ q113 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q108 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q117 := Oom.fuse_left _ _ _ _ _ _ q19 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q118 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (Nat.card (Pin α))) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 q109 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q121 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@card_pin α qi1))
                               have q122 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Pin α))) q51)) q121
                               have q123 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.L (Nat.card (Pin α))) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q125 := Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q122
                               have q127 := fun (q126 : Pin α) => Nat.le_refl (0 + 0 + 2 * width Bool)
                               have q128 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 2 * width Bool))
                               have q131 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * width Bool))
                               have q133 := fun (q129 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 * width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1)
                                 (Oom.L 2) Oom.dotZ))))) (q130 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 * width Bool)) Oom.dotZ))) => And.left q131 (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q129) q130
                               have q134 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q135 := Oom.fuse_left _ _ _ _ _ _ q134 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 (Oom.L (2 * width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q138 := Oom.fuse_cancel _ _ _ _ _ _ q82 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q140 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q142 := Oom.fuse_pos _ _ _ _ _ _ q141 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                               have q143 := Oom.fuse_neg _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q142
                               have q144 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                 (Oom.eq_le _ _ width_bool)) q143
                               have q145 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q148 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                               have q150 := Oom.fuse_pos _ _ _ _ _ _ q149 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
                               have q151 := Oom.fuse_pos _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q150 (Oom.FM.Forward.toHolds _ _ q144)
                               have q152 := Oom.fuse_neg _ _ _ _ _ _ q137 rfl rfl rfl false false q151
                               have q153 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                               have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 (Oom.L (2 * width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q156 := Oom.fuse_neg _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
                               have q157 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q133 q152 q156)
                               have q158 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (2 * width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                               have q160 := Oom.fuse_pos _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q157
                               have q161 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L (2 * width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q162 := Oom.fuse_cancel _ _ _ _ _ _ q161 (Oom.L (0 + 0 + 2 * width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q164 := Oom.fuse_neg _ _ _ _ _ _ q163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q160
                               have q165 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                               have q166 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q169 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                               have q170 := Oom.fuse_pos _ _ _ _ _ _ q169 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                               have q171 := Oom.fuse_neg _ _ _ _ _ _ q168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q170
                               have q172 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q165) q171
                                 (@Oom.FM.Forward.constImp _ _ q63)
                               have q173 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q175 := Oom.fuse_pos _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q172)
                               have q176 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 2 * width Bool)) Oom.dotZ))) _ q175
                               have q177 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 2 * width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L (2 * width Bool)) Oom.dotZ)))) _ _
                                 (And.right (And.right q128)) q164 q176
                               have q178 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (0 + 0 + 2 * width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q180 := Oom.fuse_pos _ _ _ _ _ _ q179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q177)
                               have q181 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L (0 + 0 + 2 * width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 q109 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q184 := Oom.fuse_neg _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q180
                               have q185 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q109 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 2 * width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                 (peak_le q127)) q184
                               have q186 := Oom.fuse_pos _ _ _ _ _ _ q120 rfl rfl rfl true _ q125 (Oom.FM.Forward.toHolds _ _ q185)
                               have q187 := Oom.fuse_neg _ _ _ _ _ _ q116 rfl rfl rfl false false q186
                               have q188 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                               have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q191 := Oom.fuse_pos _ _ _ _ _ _ q190 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q46
                               have q192 := Oom.fuse_cancel _ _ _ _ _ _ q14 q108 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                               have q194 := Oom.fuse_neg _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q191
                               have q195 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q112 q187 q194)
                               have q196 := Oom.fuse_cancel _ _ _ _ _ _ q20 q108 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                               have q198 := Oom.fuse_pos _ _ _ _ _ _ q197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q195
                               have q199 := Oom.fuse_left _ _ _ _ _ _ q14 q108 (Int.ofNat 1) (Int.ofNat 1) rfl
                               let q200 := @Oom.L (@Finset.sum (Pin α) ℕ _ (@Finset.univ (Pin α) (Fintype.ofFinite (Pin α))) (fun i => 0 + 0 + 2 * width Bool))
                               have q201 := Oom.fuse_cancel _ _ _ _ _ _ q199 q200 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q203 := Oom.fuse_neg _ _ _ _ _ _ q202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q198
                               have q204 := @Oom.sum_bound (Pin α) (Fintype.ofFinite (Pin α)) (fun i => 0 + 0 + 2 * width Bool)
                               have q205 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q200 (Oom.dot (Int.ofNat 1) q108 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q204) q203
                               have q206 := Oom.fuse_cancel _ _ _ _ _ _ q20 q200 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                               have q208 := Oom.fuse_pos _ _ _ _ _ _ q207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q205)
                               have q209 := Oom.fuse_left _ _ _ _ _ _ q14 q200 (Int.ofNat 1) (Int.ofNat 1) rfl
                               let q210 := Oom.L q5
                               have q211 := Oom.fuse_cancel _ _ _ _ _ _ q209 q210 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q213 := Oom.fuse_neg _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q208
                               have q214 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q210 (Oom.dot (Int.ofNat 1) q200 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q5 _ (@Oom.eq_le q5 _ rfl)) q213
                               have q215 := Oom.fuse_cancel _ _ _ _ _ _ q20 q210 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                               have q217 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q214)
                               have q218 := Oom.fuse_left _ _ _ _ _ _ q14 q210 (Int.ofNat 1) (Int.ofNat 1) rfl
                               let q219 := Oom.L q6
                               have q220 := Oom.fuse_cancel _ _ _ _ _ _ q218 q219 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q222 := Oom.fuse_neg _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q217
                               have q223 := Oom.fuse_cancel _ _ _ _ _ _ q113 q219 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q225 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q226 := Oom.fuse_pos _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q122
                               have q227 := Oom.fuse_neg _ _ _ _ _ _ q224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q226
                               have q228 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q219 (Oom.dot (Int.ofNat 1) q210 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q219 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Pin α))) Oom.dotZ)))) _ q105 q222 q227
                               have q229 := Oom.fuse_cancel _ _ _ _ _ _ q20 q219 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                               have q231 := Oom.fuse_pos _ _ _ _ _ _ q230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q228)
                               have q232 := Oom.fuse_left _ _ _ _ _ _ q14 q219 (Int.ofNat 1) (Int.ofNat 1) rfl
                               let q233 := Oom.L q7
                               have q234 := Oom.fuse_cancel _ _ _ _ _ _ q232 q233 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                               have q236 := Oom.fuse_neg _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q231
                               have q237 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q233 (Oom.dot (Int.ofNat 1) q219 Oom.dotZ)))) _ _ (And.right q104) q236
                                 (@Oom.FM.Forward.constImp _ _ q63)
                               have q238 := Oom.fuse_cancel _ _ _ _ _ _ q20 q233 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                               have q240 := Oom.fuse_pos _ _ _ _ _ _ q239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q237)
                               have q241 := Oom.fuse_left _ _ _ _ _ _ q14 q233 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q242 := Oom.fuse_cancel _ _ _ _ _ _ q241 q100 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                               have q244 := Oom.fuse_neg _ _ _ _ _ _ q243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q240
                               have q245 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                               have q246 := Oom.fuse_cancel _ _ _ _ _ _ q188 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q248 := Oom.fuse_pos _ _ _ _ _ _ q247 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                               have q249 := Oom.fuse_pos _ _ _ _ _ _ q245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q248 q46
                               have q250 := Oom.fuse_cancel _ _ _ _ _ _ q83 q100 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                               have q252 := Oom.fuse_neg _ _ _ _ _ _ q251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q249
                               have q253 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q100 (Oom.dot (Int.ofNat 1) q233 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q100 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q103 q244 q252
                               have q254 := Oom.fuse_pos _ _ _ _ _ _ q102 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q253)
                               have q255 := Oom.fuse_left _ _ _ _ _ _ q14 q100 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q256 := Oom.fuse_cancel _ _ _ _ _ _ q255 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                               have q258 := Oom.fuse_neg _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q254
                               let q260 := Oom.L (1024 * width α)
                               have q263 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q264 := Oom.fuse_left _ _ _ _ _ _ q263 q260 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
                               have q267 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (1024 * width α))
                               have q268 := Oom.fuse_cancel _ _ _ _ _ _ q12 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q269 := Oom.fuse_left _ _ _ _ _ _ q268 (Oom.L 1024) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q270 := Oom.fuse_cancel _ _ _ _ _ _ q269 q260 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 0) (Int.negSucc 9) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
                               have q272 := Oom.fuse_neg _ _ _ _ _ _ q271 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q19 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                 (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1024 rfl 10 (@Eq.refl Bool true))))
                               have q273 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 11)
                               have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 (Oom.L 1024) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.negSucc 0) (Int.negSucc 9) (Int.negSucc 0) rfl
                               have q276 := Oom.fuse_pos _ _ _ _ _ _ q275 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1024 rfl 10 (@Eq.refl Bool true)))
                               let q277 := Oom.dot (Int.negSucc 0) q13 Oom.dotZ
                               have q278 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 9) Oom.dotU (Oom.dot (Int.ofNat 1) q260 q277))) _ q276
                               have q279 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q260 (Oom.dot (Int.negSucc 0) (Oom.L 1024) q277)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                 (Oom.dot (Int.negSucc 0) (Oom.L 1024) Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q277)) _ q267 q272 q278 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _
                                 (@Oom.fuse_both _ _ _ q277 q51 _ q20 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q46))
                               have q280 := Oom.fuse_cancel _ _ _ _ _ _ q19 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 q260 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 10) (Int.negSucc 9) (Int.ofNat 0) rfl
                               have q283 := Oom.fuse_pos _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q279)
                               have q284 := Oom.fuse_neg _ _ _ _ _ _ q266 rfl rfl rfl true true q283
                               have q286 := Oom.fuse_cancel _ _ _ _ _ _ q188 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q287 := Oom.fuse_cancel _ _ _ _ _ _ q286 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 8) (Int.negSucc 9) (Int.negSucc 0) rfl
                               have q291 := fun (q1 : Nat.lt (1024 * width α) q9) => have q262 := (fun (q259 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) q260 Oom.dotZ)))) => And.left
                                 (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q260 q11 _ _ rfl) q259) :); have q285 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q262 q284) :);
                                 have q289 := (Oom.fuse_pos _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q285 :);
                                 (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.ofNat 1) q15 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                    (Int.negSucc 0) q11 (Oom.dot (Int.ofNat 1) q100 Oom.dotZ)))) _ q10 q97 q258 q289 :)
                               exact Nat.le_of_not_gt q291)

lemma Ready.full [Finite (Pin α)] (h : ∀ u, Valid α u) : Ready α :=
  Ready.of_test (by rw [show Valid α = fun _ => True by ext; simp [h]]; (suffices q0 : 0 ≤ 64 * width α from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            rename_i qi1 _
                                                                            have q1 := @Cost.const (Pin α → Bool) Prop instBusProp (Deck.own (Pin α → Bool)) True
                                                                            exact Cost.le q1 q0)); (set_option backward.isDefEq.respectTransparency false in
                                                                                                    rename_i qi1 _
                                                                                                    have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                                    have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                    have q4 := Oom.fuse_both _ _ _ _ _ _ q3 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                                    have q7 := fun (q1 : Nat.lt (64 * width α) 0) => have q5 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :);
                                                                                                      have q6 := (Oom.fuse_pos _ _ _ _ _ _ q4 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5 :);
                                                                                                      (Oom.Laws.L_zeroRow _ rfl q6 :)
                                                                                                    exact Nat.le_of_not_gt q7))

instance : Ready Bool :=
  .full (fun u => ⟨u (), funext (fun | () => rfl)⟩)

instance : Ready Prop := by
  apply Ready.full
  intro u
  refine ⟨u (), ?_⟩
  funext i; cases i
  change @decide (u () = true) (Classical.propDecidable _) = _
  simp

instance : Ready Unit :=
  letI : IsEmpty (Pin Unit) := inferInstanceAs (IsEmpty Empty)
  Ready.empty

lemma Ready.equiv {δ : Type} (e : δ ≃ α) [Ready α] :
    @Ready δ (Bus.equiv e) := by
  let : Bus δ := Bus.equiv e
  have hv : Valid δ = Valid α := by
    ext u; constructor
    · rintro ⟨d, rfl⟩; exact ⟨e d, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨e.symm a, congrArg send (e.apply_symm_apply a)⟩
  constructor
  unfold updated
  rw [hv]
  exact Ready.step (α := α)

instance [Finite (Pin α)] [Finite (Pin β)] [Ready α] [Ready β] : Ready (α × β) := by
  let f (p : (Pin (α × β) → Bool) × (Prop × Prop)) :=
    updated α (fun i => p.1 (Sum.inl i))
      (updated β (fun j => p.1 (Sum.inr j)) p.2)
  constructor
  have h : Gates f (1024 * width (α × β)) := by
    unfold f
    (suffices q0 : (tally fun (i : Pin α) => OfNat.ofNat (nat_lit 0)) + ((tally fun (i : Pin β) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1024) * width β) + OfNat.ofNat
       (nat_lit 1024) * width α ≤ OfNat.ofNat (nat_lit 1024) * width (α × β) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4 qi5 qi6
        have q2 := @Cost.own ((Pin (α × β) → Bool) × Prop × Prop) instBusProd
        have q4 := fun (q1 : Pin α) => Cost.eval (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q2) (Sum.inl q1)
        have q7 := fun (q5 : Pin β) => Cost.eval (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q2) (Sum.inr q5)
        have q8 := Cost.pair (@Cost.lam _ _ _ qi4 _ _ _ _ q7) (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q2)
        have q9 := Cost.pair (@Cost.lam _ _ _ qi3 _ _ _ _ q4) (Cost.map q8 (@Ready.step _ _ qi6))
        exact Cost.le (Cost.map q9 (@Ready.step _ _ qi5)) q0)); simp only [tally_zero]; (set_option backward.isDefEq.respectTransparency false in
                                                                                         rename_i qi1 qi2 qi3 qi4 _ _
                                                                                         let q2 := 1024 * width (α × β)
                                                                                         let q3 := width β
                                                                                         let q4 := 1024 * q3
                                                                                         let q5 := 0 + 0 + q4
                                                                                         let q6 := 0 + q5
                                                                                         let q7 := width α
                                                                                         let q8 := q6 + 1024 * q7
                                                                                         let q10 := Oom.V q8
                                                                                         let q11 := Oom.V (1024 * q7)
                                                                                         let q12 := Oom.V q6
                                                                                         have q14 := fun (q9 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q11 (Oom.dot
                                                                                           (Int.ofNat 1) q12 Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q10 _ _ _
                                                                                           (@Oom.Order.step _ _ q12 q11 _ _ rfl) rfl) q9)
                                                                                         have q15 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                         let q16 := Oom.V q7
                                                                                         have q17 := Oom.fuse_right _ _ _ _ _ _ q15 q16 (Int.ofNat 1024) (Int.negSucc 1023) rfl
                                                                                         let q18 := Oom.V q3
                                                                                         have q19 := Oom.fuse_right _ _ _ _ _ _ q17 q18 (Int.ofNat 1024) (Int.negSucc 1023) rfl
                                                                                         have q20 := Oom.fuse_left _ _ _ _ _ _ q19 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                         have q21 := Oom.fuse_left _ _ _ _ _ _ q20 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                         have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                         have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                         have q24 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                         have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q16 (Int.negSucc 1023) (Int.ofNat 1024) rfl
                                                                                         have q26 := Oom.fuse_left _ _ _ _ _ _ q25 q18 (Int.negSucc 1023) (Int.negSucc 1023) rfl
                                                                                         have q27 := Oom.fuse_left _ _ _ _ _ _ q26 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                         have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                         have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                         let q31 := Oom.V q5
                                                                                         have q33 := fun (q30 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q31 (Oom.dot (Int.ofNat 1)
                                                                                           (Oom.V 0) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q12 _ _ _
                                                                                           (@Oom.Order.step _ _ _ q31 _ _ rfl) rfl) q30)
                                                                                         have q34 := Oom.fuse_right _ _ _ _ _ _ q15 q18 (Int.ofNat 1024) (Int.negSucc 1023) rfl
                                                                                         have q35 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                         have q36 := Oom.fuse_left _ _ _ _ _ _ q35 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                         have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q12 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                         have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                         have q39 := Oom.fuse_cancel _ _ _ _ _ _ q24 q18 (Int.negSucc 1023) (Int.ofNat 1024) rfl
                                                                                         have q40 := Oom.fuse_left _ _ _ _ _ _ q39 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                         have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q31 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                         have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                         have q43 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.V 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                         have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                         have q45 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _
                                                                                           (@Eq.refl ℕ 0)))
                                                                                         have q46 := Oom.fuse_pos _ _ _ _ _ _ q44 rfl rfl rfl true _ Oom.miss_zero q45
                                                                                         let q48 := Oom.V q4
                                                                                         have q50 := fun (q47 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 (Oom.dot (Int.ofNat 1) q48 (Oom.dot (Int.ofNat 1)
                                                                                           (Oom.V (0 + 0)) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q31 _ _ _
                                                                                           (@Oom.Order.step _ _ _ q48 _ _ rfl) rfl) q47)
                                                                                         have q51 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                         have q52 := Oom.fuse_left _ _ _ _ _ _ q51 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                         have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                         have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                         have q57 := fun (q55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0)) (Oom.dot (Int.ofNat 2)
                                                                                           (Oom.V 0) Oom.dotZ)))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q55)
                                                                                         have q58 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                                                         have q59 := Oom.fuse_left _ _ _ _ _ _ q58 (Oom.V 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                                                                                         have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 (Oom.V (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                         have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                         have q62 := Oom.fuse_neg _ _ _ _ _ _ q61 rfl rfl rfl false false q46
                                                                                         have q63 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q57 q62)
                                                                                         have q64 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                         have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                         have q66 := Oom.fuse_pos _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q63
                                                                                         have q67 := Oom.fuse_left _ _ _ _ _ _ q39 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                         have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q48 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                         have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                         have q70 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ q4) _ (@Eq.refl ℕ 1024)
                                                                                         have q71 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q48 (Oom.dot (Int.ofNat 1024) q18 Oom.dotZ))) q70
                                                                                         have q72 := Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q66 q71
                                                                                         have q73 := Oom.fuse_neg _ _ _ _ _ _ q54 rfl rfl rfl false false q72
                                                                                         have q74 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q50 q73)
                                                                                         have q75 := Oom.fuse_pos _ _ _ _ _ _ q42 rfl rfl rfl true _ q46 q74
                                                                                         have q76 := Oom.fuse_neg _ _ _ _ _ _ q38 rfl rfl rfl false false q75
                                                                                         have q77 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q33 q76)
                                                                                         have q78 := Oom.fuse_cancel _ _ _ _ _ _ q39 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                         have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                         have q80 := Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q77
                                                                                         have q81 := Oom.fuse_pos _ _ _ _ _ _ q29 rfl rfl rfl true _ q80 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_mul_l_up q7 _ _ rfl 1024 (@Eq.refl ℕ 1024)))
                                                                                         have q82 := Oom.fuse_neg _ _ _ _ _ _ q23 rfl rfl rfl false false q81
                                                                                         have q83 := Oom.fuse_cancel _ _ _ _ _ _ q24 q16 (Int.ofNat 1024) (Int.negSucc 1023) rfl
                                                                                         have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 q18 (Int.ofNat 1024) (Int.negSucc 1023) rfl
                                                                                         have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                         have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                                         let q88 := Oom.V q2
                                                                                         have q91 := Oom.fuse_right _ _ _ _ _ _ q15 q16 (Int.negSucc 1023) (Int.ofNat 1024) rfl
                                                                                         have q92 := Oom.fuse_right _ _ _ _ _ _ q91 q18 (Int.negSucc 1023) (Int.ofNat 1024) rfl
                                                                                         have q93 := Oom.fuse_left _ _ _ _ _ _ q92 q88 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                         have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                         have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                                         have q96 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 1024)
                                                                                         have q97 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1024)
                                                                                         have q98 := Oom.fuse_right _ _ _ _ _ _ q97 q16 (Int.negSucc 1023) (Int.ofNat 1) rfl
                                                                                         have q99 := Oom.fuse_right _ _ _ _ _ _ q98 q18 (Int.negSucc 1023) (Int.ofNat 1) rfl
                                                                                         let q100 := Oom.V (width (α × β))
                                                                                         have q101 := Oom.fuse_left _ _ _ _ _ _ q99 q100 (Int.negSucc 1023) (Int.negSucc 0) rfl
                                                                                         have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 q88 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                         have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                         have q104 := Oom.fuse_cancel _ _ _ _ _ _ q24 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                         have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q18 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                         have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 q100 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                         have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                         let q109 := Oom.V (q7 + q3)
                                                                                         have q110 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@width_prod _ _ _ _ qi3 qi4))
                                                                                         have q112 := fun (q108 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q100 (Oom.dot (Int.negSucc 0) q109 Oom.dotZ)))) =>
                                                                                           Oom.Laws.V_le _ _ q110 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q109 q100 _ _ rfl) q108)
                                                                                         have q113 := Oom.fuse_right _ _ _ _ _ _ q15 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                         have q114 := Oom.fuse_right _ _ _ _ _ _ q113 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                         have q115 := Oom.fuse_left _ _ _ _ _ _ q114 q109 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                         have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 q100 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                         have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                         have q120 := fun (q118 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q109 (Oom.dot (Int.negSucc 0) q18 (Oom.dot
                                                                                           (Int.negSucc 0) q16 Oom.dotZ))))) => Oom.Laws.V_add_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q109 _ _ _
                                                                                           (@Oom.Order.step _ _ q16 q18 _ _ rfl) rfl) q118)
                                                                                         have q121 := Oom.fuse_cancel _ _ _ _ _ _ q105 q109 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                         have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                         have q123 := Oom.fuse_pos _ _ _ _ _ _ q122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                           (Oom.FM.Forward.toHolds _ _ q120)
                                                                                         have q124 := Oom.fuse_neg _ _ _ _ _ _ q117 rfl rfl rfl false false q123
                                                                                         have q125 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q112 q124)
                                                                                         have q126 := Oom.fuse_pos _ _ _ _ _ _ q107 rfl rfl rfl true _ Oom.miss_zero q125
                                                                                         have q127 := Oom.fuse_neg _ _ _ _ _ _ q103 rfl rfl rfl false false q126
                                                                                         have q128 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q88 (Oom.dot
                                                                                           (Int.negSucc 1023) q100 Oom.dotZ)))) _ q96 q127
                                                                                         have q129 := Oom.fuse_cancel _ _ _ _ _ _ q84 q88 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                         have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                         have q131 := Oom.fuse_pos _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                           (Oom.FM.Forward.toHolds _ _ q128)
                                                                                         have q132 := Oom.fuse_neg _ _ _ _ _ _ q95 rfl rfl rfl false false q131
                                                                                         have q135 := fun (q1 : Nat.lt q2 q8) => have q90 := (fun (q87 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot
                                                                                           (Int.negSucc 0) q88 Oom.dotZ)))) => Oom.Laws.V_lt _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q88 q10 _ _ rfl) q87) :);
                                                                                           have q133 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q90 q132) :); have q134 := (Oom.fuse_pos _ _ _ _ _ _ q86 rfl rfl rfl false _
                                                                                           (Oom.miss_neg false (Int.negSucc 0) rfl) q133 :); (Oom.FM.Forward.lift1 _ _ q14 q82 q134 :)
                                                                                         exact Nat.le_of_not_gt q135)
  apply h.congr
  rintro ⟨u, p⟩
  apply Prod.ext
  · apply propext
    constructor
    · rintro ⟨⟨h, b, hb⟩, a, ha⟩
      exact ⟨h, (a, b), funext (fun | .inl i => congrFun ha i | .inr j => congrFun hb j)⟩
    · rintro ⟨h, ⟨a, b⟩, rfl⟩; exact ⟨⟨h, b, rfl⟩, a, rfl⟩
  · apply propext
    exact ⟨fun ⟨⟨h, hb⟩, ha⟩ => ⟨h, fun | .inl i => ha i | .inr j => hb j⟩,
      fun ⟨h, hz⟩ => ⟨⟨h, fun _ => hz _⟩, fun _ => hz _⟩⟩

instance {A : ι → Type} [∀ i, Bus (A i)] [∀ i, Ready (A i)] [Finite ι]
    [∀ i, Finite (Pin (A i))] : Ready (∀ i, A i) := by
  classical
  cases nonempty_fintype ι
  let f (s : Finset ι) (u : Pin (∀ i, A i) → Bool) (p : Prop × Prop) :=
    (p.1 ∧ ∀ i ∈ s, Valid (A i) (fun j => u ⟨i, j⟩),
     p.2 ∧ ∀ i ∈ s, ∀ j, u ⟨i, j⟩ = false)
  have h (s : Finset ι) :
      Gates (fun p : _ × _ => f s p.1 p.2) (1024 * ∑ i ∈ s, width (A i)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show f ∅ = fun _ p => p by funext u p; simp [f]]
      (suffices q0 : 0 ≤ 1024 * ∑ i ∈ ∅, width (A i) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 _ _ _ _
          have q1 := @Cost.own ((Pin ((i : ι) → A i) → Bool) × Prop × Prop) instBusProd
          exact Cost.le (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q1) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qi1 _ _ _ _
                                                                         have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                         have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                         have q4 := Oom.fuse_both _ _ _ _ _ _ q3 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                         have q7 := fun (q1 : Nat.lt (1024 * ∑ i ∈ ∅, width (A i)) 0) => have q5 := (Oom.FM.Forward.toHolds _ _ (And.right (@Oom.Laws.L_ltRow _ _ q1)) :);
                                                                           have q6 := (Oom.fuse_pos _ _ _ _ _ _ q4 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5 :); (Oom.Laws.L_zeroRow _ rfl q6 :)
                                                                         exact Nat.le_of_not_gt q7)
    | @insert i s hi ih =>
      have q : Gates (fun p : (Pin (∀ i, A i) → Bool) × _ =>
          updated (A i) (fun j => p.1 ⟨i, j⟩) (f s p.1 p.2))
          (1024 * ∑ j ∈ insert i s, width (A j)) := by
        (suffices q0 : (tally fun (i : Pin (A i)) => OfNat.ofNat (nat_lit 0)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1024) * ∑ i ∈ s, width (A i)) + OfNat.ofNat (nat_lit 1024) * width (A i) ≤ OfNat.ofNat
           (nat_lit 1024) * ∑ j ∈ insert i s, width (A j) from (by
            set_option backward.isDefEq.respectTransparency false in
            rename_i qi1 qi2 _ qi3 _
            have q2 := @Cost.own ((Pin ((i : ι) → A i) → Bool) × Prop × Prop) instBusProd
            have q4 := fun (q1 : Pin (A i)) => Cost.eval (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q2) (⟨i, q1⟩)
            have q5 := Cost.pair (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q2) (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q2)
            have q6 := Cost.pair (@Cost.lam _ _ _ (qi3 i) _ _ _ _ q4) (Cost.map q5 ih)
            exact Cost.le (Cost.map q6 (@Ready.step _ _ (qi2 i))) q0)); simp only [Finset.sum_insert hi, tally_zero]; (set_option backward.isDefEq.respectTransparency false in
                                                                                                                       rename_i qi1 _ _ _ _
                                                                                                                       let q2 := width (A i)
                                                                                                                       let q3 := ∑ i ∈ s, width (A i)
                                                                                                                       let q4 := q2 + q3
                                                                                                                       let q5 := 1024 * q4
                                                                                                                       let q6 := 0 + 0 + 1024 * q3
                                                                                                                       let q7 := 0 + q6
                                                                                                                       let q8 := q7 + 1024 * q2
                                                                                                                       let q10 := Oom.V q8
                                                                                                                       let q11 := Oom.V (1024 * q2)
                                                                                                                       let q12 := Oom.V q7
                                                                                                                       have q14 := fun (q9 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot
                                                                                                                         (Int.ofNat 1) q11 (Oom.dot (Int.ofNat 1) q12 Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                                                                                         (@Oom.Order.ins _ q10 _ _ _ (@Oom.Order.step _ _ q12 q11 _ _ rfl) rfl) q9)
                                                                                                                       have q15 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                                                       let q16 := Oom.V q2
                                                                                                                       have q17 := Oom.fuse_right _ _ _ _ _ _ q15 q16 (Int.ofNat 1024) (Int.negSucc 1023) rfl
                                                                                                                       let q18 := Oom.V q3
                                                                                                                       have q19 := Oom.fuse_right _ _ _ _ _ _ q17 q18 (Int.ofNat 1024) (Int.negSucc 1023) rfl
                                                                                                                       have q20 := Oom.fuse_left _ _ _ _ _ _ q19 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                       have q21 := Oom.fuse_left _ _ _ _ _ _ q20 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                       have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                       have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                                                       have q24 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                                                       have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q16 (Int.negSucc 1023) (Int.ofNat 1024) rfl
                                                                                                                       have q26 := Oom.fuse_left _ _ _ _ _ _ q25 q18 (Int.negSucc 1023) (Int.negSucc 1023) rfl
                                                                                                                       have q27 := Oom.fuse_left _ _ _ _ _ _ q26 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                       have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                       have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                                                       let q31 := Oom.V q6
                                                                                                                       have q33 := fun (q30 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot
                                                                                                                         (Int.ofNat 1) q31 (Oom.dot (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl
                                                                                                                         (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q12 _ _ _ (@Oom.Order.step _ _ _ q31 _ _ rfl) rfl) q30)
                                                                                                                       have q34 := Oom.fuse_right _ _ _ _ _ _ q15 q18 (Int.ofNat 1024) (Int.negSucc 1023) rfl
                                                                                                                       have q35 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                       have q36 := Oom.fuse_left _ _ _ _ _ _ q35 q31 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                                                                       have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q12 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                                       have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                                                       have q39 := Oom.fuse_cancel _ _ _ _ _ _ q24 q18 (Int.negSucc 1023) (Int.ofNat 1024) rfl
                                                                                                                       have q40 := Oom.fuse_left _ _ _ _ _ _ q39 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                       have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q31 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                                       have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                                       have q43 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.V 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                       have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                                                       have q45 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ))
                                                                                                                         (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 0)))
                                                                                                                       have q46 := Oom.fuse_pos _ _ _ _ _ _ q44 rfl rfl rfl true _ Oom.miss_zero q45
                                                                                                                       let q48 := Oom.V (1024 * q3)
                                                                                                                       have q50 := fun (q47 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 (Oom.dot
                                                                                                                         (Int.ofNat 1) q48 (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0)) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl
                                                                                                                         (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q31 _ _ _ (@Oom.Order.step _ _ _ q48 _ _ rfl) rfl) q47)
                                                                                                                       have q51 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                       have q52 := Oom.fuse_left _ _ _ _ _ _ q51 q48 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                                                                       have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                                       have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                                       have q57 := fun (q55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0)) (Oom.dot
                                                                                                                         (Int.ofNat 2) (Oom.V 0) Oom.dotZ)))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                                                                                         (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q55)
                                                                                                                       have q58 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                                                                                       have q59 := Oom.fuse_left _ _ _ _ _ _ q58 (Oom.V 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                                                                                                                       have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 (Oom.V (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                       have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                                                       have q62 := Oom.fuse_neg _ _ _ _ _ _ q61 rfl rfl rfl false false q46
                                                                                                                       have q63 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q57 q62)
                                                                                                                       have q64 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                       have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                                                       have q66 := Oom.fuse_pos _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                         (@Eq.refl Bool true) true _ Oom.miss_zero q63
                                                                                                                       have q67 := Oom.fuse_left _ _ _ _ _ _ q39 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                       have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q48 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                                       have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                                       have q70 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q48 (Oom.dot
                                                                                                                         (Int.ofNat 1024) q18 Oom.dotZ))) (@Oom.Laws.V_mul_l_up q3 _ _ rfl 1024 rfl)
                                                                                                                       have q71 := Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q66 q70
                                                                                                                       have q72 := Oom.fuse_neg _ _ _ _ _ _ q54 rfl rfl rfl false false q71
                                                                                                                       have q73 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q50 q72)
                                                                                                                       have q74 := Oom.fuse_pos _ _ _ _ _ _ q42 rfl rfl rfl true _ q46 q73
                                                                                                                       have q75 := Oom.fuse_neg _ _ _ _ _ _ q38 rfl rfl rfl false false q74
                                                                                                                       have q76 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q33 q75)
                                                                                                                       have q77 := Oom.fuse_cancel _ _ _ _ _ _ q39 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                       have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                                       have q79 := Oom.fuse_pos _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                         (@Eq.refl Bool true) true _ Oom.miss_zero q76
                                                                                                                       have q80 := Oom.fuse_pos _ _ _ _ _ _ q29 rfl rfl rfl true _ q79 (@Oom.FM.Forward.toHolds _ _
                                                                                                                         (@Oom.Laws.V_mul_l_up q2 _ _ rfl 1024 rfl))
                                                                                                                       have q81 := Oom.fuse_neg _ _ _ _ _ _ q23 rfl rfl rfl false false q80
                                                                                                                       have q82 := Oom.fuse_cancel _ _ _ _ _ _ q24 q16 (Int.ofNat 1024) (Int.negSucc 1023) rfl
                                                                                                                       have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q18 (Int.ofNat 1024) (Int.negSucc 1023) rfl
                                                                                                                       have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                                       have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ
                                                                                                                         (Int.negSucc 0))
                                                                                                                       let q87 := Oom.V q5
                                                                                                                       have q90 := Oom.fuse_right _ _ _ _ _ _ q15 q16 (Int.negSucc 1023) (Int.ofNat 1024) rfl
                                                                                                                       have q91 := Oom.fuse_right _ _ _ _ _ _ q90 q18 (Int.negSucc 1023) (Int.ofNat 1024) rfl
                                                                                                                       have q92 := Oom.fuse_left _ _ _ _ _ _ q91 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                       have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                                       have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                                                                       have q95 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ q5) _ (@Eq.refl ℕ 1024)
                                                                                                                       have q96 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1024)
                                                                                                                       have q97 := Oom.fuse_right _ _ _ _ _ _ q96 q16 (Int.negSucc 1023) (Int.ofNat 1) rfl
                                                                                                                       have q98 := Oom.fuse_right _ _ _ _ _ _ q97 q18 (Int.negSucc 1023) (Int.ofNat 1) rfl
                                                                                                                       let q99 := Oom.V q4
                                                                                                                       have q100 := Oom.fuse_left _ _ _ _ _ _ q98 q99 (Int.negSucc 1023) (Int.negSucc 0) rfl
                                                                                                                       have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 q87 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                       have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                                                       have q103 := Oom.fuse_cancel _ _ _ _ _ _ q24 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                       have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q18 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                       have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q99 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                                       have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                                       have q109 := fun (q107 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q99 (Oom.dot
                                                                                                                         (Int.negSucc 0) q18 (Oom.dot (Int.negSucc 0) q16 Oom.dotZ))))) => Oom.Laws.V_add_lo _ _ _ rfl
                                                                                                                         (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q99 _ _ _ (@Oom.Order.step _ _ q16 q18 _ _ rfl) rfl) q107)
                                                                                                                       have q110 := Oom.fuse_pos _ _ _ _ _ _ q106 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q109)
                                                                                                                       have q111 := Oom.fuse_neg _ _ _ _ _ _ q102 rfl rfl rfl false false q110
                                                                                                                       have q112 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q87 (Oom.dot
                                                                                                                         (Int.negSucc 1023) q99 Oom.dotZ)))) _ q95 q111
                                                                                                                       have q113 := Oom.fuse_cancel _ _ _ _ _ _ q83 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                                       have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                                       have q115 := Oom.fuse_pos _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                         (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q112)
                                                                                                                       have q116 := Oom.fuse_neg _ _ _ _ _ _ q94 rfl rfl rfl false false q115
                                                                                                                       have q119 := fun (q1 : Nat.lt q5 q8) => have q89 := (fun (q86 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                                                         (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q87 Oom.dotZ)))) => Oom.Laws.V_lt _ _ q1 (@Oom.Order.restore _ _ _ _
                                                                                                                         (@Oom.Order.step _ _ q87 q10 _ _ rfl) q86) :); have q117 := (Oom.FM.Forward.toHolds _ _
                                                                                                                         (Oom.FM.Forward.lift1 _ _ q89 q116) :); have q118 := (Oom.fuse_pos _ _ _ _ _ _ q85 rfl rfl rfl false _
                                                                                                                         (Oom.miss_neg false (Int.negSucc 0) rfl) q117 :); (Oom.FM.Forward.lift1 _ _ q14 q81 q118 :)
                                                                                                                       exact Nat.le_of_not_gt q119)
      exact q.congr (by simp [f, updated, and_assoc, and_comm, and_left_comm])
  constructor
  rw [width_pi, tally_eq]
  apply (h _).congr
  rintro ⟨u, p⟩
  have hv : Valid (∀ i, A i) u ↔ ∀ i, Valid (A i) (fun j => u ⟨i, j⟩) := by
    constructor
    · rintro ⟨a, rfl⟩ i; exact ⟨a i, rfl⟩
    · intro hh
      choose a ha using hh
      exact ⟨a, funext fun ⟨i, j⟩ => congrFun (ha i) j⟩
  have hz : (∀ i, u i = false) ↔ (∀ i j, u ⟨i, j⟩ = false) :=
    ⟨fun h _ _ => h _, fun h ⟨i, j⟩ => h i j⟩
  simp [f, updated, hv, hz]

section Subtype
variable {p : α → Prop}

instance : Bus {a // p a} := Bus.induce _ Subtype.val_injective
instance [Finite (Pin α)] : Finite (Pin {a // p a}) :=
  inferInstanceAs (Finite (Pin α))

lemma width_subtype : width {a // p a} = width α := rfl

lemma Gates.val : Gates (@Subtype.val _ p) 0 :=
  Cost.own {a // p a}

lemma Cost.subtype {x : σ → α} (hp : ∀ s, p (x s)) (h : Cost D x k) :
    Cost D (fun s => (⟨x s, hp s⟩ : {a // p a})) k := h

end Subtype

section Option

instance : Bus (Option α) where
  Pin := Option (Pin α)
  send
    | none, _ => false
    | some _, none => true
    | some a, some i => send a i
  inj := by
    rintro (_ | a) (_ | b) h
    · rfl
    · cases congrFun h none
    · cases congrFun h none
    exact congrArg some (Bus.inj (funext fun i => congrFun h (some i)))

instance [Finite (Pin α)] : Finite (Pin (Option α)) :=
  inferInstanceAs (Finite (Option (Pin α)))

lemma width_option [Finite (Pin α)] : width (Option α) = width α + 1 :=
  Finite.card_option

lemma Gates.someOpt : Gates (@some α) 0 := by
  apply Makes.free
  rintro _ ⟨_ | i, rfl⟩
  · exact .inr ⟨true, rfl⟩
  · exact .inl ⟨i, rfl⟩

lemma Gates.isSome : Gates (fun x : Option α => x.isSome) 0 :=
  Cost.zero_bool.mpr (.inl ⟨none, funext (by intro x; cases x <;> rfl)⟩)

lemma Cost.get {x : σ → Option α} (hp : ∀ s, (x s).isSome) (h : Cost D x k) :
    Cost D (fun s => (x s).get (hp s)) k := by
  apply h.makes.restrict
  rintro _ ⟨i, rfl⟩
  refine ⟨some i, funext fun s => ?_⟩
  suffices ∀ a : Option α, ∀ h, send a (some i) = send (a.get h) i from this _ _
  rintro (_ | a)
  · simp
  intro; rfl

lemma Gates.getD [Finite (Pin α)] :
    Gates (fun p : Option α × α => p.1.getD p.2) (4 * width α) := by
  have h : Gates (fun p : Option α × α =>
      if hp : p.1.isSome then p.1.get hp else p.2) (4 * width α) := by
    (suffices q0 : 0 + 0 + 0 + (0 + 0) + 4 * width α ≤ 4 * width α from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        have q1 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Option α × α) instBusProd)
        have q4 := fun (q2 : { s : Option α × α // Option.isSome s.1 = true }) => @Subtype.property (Option α × α) (fun s => Option.isSome s.1 = true) q2
        have q5 := @Cost.pull_zero _ ({ s : Option α × α // Option.isSome s.1 = true }) _ _ _ (fun s => s) (@Cost.own (Option α × α) instBusProd) Subtype.val
        have q6 := @Cost.pull_zero _ ({ s : Option α × α // ¬Option.isSome s.1 = true }) _ _ _ (fun s => s) (@Cost.own (Option α × α) instBusProd) Subtype.val
        have q7 := @Cost.ditePin _ _ _ _ 0 0 _ _ _ qi2 (fun s hp => Option.get s.1 hp) (fun s hp => s.2) (Cost.map (Cost.map q1 (@isSome α qi1)) true_eq) (Cost.get q4 (Cost.fst q5)) (Cost.snd q6)
        exact Cost.le q7 q0)); (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 _
                                let q2 := 4 * width α
                                let q3 := 0 + 0 + 0 + (0 + 0) + q2
                                have q4 := And.right (And.right (@Oom.Laws.L_add_up _ q2 q3 rfl))
                                have q5 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0 + (0 + 0)))
                                have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                have q7 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q8 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L (0 + 0 + 0 + (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                have q10 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                have q14 := Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                have q15 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q18 := Oom.fuse_neg _ _ _ _ _ _ q17 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q14
                                have q19 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q20 := Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                have q21 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q20
                                have q22 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q10) q18 q21
                                have q23 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                have q25 := Oom.fuse_pos _ _ _ _ _ _ q24 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q22)
                                have q26 := Oom.fuse_neg _ _ _ _ _ _ q9 rfl rfl rfl false false q25
                                have q27 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
                                have q28 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                have q30 := Oom.fuse_neg _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q14
                                have q31 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q32 := Oom.fuse_pos _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q22)
                                have q33 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q32
                                have q34 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q27) q30 q33
                                have q35 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                have q37 := Oom.fuse_pos _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q34)
                                have q38 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0 + (0 + 0))) Oom.dotZ))) _ q37
                                have q39 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0 + (0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)))) _ _ (And.right
                                  (And.right q5)) q26 q38
                                have q40 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (0 + 0 + 0 + (0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                have q42 := Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q39)
                                let q43 := Oom.L q3
                                let q44 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.ofNat 1) (Oom.L q2) Oom.dotZ))
                                have q45 := Oom.FM.Forward.constImp (Oom.Miss false q44) _ q42
                                have q49 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q54 := fun (q1 : Nat.lt q2 q3) => have q48 := (fun (q46 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ)))) => And.left
                                  (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q43 _ _ rfl) q46) :); have q52 := (Oom.fuse_pos _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                  (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q48) :); (Oom.FM.Forward.lift2 (Oom.Miss false q44) _ _ q4 (@Oom.FM.Forward.trivialImp _) q45 q52 :)
                                exact Nat.le_of_not_gt q54)
  exact h.congr (by rintro ⟨_ | a, b⟩ <;> rfl)

instance [Finite (Pin α)] [Ready α] : Ready (Option α) := by
  constructor
  have h : Gates (fun p : (Pin (Option α) → Bool) × (Prop × Prop) =>
      let q := updated α (fun i => p.1 (some i)) (True, True)
      (p.2.1 ∧ (if p.1 none then q.1 else q.2), p.2.2 ∧ p.1 none = false ∧ q.2))
      (1024 * width (Option α)) := by
    (suffices q0 : (tally fun (i : Pin α) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1024) * width α + (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat
       (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width Prop) + OfNat.ofNat (nat_lit 1) + (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
       (nat_lit 2) * width Bool + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))) ≤ OfNat.ofNat (nat_lit 1024) * width (Option α) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _ qi2 qi3
        have q2 := @Cost.own ((Pin (Option α) → Bool) × Prop × Prop) instBusProd
        have q4 := fun (q1 : Pin α) => Cost.eval (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q2) (some q1)
        have q5 := @Cost.const ((Pin (Option α) → Bool) × Prop × Prop) (Prop × Prop) instBusProd (Deck.own ((Pin (Option α) → Bool) × Prop × Prop)) (True, True)
        have q6 := Cost.map (Cost.pair (@Cost.lam _ _ _ qi2 _ _ _ _ q4) q5) (@Ready.step _ _ qi3)
        have q7 := @Cost.weaken _ _ _ (Prop × Prop) _ instBusProd _ (fun s => s) q2 (fun s => updated α (fun i => s.1 (some i)) (True, True))
        have q8 := Cost.map (Cost.eval (Cost.fst q7) none) Gates.true_eq
        have q9 := @Cost.itePin _ _ _ _ _ _ _ _ _ _ _ instFinitePinProp q8 (@Cost.fst _ _ Prop Prop _ _ _ _ (@Cost.last _ _ _ _ _)) (@Cost.snd _ _ Prop Prop _ _ _ _ (@Cost.last _ _ _ _ _))
        have q10 := Cost.pair (Cost.fst (@Cost.snd _ _ _ _ _ _ _ _ q7)) q9
        have q11 := @Cost.const ((Pin (Option α) → Bool) × Prop × Prop) Bool instBusBool (Deck.add (Deck.own ((Pin (Option α) → Bool) × Prop × Prop)) fun s => updated α (fun i => s.1 (some i)) (True, True)) false
        have q12 := Cost.map (Cost.pair (Cost.eval (Cost.fst q7) none) q11) (@Gates.eq_pin _ _ instFinitePinBool)
        have q13 := @Cost.last ((Pin (Option α) → Bool) × Prop × Prop) (Prop × Prop) instBusProd (Deck.own ((Pin (Option α) → Bool) × Prop × Prop)) (fun s => updated α (fun i => s.1 (some i)) (True, True))
        have q14 := Cost.map (Cost.pair q12 (Cost.snd q13)) Gates.andProp
        have q15 := Cost.pair (@Cost.snd _ _ Prop Prop _ _ _ _ (@Cost.snd _ _ _ _ _ _ _ _ q7)) q14
        have q16 := Cost.pair (Cost.map q10 Gates.andProp) (Cost.map q15 Gates.andProp)
        exact Cost.le (Cost.bind q6 q16) q0)); simp only [tally_zero]; (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1 _ qi2 _
                                                                        let q2 := width (Option α)
                                                                        let q3 := 1024 * q2
                                                                        let q4 := width α
                                                                        let q5 := 0 + 0 + 1024 * q4
                                                                        let q6 := q5 + (0 + (0 + 0 + (0 + 0) + 4 * width Prop) + 1 + (0 + (0 + 0 + 2 * width Bool + 0 + 1) + 1))
                                                                        let q8 := Oom.V q6
                                                                        let q9 := Oom.V q5
                                                                        have q11 := fun (q7 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) (Oom.V
                                                                          (0 + (0 + 0 + (0 + 0) + 4 * width Prop) + 1 + (0 + (0 + 0 + 2 * width Bool + 0 + 1) + 1))) (Oom.dot (Int.ofNat 1) q9 Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl
                                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q8 _ _ _ (@Oom.Order.step _ _ q9 _ _ _ rfl) rfl) q7)
                                                                        have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                        let q13 := Oom.V q4
                                                                        have q14 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.ofNat 1024) (Int.negSucc 1023) rfl
                                                                        have q15 := Oom.fuse_left _ _ _ _ _ _ q14 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q16 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.V (0 + (0 + 0 + (0 + 0) + 4 * width Prop) + 1 + (0 + (0 + 0 + 2 * width Bool + 0 + 1) + 1))) (Int.ofNat 1)
                                                                          (Int.ofNat 1) rfl
                                                                        have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) rfl
                                                                        have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                        have q20 := Oom.fuse_left _ _ _ _ _ _ q19 q13 (Int.negSucc 1023) (Int.negSucc 1023) rfl
                                                                        have q21 := Oom.fuse_left _ _ _ _ _ _ q20 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V (0 + (0 + 0 + (0 + 0) + 4 * width Prop) + 1 + (0 + (0 + 0 + 2 * width Bool + 0 + 1) + 1))) (Int.ofNat 1)
                                                                          (Int.negSucc 0) rfl
                                                                        have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) rfl
                                                                        let q25 := Oom.V (1024 * q4)
                                                                        have q27 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q9 (Oom.dot (Int.ofNat 1) q25 (Oom.dot (Int.ofNat 1) (Oom.V
                                                                          (0 + 0)) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q9 _ _ _ (@Oom.Order.step _ _ _ q25 _ _ rfl) rfl) q24)
                                                                        have q28 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q29 := Oom.fuse_left _ _ _ _ _ _ q28 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q9 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q32 := Oom.fuse_cancel _ _ _ _ _ _ q19 q13 (Int.negSucc 1023) (Int.ofNat 1024) rfl
                                                                        have q33 := Oom.fuse_left _ _ _ _ _ _ q32 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q25 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q38 := fun (q36 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0)) (Oom.dot (Int.ofNat 2) (Oom.V 0) Oom.dotZ)))) =>
                                                                          Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q36)
                                                                        have q39 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                                        have q40 := Oom.fuse_left _ _ _ _ _ _ q39 (Oom.V 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                                                                        have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.V (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q43 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q45 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 0)))
                                                                        have q46 := Oom.fuse_pos _ _ _ _ _ _ q44 rfl rfl rfl true _ Oom.miss_zero q45
                                                                        have q47 := Oom.fuse_neg _ _ _ _ _ _ q42 rfl rfl rfl false false q46
                                                                        have q48 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q38 q47)
                                                                        have q49 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q51 := Oom.fuse_pos _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q48
                                                                        have q52 := Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ q51 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_mul_l_up q4 _ _ rfl 1024 rfl))
                                                                        have q53 := Oom.fuse_neg _ _ _ _ _ _ q31 rfl rfl rfl false false q52
                                                                        have q54 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q27 q53)
                                                                        have q55 := Oom.fuse_cancel _ _ _ _ _ _ q32 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                        have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q54
                                                                        have q60 := fun (q58 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V
                                                                          (0 + (0 + 0 + (0 + 0) + 4 * width Prop) + 1 + (0 + (0 + 0 + 2 * width Bool + 0 + 1) + 1))) (Oom.dot (Int.ofNat 1) (Oom.V (0 + (0 + 0 + 2 * width Bool + 0 + 1) + 1))
                                                                          (Oom.dot (Int.ofNat 1) (Oom.V (0 + (0 + 0 + (0 + 0) + 4 * width Prop) + 1)) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                                          (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q58)
                                                                        have q61 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.V (0 + (0 + 0 + (0 + 0) + 4 * width Prop) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q62 := Oom.fuse_left _ _ _ _ _ _ q61 (Oom.V (0 + (0 + 0 + 2 * width Bool + 0 + 1) + 1)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                        have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.V (0 + (0 + 0 + (0 + 0) + 4 * width Prop) + 1 + (0 + (0 + 0 + 2 * width Bool + 0 + 1) + 1))) (Int.negSucc 0)
                                                                          (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
                                                                        have q65 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q66 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.V (0 + (0 + 0 + (0 + 0) + 4 * width Prop))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 (Oom.V (0 + (0 + 0 + (0 + 0) + 4 * width Prop) + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                                        have q69 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                        have q71 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                                                                        have q72 := Oom.fuse_pos _ _ _ _ _ _ q70 rfl rfl rfl true _ Oom.miss_zero q71
                                                                        have q75 := fun (q73 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + (0 + 0) + 4 * width Prop))) (Oom.dot (Int.ofNat 1)
                                                                          (Oom.V (0 + 0 + (0 + 0) + 4 * width Prop)) (Oom.dot (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                                          (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q73)
                                                                        have q76 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q77 := Oom.fuse_left _ _ _ _ _ _ q76 (Oom.V (0 + 0 + (0 + 0) + 4 * width Prop)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 (Oom.V (0 + (0 + 0 + (0 + 0) + 4 * width Prop))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                                        have q82 := fun (q80 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + (0 + 0) + 4 * width Prop)) (Oom.dot (Int.ofNat 1) (Oom.V
                                                                          (4 * width Prop)) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0 + (0 + 0))) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
                                                                          (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q80)
                                                                        have q83 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.V (0 + 0 + (0 + 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q84 := Oom.fuse_left _ _ _ _ _ _ q83 (Oom.V (4 * width Prop)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                        have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 (Oom.V (0 + 0 + (0 + 0) + 4 * width Prop)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                                        have q89 := fun (q87 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + (0 + 0))) (Oom.dot (Int.ofNat 2) (Oom.V
                                                                          (0 + 0)) Oom.dotZ)))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q87)
                                                                        have q90 := Oom.fuse_left _ _ _ _ _ _ q39 (Oom.V (0 + 0)) (Int.ofNat 2) (Int.ofNat 1) rfl
                                                                        have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 (Oom.V (0 + 0 + (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q93 := Oom.fuse_neg _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q51
                                                                        have q94 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q89 q93)
                                                                        have q95 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V (0 + 0 + (0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q97 := Oom.fuse_pos _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q94
                                                                        have q98 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (4 * width Prop)) _ (@Eq.refl ℕ 4)
                                                                        have q99 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                                                        have q100 := Oom.fuse_left _ _ _ _ _ _ q99 (Oom.V (width Prop)) (Int.ofNat 4) (Int.ofNat 1) rfl
                                                                        have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 (Oom.V (4 * width Prop)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 0) rfl
                                                                        have q103 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V (width Prop)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                        have q105 := Oom.fuse_cancel _ _ _ _ _ _ q65 (Oom.V (width Prop)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q107 := Oom.fuse_neg _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q72
                                                                        have q108 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (width Prop)) (Oom.dot (Int.ofNat 1)
                                                                          (Oom.V 1) Oom.dotZ)))) _ (Oom.Laws.V_le _ _ (Oom.eq_le _ _ width_prop)) q107
                                                                        have q109 := Oom.fuse_pos _ _ _ _ _ _ q104 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q108)
                                                                        have q110 := Oom.fuse_neg _ _ _ _ _ _ q102 rfl rfl rfl false false q109
                                                                        have q111 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (4 * width Prop)) (Oom.dot (Int.ofNat 4) (Oom.V
                                                                          (width Prop)) Oom.dotZ)))) _ q98 q110
                                                                        have q112 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.V (0 + 0 + (0 + 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 (Oom.V (4 * width Prop)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q115 := Oom.fuse_pos _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q97 (Oom.FM.Forward.toHolds _ _ q111)
                                                                        have q116 := Oom.fuse_neg _ _ _ _ _ _ q86 rfl rfl rfl false false q115
                                                                        have q117 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q82 q116)
                                                                        have q118 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.V (0 + 0 + (0 + 0) + 4 * width Prop)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q121 := Oom.fuse_pos _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q46 q117
                                                                        have q122 := Oom.fuse_neg _ _ _ _ _ _ q79 rfl rfl rfl false false q121
                                                                        have q123 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q75 q122)
                                                                        have q124 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q125 := Oom.fuse_cancel _ _ _ _ _ _ q124 (Oom.V (0 + (0 + 0 + (0 + 0) + 4 * width Prop))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.negSucc 4) (Int.ofNat 4) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                        have q127 := Oom.fuse_pos _ _ _ _ _ _ q126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q72 q123
                                                                        have q128 := Oom.fuse_neg _ _ _ _ _ _ q68 rfl rfl rfl false false q127
                                                                        have q129 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + (0 + 0) + 4 * width Prop) + 1)) (Oom.dot
                                                                          (Int.ofNat 1) (Oom.V (0 + (0 + 0 + (0 + 0) + 4 * width Prop))) (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q128
                                                                        have q130 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V (0 + (0 + 0 + (0 + 0) + 4 * width Prop) + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q132 := Oom.fuse_pos _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q129)
                                                                        have q135 := fun (q133 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + 2 * width Bool + 0 + 1))) (Oom.dot (Int.ofNat 1)
                                                                          (Oom.V (0 + 0 + 2 * width Bool + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                                          (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q133)
                                                                        have q138 := fun (q136 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + 2 * width Bool)) (Oom.dot (Int.ofNat 1) (Oom.V
                                                                          (2 * width Bool)) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0)) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
                                                                          (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q136)
                                                                        have q139 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q140 := Oom.fuse_left _ _ _ _ _ _ q139 (Oom.V (2 * width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 (Oom.V (0 + 0 + 2 * width Bool)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                        have q143 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (2 * width Bool)) _ (@Eq.refl ℕ 2)
                                                                        have q144 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                        have q146 := Oom.fuse_cancel _ _ _ _ _ _ q65 (Oom.V (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q148 := Oom.fuse_neg _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q72
                                                                        have q149 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (width Bool)) (Oom.dot (Int.ofNat 1)
                                                                          (Oom.V 1) Oom.dotZ)))) _ (Oom.Laws.V_le _ _ (Oom.eq_le _ _ width_bool)) q148
                                                                        have q150 := Oom.fuse_pos _ _ _ _ _ _ q145 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q149)
                                                                        have q151 := Oom.fuse_left _ _ _ _ _ _ q39 (Oom.V (width Bool)) (Int.ofNat 2) (Int.ofNat 1) rfl
                                                                        have q152 := Oom.fuse_cancel _ _ _ _ _ _ q151 (Oom.V (2 * width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 0) rfl
                                                                        have q154 := Oom.fuse_neg _ _ _ _ _ _ q153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q150
                                                                        have q155 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (2 * width Bool)) (Oom.dot (Int.ofNat 2) (Oom.V
                                                                          (width Bool)) Oom.dotZ)))) _ q143 q154
                                                                        have q156 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q157 := Oom.fuse_cancel _ _ _ _ _ _ q156 (Oom.V (2 * width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q159 := Oom.fuse_pos _ _ _ _ _ _ q158 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q51 (Oom.FM.Forward.toHolds _ _ q155)
                                                                        have q160 := Oom.fuse_neg _ _ _ _ _ _ q142 rfl rfl rfl false false q159
                                                                        have q161 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q138 q160)
                                                                        have q162 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.V (0 + 0 + 2 * width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q164 := Oom.fuse_pos _ _ _ _ _ _ q163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q46 q161
                                                                        have q165 := Oom.fuse_left _ _ _ _ _ _ q76 (Oom.V (0 + 0 + 2 * width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 (Oom.V (0 + 0 + 2 * width Bool + 0)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                        have q168 := Oom.fuse_neg _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q164
                                                                        have q169 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + 2 * width Bool + 0)) (Oom.dot (Int.ofNat 1)
                                                                          (Oom.V (0 + 0 + 2 * width Bool)) (Oom.dot (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q168
                                                                        have q170 := Oom.fuse_cancel _ _ _ _ _ _ q124 (Oom.V (0 + 0 + 2 * width Bool + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                        have q172 := Oom.fuse_pos _ _ _ _ _ _ q171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q72 (Oom.FM.Forward.toHolds _ _ q169)
                                                                        have q173 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.V (0 + 0 + 2 * width Bool + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 (Oom.V (0 + 0 + 2 * width Bool + 0 + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                        have q176 := Oom.fuse_neg _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q172
                                                                        have q177 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + 2 * width Bool + 0 + 1)) (Oom.dot
                                                                          (Int.ofNat 1) (Oom.V (0 + 0 + 2 * width Bool + 0)) (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q176
                                                                        have q178 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.V (0 + 0 + 2 * width Bool + 0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q180 := Oom.fuse_pos _ _ _ _ _ _ q179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q46 (Oom.FM.Forward.toHolds _ _ q177)
                                                                        have q181 := Oom.fuse_left _ _ _ _ _ _ q76 (Oom.V (0 + 0 + 2 * width Bool + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 (Oom.V (0 + (0 + 0 + 2 * width Bool + 0 + 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                        have q184 := Oom.fuse_neg _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q180
                                                                        have q185 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q135 q184)
                                                                        have q186 := Oom.fuse_cancel _ _ _ _ _ _ q124 (Oom.V (0 + (0 + 0 + 2 * width Bool + 0 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.negSucc 3) (Int.ofNat 3) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                        have q188 := Oom.fuse_pos _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q72 q185
                                                                        have q189 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.V (0 + (0 + 0 + 2 * width Bool + 0 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 (Oom.V (0 + (0 + 0 + 2 * width Bool + 0 + 1) + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                                        have q192 := Oom.fuse_neg _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q188
                                                                        have q193 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + 2 * width Bool + 0 + 1) + 1)) (Oom.dot
                                                                          (Int.ofNat 1) (Oom.V (0 + (0 + 0 + 2 * width Bool + 0 + 1))) (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q192
                                                                        have q194 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.V (0 + (0 + 0 + (0 + 0) + 4 * width Prop) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 (Oom.V (0 + (0 + 0 + 2 * width Bool + 0 + 1) + 1)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                        have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.negSucc 8) (Int.ofNat 4) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                                        have q197 := Oom.fuse_pos _ _ _ _ _ _ q196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q132 (Oom.FM.Forward.toHolds _ _ q193)
                                                                        have q198 := Oom.fuse_neg _ _ _ _ _ _ q64 rfl rfl rfl false false q197
                                                                        have q199 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q60 q198)
                                                                        have q200 := Oom.fuse_pos _ _ _ _ _ _ q23 rfl rfl rfl true _ q57 q199
                                                                        have q201 := Oom.fuse_neg _ _ _ _ _ _ q18 rfl rfl rfl false false q200
                                                                        have q202 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1016)
                                                                        have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q13 (Int.ofNat 1024) (Int.negSucc 1023) rfl
                                                                        have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 9) (Int.negSucc 1024) (Int.negSucc 0) rfl
                                                                        let q207 := Oom.V q3
                                                                        have q210 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.negSucc 1023) (Int.ofNat 1024) rfl
                                                                        have q211 := Oom.fuse_left _ _ _ _ _ _ q210 q207 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.negSucc 0) (Int.negSucc 1024) (Int.ofNat 1024) (@Eq.refl ℤ (Int.ofNat 1024))
                                                                        have q214 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ q3) _ (@Eq.refl ℕ 1024)
                                                                        have q215 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1024)
                                                                        have q216 := Oom.fuse_right _ _ _ _ _ _ q215 q13 (Int.negSucc 1023) (Int.ofNat 1) rfl
                                                                        let q217 := Oom.V q2
                                                                        have q218 := Oom.fuse_left _ _ _ _ _ _ q216 q217 (Int.negSucc 1023) (Int.negSucc 0) rfl
                                                                        have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 q207 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.negSucc 1023) (Int.ofNat 1) rfl
                                                                        let q222 := Oom.V (q4 + 1)
                                                                        have q223 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@width_option _ _ qi2))
                                                                        have q225 := fun (q221 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q217 (Oom.dot (Int.negSucc 0) q222 Oom.dotZ)))) => Oom.Laws.V_le _ _ q223
                                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q222 q217 _ _ rfl) q221)
                                                                        have q226 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q227 := Oom.fuse_left _ _ _ _ _ _ q226 q222 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q217 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                        have q232 := fun (q230 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q222 (Oom.dot (Int.negSucc 0) (Oom.V 1) (Oom.dot
                                                                          (Int.negSucc 0) q13 Oom.dotZ))))) => Oom.Laws.V_add_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q222 _ _ _
                                                                          (@Oom.Order.step _ _ q13 _ _ _ rfl) rfl) q230)
                                                                        have q233 := Oom.fuse_cancel _ _ _ _ _ _ q12 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q234 := Oom.fuse_left _ _ _ _ _ _ q233 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                        have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 q222 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                        have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                        have q237 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                        have q239 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                                                                        have q240 := Oom.fuse_pos _ _ _ _ _ _ q238 rfl rfl rfl true _ Oom.miss_zero q239
                                                                        have q241 := Oom.fuse_neg _ _ _ _ _ _ q236 rfl rfl rfl false false q240
                                                                        have q242 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q232 q241)
                                                                        have q243 := Oom.fuse_cancel _ _ _ _ _ _ q19 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                        have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 q222 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                        have q246 := Oom.fuse_pos _ _ _ _ _ _ q245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q242
                                                                        have q247 := Oom.fuse_neg _ _ _ _ _ _ q229 rfl rfl rfl false false q246
                                                                        have q248 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q225 q247)
                                                                        have q249 := Oom.fuse_cancel _ _ _ _ _ _ q243 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                        have q251 := Oom.fuse_pos _ _ _ _ _ _ q250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q248
                                                                        have q252 := Oom.fuse_neg _ _ _ _ _ _ q220 rfl rfl rfl false false q251
                                                                        have q253 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q207 (Oom.dot (Int.negSucc 1023) q217 Oom.dotZ)))) _ q214 q252
                                                                        have q254 := Oom.fuse_cancel _ _ _ _ _ _ q19 q13 (Int.ofNat 1024) (Int.negSucc 1023) rfl
                                                                        have q255 := Oom.fuse_cancel _ _ _ _ _ _ q254 q207 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                        have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.ofNat 1024) (Int.negSucc 1023) (Int.ofNat 0) rfl
                                                                        have q257 := Oom.fuse_pos _ _ _ _ _ _ q256 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q253)
                                                                        have q258 := Oom.fuse_neg _ _ _ _ _ _ q213 rfl rfl rfl false false q257
                                                                        have q261 := fun (q1 : Nat.lt q3 q6) => have q209 := (fun (q206 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot
                                                                          (Int.negSucc 0) q207 Oom.dotZ)))) => Oom.Laws.V_lt _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q207 q8 _ _ rfl) q206) :);
                                                                          have q259 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q209 q258) :); have q260 := (Oom.fuse_pos _ _ _ _ _ _ q205 rfl rfl rfl false _ (Oom.miss_neg false
                                                                          (Int.negSucc 0) rfl) q259 :); (Oom.FM.Forward.lift1 _ _ q11 q201 q260 :)
                                                                        exact Nat.le_of_not_gt q261)
  apply h.congr
  rintro ⟨u, p⟩
  have hz : (∀ i, u i = false) ↔ u none = false ∧ ∀ i, u (some i) = false :=
    ⟨fun h => ⟨h _, fun _ => h _⟩, fun h => fun | none => h.1 | some i => h.2 i⟩
  have hv : Valid (Option α) u ↔
      if u none then Valid α (fun i => u (some i)) else ∀ i, u (some i) = false := by
    constructor
    · rintro ⟨_ | a, rfl⟩
      · rw [if_neg (by change false ≠ true; decide)]; intro; rfl
      · rw [if_pos (by rfl)]; exact ⟨a, rfl⟩
    split
    · rename_i hn
      exact fun ⟨a, ha⟩ => ⟨some a, funext (fun | none => hn.symm | some i => congrFun ha i)⟩
    · rename_i hn
      simp only [Bool.not_eq_true] at hn
      exact fun h => ⟨none, funext (fun | none => hn.symm | some i => (h i).symm)⟩
  simp only [updated, true_and, hz, hv]

end Option

/-- Decode a promised valid string. -/
def decoded (α : Type) [Bus α] (u : Pin α → Bool) (h : Valid α u) : α :=
  h.choose

lemma send_decoded (u : Pin α → Bool) (h : Valid α u) :
    send (decoded α u h) = u := h.choose_spec

lemma Cost.decoded_wire (x : σ → Pin α → Bool)
    (hv : ∀ s, Valid α (x s)) (h : Cost D x k) :
    Cost D (fun s => decoded α (x s) (hv s)) k := by
  rwa [← cost_send, show (fun s => send (decoded α (x s) (hv s))) = x
    from funext (fun _ => send_decoded ..)]

/-- Decode if valid. -/
def decode? (α : Type) [Bus α] (u : Pin α → Bool) : Option α :=
  open scoped Classical in
  if h : Valid α u then some (decoded α u h) else none

lemma decode_eq (u : Pin α → Bool) (a : α) :
    decode? α u = some a ↔ u = send a := by
  unfold decode?
  split
  · rw [Option.some.injEq, ← Bus.inj.eq_iff, send_decoded]
  · rename_i h; exact iff_of_false (by simp) (by rintro rfl; exact h ⟨a, rfl⟩)

lemma Gates.decode [Ready α] [Finite (Pin α)] :
    Gates (decode? α) (2048 * (1 + width α)) := by
  unfold decode?
  (suffices q0 : 0 + 1024 * width α + (0 + 0 + 0) + 4 * width (Option α) ≤ 2048 * (1 + width α) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      have q1 := @Cost.map _ _ _ _ _ _ _ _ (fun s => s) _ (@Cost.own (Pin α → Bool) instBusForall) (@Ready.test _ _ qi2)
      have q4 := fun (q2 : { s // Valid α s }) => @Subtype.property (Pin α → Bool) (fun s => Valid α s) q2
      have q5 := @Cost.pull_zero _ ({ s // Valid α s }) _ _ _ (fun s => s) (@Cost.own (Pin α → Bool) instBusForall) Subtype.val
      have q6 := Cost.map (Cost.decoded_wire _ q4 q5) (@someOpt α qi1)
      have q7 := @Cost.const ({ s // ¬Valid α s }) (Option α) instBusOption (Deck.pull (Deck.own (Pin α → Bool)) Subtype.val) none
      have q8 := @Cost.ditePin _ _ _ _ (0 + 0) 0 _ _ (fun s => Classical.propDecidable (Valid α s)) (@instFinitePinOption _ _ qi3) (fun s h => some (decoded α s h)) (fun s h => none) q1 q6 q7
      exact Cost.le q8 q0)); (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 _ qi2
                              let q2 := 1 + width α
                              let q3 := 1024 * width α
                              let q4 := 0 + q3 + (0 + 0 + 0)
                              let q5 := q4 + 4 * width (Option α)
                              have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 7)
                              have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.negSucc 6) (Int.negSucc 0) rfl
                              have q16 := fun (q6 : Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q7 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                (Oom.L 1) Oom.dotZ)) → False) => have q9 := (fun (q8 : Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q6 q8 :); have q15 := (fun (q10 : Oom.Holds true (Oom.dot
                                (Int.negSucc 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q14 := (Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q10 :); (q7 q14 :) :);
                                (Oom.pivot _ _ q9 q15 :)
                              let q18 := Oom.L (width α)
                              let q19 := Oom.dot (Int.ofNat 1) q18 Oom.dotZ
                              let q20 := Oom.dot (Int.ofNat 0) Oom.dotU q19
                              let q22 := Oom.dot (Int.negSucc 0) q18 Oom.dotZ
                              let q23 := Oom.dot (Int.negSucc 0) Oom.dotU q22
                              let q24 := Oom.dot (Int.negSucc 0) q18 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                              have q28 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                              have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q32 := Oom.fuse_left _ _ _ _ _ _ q28 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) rfl
                              have q38 := fun (q17 : Oom.Miss true q20 → Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q21 : Oom.Miss false q23 → Oom.Miss true (Oom.dot
                                (Int.negSucc 6) Oom.dotU q24) → False) (q25 : Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q36 := (fun (q27 : Oom.Holds true q20) =>
                                have q31 := (Oom.fuse_pos _ _ _ _ _ _ q30 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q27 :); have q35 := (Oom.fuse_pos _ _ _ _ _ _ q34 rfl rfl rfl true _ q25 q27 :); (q21 q31 q35 :) :);
                                (Oom.pivot _ _ (fun (q26 : Oom.Miss true q20) => q17 q26 q25) q36 :)
                              let q40 := Oom.L q4
                              let q41 := Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q40 q19)
                              let q43 := Oom.dot (Int.negSucc 9) Oom.dotU (Oom.dot (Int.ofNat 1) q40 Oom.dotZ)
                              have q48 := Oom.fuse_right _ _ _ _ _ _ q28 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q40 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
                              have q55 := fun (q39 : Oom.Miss false q41 → False) (q42 : Oom.Miss true q43 → Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU q19) → Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU (Oom.dot (Int.ofNat 1)
                                (Oom.L 1) Oom.dotZ)) → False) (q44 : Oom.Miss true q20) (q45 : Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q52 := (Oom.weaken true true (Int.negSucc 6)
                                (Int.ofNat 0) q19 rfl q44 :); have q53 := (fun (q47 : Oom.Holds false q41) => have q51 := (Oom.fuse_pos _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q44 q47 :);
                                (q42 q51 q52 q45 :) :); (Oom.pivot _ _ (fun (q46 : Oom.Miss false q41) => q39 q46) q53 :)
                              have q56 := And.left (And.right (@Oom.Laws.L_add_up _ _ q4 rfl))
                              have q57 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                              have q58 := Oom.fuse_right _ _ _ _ _ _ q57 q18 (Int.ofNat 1) (Int.negSucc 0) rfl
                              let q59 := Oom.L (0 + q3)
                              have q60 := Oom.fuse_left _ _ _ _ _ _ q58 q59 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q40 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) rfl
                              have q63 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + q3)))
                              have q64 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q3))
                              have q65 := Oom.fuse_cancel _ _ _ _ _ _ q57 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q66 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
                              let q67 := Oom.L q3
                              have q68 := Oom.fuse_cancel _ _ _ _ _ _ q66 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                              have q70 := Oom.fuse_neg _ _ _ _ _ _ q69 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q28 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1024 rfl 10 (@Eq.refl Bool true))))
                              have q71 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10)
                              have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.negSucc 10) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q74 := Oom.fuse_pos _ _ _ _ _ _ q73 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                              have q75 := Oom.fuse_cancel _ _ _ _ _ _ q58 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.negSucc 0) (Int.ofNat 10) (Int.negSucc 10) rfl
                              have q77 := Oom.fuse_neg _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q74
                              have q78 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q67 (Oom.dot (Int.ofNat 1) (Oom.L 1024) q19)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                (Oom.dot (Int.negSucc 0) q67 Oom.dotZ))) _ q64 q70 q77
                              have q79 := Oom.fuse_cancel _ _ _ _ _ _ q29 q67 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
                              have q81 := Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q78)
                              have q82 := Oom.fuse_left _ _ _ _ _ _ q58 q67 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                              have q85 := Oom.fuse_neg _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q81
                              have q86 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q88 := Oom.fuse_pos _ _ _ _ _ _ q87 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                              have q89 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q59 q19))) _ q88
                              have q90 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q59 (Oom.dot (Int.ofNat 1) q67 Oom.dotZ)))) _ _ (And.right q63) q85 q89
                              have q91 := Oom.fuse_cancel _ _ _ _ _ _ q29 q59 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
                              have q93 := Oom.fuse_pos _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q90)
                              have q94 := Oom.fuse_neg _ _ _ _ _ _ q62 rfl rfl rfl false false q93
                              have q95 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
                              have q96 := Oom.fuse_left _ _ _ _ _ _ q57 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q99 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                              have q100 := Oom.fuse_pos _ _ _ _ _ _ q99 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                              have q101 := Oom.fuse_neg _ _ _ _ _ _ q98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q100
                              have q102 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                              have q103 := Oom.fuse_cancel _ _ _ _ _ _ q96 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q105 := Oom.fuse_neg _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q100
                              have q106 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q88
                              have q107 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q102) q105 q106
                              have q108 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q110 := Oom.fuse_pos _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q107)
                              have q111 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q110
                              have q112 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q95) q101 q111
                              have q113 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q115 := Oom.fuse_pos _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q112)
                              have q116 := Oom.FM.Forward.constImp (Oom.Miss false q41) _ q115
                              have q117 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q40 (Oom.dot (Int.ofNat 1) q59 Oom.dotZ)))) _ _ q56 q94 q116
                              have q126 := Oom.fuse_left _ _ _ _ _ _ q28 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.negSucc 8) (Int.ofNat 2) (Int.negSucc 6) rfl
                              have q132 := fun (q118 : Oom.Miss false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ)) → False) (q119 : Oom.Miss true q43 → Oom.Miss true (Oom.dot (Int.negSucc 8) Oom.dotU
                                (Oom.dot (Int.ofNat 1) (Oom.L 4) q19)) → Oom.Miss true (Oom.dot (Int.negSucc 8) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q120 : Oom.Miss true q43)
                                (q121 : Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU q19)) (q122 : Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q124 := (fun (q123 : Oom.Miss false
                                (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))) => q118 q123 :); have q131 := (fun (q125 : Oom.Holds false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0)
                                (Oom.L 4) Oom.dotZ))) => have q129 := (Oom.fuse_pos _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q121 q125 :); (q119 q120 q129 (@Oom.fuse_pos _ _ _ _ _ _
                                (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q32 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q122 q125) :) :);
                                (Oom.pivot _ _ q124 q131 :)
                              have q133 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 4) 2 (@Eq.refl Bool true)
                              let q135 := Oom.L (width α + 1)
                              let q136 := Oom.dot (Int.negSucc 9) Oom.dotU (Oom.dot (Int.ofNat 1) q135 (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ))
                              have q144 := Oom.fuse_right _ _ _ _ _ _ q126 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 1) (Int.negSucc 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
                              have q148 := Oom.fuse_right _ _ _ _ _ _ q32 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 1) (Int.negSucc 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
                              have q153 := fun (q134 : Oom.Miss true q43 → Oom.Miss true q136 → False) (q137 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q135 q19)) → Oom.Miss false (Oom.dot
                                (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q135 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q138 : Oom.Miss true q43) (q139 : Oom.Miss true (Oom.dot (Int.negSucc 8) Oom.dotU (Oom.dot
                                (Int.ofNat 1) (Oom.L 4) q19))) (q140 : Oom.Miss true (Oom.dot (Int.negSucc 8) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) => have q142 := (fun
                                (q141 : Oom.Miss true q136) => q134 q138 q141 :); have q152 := (fun (q143 : Oom.Holds true q136) => have q147 := (Oom.fuse_pos _ _ _ _ _ _ q146 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) false _ q139 q143 :); have q151 := (Oom.fuse_pos _ _ _ _ _ _ q150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q140 q143 :); (q137 q147 q151 :) :);
                                (Oom.pivot _ _ q142 q152 :)
                              let q155 := Oom.L (width (Option α))
                              let q156 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q155 (Oom.dot (Int.ofNat 1) q135 Oom.dotZ))
                              let q158 := Oom.dot (Int.ofNat 1) q155 (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ)
                              have q163 := Oom.fuse_left _ _ _ _ _ _ q28 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q164 := Oom.fuse_right _ _ _ _ _ _ q163 q135 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q165 := Oom.fuse_cancel _ _ _ _ _ _ q164 q155 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                              have q170 := fun (q154 : Oom.Miss false q156 → False) (q157 : Oom.Miss true q43 → Oom.Miss true (Oom.dot (Int.negSucc 9) Oom.dotU q158) → False) (q159 : Oom.Miss true q43) (q160 : Oom.Miss true q136) =>
                                have q168 := (fun (q162 : Oom.Holds false q156) => have q167 := (Oom.fuse_pos _ _ _ _ _ _ q166 rfl rfl rfl true _ q160 q162 :); (q157 q159 q167 :) :);
                                (Oom.pivot _ _ (fun (q161 : Oom.Miss false q156) => q154 q161) q168 :)
                              have q171 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_option _ _ qi2))
                              let q173 := Oom.L (4 * width (Option α))
                              let q174 := Oom.dot (Int.negSucc 9) Oom.dotU (Oom.dot (Int.ofNat 1) q173 Oom.dotZ)
                              have q181 := Oom.fuse_left _ _ _ _ _ _ q163 q155 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 q173 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.negSucc 9) (Int.negSucc 9) rfl
                              have q185 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 11)
                              have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 q173 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.negSucc 0) (Int.negSucc 9) (Int.negSucc 0) rfl
                              have q190 := fun (q172 : Oom.Miss true q43 → Oom.Miss true q174 → False) (q175 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q173 q158)) → Oom.Miss false (Oom.dot
                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q173 Oom.dotZ)) → False) (q176 : Oom.Miss true q43) (q177 : Oom.Miss true (Oom.dot (Int.negSucc 9) Oom.dotU q158)) => have q179 := (fun
                                (q178 : Oom.Miss true q174) => q172 q176 q178 :); have q189 := (fun (q180 : Oom.Holds true q174) => have q184 := (Oom.fuse_pos _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) false _ q177 q180 :); have q188 := (Oom.fuse_pos _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q180 :);
                                (q175 q184 q188 :) :); (Oom.pivot _ _ q179 q189 :)
                              let q192 := Oom.L q5
                              let q193 := Oom.dot (Int.negSucc 10) Oom.dotU (Oom.dot (Int.ofNat 1) q192 Oom.dotZ)
                              have q199 := Oom.fuse_left _ _ _ _ _ _ q28 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 q192 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 1) (Int.negSucc 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                              have q203 := Oom.fuse_left _ _ _ _ _ _ q28 q173 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q192 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 1) (Int.negSucc 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                              have q209 := fun (q191 : Oom.Miss true q193 → False) (q194 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q192 (Oom.dot (Int.ofNat 1) q40 Oom.dotZ))) → Oom.Miss false (Oom.dot
                                (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q192 (Oom.dot (Int.ofNat 1) q173 Oom.dotZ))) → False) (q195 : Oom.Miss true q43) (q196 : Oom.Miss true q174) => have q207 := (fun
                                (q198 : Oom.Holds true q193) => have q202 := (Oom.fuse_pos _ _ _ _ _ _ q201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q195 q198 :); have q206 := (Oom.fuse_pos _ _ _ _ _ _ q205
                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q196 q198 :); (q194 q202 q206 :) :); (Oom.pivot _ _ (fun (q197 : Oom.Miss true q193) => q191 q197) q207 :)
                              let q211 := Oom.L (2048 * q2)
                              let q212 := Oom.dot (Int.negSucc 0) q211 Oom.dotZ
                              let q213 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q192 q212)
                              let q217 := Oom.L q2
                              let q218 := Oom.dot (Int.negSucc 0) q217 (Oom.dot (Int.negSucc 0) (Oom.L 2048) Oom.dotZ)
                              let q219 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q211 q218)
                              let q222 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q217 Oom.dotZ)
                              have q224 := fun (q216 : Oom.Miss false q219) (q220 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2048) Oom.dotZ))) (q221 : Oom.Miss false q222) =>
                                Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q211 _ q218 _ (@Oom.Order.step _ _ _ q217 _ _ rfl) rfl) q216) q220 q221
                              have q225 := Oom.fuse_left _ _ _ _ _ _ q57 (Oom.L 2048) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q226 := Oom.fuse_left _ _ _ _ _ _ q225 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 q211 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 0) (Int.negSucc 10) (Int.ofNat 11) rfl
                              have q229 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                              have q230 := Oom.fuse_left _ _ _ _ _ _ q57 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q231 := Oom.fuse_cancel _ _ _ _ _ _ q230 q217 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q233 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q235 := Oom.fuse_pos _ _ _ _ _ _ q234 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                              have q236 := Oom.fuse_neg _ _ _ _ _ _ q232 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q235
                              have q237 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q217 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q229 q236
                              have q238 := Oom.fuse_left _ _ _ _ _ _ q28 (Oom.L 2048) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) rfl
                              have q241 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L 2048) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 11) (Int.negSucc 10) (Int.ofNat 0) rfl
                              have q243 := Oom.fuse_pos _ _ _ _ _ _ q242 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2048 rfl 11 (@Eq.refl Bool true)))
                              have q244 := Oom.fuse_pos _ _ _ _ _ _ q240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q243 (Oom.FM.Forward.toHolds _ _ q237)
                              have q245 := Oom.fuse_neg _ _ _ _ _ _ q228 rfl rfl rfl false false q244
                              have q246 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 12)
                              have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 (Oom.L 2048) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.negSucc 0) (Int.negSucc 10) (Int.negSucc 0) rfl
                              have q249 := Oom.fuse_pos _ _ _ _ _ _ q248 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2048 rfl 11 (@Eq.refl Bool true)))
                              let q250 := Oom.dot (Int.negSucc 10) Oom.dotU (Oom.dot (Int.ofNat 1) q211 Oom.dotZ)
                              have q251 := Oom.FM.Forward.constImp (Oom.Miss false q250) _ q249
                              have q252 := Oom.fuse_cancel _ _ _ _ _ _ q28 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q254 := Oom.fuse_pos _ _ _ _ _ _ q253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q237)
                              have q255 := Oom.FM.Forward.constImp (Oom.Miss false q250) _ q254
                              have q256 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q224 q245 q251 q255)
                              have q257 := Oom.fuse_cancel _ _ _ _ _ _ q28 q211 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 11) (Int.negSucc 10) (Int.ofNat 0) rfl
                              have q259 := Oom.fuse_pos _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q256
                              have q260 := Oom.fuse_left _ _ _ _ _ _ q57 q211 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 q192 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.negSucc 10) (Int.ofNat 11) rfl
                              have q263 := Oom.fuse_neg _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q259
                              have q264 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
                              have q268 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4 * width (Option α)))
                              have q270 := fun (q266 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q173 q158))) (q267 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                (Int.negSucc 0) q173 Oom.dotZ))) => And.left q268 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q173 _ q158 _ (@Oom.Order.step _ _ _ q155 _ _ rfl) rfl) q266) q267
                              have q272 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width α + 1))
                              have q282 := Oom.fuse_left _ _ _ _ _ _ q28 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 (Oom.L 2048) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0) (Int.negSucc 10) (Int.negSucc 10) rfl
                              have q286 := Oom.fuse_left _ _ _ _ _ _ q32 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q287 := Oom.fuse_cancel _ _ _ _ _ _ q286 (Oom.L 2048) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 4) (Int.negSucc 10) (Int.negSucc 6) rfl
                              have q292 := fun (q274 : Oom.Miss false (Oom.dot (Int.negSucc 10) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2048) Oom.dotZ)) → False) (q275 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0)
                                (Oom.L 2048) Oom.dotZ)) → Oom.Miss false q23 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2048) q22)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
                                (Int.negSucc 0) (Oom.L 2048) q24)) → False) (q276 : Oom.Miss false q23) (q277 : Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU q24)) => have q279 := (fun (q278 : Oom.Miss false (Oom.dot
                                (Int.negSucc 10) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2048) Oom.dotZ))) => q274 q278 :); have q281 := (Oom.weaken true false (Int.negSucc 10) (Int.negSucc 0) q22 rfl q276 :); have q291 := (fun
                                (q280 : Oom.Holds false (Oom.dot (Int.negSucc 10) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2048) Oom.dotZ))) => have q285 := (Oom.fuse_pos _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) true _ q281 q280 :); have q289 := (Oom.fuse_pos _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q277 q280 :); (q275 (@Oom.fuse_pos _ _ _ _ _ _ q242
                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero q280) q276 q285 q289 :) :); (Oom.pivot _ _ q279 q291 :)
                              have q293 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 2048) 11 (@Eq.refl Bool true)
                              let q295 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q217 q22)
                              have q304 := Oom.fuse_right _ _ _ _ _ _ q28 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q305 := Oom.fuse_cancel _ _ _ _ _ _ q304 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q306 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q308 := Oom.fuse_cancel _ _ _ _ _ _ q28 q18 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q309 := Oom.fuse_left _ _ _ _ _ _ q308 (Oom.L 2048) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q310 := Oom.fuse_cancel _ _ _ _ _ _ q309 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 11))
                              have q313 := Oom.fuse_left _ _ _ _ _ _ q304 (Oom.L 2048) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q314 := Oom.fuse_cancel _ _ _ _ _ _ q313 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q317 := Oom.fuse_right _ _ _ _ _ _ q32 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q318 := Oom.fuse_left _ _ _ _ _ _ q317 (Oom.L 2048) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q319 := Oom.fuse_cancel _ _ _ _ _ _ q318 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                              have q324 := fun (q294 : Oom.Miss false q295 → False) (q296 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2048) Oom.dotZ)) → Oom.Miss false q222 → Oom.Miss true (Oom.dot
                                (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q217 (Oom.dot (Int.negSucc 0) (Oom.L 2048) q19))) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q218) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU
                                (Oom.dot (Int.negSucc 0) q217 (Oom.dot (Int.negSucc 0) (Oom.L 2048) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) → False) (q297 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0)
                                (Oom.L 2048) Oom.dotZ))) (q298 : Oom.Miss false q23) (q299 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2048) q22))) (q300 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU
                                (Oom.dot (Int.negSucc 0) (Oom.L 2048) q24))) => have q303 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 11) (Oom.dot (Int.negSucc 0) (Oom.L 2048) Oom.dotZ) rfl q297 :); have q322 := (fun
                                (q302 : Oom.Holds false q295) => have q307 := (Oom.fuse_pos _ _ _ _ _ _ q306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q298 q302 :);
                                have q312 := (Oom.fuse_pos _ _ _ _ _ _ q311 rfl rfl rfl true _ q297 q302 :); have q316 := (Oom.fuse_pos _ _ _ _ _ _ q315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q299 q302 :);
                                have q321 := (Oom.fuse_pos _ _ _ _ _ _ q320 rfl rfl rfl true _ q300 q302 :); (q296 q303 q307 q312 q316 q321 :) :); (Oom.pivot _ _ (fun (q301 : Oom.Miss false q295) => q294 q301) q322 :)
                              have q325 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                              let q328 := Oom.dot (Int.negSucc 0) q211 q19
                              let q329 := Oom.dot (Int.ofNat 0) Oom.dotU q212
                              let q330 := Oom.dot (Int.negSucc 0) q211 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                              let q331 := Oom.dot (Int.ofNat 4) Oom.dotU q330
                              have q340 := Oom.fuse_right _ _ _ _ _ _ q126 (Oom.L 2048) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q341 := Oom.fuse_right _ _ _ _ _ _ q340 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q342 := Oom.fuse_cancel _ _ _ _ _ _ q341 q211 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q343 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 11))
                              have q345 := Oom.fuse_right _ _ _ _ _ _ q28 (Oom.L 2048) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q346 := Oom.fuse_right _ _ _ _ _ _ q345 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q347 := Oom.fuse_cancel _ _ _ _ _ _ q346 q211 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q350 := Oom.fuse_right _ _ _ _ _ _ q32 (Oom.L 2048) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q351 := Oom.fuse_right _ _ _ _ _ _ q350 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 q211 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                              have q356 := fun (q326 : Oom.Miss false q219 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2048) Oom.dotZ)) → Oom.Miss false q222 → False) (q327 : Oom.Miss true (Oom.dot
                                (Int.ofNat 11) Oom.dotU q328) → Oom.Miss true q329 → Oom.Miss true q331 → False) (q332 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2048) Oom.dotZ)))
                                (q333 : Oom.Miss false q222) (q334 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q217 (Oom.dot (Int.negSucc 0) (Oom.L 2048) q19)))) (q335 : Oom.Miss true (Oom.dot
                                (Int.ofNat 0) Oom.dotU q218)) (q336 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q217 (Oom.dot (Int.negSucc 0) (Oom.L 2048) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))) =>
                                have q338 := (fun (q337 : Oom.Miss false q219) => q326 q337 q332 q333 :); have q355 := (fun (q339 : Oom.Holds false q219) => have q344 := (Oom.fuse_pos _ _ _ _ _ _ q343 rfl rfl rfl true _ q334 q339 :);
                                have q349 := (Oom.fuse_pos _ _ _ _ _ _ q348 rfl rfl rfl true _ q335 q339 :); have q354 := (Oom.fuse_pos _ _ _ _ _ _ q353 rfl rfl rfl true _ q336 q339 :); (q327 q344 q349 q354 :) :);
                                (Oom.pivot _ _ q338 q355 :)
                              let q359 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q40 q212)
                              have q365 := Oom.fuse_left _ _ _ _ _ _ q48 q211 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 q40 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 11) rfl
                              have q372 := fun (q357 : Oom.Miss false q41 → False) (q358 : Oom.Miss true q359 → Oom.Miss true q329 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q328) → Oom.Miss true q331 → False) (q360 : Oom.Miss true
                                (Oom.dot (Int.ofNat 11) Oom.dotU q328)) (q361 : Oom.Miss true q329) (q362 : Oom.Miss true q331) => have q369 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 11) q328 rfl q360 :); have q370 := (fun
                                (q364 : Oom.Holds false q41) => have q368 := (Oom.fuse_pos _ _ _ _ _ _ q367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q360 q364 :); (q358 q368 q361 q369 q362 :) :);
                                (Oom.pivot _ _ (fun (q363 : Oom.Miss false q41) => q357 q363) q370 :)
                              have q382 := Oom.fuse_left _ _ _ _ _ _ q126 q211 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q383 := Oom.fuse_cancel _ _ _ _ _ _ q382 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q384 := Oom.fuse_both _ _ _ _ _ _ q383 Oom.dotU (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 4) rfl
                              have q386 := Oom.fuse_left _ _ _ _ _ _ q32 q211 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q387 := Oom.fuse_cancel _ _ _ _ _ _ q386 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q388 := Oom.fuse_both _ _ _ _ _ _ q387 Oom.dotU (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 4) rfl
                              have q391 := fun (q373 : Oom.Miss false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ)) → False) (q374 : Oom.Miss true q359 → Oom.Miss true q329 → Oom.Miss true (Oom.dot
                                (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q328)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q330)) → False) (q375 : Oom.Miss true q359)
                                (q376 : Oom.Miss true q329) (q377 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q328)) (q378 : Oom.Miss true q331) => have q380 := (fun (q379 : Oom.Miss false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                (Int.negSucc 0) (Oom.L 4) Oom.dotZ))) => q373 q379 :); have q390 := (fun (q381 : Oom.Holds false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))) =>
                                have q385 := (Oom.fuse_pos _ _ _ _ _ _ q384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q377 q381 :); have q389 := (Oom.fuse_pos _ _ _ _ _ _ q388 (@Eq.refl Bool true)
                                (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q378 q381 :); (q374 q375 q376 q385 q389 :) :); (Oom.pivot _ _ q380 q390 :)
                              let q393 := Oom.dot (Int.ofNat 1) (Oom.L 4) q212
                              let q394 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q135 q393)
                              have q403 := Oom.fuse_right _ _ _ _ _ _ q126 q211 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q404 := Oom.fuse_right _ _ _ _ _ _ q403 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q405 := Oom.fuse_cancel _ _ _ _ _ _ q404 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                              have q408 := Oom.fuse_right _ _ _ _ _ _ q32 q211 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q409 := Oom.fuse_right _ _ _ _ _ _ q408 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q410 := Oom.fuse_cancel _ _ _ _ _ _ q409 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                              have q414 := fun (q392 : Oom.Miss true q359 → Oom.Miss true q394 → Oom.Miss true q329 → False) (q395 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q135 q19)) → Oom.Miss false
                                (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q135 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q396 : Oom.Miss true q359) (q397 : Oom.Miss true q329) (q398 : Oom.Miss true (Oom.dot
                                (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q328))) (q399 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q330))) => have q401 := (fun
                                (q400 : Oom.Miss true q394) => q392 q396 q400 q397 :); have q413 := (fun (q402 : Oom.Holds true q394) => have q407 := (Oom.fuse_pos _ _ _ _ _ _ q406 rfl rfl rfl false _ q398 q402 :);
                                have q412 := (Oom.fuse_pos _ _ _ _ _ _ q411 rfl rfl rfl false _ q399 q402 :); (q395 q407 q412 :) :); (Oom.pivot _ _ q401 q413 :)
                              have q422 := Oom.fuse_left _ _ _ _ _ _ q28 q211 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q423 := Oom.fuse_left _ _ _ _ _ _ q422 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q424 := Oom.fuse_right _ _ _ _ _ _ q423 q135 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q425 := Oom.fuse_cancel _ _ _ _ _ _ q424 q155 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                              have q430 := fun (q415 : Oom.Miss false q156 → False) (q416 : Oom.Miss true q359 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q155 q393)) → Oom.Miss true q329 → False)
                                (q417 : Oom.Miss true q359) (q418 : Oom.Miss true q394) (q419 : Oom.Miss true q329) => have q428 := (fun (q421 : Oom.Holds false q156) =>
                                have q427 := (Oom.fuse_pos _ _ _ _ _ _ q426 rfl rfl rfl true _ q418 q421 :); (q416 q417 q427 q419 :) :); (Oom.pivot _ _ (fun (q420 : Oom.Miss false q156) => q415 q420) q428 :)
                              let q432 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q173 q212)
                              have q440 := Oom.fuse_right _ _ _ _ _ _ q28 q211 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q441 := Oom.fuse_left _ _ _ _ _ _ q440 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q442 := Oom.fuse_left _ _ _ _ _ _ q441 q155 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q443 := Oom.fuse_cancel _ _ _ _ _ _ q442 q173 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q448 := fun (q431 : Oom.Miss true q359 → Oom.Miss true q432 → False) (q433 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q173 q158)) → Oom.Miss false (Oom.dot
                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q173 Oom.dotZ)) → False) (q434 : Oom.Miss true q359) (q435 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q155 q393)))
                                (q436 : Oom.Miss true q329) => have q438 := (fun (q437 : Oom.Miss true q432) => q431 q434 q437 :); have q447 := (fun (q439 : Oom.Holds true q432) =>
                                have q445 := (Oom.fuse_pos _ _ _ _ _ _ q444 rfl rfl rfl false _ q435 q439 :); (q433 q445 (@Oom.fuse_pos _ _ _ _ q432 q329 (@Oom.fuse_both _ _ _ _ _ q212 (@Oom.fuse_cancel _ _ _ _ q212 q212 q440 q173 _ _
                                (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q436 q439) :) :); (Oom.pivot _ _ q438 q447 :)
                              have q455 := Oom.fuse_left _ _ _ _ _ _ q440 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q456 := Oom.fuse_cancel _ _ _ _ _ _ q455 q192 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q457 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q459 := Oom.fuse_left _ _ _ _ _ _ q440 q173 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q192 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q465 := fun (q449 : Oom.Miss true q213 → False) (q450 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q192 (Oom.dot (Int.ofNat 1) q40 Oom.dotZ))) → Oom.Miss false (Oom.dot
                                (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q192 (Oom.dot (Int.ofNat 1) q173 Oom.dotZ))) → False) (q451 : Oom.Miss true q359) (q452 : Oom.Miss true q432) => have q463 := (fun
                                (q454 : Oom.Holds true q213) => have q458 := (Oom.fuse_pos _ _ _ _ _ _ q457 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q451 q454 :); have q462 := (Oom.fuse_pos _ _ _ _ _ _ q461
                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q452 q454 :); (q450 q458 q462 :) :); (Oom.pivot _ _ (fun (q453 : Oom.Miss true q213) => q449 q453) q463 :)
                              have q471 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                              have q472 := fun (q1 : Nat.lt (2048 * q2) q5) => have q215 := (fun (q210 : Oom.Miss true q213) => And.left (@Oom.Laws.L_ltRow _ q5 q1) (@Oom.Order.restore _ _ _ _
                                (@Oom.Order.step _ _ q211 q192 _ q212 rfl) q210) :); have q265 := (Oom.combine _ _ _ q209 (Oom.FM.Forward.lift1 _ _ q215 q263) q264 :); have q271 := (Oom.combine _ _ _ q170 q171
                                (Oom.combine _ _ _ q190 q265 q270) :); have q273 := (Oom.combine _ _ _ q132 q133 (Oom.combine _ _ _ q153 q271 (And.left q272)) :); have q466 := (Oom.combine _ _ _ q448
                                (Oom.combine _ _ _ q465 q215 q264) q270 :); have q467 := (Oom.combine _ _ _ q414 (Oom.combine _ _ _ q430 q171 q466) (And.left q272) :); have q468 := (Oom.combine _ _ _ q372 q117
                                (Oom.combine _ _ _ q391 q133 q467) :); have q469 := (Oom.combine _ _ _ q324 q325 (Oom.combine _ _ _ q356 q224 q468) :); have q470 := (Oom.combine _ _ _ q38 (Oom.combine _ _ _ q55 q117 q273)
                                (Oom.combine _ _ _ q292 q293 q469) :); (Oom.combine _ _ _ q16 q470 q471 :)
                              exact Nat.le_of_not_gt q472)

end OAI.NumberTheory.HeckeWeil.Flats
