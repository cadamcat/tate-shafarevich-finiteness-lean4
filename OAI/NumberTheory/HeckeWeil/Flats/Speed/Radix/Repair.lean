-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Bag
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Pair

/-!
# Correct sparse color mismatches

When the color set grows, our color pairing bound may bill too much on a full array.
After the two-sort mixer, only a few errors remain (for correct tags).
Pack them first (this just needs pairing with a *binary* color mask).
Then we can afford to pair by actual colors on a short prefix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {I α C : Type} [Bus C] [Finite (Pin C)]

section zone

variable (P : I → Prop) [Finite I]

/-- Pair by color on a zone only. -/
def zone (want has : I → C) (x : I → α) : I → α :=
  let y := gatherColor (fun i : Subtype P => want i) (fun i => has i) (fun i => x i)
  fun i => if h : P i then y ⟨i, h⟩ else x i

lemma zone_same (want has : I → C) (x : I → α) : Same (zone P want has x) x := by
  let e := matchColor (fun i : Subtype P => want i) (fun i => has i)
  refine ⟨Equiv.Perm.ofSubtype e, fun i => ?_⟩
  by_cases h : P i
  · simp only [Equiv.Perm.ofSubtype_apply_of_mem e h, zone, dif_pos h]; rfl
  · simp only [Equiv.Perm.ofSubtype_apply_of_not_mem e h, zone, dif_neg h]

private lemma pop_sub (p : I → Prop) :
    pop (fun i : Subtype P => p i) + pop (fun i => ¬ P i ∧ p i) = pop p := by
  rw [show pop (fun i : Subtype P => p i) = pop (fun i => P i ∧ p i) from
    Nat.card_congr ⟨fun i => ⟨i.1, i.1.2, i.2⟩, fun i => ⟨⟨i.1, i.2.1⟩, i.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩]
  let := Fintype.ofFinite I
  rw [pop_eq, pop_eq, pop_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : P i <;> simp [h]

/-- If things are right outside and populations match globally,
populations match on zone too, so get complete correction. -/
lemma zone_ok (want : I → C) (color : α → C) (x : I → α)
    (h : Same (fun i => color (x i)) want)
    (outside : ∀ i, ¬ P i → color (x i) = want i) (i : I) :
    color (zone P want (fun j => color (x j)) x i) = want i := by
  by_cases pi : P i
  case neg =>
    simp only [zone, dif_neg pi]; exact outside _ pi
  simp only [zone, dif_pos pi, gatherColor]
  refine matchColor_eq (fun j : Subtype P => want j) (fun j => color (x j)) ?_ ⟨i, pi⟩
  intro c
  have out : (fun i => ¬ P i ∧ want i = c) = (fun i => ¬ P i ∧ color (x i) = c) := by
    ext i
    by_cases p : P i
    · simp [p]
    · rw [outside _ p]
  apply Nat.add_right_cancel (m := pop (fun i => ¬ P i ∧ want i = c))
  rw [pop_sub P (fun i => want i = c), out, pop_sub P (fun i => color (x i) = c)]
  exact (h.pop (· = c)).symm

lemma zone_gates [Bus α] [Finite (Pin α)] :
    Gates (fun p : (I → C) × (I → C) × (I → α) => zone P p.1 p.2.1 p.2.2)
      (pairCost (Subtype P) C α) := by
  (suffices q0 : ((tally fun (i : Subtype P) => OfNat.ofNat (nat_lit 0)) + ((tally fun (i : Subtype P) => OfNat.ofNat (nat_lit 0)) + tally fun (i : Subtype P) => OfNat.ofNat (nat_lit 0)) + pairCost (Subtype P) C α + tally fun (i : I) =>
     if h : P i then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) ≤ pairCost (Subtype P) C α from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5
      have q2 := @Cost.own ((I → C) × (I → C) × (I → α)) instBusProd
      have q4 := fun (q1 : Subtype P) => Cost.eval (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q2) q1.val
      have q5 := @Cost.lam _ _ _ (@Subtype.finite _ qi3 P) _ _ _ _ q4
      have q7 := Cost.fst (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q2)
      have q8 := @Cost.lam _ _ _ (@Subtype.finite _ qi3 P) _ _ _ _ (fun (q6 : Subtype P) => Cost.eval q7 q6.val)
      have q10 := Cost.snd (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q2)
      have q11 := @Cost.lam _ _ _ (@Subtype.finite _ qi3 P) _ _ _ _ (fun (q9 : Subtype P) => Cost.eval q10 q9.val)
      have q12 := @gatherColor_gates _ _ _ (@Subtype.finite _ qi3 P) pairAPI _ qi5 _ qi2
      have q15 := @Subtype.finite _ qi3 P
      have q16 := @Cost.last ((I → C) × (I → C) × (I → α)) (Subtype P → α) instBusForall (Deck.own ((I → C) × (I → C) × (I → α))) (fun s => gatherColor (fun i => s.1 i.val) (fun i => s.2.1 i.val) fun i => s.2.2 i.val)
      have q18 := @Cost.weaken _ _ _ (Subtype P → α) _ instBusForall _ (fun s => s) q2 (fun s => gatherColor (fun i => s.1 i.val) (fun i => s.2.1 i.val) fun i => s.2.2 i.val)
      have q21 := fun (q13 : I) => have q19 := (fun (q17 : ¬P q13) => Cost.eval (Cost.snd (Cost.snd q18)) q13 :); (Cost.staticD _ _ _ _ _ (fun (q14 : P q13) => Cost.eval q16 (⟨q13, q14⟩)) q19 :)
      have q22 := Cost.bind (Cost.map (Cost.pair q5 (Cost.pair q8 q11)) q12) (@Cost.lam _ _ _ qi3 _ _ _ _ q21)
      exact @Cost.le ((I → C) × (I → C) × (I → α)) ((tally fun (i : Subtype P) => OfNat.ofNat (nat_lit 0)) + ((tally fun (i : Subtype P) => OfNat.ofNat (nat_lit 0)) + tally fun (i : Subtype P) => OfNat.ofNat (nat_lit 0)) + pairCost
        (Subtype P) C α + tally fun (i : I) => if h : P i then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) (pairCost (Subtype P) C α) (I → α) _ (Deck.own ((I → C) × (I → C) × (I → α))) (fun p => zone P p.1 p.2.1 p.2.2) q22 q0))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ qi2 qi3 _
   have q2 := @Subtype.finite _ qi2 P
   let q3 := tally fun (i : Subtype P) => OfNat.ofNat (nat_lit 0)
   let q4 := q3 + q3
   let q5 := q3 + q4
   let q6 := q5 + pairCost (Subtype P) C α
   let q7 := tally fun i => if h : P i then 0 else 0
   let q8 := q6 + q7
   have q9 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
   have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   let q11 := Oom.L (1 + Nat.card C)
   have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 8) (Int.negSucc 7) rfl
   let q13 := 1 + Nat.card (Subtype P)
   let q14 := Oom.L q13
   have q15 := Oom.fuse_right _ _ _ _ _ _ q12 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q16 := 1 + width C
   let q17 := q16 + width α
   let q18 := q17 + Nat.clog 2 (Nat.card (Subtype P))
   let q19 := Oom.L q18
   have q20 := Oom.fuse_right _ _ _ _ _ _ q15 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   let q21 := Oom.L q6
   have q22 := Oom.fuse_left _ _ _ _ _ _ q20 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q23 := Oom.L q8
   have q24 := Oom.fuse_cancel _ _ _ _ _ _ q22 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000000) (Int.negSucc 999999) rfl
   have q26 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q11 (Int.negSucc 7) (Int.ofNat 8) rfl
   have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.negSucc 999999) (Int.ofNat 1000000) (Int.ofNat 0) rfl
   have q32 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q6))
   let q34 := (1 + Nat.card C) ^ 8
   let q35 := 2 ^ shield 1000000 * q34
   let q36 := q35 * q13
   let q37 := Oom.L (q36 * q18)
   let q38 := Oom.L q36
   let q40 := Oom.dot (Int.negSucc 0) q37 Oom.dotZ
   have q42 := fun (q33 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q37 (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.ofNat 1) q38 Oom.dotZ))))) (q39 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q40)) =>
     And.left (@Oom.Laws.L_mulRow_up q36 q18 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q37 _ _ _ (@Oom.Order.step _ _ q38 q19 _ _ rfl) rfl) q33) q39
   have q43 := Oom.fuse_left _ _ _ _ _ _ q15 q38 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 q19 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q37 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000000) (Int.negSucc 999999) (@Eq.refl ℤ (Int.negSucc 999999))
   let q48 := Oom.L q35
   let q50 := Oom.dot (Int.negSucc 0) q38 Oom.dotZ
   let q51 := Oom.dot (Int.negSucc 0) Oom.dotU q50
   have q53 := fun (q47 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.ofNat 1) q48 Oom.dotZ))))) (q49 : Oom.Miss false q51) => And.left (Oom.Laws.L_mulRow_up _ _ _
     (@Eq.refl ℕ q36)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q38 _ _ _ (@Oom.Order.step _ _ q48 q14 _ _ rfl) rfl) q47) q49
   have q54 := Oom.fuse_left _ _ _ _ _ _ q12 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q14 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q38 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000000) (Int.negSucc 999999) (@Eq.refl ℤ (Int.negSucc 999999))
   let q59 := Oom.L q34
   let q61 := Oom.dot (Int.negSucc 0) q48 Oom.dotZ
   let q62 := Oom.dot (Int.negSucc 0) Oom.dotU q61
   have q64 := fun (q58 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q48 (Oom.dot (Int.ofNat 1) q59 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000000)) Oom.dotZ)))) :)) (q60 : Oom.Miss false q62) => And.left
     (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q35)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q48 _ _ _ (@Oom.Order.step _ _ _ q59 _ _ rfl) rfl) q58) q60
   have q65 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.L (2 ^ shield 1000000) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q66 := Oom.fuse_right _ _ _ _ _ _ q65 q11 (Int.ofNat 8) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
   have q67 := Oom.fuse_left _ _ _ _ _ _ q66 q59 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q48 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000000) (Int.negSucc 999999) rfl
   have q70 := Oom.fuse_left _ _ _ _ _ _ q26 (Oom.L (2 ^ shield 1000000) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 q11 (Int.negSucc 7) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 0))
   have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 q59 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.negSucc 999999) (Int.ofNat 0) (Int.negSucc 999999) (@Eq.refl ℤ (Int.negSucc 999999))
   have q74 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 1000000 :))
   have q75 := And.left (Oom.Laws.V_num _ _ (shield_eq 1000000))
   have q76 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1000000) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000)) Oom.dotZ)) q75
   have q77 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V (shield 1000000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.negSucc 999999) (Int.ofNat 1000000) (Int.ofNat 0) rfl
   have q79 := Oom.fuse_pos _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q76
   have q80 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.V (shield 1000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 (Oom.L (2 ^ shield 1000000) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000000) (Int.negSucc 999999) (@Eq.refl ℤ (Int.negSucc 999999))
   have q83 := Oom.fuse_neg _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q79
   have q84 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000000)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000)) Oom.dotZ))) :) _ q74 q83
   have q85 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L (2 ^ shield 1000000) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.negSucc 999999) (Int.ofNat 1000000) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q87 := Oom.fuse_pos _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q84)
   have q88 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q34) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
   have q89 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + Nat.card C))
   have q90 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q93 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q95 := Oom.fuse_pos _ _ _ _ _ _ q94 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
   have q96 := Oom.fuse_neg _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q95
   have q97 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ (And.left q89) q96
   have q98 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8) (Int.ofNat 1)
   have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 q11 (Int.negSucc 7) (Int.ofNat 1) rfl
   have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q101 := Oom.fuse_pos _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q97)
   have q102 := Oom.fuse_cancel _ _ _ _ _ _ q12 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q104 := Oom.fuse_neg _ _ _ _ _ _ q103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q101
   let q105 := Oom.dot (Int.ofNat 8) q11 Oom.dotZ
   let q106 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q59 Oom.dotZ)
   have q107 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q59 q105))) (Oom.Miss false q106) _ q88 (@Oom.FM.Forward.trivialImp _) q104
   have q108 := Oom.fuse_pos _ _ _ _ _ _ q73 rfl rfl rfl true _ q87 (Oom.FM.Forward.toHolds _ _ q107)
   have q109 := Oom.fuse_neg _ _ _ _ _ _ q69 rfl rfl rfl false false q108
   have q110 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8) (Int.ofNat 1000001)
   have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 q11 (Int.negSucc 7) (Int.ofNat 1) rfl
   have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.negSucc 1000000) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q113 := Oom.fuse_pos _ _ _ _ _ _ q112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q97)
   have q114 := Oom.fuse_cancel _ _ _ _ _ _ q12 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.negSucc 0) (Int.ofNat 1000000) (Int.negSucc 1000000) (@Eq.refl ℤ (Int.negSucc 1000000))
   have q116 := Oom.fuse_neg _ _ _ _ _ _ q115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q113
   have q117 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q64 q109 q116)
   have q118 := Oom.fuse_cancel _ _ _ _ _ _ q27 q48 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.negSucc 999999) (Int.ofNat 1000000) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q120 := Oom.fuse_pos _ _ _ _ _ _ q119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q117
   have q121 := Oom.fuse_neg _ _ _ _ _ _ q57 rfl rfl rfl false false q120
   have q122 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q13))
   have q123 := Oom.fuse_cancel _ _ _ _ _ _ q90 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q125 := Oom.fuse_neg _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q95
   have q126 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q122 q125
   have q127 := Oom.fuse_left _ _ _ _ _ _ q26 q11 (Int.negSucc 7) (Int.negSucc 7) rfl
   have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.negSucc 1000000) (Int.ofNat 0) (Int.negSucc 1000000) (@Eq.refl ℤ (Int.negSucc 1000000))
   have q130 := Oom.fuse_pos _ _ _ _ _ _ q129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q113 (Oom.FM.Forward.toHolds _ _ q126)
   have q131 := Oom.fuse_cancel _ _ _ _ _ _ q15 q38 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.negSucc 0) (Int.ofNat 1000000) (Int.negSucc 1000000) (@Eq.refl ℤ (Int.negSucc 1000000))
   have q133 := Oom.fuse_neg _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q130
   have q134 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q53 q121 q133)
   have q135 := Oom.fuse_cancel _ _ _ _ _ _ q28 q38 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.negSucc 999999) (Int.ofNat 1000000) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q137 := Oom.fuse_pos _ _ _ _ _ _ q136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q134
   have q138 := Oom.fuse_neg _ _ _ _ _ _ q46 rfl rfl rfl false false q137
   have q139 := Oom.fuse_left _ _ _ _ _ _ q127 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
   let q140 := Oom.L q17
   have q141 := Oom.fuse_right _ _ _ _ _ _ q139 q140 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.negSucc 1000000) (Int.ofNat 0) (Int.negSucc 1000000) (@Eq.refl ℤ (Int.negSucc 1000000))
   have q144 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q16))
   let q145 := Oom.L q16
   have q146 := Oom.fuse_cancel _ _ _ _ _ _ q90 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q148 := Oom.fuse_neg _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q95
   have q149 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q145 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q144 q148
   have q150 := Oom.fuse_cancel _ _ _ _ _ _ q139 q145 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.negSucc 1000000) (Int.ofNat 0) (Int.negSucc 1000000) (@Eq.refl ℤ (Int.negSucc 1000000))
   have q152 := Oom.fuse_pos _ _ _ _ _ _ q151 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q130 (Oom.FM.Forward.toHolds _ _ q149)
   have q153 := @And.left (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 q140 (Oom.dot (-1) q145 Oom.dotZ))) → False) (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 q140 (Oom.dot (-1) (Oom.L (width α)) Oom.dotZ))) → False)
     (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q17))
   have q154 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q140 (Oom.dot (Int.negSucc 0) q145 Oom.dotZ))) q153
   have q155 := Oom.fuse_right _ _ _ _ _ _ q139 q145 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q140 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.negSucc 1000000) (Int.ofNat 0) (Int.negSucc 1000000) (@Eq.refl ℤ (Int.negSucc 1000000))
   have q158 := Oom.fuse_pos _ _ _ _ _ _ q157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q152 q154
   have q159 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q18))
   have q160 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) q140 Oom.dotZ))) q159
   have q161 := Oom.fuse_pos _ _ _ _ _ _ q143 rfl rfl rfl true _ q158 q160
   have q162 := Oom.fuse_cancel _ _ _ _ _ _ q20 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.negSucc 0) (Int.ofNat 1000000) (Int.negSucc 1000000) (@Eq.refl ℤ (Int.negSucc 1000000))
   have q164 := Oom.fuse_neg _ _ _ _ _ _ q163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q161
   have q165 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q42 q138 q164)
   have q166 := Oom.fuse_cancel _ _ _ _ _ _ q29 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.negSucc 999999) (Int.ofNat 1000000) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q168 := Oom.fuse_pos _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q165
   have q169 := Oom.fuse_left _ _ _ _ _ _ q20 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q170 := Oom.L (pairCost (Subtype P) C α)
   have q171 := Oom.fuse_cancel _ _ _ _ _ _ q169 q170 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000000) (Int.negSucc 999999) (@Eq.refl ℤ (Int.negSucc 999999))
   have q173 := Oom.fuse_neg _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q168
   have q174 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q170 (Oom.dot (Int.ofNat 1) q37 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q173
   have q175 := Oom.fuse_cancel _ _ _ _ _ _ q29 q170 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.negSucc 999999) (Int.ofNat 1000000) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q177 := Oom.fuse_pos _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q174)
   have q178 := Oom.fuse_left _ _ _ _ _ _ q20 q170 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q179 := Oom.fuse_cancel _ _ _ _ _ _ q178 q21 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000000) (Int.negSucc 999999) (@Eq.refl ℤ (Int.negSucc 999999))
   have q181 := Oom.fuse_neg _ _ _ _ _ _ q180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q177
   have q182 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
   have q183 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
   have q184 := @Eq.refl ℕ (@Finset.sum (Subtype P) ℕ _ (@Finset.univ (Subtype P) (Fintype.ofFinite (Subtype P))) (fun i => 0))
   have q185 := @Eq.refl ℕ (Nat.card (Subtype P) * peak fun (i : Subtype P) => OfNat.ofNat (nat_lit 0))
   have q186 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q185))
   have q188 := peak_le (fun (q187 : Subtype P) => Nat.le_refl 0)
   have q189 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q190 := Oom.L (peak fun (i : Subtype P) => OfNat.ofNat (nat_lit 0))
   have q191 := Oom.fuse_cancel _ _ _ _ _ _ q189 q190 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q193 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q195 := Oom.fuse_pos _ _ _ _ _ _ q194 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q196 := Oom.fuse_neg _ _ _ _ _ _ q192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q195
   have q197 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q190 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _
     (Oom.Laws.L_leRow _ _ q188) q196
   have q198 := Oom.fuse_cancel _ _ _ _ _ _ q26 q190 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q200 := Oom.fuse_pos _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q197)
   let q201 := Oom.L (Nat.card (Subtype P) * peak fun (i : Subtype P) => OfNat.ofNat (nat_lit 0))
   let q202 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q201 Oom.dotZ)
   have q203 := Oom.FM.Forward.constImp (Oom.Miss false q202) _ q200
   have q204 := Oom.FM.Forward.lift2 (Oom.Miss false q202) _ _ q186 (@Oom.FM.Forward.trivialImp _) q203
   have q205 := Oom.fuse_cancel _ _ _ _ _ _ q26 q201 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q206 := Oom.fuse_both _ _ _ _ _ _ q205 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q207 := Oom.fuse_pos _ _ _ _ _ _ q206 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q204)
   have q208 := Oom.fuse_left _ _ _ _ _ _ q10 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q209 := @Oom.L (@Finset.sum (Subtype P) ℕ _ (@Finset.univ (Subtype P) (Fintype.ofFinite (Subtype P))) (fun i => 0))
   have q210 := Oom.fuse_cancel _ _ _ _ _ _ q208 q209 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q212 := Oom.fuse_neg _ _ _ _ _ _ q211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q207
   have q213 := @Oom.sum_bound (Subtype P) (Fintype.ofFinite (Subtype P)) (fun i => 0)
   have q214 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q209 (Oom.dot (Int.ofNat 1) q201 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q213) q212
   have q215 := Oom.fuse_cancel _ _ _ _ _ _ q26 q209 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q217 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q214)
   have q218 := Oom.fuse_left _ _ _ _ _ _ q10 q209 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q219 := Oom.L q3
   have q220 := Oom.fuse_cancel _ _ _ _ _ _ q218 q219 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q222 := Oom.fuse_neg _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q217
   have q223 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q219 (Oom.dot (Int.ofNat 1) q209 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le q3 _ q184)) q222
   have q224 := Oom.fuse_cancel _ _ _ _ _ _ q26 q219 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q226 := Oom.fuse_pos _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q223)
   have q227 := Oom.fuse_left _ _ _ _ _ _ q10 q219 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q228 := Oom.L q4
   have q229 := Oom.fuse_cancel _ _ _ _ _ _ q227 q228 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q231 := Oom.fuse_neg _ _ _ _ _ _ q230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q226
   have q232 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q228 (Oom.dot (Int.ofNat 1) q219 Oom.dotZ)))) _ _ (And.right q183) q231 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _
     (@Oom.fuse_both _ _ _ _ _ _ q224 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q223)))
   have q233 := Oom.fuse_cancel _ _ _ _ _ _ q26 q228 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q235 := Oom.fuse_pos _ _ _ _ _ _ q234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q232)
   have q236 := Oom.fuse_left _ _ _ _ _ _ q10 q228 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q237 := Oom.L q5
   have q238 := Oom.fuse_cancel _ _ _ _ _ _ q236 q237 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q240 := Oom.fuse_neg _ _ _ _ _ _ q239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q235
   have q241 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q237 (Oom.dot (Int.ofNat 1) q228 Oom.dotZ)))) _ _ (And.right q182) q240 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _
     (@Oom.fuse_both _ _ _ _ _ _ q224 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q223)))
   have q242 := Oom.fuse_cancel _ _ _ _ _ _ q26 q237 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q244 := Oom.fuse_pos _ _ _ _ _ _ q243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q241)
   let q245 := Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.ofNat 1) q14 q105)
   have q246 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 1000000) Oom.dotU (Oom.dot (Int.negSucc 0) q21 q245))) _ q244
   have q247 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 (Oom.dot (Int.ofNat 1) q170 Oom.dotZ)))) _ _ (And.right q32) q181 q246
   have q248 := Oom.fuse_pos _ _ _ _ _ _ q31 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q247)
   have q249 := Oom.fuse_neg _ _ _ _ _ _ q25 rfl rfl rfl false false q248
   let q250 := peak fun i => if h : P i then 0 else 0
   let q251 := Nat.card I * q250
   have q252 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q251))
   have q260 := fun (q253 : I) => have q254 := (@dite_up (P q253) (Classical.propDecidable (P q253)) (fun h => 0) (fun h => 0) :); have q256 := (peak_le (fun (q255 : PLift (P q253)) => Nat.le_refl 0) :); have q258 := (peak_le (fun
     (q257 : PLift ¬P q253) => Nat.le_refl 0) :); (Nat.le_trans q254 (Oom.Push.maxi _ _ _ _ q256 q258) :)
   have q261 := Oom.fuse_cancel _ _ _ _ _ _ q189 (Oom.L (max 0 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q263 := Oom.fuse_neg _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q195
   have q264 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max 0 0))) q263 q263
   have q265 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q267 := Oom.fuse_pos _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q264)
   have q268 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q269 := Oom.L q250
   have q270 := Oom.fuse_cancel _ _ _ _ _ _ q268 q269 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q272 := Oom.fuse_neg _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q267
   have q273 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q269 (Oom.dot (Int.ofNat 1) (Oom.L (max 0 0)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q260)) q272
   have q274 := Oom.fuse_cancel _ _ _ _ _ _ q26 q269 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q276 := Oom.fuse_pos _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q273)
   let q277 := Oom.L q251
   let q278 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q277 Oom.dotZ)
   have q279 := Oom.FM.Forward.constImp (Oom.Miss false q278) _ q276
   have q280 := Oom.FM.Forward.lift2 (Oom.Miss false q278) _ _ (And.right q252) (@Oom.FM.Forward.trivialImp _) q279
   have q281 := Oom.fuse_cancel _ _ _ _ _ _ q26 q277 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q283 := Oom.fuse_pos _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q280)
   have q284 := Oom.fuse_left _ _ _ _ _ _ q10 q277 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q285 := @Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => if h : P i then 0 else 0))
   have q286 := Oom.fuse_cancel _ _ _ _ _ _ q284 q285 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q288 := Oom.fuse_neg _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q283
   have q289 := @Oom.sum_bound I (Fintype.ofFinite I) (fun i => if h : P i then 0 else 0)
   have q290 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q285 (Oom.dot (Int.ofNat 1) q277 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q289) q288
   have q291 := Oom.fuse_cancel _ _ _ _ _ _ q26 q285 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q293 := Oom.fuse_pos _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q290)
   have q294 := Oom.fuse_left _ _ _ _ _ _ q10 q285 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q295 := Oom.L q7
   have q296 := Oom.fuse_cancel _ _ _ _ _ _ q294 q295 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q298 := Oom.fuse_neg _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q293
   have q299 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q295 (Oom.dot (Int.ofNat 1) q285 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q7 _ (@Oom.eq_le q7 _ rfl)) q298
   have q300 := Oom.fuse_cancel _ _ _ _ _ _ q26 q295 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q302 := Oom.fuse_pos _ _ _ _ _ _ q301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q299)
   have q303 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 1000000) Oom.dotU (Oom.dot (Int.negSucc 0) q23 q245))) _ q302
   have q304 := Oom.fuse_cancel _ _ _ _ _ _ q26 q11 (Int.ofNat 8) (Int.negSucc 7) rfl
   have q305 := Oom.fuse_cancel _ _ _ _ _ _ q304 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q307 := Oom.fuse_cancel _ _ _ _ _ _ q306 q23 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 1000000) (Int.negSucc 999999) (Int.ofNat 0) rfl
   have q312 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 7) (Int.ofNat 8) rfl
   have q313 := Oom.fuse_right _ _ _ _ _ _ q312 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q314 := Oom.fuse_right _ _ _ _ _ _ q313 q19 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q315 := Oom.fuse_left _ _ _ _ _ _ q314 q170 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999) (Int.ofNat 1000000) rfl
   have q320 := fun (q318 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q170 q40))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q37 q170 _ q40 rfl) q318)
   have q325 := fun (q321 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.negSucc 0) q19 q50)))) (q322 : Oom.Miss false q51) (q323 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q19 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q37 _ _ _ (@Oom.Order.step _ _ q38 q19 _ q50 rfl) rfl) q321) q322 q323
   have q326 := Oom.fuse_left _ _ _ _ _ _ q313 q38 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q19 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q328 := Oom.fuse_cancel _ _ _ _ _ _ q327 q37 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q329 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999) (Int.ofNat 1000000) (@Eq.refl ℤ (Int.ofNat 1000000))
   have q334 := fun (q330 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 0) q14 q61)))) (q331 : Oom.Miss false q62) (q332 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q14 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q38 _ _ _ (@Oom.Order.step _ _ q48 q14 _ q61 rfl) rfl) q330) q331 q332
   have q335 := Oom.fuse_left _ _ _ _ _ _ q312 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q336 := Oom.fuse_cancel _ _ _ _ _ _ q335 q14 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 q38 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999) (Int.ofNat 1000000) (@Eq.refl ℤ (Int.ofNat 1000000))
   have q343 := fun (q339 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q48 (Oom.dot (Int.negSucc 0) q59 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000000)) Oom.dotZ)))) :)) (q340 : (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000000)) Oom.dotZ)) :)) (q341 : Oom.Miss false q106) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q48 _ _ _
     (@Oom.Order.step _ _ _ q59 _ _ rfl) rfl) q339) q340 q341
   have q344 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.L (2 ^ shield 1000000) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q345 := Oom.fuse_right _ _ _ _ _ _ q344 q11 (Int.negSucc 7) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
   have q346 := Oom.fuse_left _ _ _ _ _ _ q345 q59 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q347 := Oom.fuse_cancel _ _ _ _ _ _ q346 q48 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999) (Int.ofNat 1000000) rfl
   have q349 := Oom.fuse_left _ _ _ _ _ _ q26 (Oom.L (2 ^ shield 1000000) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q350 := Oom.fuse_cancel _ _ _ _ _ _ q349 q11 (Int.ofNat 8) (Int.negSucc 7) (@Eq.refl ℤ (Int.ofNat 0))
   have q351 := Oom.fuse_cancel _ _ _ _ _ _ q350 q59 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.ofNat 1000000) (Int.ofNat 0) (Int.ofNat 1000000) (@Eq.refl ℤ (Int.ofNat 1000000))
   have q353 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 1000000 :))
   have q354 := And.right (Oom.Laws.V_num _ _ (shield_eq 1000000))
   have q355 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000)) Oom.dotZ)) q354
   have q356 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V (shield 1000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 1000000) (Int.negSucc 999999) (Int.ofNat 0) rfl
   have q358 := Oom.fuse_pos _ _ _ _ _ _ q357 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q355
   have q359 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.V (shield 1000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 (Oom.L (2 ^ shield 1000000) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999) (Int.ofNat 1000000) (@Eq.refl ℤ (Int.ofNat 1000000))
   have q362 := Oom.fuse_neg _ _ _ _ _ _ q361 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q358
   have q363 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000000)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000)) Oom.dotZ))) :) _ q353 q362
   have q364 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L (2 ^ shield 1000000) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.ofNat 1000000) (Int.negSucc 999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q366 := Oom.fuse_pos _ _ _ _ _ _ q365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q363)
   have q367 := Oom.fuse_pos _ _ _ _ _ _ q352 rfl rfl rfl true _ q366 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo _ _ q34 (@Eq.refl ℕ q34) 8 (@Eq.refl ℕ 8) (@Eq.refl Bool true)))
   have q368 := Oom.fuse_neg _ _ _ _ _ _ q348 rfl rfl rfl false false q367
   have q369 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000001)
   have q370 := Oom.fuse_cancel _ _ _ _ _ _ q369 (Oom.L (2 ^ shield 1000000) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1000000))
   have q372 := Oom.fuse_pos _ _ _ _ _ _ q371 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q363)
   let q373 := Oom.dot (Int.negSucc 7) q11 Oom.dotZ
   let q374 := Oom.dot (Int.negSucc 999999) Oom.dotU (Oom.dot (Int.ofNat 1) q48 q373)
   have q375 := Oom.FM.Forward.constImp (Oom.Miss false q374) _ q372
   have q376 := Oom.fuse_right _ _ _ _ _ _ q26 q11 (Int.negSucc 7) (Int.negSucc 7) rfl
   have q377 := Oom.fuse_cancel _ _ _ _ _ _ q376 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q379 := Oom.fuse_pos _ _ _ _ _ _ q100 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q97)
   have q380 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q34) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
   have q381 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q59 q373)) q380
   have q382 := Oom.fuse_pos _ _ _ _ _ _ q378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q379 q381
   have q383 := Oom.FM.Forward.constImp (Oom.Miss false q374) _ q382
   have q384 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q343 q368 q375 q383)
   have q385 := Oom.fuse_cancel _ _ _ _ _ _ q304 q48 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.ofNat 1000000) (Int.negSucc 999999) (Int.ofNat 0) rfl
   have q387 := Oom.fuse_pos _ _ _ _ _ _ q386 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q384
   have q388 := Oom.fuse_neg _ _ _ _ _ _ q338 rfl rfl rfl false false q387
   have q389 := Oom.fuse_cancel _ _ _ _ _ _ q376 q48 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999) (Int.negSucc 1000000) rfl
   have q391 := Oom.fuse_pos _ _ _ _ _ _ q112 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q97)
   have q392 := Oom.fuse_pos _ _ _ _ _ _ q390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q391 q384
   let q393 := Oom.dot (Int.negSucc 0) q14 q373
   let q394 := Oom.dot (Int.negSucc 999999) Oom.dotU (Oom.dot (Int.ofNat 1) q38 q393)
   have q395 := Oom.FM.Forward.constImp (Oom.Miss false q394) _ q392
   have q396 := Oom.fuse_cancel _ _ _ _ _ _ q26 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q398 := Oom.fuse_pos _ _ _ _ _ _ q397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q126)
   have q399 := Oom.FM.Forward.constImp (Oom.Miss false q394) _ q398
   have q400 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q334 q388 q395 q399)
   have q401 := Oom.fuse_cancel _ _ _ _ _ _ q305 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q402 := Oom.fuse_both _ _ _ _ _ _ q401 Oom.dotU (Int.ofNat 1000000) (Int.negSucc 999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q403 := Oom.fuse_pos _ _ _ _ _ _ q402 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q400
   have q404 := Oom.fuse_neg _ _ _ _ _ _ q329 rfl rfl rfl false false q403
   have q405 := Oom.fuse_right _ _ _ _ _ _ q376 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q406 := Oom.fuse_cancel _ _ _ _ _ _ q405 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999) (Int.negSucc 1000000) rfl
   have q408 := Oom.fuse_pos _ _ _ _ _ _ q129 rfl rfl rfl false _ q391 (Oom.FM.Forward.toHolds _ _ q126)
   have q409 := Oom.fuse_pos _ _ _ _ _ _ q407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q408 q400
   let q410 := Oom.dot (Int.negSucc 999999) Oom.dotU (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.negSucc 0) q19 q393))
   have q411 := Oom.FM.Forward.constImp (Oom.Miss false q410) _ q409
   have q412 := Oom.fuse_right _ _ _ _ _ _ q26 q145 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q413 := Oom.fuse_cancel _ _ _ _ _ _ q412 q140 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q415 := Oom.fuse_cancel _ _ _ _ _ _ q26 q145 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q417 := Oom.fuse_pos _ _ _ _ _ _ q416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q149)
   have q418 := Oom.fuse_pos _ _ _ _ _ _ q414 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q417 q154
   have q419 := Oom.fuse_right _ _ _ _ _ _ q26 q140 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q420 := Oom.fuse_cancel _ _ _ _ _ _ q419 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q421 := Oom.fuse_both _ _ _ _ _ _ q420 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q422 := Oom.fuse_pos _ _ _ _ _ _ q421 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q418 q160
   have q423 := Oom.FM.Forward.constImp (Oom.Miss false q410) _ q422
   have q424 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q325 q404 q411 q423)
   have q425 := Oom.fuse_cancel _ _ _ _ _ _ q306 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.ofNat 1000000) (Int.negSucc 999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q427 := Oom.fuse_pos _ _ _ _ _ _ q426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q424
   have q428 := Oom.fuse_left _ _ _ _ _ _ q314 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q429 := Oom.fuse_cancel _ _ _ _ _ _ q428 q170 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999) (Int.ofNat 1000000) (@Eq.refl ℤ (Int.ofNat 1000000))
   have q431 := Oom.fuse_neg _ _ _ _ _ _ q430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q427
   have q432 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q320 q431)
   have q433 := Oom.fuse_cancel _ _ _ _ _ _ q306 q170 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q434 := Oom.fuse_both _ _ _ _ _ _ q433 Oom.dotU (Int.ofNat 1000000) (Int.negSucc 999999) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q435 := Oom.fuse_pos _ _ _ _ _ _ q434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q432
   have q436 := Oom.fuse_neg _ _ _ _ _ _ q317 rfl rfl rfl true true q435
   have q440 := fun (q1 : Nat.lt (pairCost (Subtype P) C α) q8) => have q311 := (fun (q309 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.negSucc 0) q170 Oom.dotZ)))) => And.left
     (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q170 q23 _ _ rfl) q309) :); have q437 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q311 q436) :);
     have q438 := (Oom.fuse_pos _ _ _ _ _ _ q308 rfl rfl rfl false _ Oom.miss_zero q437 :); (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 (Oom.dot (Int.ofNat 1) q21 Oom.dotZ)))) _ _
                                                                                               (And.left q9) q249 q303 q438 :)
   exact Nat.le_of_not_gt q440)

end zone

variable [Finite I] (k : ℕ)

/-- Repair by gathering on the initial k packed slots.
Always returns some permutation of `x`; succeeds if ≤k errors and populations match
(using actual record colors as `has`). -/
def repair (want has : I → C) (x : I → α) : I → α :=
  let m := fun i => has i ≠ want i
  unpack m (zone (fun j => j.val < k) (pack m want) (pack m has) (pack m x))

lemma repair_same (want has : I → C) (x : I → α) : Same (repair k want has x) x :=
  let m := fun i => has i ≠ want i
  (Same.pull _ (compact m)).trans
    ((zone_same (fun j : Fin (Nat.card I) => j.val < k) (pack m want) (pack m has) (pack m x)).trans
      (Same.pull x (compact m).symm))

lemma repair_ok (want : I → C) (color : α → C) (x : I → α)
    (h : Same (fun i => color (x i)) want)
    (err : pop (fun i => color (x i) ≠ want i) ≤ k) (i : I) :
    color (repair k want (fun j => color (x j)) x i) = want i := by
  let m := fun i => color (x i) ≠ want i
  have eq : pack m want (compact m i) = want i := congrArg want ((compact m).symm_apply_apply _)
  refine (zone_ok (fun j : Fin (Nat.card I) => j.val < k) (pack m want) color (pack m x)
    ?_ ?_ _).trans eq
  · exact (Same.pull (fun j => color (x j)) (compact m).symm).trans
      (h.trans (Same.pull want (compact m).symm).symm)
  · intro j out
    by_contra bad
    exact out (((compact_symm m _).mp bad).trans_le err)


lemma prefix_size (n k : ℕ) : Nat.card {j : Fin n // j.val < k} ≤ k := by
  refine le_trans ?_ (Nat.card_fin k).le
  refine Nat.card_le_card_of_injective (fun j => ⟨j.1, j.2⟩) (fun j j' h => ?_)
  exact Subtype.ext (Fin.ext (congrArg (fun u : Fin k => u.val) h))

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
