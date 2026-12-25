-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Expand

/-!
# A partial matching with sparse residuals

Given two masks of equal population, build a matching by scanning
edges of a rich graph. We always pick up a match when both ends
are in the masks and not taken yet. Not trying for low depth;
linear gate cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

section Fall

variable {n : ℕ}

def Fall (p : Fin (n + 1) → Prop) (e : Fin n) :=
  p e.castSucc ∧ ¬ p e.succ

lemma stay {p : Fin (n + 1) → Prop} (h : p 0) (g : ∀ e, ¬ Fall p e) :
    ∀ k, p k := Fin.induction h (fun e ih => by_contra (fun no => g e ⟨ih, no⟩))

lemma fall_unique {p : Fin (n + 1) → Prop} (hp : Antitone p) {e f : Fin n}
    (he : Fall p e) (hf : Fall p f) : e = f := by
  rcases lt_trichotomy e f with h | h | h
  · exact (he.2 (hp (h : e.succ ≤ f.castSucc) hf.1)).elim
  · exact h
  · exact (hf.2 (hp (h : f.succ ≤ e.castSucc) he.1)).elim

end Fall

variable {I : Type}

abbrev PairMask (I : Type) := (I → Prop) × (I → Prop)

/-- A matching on the indicated sides except for equally sparse residuals. -/
structure Almost (r : Link I I) (p : PairMask I) : Prop where
  matching : r.Matching
  dom : r.dom ≤ p.1
  ran : r.ran ≤ p.2
  eq : pop (fun i => p.1 i ∧ ¬ r.dom i) = pop (fun j => p.2 j ∧ ¬ r.ran j)
  few : pop (fun i => p.1 i ∧ ¬ r.dom i) ≤ sparse I

namespace Greedy
variable {n : ℕ} (s t : Fin n → I)

/-- Active flags: clear both upon match. -/
def flags (p : PairMask I) :=
  run n p fun e q =>
    (writeAt (s e) q.1 (q.1 (s e) ∧ ¬ q.2 (t e)),
     writeAt (t e) q.2 (q.2 (t e) ∧ ¬ q.1 (s e)))

/-- Picked edges of the matching. -/
def picked (p : PairMask I) : Fin n → Prop :=
  let u := flags s t p
  fun e => (u e.castSucc).1 (s e) ∧ (u e.castSucc).2 (t e)

lemma picked_gates [Finite I] :
    Gates (picked s t) (256 * n) := by
  unfold picked flags
  (suffices q0 : (OfNat.ofNat (nat_lit 0) + ∑ i : Fin n, (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat
     (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 0))) + tally fun (i : Fin n) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 1)) ≤ OfNat.ofNat (nat_lit 256) * n from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q9 := fun (q1 : Fin n) => have q2 := (@Cost.last (PairMask I) (PairMask I) instBusProd (Deck.own (PairMask I)) (fun s_1 => run n s_1 (fun e q => (writeAt (s e) q.1 (q.1 (s e) ∧ ¬q.2 (t e)), writeAt (t e) q.2 (q.2 (t e) ∧ ¬q.1
        (s e)))) (Fin.castSucc q1)) :); have q3 := (Cost.map (Cost.eval (Cost.snd q2) (t q1)) Gates.notProp :); have q4 := (Cost.pair (Cost.eval (@Cost.fst _ _ _ _ _ _ _ _ q2) (s q1)) q3 :); have q5 := (Cost.pair (@Cost.fst _ _ _ _ _ _ _ _
        (@Cost.last _ _ _ _ _)) (Cost.map q4 Gates.andProp) :); have q6 := (Cost.map q5 (@write_gates _ Prop qi1 instBusProp (s q1)) :); have q7 := (Cost.pair (Cost.snd q2) (@Cost.map _ _ _ _ Prop _ _ _ _ _
        (@Cost.pair _ _ _ Prop Prop _ _ _ _ _ (Cost.eval (Cost.snd q2) (t q1)) (@Cost.map _ _ _ Prop Prop _ _ _ _ _ (Cost.eval (@Cost.fst _ _ _ _ _ _ _ _ q2) (s q1)) Gates.notProp)) Gates.andProp) :); have q8 := (Cost.map q7
        (@write_gates _ Prop qi1 instBusProp (t q1)) :); (Cost.pair q6 q8 :)
      have q10 := Cost.run_wire (fun s => s) _ (@Cost.own (PairMask I) instBusProd) q9
      have q12 := @Cost.last (PairMask I) (Fin (n + 1) → PairMask I) instBusForall (Deck.own (PairMask I)) (fun s_1 => run n s_1 fun e q => (writeAt (s e) q.1 (q.1 (s e) ∧ ¬q.2 (t e)), writeAt (t e) q.2 (q.2 (t e) ∧ ¬q.1 (s e))))
      have q15 := fun (q11 : Fin n) => have q13 := (Cost.eval (Cost.fst (Cost.eval q12 (Fin.castSucc q11))) (s q11) :); have q14 := (Cost.eval (@Cost.snd _ _ _ _ _ _ _ _ (Cost.eval q12 (Fin.castSucc q11))) (t q11) :);
        (Cost.map (Cost.pair q13 q14) Gates.andProp :)
      have q16 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin n) (Fin.fintype n)) _ _ _ _ q15
      exact Cost.le (Cost.bind q10 q16) q0)); (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := 256 * n
                                               let q3 := ∑ i : Fin n, (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat
                                                 (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 0)))
                                               let q4 := 0 + q3
                                               have q5 := @Finite.of_fintype (Fin n) (Fin.fintype n)
                                               let q6 := tally fun (i : Fin n) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)
                                               let q7 := q4 + q6
                                               let q9 := Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ
                                               let q10 := Oom.dot (Int.ofNat 0) Oom.dotU q9
                                               let q12 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ)
                                               have q15 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                               have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q21 := fun (q8 : Oom.Miss false q10 → False) (q11 : Oom.Miss false q12 → False) => have q19 := (fun (q14 : Oom.Holds false q10) =>
                                                 have q18 := (Oom.fuse_pos _ _ _ _ _ _ q17 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q14 :); (q11 q18 :) :); (Oom.pivot _ _ (fun (q13 : Oom.Miss false q10) => q8 q13) q19 :)
                                               have q30 := fun (q22 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 0) Oom.dotZ)) → False) (q23 : Oom.Miss false q10 → Oom.Miss false (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)) → False) (q24 : Oom.Miss false q10) => have q26 := (fun (q25 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) (Oom.L 0) Oom.dotZ))) => q22 q25 :); have q29 := (fun (q27 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 0) Oom.dotZ))) => q23 q24
                                                 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q15 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q27) :);
                                                 (Oom.pivot _ _ q26 q29 :)
                                               let q32 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin n))) q9)
                                               let q34 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin n))) Oom.dotZ
                                               have q39 := Oom.fuse_right _ _ _ _ _ _ q15 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (Nat.card (Fin n))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q45 := fun (q31 : Oom.Miss false q32 → False) (q33 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q34) → Oom.Miss false q10 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.ofNat 1) (Oom.L 0) Oom.dotZ)) → False) (q35 : Oom.Miss false q10) (q36 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))) => have q43 := (fun
                                                 (q38 : Oom.Holds false q32) => have q42 := (Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q35 q38 :); (q33 q42 q35 q36 :) :);
                                                 (Oom.pivot _ _ (fun (q37 : Oom.Miss false q32) => q31 q37) q43 :)
                                               have q46 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin n))
                                               let q48 := peak fun (i : Fin n) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat
                                                 (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 0))
                                               let q49 := Oom.L (Nat.card (Fin n) * q48)
                                               let q50 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q49 Oom.dotZ)
                                               let q52 := Oom.dot (Int.ofNat 1) q49 Oom.dotZ
                                               have q61 := fun (q47 : Oom.Miss false q50 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q34) → False) (q51 : Oom.Miss false (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU q52) → Oom.Miss false q10 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)) → False) (q53 : Oom.Miss false (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU q34)) (q54 : Oom.Miss false q10) (q55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))) => have q59 := (fun
                                                 (q57 : Oom.Holds false q50) => q51 (@Oom.fuse_pos _ _ _ _ q50 _ (@Oom.fuse_both _ _ _ q52 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q15 q49 _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q57) q54 q55 :); (Oom.pivot _ _ (fun (q56 : Oom.Miss false q50) => q47 q56 q53) q59 :)
                                               have q62 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin n) * q48))
                                               let q64 := Oom.L q3
                                               let q65 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q64 q52)
                                               let q67 := Oom.dot (Int.ofNat 1) q64 Oom.dotZ
                                               have q73 := Oom.fuse_right _ _ _ _ _ _ q15 q49 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 q64 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q79 := fun (q63 : Oom.Miss false q65 → False) (q66 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q67) → Oom.Miss false q10 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.ofNat 1) (Oom.L 0) Oom.dotZ)) → False) (q68 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q52)) (q69 : Oom.Miss false q10) (q70 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                                 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))) => have q77 := (fun (q72 : Oom.Holds false q65) => have q76 := (Oom.fuse_pos _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) false _ q68 q72 :); (q66 q76 q69 q70 :) :); (Oom.pivot _ _ (fun (q71 : Oom.Miss false q65) => q63 q71) q77 :)
                                               let q81 := Oom.L q4
                                               let q82 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q81 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))
                                               let q84 := Oom.dot (Int.ofNat 1) q81 Oom.dotZ
                                               let q85 := Oom.dot (Int.ofNat 0) Oom.dotU q84
                                               have q91 := Oom.fuse_right _ _ _ _ _ _ q15 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 q81 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q97 := fun (q80 : Oom.Miss false q82 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q67) → False) (q83 : Oom.Miss false q10 → Oom.Miss false q85 → False) (q86 : Oom.Miss false (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU q67)) (q87 : Oom.Miss false q10) (q88 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))) => have q95 := (fun
                                                 (q90 : Oom.Holds false q82) => have q94 := (Oom.fuse_pos _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q88 q90 :); (q83 q87 q94 :) :);
                                                 (Oom.pivot _ _ (fun (q89 : Oom.Miss false q82) => q80 q89 q86) q95 :)
                                               have q98 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                                               let q100 := Oom.L q6
                                               let q101 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q100 q9)
                                               let q103 := Oom.dot (Int.ofNat 1) q100 Oom.dotZ
                                               have q111 := fun (q99 : Oom.Miss false q101 → False) (q102 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q103) → Oom.Miss false q85 → False) (q104 : Oom.Miss false q10)
                                                 (q105 : Oom.Miss false q85) => have q109 := (fun (q107 : Oom.Holds false q101) => q102 (@Oom.fuse_pos _ _ _ _ q101 q10 (@Oom.fuse_both _ _ _ q103 _ q9
                                                 (@Oom.fuse_cancel _ _ _ _ q9 q9 q39 q100 _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q104 q107) q105 :);
                                                 (Oom.pivot _ _ (fun (q106 : Oom.Miss false q101) => q99 q106) q109 :)
                                               have q112 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                               have q113 := Oom.fuse_right _ _ _ _ _ _ q112 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q114 := @Oom.L (@Finset.sum (Fin n) ℕ _ (@Finset.univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => 0 + 0 + 1))
                                               have q115 := Oom.fuse_left _ _ _ _ _ _ q113 q114 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 q100 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q119 := peak fun (i : Fin n) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)
                                               let q120 := Oom.L (Nat.card (Fin n) * q119)
                                               let q121 := Oom.L q119
                                               have q124 := fun (q118 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q120 (Oom.dot (Int.ofNat 1) q121 q34)))) (q122 : Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q120 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q119 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q120 _ _ _
                                                 (@Oom.Order.step _ _ _ q121 _ q34 rfl) rfl) q118) q122
                                               have q125 := Oom.fuse_left _ _ _ _ _ _ q113 (Oom.L (Nat.card (Fin n))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q126 := Oom.fuse_left _ _ _ _ _ _ q125 q121 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 q120 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q129 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q130 := Oom.fuse_left _ _ _ _ _ _ q129 (Oom.L (Nat.card (Fin n))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q121 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q134 := peak_le (fun (q133 : Fin n) => Nat.le_refl (0 + 0 + 1))
                                               have q135 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 1)))
                                               have q136 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 (Oom.L (0 + 0 + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q139 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q141 := Oom.fuse_pos _ _ _ _ _ _ q140 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                               have q142 := Oom.fuse_neg _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q141
                                               have q143 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                               have q144 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q147 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                               have q149 := Oom.fuse_pos _ _ _ _ _ _ q148 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_zeroRow _ rfl))
                                               have q150 := Oom.fuse_neg _ _ _ _ _ _ q146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q149
                                               have q151 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                 (And.right q143) q150 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q147 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
                                                 (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_zeroRow _ rfl))))
                                               have q152 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q154 := Oom.fuse_pos _ _ _ _ _ _ q153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q151)
                                               have q155 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 1)) Oom.dotZ))) _ q154
                                               have q156 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ _
                                                 (And.right q135) q142 q155
                                               have q157 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (0 + 0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q159 := Oom.fuse_pos _ _ _ _ _ _ q158 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q156)
                                               have q160 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L (0 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 q121 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q163 := Oom.fuse_neg _ _ _ _ _ _ q162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q159
                                               have q164 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q121 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 1)) Oom.dotZ)))) _
                                                 (Oom.Laws.L_leRow _ _ q134) q163
                                               have q165 := Oom.fuse_pos _ _ _ _ _ _ q132 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q32 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q9 _ q16 _ _ _ (@Eq.refl ℤ
                                                 (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ q32 q46))
                                                 (Oom.FM.Forward.toHolds _ _ q164)
                                               have q166 := Oom.fuse_neg _ _ _ _ _ _ q128 rfl rfl rfl false false q165
                                               have q167 := Oom.fuse_cancel _ _ _ _ _ _ q113 q120 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q169 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q170 := Oom.fuse_pos _ _ _ _ _ _ q169 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base n))
                                               have q171 := Oom.fuse_neg _ _ _ _ _ _ q168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q170
                                               have q172 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q124 q166 q171)
                                               have q173 := Oom.fuse_cancel _ _ _ _ _ _ q16 q120 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q175 := Oom.fuse_pos _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q172
                                               have q176 := Oom.fuse_left _ _ _ _ _ _ q113 q120 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 q114 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q179 := Oom.fuse_neg _ _ _ _ _ _ q178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q175
                                               have q180 := @Oom.sum_bound (Fin n) (Fintype.ofFinite (Fin n)) (fun i => 0 + 0 + 1)
                                               have q181 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q114 (Oom.dot (Int.ofNat 1) q120 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q180) q179
                                               have q182 := Oom.fuse_cancel _ _ _ _ _ _ q16 q114 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q184 := Oom.fuse_pos _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q181)
                                               have q185 := Oom.fuse_neg _ _ _ _ _ _ q117 rfl rfl rfl false false q184
                                               have q186 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q100 (Oom.dot (Int.ofNat 1) q114 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q6 _
                                                 (@Oom.eq_le q6 _ rfl)) q185
                                               let q188 := Oom.L q7
                                               let q189 := Oom.dot (Int.negSucc 0) q188 q84
                                               let q190 := Oom.dot (Int.ofNat 0) Oom.dotU q189
                                               have q197 := Oom.fuse_right _ _ _ _ _ _ q15 q81 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q188 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q202 := fun (q187 : Oom.Miss false q190 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q103) → False) (q191 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.ofNat 1) q188 Oom.dotZ)) → False) (q192 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q103)) (q193 : Oom.Miss false q85) => have q195 := (fun (q194 : Oom.Miss false q190) =>
                                                 q187 q194 q192 :); have q201 := (fun (q196 : Oom.Holds false q190) => have q200 := (Oom.fuse_pos _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) false _ q193 q196 :); (q191 q200 :) :); (Oom.pivot _ _ q195 q201 :)
                                               have q203 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
                                               have q215 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
                                               have q216 := Oom.fuse_cancel _ _ _ _ _ _ q215 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 3) (Int.negSucc 7) (Int.negSucc 0) rfl
                                               have q220 := fun (q209 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q210 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q12 → False) (q211 : Oom.Miss false q12) => have q213 := (fun (q212 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot
                                                 (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q209 q212 :); have q219 := (fun (q214 : Oom.Holds false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) =>
                                                 have q218 := (Oom.fuse_pos _ _ _ _ _ _ q217 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q214 :); (q210 q218 q211 :) :); (Oom.pivot _ _ q213 q219 :)
                                               have q221 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 256) 8 (@Eq.refl Bool true)
                                               let q223 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) (Oom.L 256) (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ)))
                                               have q231 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q232 := Oom.fuse_right _ _ _ _ _ _ q231 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                               have q237 := fun (q222 : Oom.Miss false q223 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q12 → False)
                                                 (q224 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) q9)) → False) (q225 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                 (Oom.L 256) Oom.dotZ))) (q226 : Oom.Miss false q12) => have q228 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 3) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ) rfl q225 :);
                                                 have q229 := (fun (q227 : Oom.Miss false q223) => q222 q227 q228 q226 :); have q236 := (fun (q230 : Oom.Holds false q223) =>
                                                 have q235 := (Oom.fuse_pos _ _ _ _ _ _ q234 rfl rfl rfl true _ q225 q230 :); (q224 q235 :) :); (Oom.pivot _ _ q229 q236 :)
                                               let q239 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q188 q9)
                                               have q244 := Oom.fuse_left _ _ _ _ _ _ q39 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 q188 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                               have q250 := fun (q238 : Oom.Miss false q239 → False) (q240 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q188 (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))) → False)
                                                 (q241 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) q9))) => have q248 := (fun (q243 : Oom.Holds false q239) =>
                                                 have q247 := (Oom.fuse_pos _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q241 q243 :); (q240 q247 :) :);
                                                 (Oom.pivot _ _ (fun (q242 : Oom.Miss false q239) => q238 q242) q248 :)
                                               have q251 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
                                               let q253 := Oom.L q48
                                               have q256 := fun (q252 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q49 (Oom.dot (Int.ofNat 1) q253 q34)))) (q254 : Oom.Miss false q50) => And.left q62
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q49 _ _ _ (@Oom.Order.step _ _ _ q253 _ q34 rfl) rfl) q252) q254
                                               have q258 := Nat.le_refl (0 + (0 + (0 + 1) + 1) + 0 + (0 + (0 + (0 + 1) + 1) + 0))
                                               have q259 := Oom.Laws.L_leRow _ _ (peak_le (fun (q257 : Fin n) => q258))
                                               have q260 := @Eq.refl ℕ (0 + (0 + (0 + 1) + 1) + 0 + (0 + (0 + (0 + 1) + 1) + 0))
                                               have q261 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + (0 + (0 + 1) + 1) + 0))
                                               have q262 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + (0 + (0 + 1) + 1)))
                                               have q263 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + (0 + 1) + 1))
                                               have q264 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + (0 + 1)))
                                               have q265 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 1)))
                                               have q266 := Oom.fuse_cancel _ _ _ _ _ _ q136 (Oom.L (0 + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q268 := Oom.fuse_neg _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q141
                                               have q269 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q270 := Oom.fuse_pos _ _ _ _ _ _ q269 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_zeroRow _ rfl))
                                               have q271 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 1)) Oom.dotZ))) _ q270
                                               have q272 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ _
                                                 (And.right q265) q268 q271
                                               have q273 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q275 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q272)
                                               have q276 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L (0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q277 := Oom.fuse_cancel _ _ _ _ _ _ q276 (Oom.L (0 + (0 + 1))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q279 := Oom.fuse_neg _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q275
                                               have q280 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + 1))) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 1)) Oom.dotZ)))) _ _
                                                 (And.right (And.right q264)) q279 (@Oom.FM.Forward.constImp _ _ q270)
                                               have q281 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (0 + (0 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q283 := Oom.fuse_pos _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q280)
                                               have q284 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L (0 + (0 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q285 := Oom.fuse_cancel _ _ _ _ _ _ q284 (Oom.L (0 + (0 + 1) + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q287 := Oom.fuse_neg _ _ _ _ _ _ q286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q283
                                               have q288 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + 1) + 1)) (Oom.dot (Int.ofNat 1) (Oom.L (0 + (0 + 1))) Oom.dotZ))))
                                                 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + 1) + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (And.left q263) q287
                                                 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q136 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q141)
                                               have q289 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (0 + (0 + 1) + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q291 := Oom.fuse_pos _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q288)
                                               have q292 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L (0 + (0 + 1) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q293 := Oom.fuse_cancel _ _ _ _ _ _ q292 (Oom.L (0 + (0 + (0 + 1) + 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q294 := Oom.fuse_both _ _ _ _ _ _ q293 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q295 := Oom.fuse_neg _ _ _ _ _ _ q294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q291
                                               have q296 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + (0 + 1) + 1))) (Oom.dot (Int.ofNat 1) (Oom.L
                                                 (0 + (0 + 1) + 1)) Oom.dotZ)))) _ _ (And.right (And.right q262)) q295 (@Oom.FM.Forward.constImp _ _ q270)
                                               have q297 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (0 + (0 + (0 + 1) + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q298 := Oom.fuse_both _ _ _ _ _ _ q297 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q299 := Oom.fuse_pos _ _ _ _ _ _ q298 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q296)
                                               have q300 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L (0 + (0 + (0 + 1) + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 (Oom.L (0 + (0 + (0 + 1) + 1) + 0)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q303 := Oom.fuse_neg _ _ _ _ _ _ q302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q299
                                               have q304 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + (0 + 1) + 1) + 0)) (Oom.dot (Int.ofNat 1) (Oom.L
                                                 (0 + (0 + (0 + 1) + 1))) Oom.dotZ)))) _ _ (And.left (And.right q261)) q303 (@Oom.FM.Forward.constImp _ _ q270)
                                               have q305 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (0 + (0 + (0 + 1) + 1) + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q306 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q307 := Oom.fuse_pos _ _ _ _ _ _ q306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q304)
                                               have q308 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L (0 + (0 + (0 + 1) + 1) + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q309 := Oom.fuse_cancel _ _ _ _ _ _ q308 (Oom.L (0 + (0 + (0 + 1) + 1) + 0 + (0 + (0 + (0 + 1) + 1) + 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q310 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q311 := Oom.fuse_neg _ _ _ _ _ _ q310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q307
                                               have q312 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + (0 + 1) + 1) + 0 + (0 + (0 + (0 + 1) + 1) + 0))) (Oom.dot
                                                 (Int.ofNat 1) (Oom.L (0 + (0 + (0 + 1) + 1) + 0)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                                 (0 + (0 + (0 + 1) + 1) + 0 + (0 + (0 + (0 + 1) + 1) + 0))) (Oom.dot (Int.ofNat 1) (Oom.L (0 + (0 + (0 + 1) + 1) + 0)) Oom.dotZ)))) _ (And.left (Oom.Laws.L_add_up _ _ _ q260)) q311 q311
                                               have q313 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (0 + (0 + (0 + 1) + 1) + 0 + (0 + (0 + (0 + 1) + 1) + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q314 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q315 := Oom.fuse_pos _ _ _ _ _ _ q314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q312)
                                               have q316 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.L (0 + (0 + (0 + 1) + 1) + 0 + (0 + (0 + (0 + 1) + 1) + 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q253 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                               have q319 := Oom.fuse_neg _ _ _ _ _ _ q318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q315
                                               have q320 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q253 (Oom.dot (Int.ofNat 1) (Oom.L
                                                 (0 + (0 + (0 + 1) + 1) + 0 + (0 + (0 + (0 + 1) + 1) + 0))) Oom.dotZ)))) _ q259 q319
                                               have q321 := Oom.fuse_cancel _ _ _ _ _ _ q130 q253 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q322 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q323 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L (Nat.card (Fin n))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q325 := Oom.fuse_pos _ _ _ _ _ _ q324 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ q32 q46)
                                               have q326 := Oom.fuse_pos _ _ _ _ _ _ q322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q325 (Oom.FM.Forward.toHolds _ _ q320)
                                               have q327 := Oom.fuse_left _ _ _ _ _ _ q125 q253 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q328 := Oom.fuse_cancel _ _ _ _ _ _ q327 q49 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q329 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                               have q330 := Oom.fuse_neg _ _ _ _ _ _ q329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q326
                                               have q331 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                               have q332 := Oom.fuse_cancel _ _ _ _ _ _ q331 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q334 := Oom.fuse_pos _ _ _ _ _ _ q333 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base n))
                                               have q335 := Oom.fuse_cancel _ _ _ _ _ _ q113 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
                                               have q337 := Oom.fuse_neg _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q334
                                               have q338 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q256 q330 q337)
                                               have q339 := Oom.fuse_cancel _ _ _ _ _ _ q16 q49 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q340 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                               have q341 := Oom.fuse_pos _ _ _ _ _ _ q340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q338
                                               have q342 := Oom.fuse_left _ _ _ _ _ _ q113 q49 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 q64 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                               have q345 := Oom.fuse_neg _ _ _ _ _ _ q344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q341
                                               have q346 := Oom.FM.Forward.lift1 (Oom.Miss false q65) _ (@Oom.Laws.L_leRow q3 _ (@Oom.sum_bound _ _ _)) q345
                                               have q347 := Oom.fuse_cancel _ _ _ _ _ _ q16 q64 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                               have q349 := Oom.fuse_pos _ _ _ _ _ _ q348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q346)
                                               have q350 := Oom.fuse_left _ _ _ _ _ _ q113 q64 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q351 := Oom.fuse_cancel _ _ _ _ _ _ q350 q81 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                               have q353 := Oom.fuse_neg _ _ _ _ _ _ q352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q349
                                               have q354 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q81 q67))) _ _ (And.right q98) q353 (@Oom.FM.Forward.constImp _ _ q270)
                                               have q355 := Oom.fuse_cancel _ _ _ _ _ _ q16 q81 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                               have q357 := Oom.fuse_pos _ _ _ _ _ _ q356 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q354)
                                               have q358 := Oom.fuse_left _ _ _ _ _ _ q113 q81 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q359 := Oom.fuse_cancel _ _ _ _ _ _ q358 q188 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                               have q361 := Oom.fuse_neg _ _ _ _ _ _ q360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q357
                                               have q362 := Oom.fuse_left _ _ _ _ _ _ q113 q100 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q188 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                               have q365 := Oom.fuse_cancel _ _ _ _ _ _ q332 q100 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q367 := Oom.fuse_pos _ _ _ _ _ _ q366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q186)
                                               have q368 := Oom.fuse_neg _ _ _ _ _ _ q364 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q367
                                               have q369 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU q189)) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q188 q103))) _ q251 q361 q368
                                               have q375 := fun (q1 : Nat.lt q2 q7) => have q204 := (Oom.combine _ _ _ q202 (And.left q203) (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q205 := (Oom.combine _ _ _ q97 (And.left q98)
                                                 (Oom.combine _ _ _ q111 q186 q204) :); have q206 := (Oom.combine _ _ _ q79 (@Oom.Laws.L_leRow q3 _ (@Oom.sum_bound _ _ _)) q205 :); have q207 := (Oom.combine _ _ _ q61 (And.left
                                                 (And.right q62)) q206 :); have q208 := (Oom.combine _ _ _ q30 (Oom.Laws.L_zeroRow _ rfl) (Oom.combine _ _ _ q45 q46 q207) :); have q372 := (fun (q370 : Oom.Miss true (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q188 (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.step _ _ _ q188 _ _ rfl) q370) :); have q373 := (Oom.combine _ _ _ q237 (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q2)) (Oom.combine _ _ _ q250 q369 q372) :);
                                                 (Oom.combine _ _ _ q21 q208 (Oom.combine _ _ _ q220 q221 q373) :)
                                               exact Nat.le_of_not_gt q375)

end Greedy

open Greedy

private lemma greedy_ok [Finite I] (s t : Fin (richSize I) → I)
    (hr : Rich fun e => (s e, t e)) (p : PairMask I) (hp : pop p.1 = pop p.2) :
    Almost (edge s t (picked s t p)) p := by
  let r := edge s t (picked s t p)
  let x i k := (flags s t p k).1 i
  let y j k := (flags s t p k).2 j
  have mx i : Antitone (x i) := by
    rw [Fin.antitone_iff_succ_le]
    intro e
    simp only [x, flags, run_succ, writeAt]
    split
    · subst i; exact And.left
    · exact le_rfl
  have my j : Antitone (y j) := by
    rw [Fin.antitone_iff_succ_le]
    intro e
    simp only [y, flags, run_succ, writeAt]
    split
    · subst j; exact And.left
    · exact le_rfl
  -- If picked, that endpoint flag falls (once!). Conversely
  -- falling implies picked, so missed positions stay active.
  have fx i e : Fall (x i) e ↔ picked s t p e ∧ s e = i := by
    by_cases h : i = s e
    · subst i
      simp only [Fall, x, picked, flags, run_succ, writeAt, if_true]
      tauto
    simp [Fall, x, flags, run_succ, writeAt, h, Ne.symm h]
  have fy j e : Fall (y j) e ↔ picked s t p e ∧ t e = j := by
    by_cases h : j = t e
    · subst j
      simp only [Fall, y, picked, flags, run_succ, writeAt, if_true]
      tauto
    simp [Fall, y, flags, run_succ, writeAt, h, Ne.symm h]
  have M : r.Matching := by
    constructor
    · rintro i j j' ⟨e, h, a, rfl⟩ ⟨f, g, b, rfl⟩
      exact congrArg t (fall_unique (mx i) ((fx _ _).2 ⟨h, a⟩) ((fx _ _).2 ⟨g, b⟩))
    · rintro i i' j ⟨e, h, rfl, a⟩ ⟨f, g, rfl, b⟩
      exact congrArg s (fall_unique (my j) ((fy _ _).2 ⟨h, a⟩) ((fy _ _).2 ⟨g, b⟩))
  have ha : r.dom ≤ p.1 := by
    rintro _ ⟨_, e, h, rfl, _⟩
    exact mx _ (Fin.zero_le e.castSucc) h.1
  have hb : r.ran ≤ p.2 := by
    rintro _ ⟨_, e, h, _, rfl⟩
    exact my _ (Fin.zero_le e.castSucc) h.2
  have eq : pop (fun i => p.1 i ∧ ¬ r.dom i) = pop (fun j => p.2 j ∧ ¬ r.ran j) := by
    have := pop_sdiff_add ha
    have := pop_sdiff_add hb
    have := M.pop
    omega
  refine ⟨M, ha, hb, eq, ?_⟩
  change pop (fun i => p.1 i ∧ ¬ r.dom i) ≤ _
  by_contra! big
  -- Some edge allegedly in the misses would have been picked.
  obtain ⟨e, ⟨a, c⟩, ⟨b, d⟩⟩ := hr _ _ big (big.trans_eq eq)
  apply c
  refine ⟨t e, e, ⟨stay (p := x _) a ?_ _, stay (p := y _) b ?_ _⟩, rfl, rfl⟩
  · intro f fall
    obtain ⟨h, g⟩ := (fx _ _).1 fall
    exact c ⟨_, f, h, g, rfl⟩
  · intro f fall
    obtain ⟨h, g⟩ := (fy _ _).1 fall
    exact d ⟨_, f, h, rfl, g⟩

/-- A fabric and circuit for almost matching masks. -/
lemma greedy [Finite I] :
    ∃ (f : Fabric I I) (pick : PairMask I → f.Knob),
      f.toll ≤ 2 ^ shield 600 * Nat.card I ∧
      Gates pick (2 ^ shield 600 * Nat.card I) ∧
      ∀ p, pop p.1 = pop p.2 → Almost (f.get (pick p)) p := by
  obtain ⟨edges, h⟩ := rich_exists (I := I)
  let s e := (edges e).1
  let t e := (edges e).2
  exact ⟨.edges s t, picked s t, by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     let q2 := 2 ^ shield 600 * Nat.card I
                                     let q3 := richSize I
                                     have q4 := @Finite.of_fintype (Fin q3) (Fin.fintype q3)
                                     let q6 := Oom.L (Nat.card I)
                                     let q7 := Oom.dot (Int.ofNat 1) q6 Oom.dotZ
                                     let q8 := Oom.dot (Int.ofNat 0) Oom.dotU q7
                                     let q10 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)
                                     have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                     have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q19 := fun (q5 : Oom.Miss false q8 → False) (q9 : Oom.Miss false q10 → False) => have q17 := (fun (q12 : Oom.Holds false q8) => have q16 := (Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl false _
                                       (Oom.miss_neg false (Int.negSucc 0) rfl) q12 :); (q9 q16 :) :); (Oom.pivot _ _ (fun (q11 : Oom.Miss false q8) => q5 q11) q17 :)
                                     let q21 := Oom.L (2 ^ shield 520 * Nat.card I)
                                     let q22 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 Oom.dotZ)
                                     let q24 := Oom.dot (Int.ofNat 1) q21 Oom.dotZ
                                     have q31 := fun (q20 : Oom.Miss false q22 → Oom.Miss false q8 → False) (q23 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q24) → False) (q25 : Oom.Miss false q8) => have q29 := (fun
                                       (q27 : Oom.Holds false q22) => q23 (@Oom.fuse_pos _ _ _ _ q22 _ (@Oom.fuse_both _ _ _ q24 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q13 q21 _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ (Oom.miss_neg false
                                       (Int.negSucc 0) rfl) q27) :); (Oom.pivot _ _ (fun (q26 : Oom.Miss false q22) => q20 q26 q25) q29 :)
                                     have q32 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 ^ shield 520 * Nat.card I))
                                     let q34 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) q24)
                                     have q39 := Oom.fuse_right _ _ _ _ _ _ q13 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L q3) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q45 := fun (q33 : Oom.Miss false q34 → False) (q35 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) Oom.dotZ)) → False) (q36 : Oom.Miss false (Oom.dot
                                       (Int.ofNat 0) Oom.dotU q24)) => have q43 := (fun (q38 : Oom.Holds false q34) => have q42 := (Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) false _ q36 q38 :); (q35 q42 :) :); (Oom.pivot _ _ (fun (q37 : Oom.Miss false q34) => q33 q37) q43 :)
                                     let q47 := Oom.L (Nat.card (Fin q3))
                                     let q48 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q47 (Oom.dot (Int.ofNat 1) (Oom.L q3) Oom.dotZ))
                                     have q53 := Oom.fuse_right _ _ _ _ _ _ q13 (Oom.L q3) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q59 := fun (q46 : Oom.Miss false q48 → False) (q49 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q47 Oom.dotZ)) → False) (q50 : Oom.Miss false (Oom.dot
                                       (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) Oom.dotZ))) => have q57 := (fun (q52 : Oom.Holds false q48) => have q56 := (Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q50 q52 :); (q49 q56 :) :); (Oom.pivot _ _ (fun (q51 : Oom.Miss false q48) => q46 q51) q57 :)
                                     have q60 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q3))
                                     let q62 := Oom.L (128 * Nat.card (Fin q3))
                                     let q63 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q62 Oom.dotZ)
                                     let q65 := Oom.dot (Int.ofNat 1) q62 Oom.dotZ
                                     have q72 := fun (q61 : Oom.Miss false q63 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q47 Oom.dotZ)) → False) (q64 : Oom.Miss false (Oom.dot
                                       (Int.ofNat 0) Oom.dotU q65) → False) (q66 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q47 Oom.dotZ))) => have q70 := (fun (q68 : Oom.Holds false q63) => q64
                                       (@Oom.fuse_pos _ _ _ _ q63 _ (@Oom.fuse_both _ _ _ q65 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q13 q62 _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
                                       (Oom.miss_neg false (Int.negSucc 0) rfl) q68) :); (Oom.pivot _ _ (fun (q67 : Oom.Miss false q63) => q61 q67 q66) q70 :)
                                     have q73 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (128 * Nat.card (Fin q3)))
                                     let q75 := Oom.L (Fabric.edges s t).toll
                                     let q76 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q75 q65)
                                     have q81 := Oom.fuse_right _ _ _ _ _ _ q13 q62 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q87 := fun (q74 : Oom.Miss false q76 → False) (q77 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q75 Oom.dotZ)) → False) (q78 : Oom.Miss false (Oom.dot
                                       (Int.ofNat 0) Oom.dotU q65)) => have q85 := (fun (q80 : Oom.Holds false q76) => have q84 := (Oom.fuse_pos _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) false _ q78 q80 :); (q77 q84 :) :); (Oom.pivot _ _ (fun (q79 : Oom.Miss false q76) => q74 q79) q85 :)
                                     have q88 := Oom.eq_le _ _ (@Fabric.toll_edges _ _ _ q4 qi1 qi1 s t)
                                     have q99 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 73)
                                     have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.L (2 ^ shield 600)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 527) (Int.negSucc 599) (Int.negSucc 0) rfl
                                     have q104 := fun (q93 : Oom.Miss false (Oom.dot (Int.negSucc 599) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 600)) Oom.dotZ)) → False) (q94 : Oom.Miss true (Oom.dot (Int.ofNat 527) Oom.dotU
                                       (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 600)) Oom.dotZ)) → Oom.Miss false q10 → False) (q95 : Oom.Miss false q10) => have q97 := (fun (q96 : Oom.Miss false (Oom.dot (Int.negSucc 599) Oom.dotU
                                       (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 600)) Oom.dotZ))) => q93 q96 :); have q103 := (fun (q98 : Oom.Holds false (Oom.dot (Int.negSucc 599) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                       (2 ^ shield 600)) Oom.dotZ))) => have q102 := (Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q98 :);
                                       (q94 q102 q95 :) :); (Oom.pivot _ _ q97 q103 :)
                                     have q105 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 600))
                                     have q106 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                     have q107 := Oom.fuse_left _ _ _ _ _ _ q106 (Oom.V (shield 600)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q108 := Oom.fuse_cancel _ _ _ _ _ _ q107 (Oom.L (2 ^ shield 600)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 0) (Int.negSucc 599) (Int.ofNat 600) (@Eq.refl ℤ (Int.ofNat 600))
                                     have q110 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 599) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 600)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 600)))
                                     have q111 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V (shield 600)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 600) (Int.negSucc 599) (Int.ofNat 0) rfl
                                     have q113 := Oom.fuse_pos _ _ _ _ _ _ q112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q110
                                     have q114 := Oom.fuse_neg _ _ _ _ _ _ q109 rfl rfl rfl false false q113
                                     have q115 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 600)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 600)) Oom.dotZ)))) _ q105 q114
                                     let q117 := Oom.L q2
                                     let q118 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q117 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 600)) (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)))
                                     have q126 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q127 := Oom.fuse_right _ _ _ _ _ _ q126 (Oom.L (2 ^ shield 600)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 q117 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 527) (Int.ofNat 0) (Int.ofNat 527) (@Eq.refl ℤ (Int.ofNat 527))
                                     have q132 := fun (q116 : Oom.Miss false q118 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 600)) Oom.dotZ)) → Oom.Miss false q10 → False)
                                       (q119 : Oom.Miss true (Oom.dot (Int.ofNat 527) Oom.dotU (Oom.dot (Int.negSucc 0) q117 q7)) → False) (q120 : Oom.Miss true (Oom.dot (Int.ofNat 527) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                       (2 ^ shield 600)) Oom.dotZ))) (q121 : Oom.Miss false q10) => have q123 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 527) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 600)) Oom.dotZ) rfl q120 :);
                                       have q124 := (fun (q122 : Oom.Miss false q118) => q116 q122 q123 q121 :); have q131 := (fun (q125 : Oom.Holds false q118) => have q130 := (Oom.fuse_pos _ _ _ _ _ _ q129 rfl rfl rfl true _ q120 q125 :);
                                       (q119 q130 :) :); (Oom.pivot _ _ q124 q131 :)
                                     let q134 := Oom.dot (Int.ofNat 527) Oom.dotU (Oom.dot (Int.negSucc 0) q75 q7)
                                     have q139 := Oom.fuse_right _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q140 := Oom.fuse_left _ _ _ _ _ _ q139 q117 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.ofNat 527) (Int.ofNat 527) (@Eq.refl ℤ (Int.ofNat 527))
                                     have q146 := fun (q133 : Oom.Miss false q134 → False) (q135 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q75 (Oom.dot (Int.negSucc 0) q117 Oom.dotZ))) → False)
                                       (q136 : Oom.Miss true (Oom.dot (Int.ofNat 527) Oom.dotU (Oom.dot (Int.negSucc 0) q117 q7))) => have q144 := (fun (q138 : Oom.Holds false q134) =>
                                       have q143 := (Oom.fuse_pos _ _ _ _ _ _ q142 rfl rfl rfl true _ q136 q138 :); (q135 q143 :) :); (Oom.pivot _ _ (fun (q137 : Oom.Miss false q134) => q133 q137) q144 :)
                                     have q147 := Oom.fuse_right _ _ _ _ _ _ q106 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q148 := Oom.fuse_left _ _ _ _ _ _ q147 q62 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 q75 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 0) (Int.ofNat 527) (Int.negSucc 526) (@Eq.refl ℤ (Int.negSucc 526))
                                     have q154 := fun (q151 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q62 (Oom.dot (Int.ofNat 1) q47 (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ)))))
                                       (q152 : Oom.Miss false q63) => And.left q73 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q62 _ _ _ (@Oom.Order.step _ _ _ q47 _ _ rfl) rfl) q151) q152
                                     have q155 := Oom.fuse_left _ _ _ _ _ _ q147 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q156 := Oom.fuse_left _ _ _ _ _ _ q155 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q157 := Oom.fuse_cancel _ _ _ _ _ _ q156 q62 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.ofNat 0) (Int.ofNat 527) (Int.negSucc 526) (@Eq.refl ℤ (Int.negSucc 526))
                                     have q159 := Oom.fuse_cancel _ _ _ _ _ _ q106 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q160 := Oom.fuse_left _ _ _ _ _ _ q159 (Oom.L (2 ^ shield 520)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.ofNat 520) (Int.negSucc 519) (@Eq.refl ℤ (Int.negSucc 519))
                                     have q163 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 520))
                                     have q164 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 520) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 520)) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (shield_eq 520)))
                                     have q165 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V (shield 520)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.negSucc 519) (Int.ofNat 520) (Int.ofNat 0) rfl
                                     have q167 := Oom.fuse_pos _ _ _ _ _ _ q166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q164
                                     have q168 := Oom.fuse_left _ _ _ _ _ _ q106 (Oom.V (shield 520)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 (Oom.L (2 ^ shield 520)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 0) (Int.ofNat 520) (Int.negSucc 519) (@Eq.refl ℤ (Int.negSucc 519))
                                     have q171 := Oom.fuse_neg _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q167
                                     have q172 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 520)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 520)) Oom.dotZ)))) _ q163 q171
                                     have q173 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (2 ^ shield 520)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.negSucc 519) (Int.ofNat 520) (Int.ofNat 0) rfl
                                     have q175 := Oom.fuse_pos _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q172)
                                     have q176 := Oom.fuse_neg _ _ _ _ _ _ q162 rfl rfl rfl false false q175
                                     have q177 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 520)
                                     have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.negSucc 520) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q180 := Oom.fuse_pos _ _ _ _ _ _ q179 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                                     have q181 := Oom.fuse_cancel _ _ _ _ _ _ q147 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.negSucc 0) (Int.ofNat 520) (Int.negSucc 520) rfl
                                     have q183 := Oom.fuse_neg _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q180
                                     have q184 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 520)) q7)))) (Oom.Miss false q22) _
                                       (And.left q32) q176 q183
                                     have q185 := Oom.fuse_cancel _ _ _ _ _ _ q14 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.negSucc 519) (Int.ofNat 520) (Int.ofNat 0) rfl
                                     have q187 := Oom.fuse_pos _ _ _ _ _ _ q186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q184)
                                     have q188 := Oom.fuse_left _ _ _ _ _ _ q147 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0) (Int.ofNat 520) (Int.negSucc 519) (@Eq.refl ℤ (Int.negSucc 519))
                                     have q191 := Oom.fuse_neg _ _ _ _ _ _ q190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q187
                                     have q192 := Oom.FM.Forward.lift1 (Oom.Miss false q34) _ (@Oom.Laws.L_leRow q3 _ (@Oom.eq_le q3 _ (@Eq.refl ℕ (2 ^ shield 520 * Nat.card I)))) q191
                                     have q193 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L q3) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.negSucc 519) (Int.ofNat 520) (Int.ofNat 0) rfl
                                     have q195 := Oom.fuse_pos _ _ _ _ _ _ q194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q192)
                                     have q196 := Oom.fuse_left _ _ _ _ _ _ q147 (Oom.L q3) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.ofNat 520) (Int.negSucc 519) (@Eq.refl ℤ (Int.negSucc 519))
                                     have q199 := Oom.fuse_neg _ _ _ _ _ _ q198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q195
                                     have q200 := Oom.FM.Forward.lift1 (Oom.Miss false q48) _ q60 q199
                                     have q201 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.negSucc 526) (Int.ofNat 520) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                     have q204 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 128) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                     have q206 := Oom.fuse_pos _ _ _ _ _ _ q205 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 128 rfl 7 (@Eq.refl Bool true)))
                                     have q207 := Oom.fuse_pos _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q206 (Oom.FM.Forward.toHolds _ _ q200)
                                     have q208 := Oom.fuse_neg _ _ _ _ _ _ q158 rfl rfl rfl false false q207
                                     have q209 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 527)
                                     have q210 := Oom.fuse_cancel _ _ _ _ _ _ q209 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.negSucc 527) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q212 := Oom.fuse_pos _ _ _ _ _ _ q211 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                                     have q213 := Oom.fuse_cancel _ _ _ _ _ _ q147 q62 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.negSucc 0) (Int.ofNat 527) (Int.negSucc 527) rfl
                                     have q215 := Oom.fuse_neg _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q212
                                     have q216 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q154 q208 q215)
                                     have q217 := Oom.fuse_cancel _ _ _ _ _ _ q14 q62 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.negSucc 526) (Int.ofNat 527) (Int.ofNat 0) rfl
                                     have q219 := Oom.fuse_pos _ _ _ _ _ _ q218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q216
                                     have q220 := Oom.fuse_neg _ _ _ _ _ _ q150 rfl rfl rfl false false q219
                                     have q221 := Oom.FM.Forward.lift1 (Oom.Miss false q76) _ (Oom.Laws.L_leRow _ _ q88) q220
                                     have q227 := fun (q1 : Nat.lt q2 (Fabric.edges s t).toll) => have q89 := (Oom.combine _ _ _ q87 (Oom.Laws.L_leRow _ _ q88) (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q90 := (Oom.combine _ _ _ q72
                                       (And.right (And.right q73)) q89 :); have q91 := (Oom.combine _ _ _ q45 (@Oom.Laws.L_leRow q3 _ (@Oom.eq_le q3 _ (@Eq.refl ℕ (2 ^ shield 520 * Nat.card I)))) (Oom.combine _ _ _ q59 q60 q90) :);
                                       have q92 := (Oom.combine _ _ _ q31 (And.right (And.right q32)) q91 :); have q224 := (fun (q222 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q75 (Oom.dot
                                       (Int.negSucc 0) q117 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q117 q75 _ _ rfl) q222) :); have q225 := (Oom.combine _ _ _ q132
                                       (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q2)) (Oom.combine _ _ _ q146 q221 q224) :); (Oom.combine _ _ _ q19 q92 (Oom.combine _ _ _ q104 q115 q225) :)
                                     exact Nat.le_of_not_gt q227), (picked_gates s t).le (by (set_option backward.isDefEq.respectTransparency false in
                                                                                              let q2 := 2 ^ shield 600 * Nat.card I
                                                                                              let q3 := richSize I
                                                                                              let q5 := Oom.L (Nat.card I)
                                                                                              let q6 := Oom.dot (Int.ofNat 1) q5 Oom.dotZ
                                                                                              let q7 := Oom.dot (Int.ofNat 0) Oom.dotU q6
                                                                                              let q9 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 Oom.dotZ)
                                                                                              have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                              have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                              have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                              have q18 := fun (q4 : Oom.Miss false q7 → False) (q8 : Oom.Miss false q9 → False) => have q16 := (fun (q11 : Oom.Holds false q7) =>
                                                                                                have q15 := (Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q11 :); (q8 q15 :) :);
                                                                                                (Oom.pivot _ _ (fun (q10 : Oom.Miss false q7) => q4 q10) q16 :)
                                                                                              let q20 := Oom.L (2 ^ shield 520 * Nat.card I)
                                                                                              let q21 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 Oom.dotZ)
                                                                                              let q23 := Oom.dot (Int.ofNat 1) q20 Oom.dotZ
                                                                                              have q30 := fun (q19 : Oom.Miss false q21 → Oom.Miss false q7 → False) (q22 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q23) → False)
                                                                                                (q24 : Oom.Miss false q7) => have q28 := (fun (q26 : Oom.Holds false q21) => q22 (@Oom.fuse_pos _ _ _ _ q21 _ (@Oom.fuse_both _ _ _ q23 _ _
                                                                                                (@Oom.fuse_cancel _ _ _ _ _ _ q12 q20 _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q26) :);
                                                                                                (Oom.pivot _ _ (fun (q25 : Oom.Miss false q21) => q19 q25 q24) q28 :)
                                                                                              have q31 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 ^ shield 520 * Nat.card I))
                                                                                              let q33 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) q23)
                                                                                              have q38 := Oom.fuse_right _ _ _ _ _ _ q12 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                              have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L q3) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                              have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                              have q44 := fun (q32 : Oom.Miss false q33 → False) (q34 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
                                                                                                (Oom.L q3) Oom.dotZ)) → False) (q35 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q23)) => have q42 := (fun (q37 : Oom.Holds false q33) =>
                                                                                                have q41 := (Oom.fuse_pos _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q35 q37 :); (q34 q41 :) :);
                                                                                                (Oom.pivot _ _ (fun (q36 : Oom.Miss false q33) => q32 q36) q42 :)
                                                                                              let q46 := Oom.L (256 * q3)
                                                                                              let q47 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q46 Oom.dotZ)
                                                                                              have q55 := fun (q45 : Oom.Miss false q47 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) Oom.dotZ)) → False)
                                                                                                (q48 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q46 Oom.dotZ)) → False) (q49 : Oom.Miss false (Oom.dot
                                                                                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) Oom.dotZ))) => have q53 := (fun (q51 : Oom.Holds false q47) => q48
                                                                                                (@Oom.fuse_pos _ _ _ _ q47 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q12 q46 _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true)
                                                                                                (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q51) :);
                                                                                                (Oom.pivot _ _ (fun (q50 : Oom.Miss false q47) => q45 q50 q49) q53 :)
                                                                                              have q56 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (256 * q3))
                                                                                              have q66 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 72)
                                                                                              have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 (Oom.L (2 ^ shield 600)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                              have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 528) (Int.negSucc 599) (Int.negSucc 0) rfl
                                                                                              have q71 := fun (q60 : Oom.Miss false (Oom.dot (Int.negSucc 599) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 600)) Oom.dotZ)) → False)
                                                                                                (q61 : Oom.Miss true (Oom.dot (Int.ofNat 528) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 600)) Oom.dotZ)) → Oom.Miss false q9 → False)
                                                                                                (q62 : Oom.Miss false q9) => have q64 := (fun (q63 : Oom.Miss false (Oom.dot (Int.negSucc 599) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                                                                                (2 ^ shield 600)) Oom.dotZ))) => q60 q63 :); have q70 := (fun (q65 : Oom.Holds false (Oom.dot (Int.negSucc 599) Oom.dotU (Oom.dot (Int.ofNat 1)
                                                                                                (Oom.L (2 ^ shield 600)) Oom.dotZ))) => have q69 := (Oom.fuse_pos _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q65 :); (q61 q69 q62 :) :); (Oom.pivot _ _ q64 q70 :)
                                                                                              have q72 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 600))
                                                                                              have q73 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                              have q74 := Oom.fuse_left _ _ _ _ _ _ q73 (Oom.V (shield 600)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                              have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.L (2 ^ shield 600)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                              have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.negSucc 599) (Int.ofNat 600) (@Eq.refl ℤ (Int.ofNat 600))
                                                                                              have q77 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 599) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 600)) Oom.dotZ)) (And.right
                                                                                                (Oom.Laws.V_num _ _ (shield_eq 600)))
                                                                                              have q78 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V (shield 600)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                              have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 600) (Int.negSucc 599) (Int.ofNat 0) rfl
                                                                                              have q80 := Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q77
                                                                                              have q81 := Oom.fuse_neg _ _ _ _ _ _ q76 rfl rfl rfl false false q80
                                                                                              have q82 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 600)) (Oom.dot
                                                                                                (Int.negSucc 0) (Oom.V (shield 600)) Oom.dotZ)))) _ q72 q81
                                                                                              let q84 := Oom.L q2
                                                                                              let q85 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q84 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 600)) (Oom.dot
                                                                                                (Int.negSucc 0) q5 Oom.dotZ)))
                                                                                              have q93 := Oom.fuse_cancel _ _ _ _ _ _ q12 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                              have q94 := Oom.fuse_right _ _ _ _ _ _ q93 (Oom.L (2 ^ shield 600)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                              have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q84 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                              have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 528) (Int.ofNat 0) (Int.ofNat 528) (@Eq.refl ℤ (Int.ofNat 528))
                                                                                              have q99 := fun (q83 : Oom.Miss false q85 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                                                                                (2 ^ shield 600)) Oom.dotZ)) → Oom.Miss false q9 → False) (q86 : Oom.Miss true (Oom.dot (Int.ofNat 528) Oom.dotU (Oom.dot
                                                                                                (Int.negSucc 0) q84 q6)) → False) (q87 : Oom.Miss true (Oom.dot (Int.ofNat 528) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                                                                                (2 ^ shield 600)) Oom.dotZ))) (q88 : Oom.Miss false q9) => have q90 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 528) (Oom.dot
                                                                                                (Int.negSucc 0) (Oom.L (2 ^ shield 600)) Oom.dotZ) rfl q87 :); have q91 := (fun (q89 : Oom.Miss false q85) => q83 q89 q90 q88 :);
                                                                                                have q98 := (fun (q92 : Oom.Holds false q85) => have q97 := (Oom.fuse_pos _ _ _ _ _ _ q96 rfl rfl rfl true _ q87 q92 :); (q86 q97 :) :);
                                                                                                (Oom.pivot _ _ q91 q98 :)
                                                                                              let q101 := Oom.dot (Int.ofNat 528) Oom.dotU (Oom.dot (Int.negSucc 0) q46 q6)
                                                                                              have q106 := Oom.fuse_right _ _ _ _ _ _ q12 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                              have q107 := Oom.fuse_left _ _ _ _ _ _ q106 q84 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                              have q108 := Oom.fuse_cancel _ _ _ _ _ _ q107 q46 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                              have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 0) (Int.ofNat 528) (Int.ofNat 528) (@Eq.refl ℤ (Int.ofNat 528))
                                                                                              have q113 := fun (q100 : Oom.Miss false q101 → False) (q102 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q46 (Oom.dot
                                                                                                (Int.negSucc 0) q84 Oom.dotZ))) → False) (q103 : Oom.Miss true (Oom.dot (Int.ofNat 528) Oom.dotU (Oom.dot (Int.negSucc 0) q84 q6))) =>
                                                                                                have q111 := (fun (q105 : Oom.Holds false q101) => have q110 := (Oom.fuse_pos _ _ _ _ _ _ q109 rfl rfl rfl true _ q103 q105 :);
                                                                                                (q102 q110 :) :); (Oom.pivot _ _ (fun (q104 : Oom.Miss false q101) => q100 q104) q111 :)
                                                                                              have q117 := fun (q114 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q46 (Oom.dot (Int.ofNat 1) (Oom.L q3) (Oom.dot
                                                                                                (Int.ofNat 1) (Oom.L 256) Oom.dotZ))))) (q115 : Oom.Miss false q47) => And.left q56 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q46 _ _ _
                                                                                                (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q114) q115
                                                                                              have q118 := Oom.fuse_right _ _ _ _ _ _ q73 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                              have q119 := Oom.fuse_left _ _ _ _ _ _ q118 (Oom.L 256) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                              have q120 := Oom.fuse_left _ _ _ _ _ _ q119 (Oom.L q3) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                              have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q46 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                              have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 528) (Int.negSucc 527) rfl
                                                                                              have q123 := Oom.fuse_cancel _ _ _ _ _ _ q73 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                              have q124 := Oom.fuse_left _ _ _ _ _ _ q123 (Oom.L (2 ^ shield 520)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                              have q125 := Oom.fuse_cancel _ _ _ _ _ _ q124 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                              have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 0) (Int.ofNat 520) (Int.negSucc 519) (@Eq.refl ℤ (Int.negSucc 519))
                                                                                              have q127 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 520))
                                                                                              have q128 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 520) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 520)) Oom.dotZ)) (And.left
                                                                                                (Oom.Laws.V_num _ _ (shield_eq 520)))
                                                                                              have q129 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V (shield 520)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                              have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.negSucc 519) (Int.ofNat 520) (Int.ofNat 0) rfl
                                                                                              have q131 := Oom.fuse_pos _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q128
                                                                                              have q132 := Oom.fuse_left _ _ _ _ _ _ q73 (Oom.V (shield 520)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                              have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 (Oom.L (2 ^ shield 520)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                              have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 520) (Int.negSucc 519) (@Eq.refl ℤ (Int.negSucc 519))
                                                                                              have q135 := Oom.fuse_neg _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q131
                                                                                              have q136 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 520)) (Oom.dot
                                                                                                (Int.ofNat 1) (Oom.V (shield 520)) Oom.dotZ)))) _ q127 q135
                                                                                              have q137 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (2 ^ shield 520)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                              have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.negSucc 519) (Int.ofNat 520) (Int.ofNat 0) rfl
                                                                                              have q139 := Oom.fuse_pos _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                                (Oom.FM.Forward.toHolds _ _ q136)
                                                                                              have q140 := Oom.fuse_neg _ _ _ _ _ _ q126 rfl rfl rfl false false q139
                                                                                              have q141 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 520)
                                                                                              have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                              have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.negSucc 520) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                              have q144 := Oom.fuse_pos _ _ _ _ _ _ q143 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _
                                                                                                (@Oom.Laws.L_base _))
                                                                                              have q145 := Oom.fuse_cancel _ _ _ _ _ _ q118 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                              have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.negSucc 0) (Int.ofNat 520) (Int.negSucc 520) rfl
                                                                                              have q147 := Oom.fuse_neg _ _ _ _ _ _ q146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q144
                                                                                              have q148 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.ofNat 1) (Oom.L
                                                                                                (2 ^ shield 520)) q6)))) (Oom.Miss false q21) _ (And.left q31) q140 q147
                                                                                              have q149 := Oom.fuse_cancel _ _ _ _ _ _ q13 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                              have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.negSucc 519) (Int.ofNat 520) (Int.ofNat 0) rfl
                                                                                              have q151 := Oom.fuse_pos _ _ _ _ _ _ q150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero
                                                                                                (Oom.FM.Forward.toHolds _ _ q148)
                                                                                              have q152 := Oom.fuse_left _ _ _ _ _ _ q118 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                              have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                              have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.ofNat 520) (Int.negSucc 519) (@Eq.refl ℤ (Int.negSucc 519))
                                                                                              have q155 := Oom.fuse_neg _ _ _ _ _ _ q154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q151
                                                                                              have q156 := Oom.FM.Forward.lift1 (Oom.Miss false q33) _ (@Oom.Laws.L_leRow q3 _ (@Oom.eq_le q3 _ (@Eq.refl ℕ
                                                                                                (2 ^ shield 520 * Nat.card I)))) q155
                                                                                              have q157 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L 256) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                              have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 (Oom.L q3) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                              have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.negSucc 527) (Int.ofNat 520) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
                                                                                              have q160 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 256) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                              have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.negSucc 7) (Int.ofNat 8) (Int.ofNat 0) rfl
                                                                                              have q162 := Oom.fuse_pos _ _ _ _ _ _ q161 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 256 rfl 8
                                                                                                (@Eq.refl Bool true)))
                                                                                              have q163 := Oom.fuse_pos _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q162
                                                                                                (Oom.FM.Forward.toHolds _ _ q156)
                                                                                              have q164 := Oom.fuse_neg _ _ _ _ _ _ q122 rfl rfl rfl false false q163
                                                                                              have q165 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 528)
                                                                                              have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                              have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.negSucc 528) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                              have q168 := Oom.fuse_pos _ _ _ _ _ _ q167 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _
                                                                                                (@Oom.Laws.L_base _))
                                                                                              have q169 := Oom.fuse_cancel _ _ _ _ _ _ q118 q46 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                              have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.negSucc 0) (Int.ofNat 528) (Int.negSucc 528) rfl
                                                                                              have q171 := Oom.fuse_neg _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q168
                                                                                              have q178 := fun (q1 : Nat.lt q2 (256 * q3)) => have q57 := (Oom.combine _ _ _ q55 (And.right (And.right q56)) (And.right
                                                                                                (Oom.Laws.L_ltRow _ _ q1)) :); have q58 := (Oom.combine _ _ _ q44 (@Oom.Laws.L_leRow q3 _ (@Oom.eq_le q3 _ (@Eq.refl ℕ
                                                                                                (2 ^ shield 520 * Nat.card I)))) q57 :); have q59 := (Oom.combine _ _ _ q30 (And.right (And.right q31)) q58 :); have q174 := (fun
                                                                                                (q172 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q46 (Oom.dot (Int.negSucc 0) q84 Oom.dotZ)))) => And.left
                                                                                                (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q84 q46 _ _ rfl) q172) :); have q175 := (Oom.combine _ _ _ q113
                                                                                                (Oom.FM.Forward.lift2 _ _ _ q117 q164 q171) q174 :); have q176 := (Oom.combine _ _ _ q99 (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q2)) q175 :);
                                                                                                (Oom.combine _ _ _ q18 q59 (Oom.combine _ _ _ q71 q82 q176) :)
                                                                                              exact Nat.le_of_not_gt q178)), greedy_ok s t h⟩

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
