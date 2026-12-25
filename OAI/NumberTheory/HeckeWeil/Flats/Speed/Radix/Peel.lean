-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Greedy

/-!
# Pack sparse subsets into a smaller buffer by private-neighbor peeling

The fan's high expansion rate lets us remove many active points
at once: all with a private neighbor (counting edge multiplicity).
Choose such an edge for each. After logarithmic rounds take the
union of chosen edges. This gives a matching along which to pack
payloads.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {E I J : Type}

lemma pop_fibre [Finite E] [Fintype J] (t : E → J) (x : E → Prop) :
    ∑ j, pop (fun e => t e = j ∧ x e) = pop x := by
  let := Fintype.ofFinite E
  simp only [pop_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : x e <;> simp [h]

/-- One per hit, plus one per multiple hit. -/
private lemma hits_excess [Finite E] [Finite J] (t : E → J) (x : E → Prop)
    {z : J → Prop} (hz : ∀ j, z j → ¬ solo t x j) :
    pop (hits t x) + pop z ≤ pop x := by
  let := Fintype.ofFinite J
  rw [pop_eq, pop_eq, ← Finset.sum_add_distrib, ← pop_fibre t x]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : z j
  · have := hz j h
    unfold solo at this
    push Not at this
    obtain ⟨e, e', a, b, a', b', ne⟩ := this
    simp only [if_pos h, if_pos (show hits t x j from ⟨e, a, b⟩)]
    let : Nontrivial {e // t e = j ∧ x e} :=
      ⟨⟨⟨e, a, b⟩, ⟨e', a', b'⟩,
        fun eq => ne (congrArg (fun u : {e // t e = j ∧ x e} => u.val) eq)⟩⟩
    exact Finite.one_lt_card
  · simp only [if_neg h, add_zero]
    split
    next hi =>
      by_contra! z
      obtain ⟨e, a, b⟩ := hi
      exact pop_zero.mp (Nat.lt_one_iff.mp z) e ⟨a, b⟩
    · omega

namespace Peel

variable (f : I × Fin 16 → J)

/-- On active sources: private edges. -/
def privateMask (a : I → Prop) : I → Fin 16 → Prop :=
  let s := solo f (fun e => a e.1)
  fun i k => s (f (i, k))

/-- Active left over after peeling. -/
def nextMask (a : I → Prop) : I → Prop :=
  let p := privateMask f a
  fun i => a i ∧ ¬ ∃ k, p i k

/-- For each one removed, use its first such edge. -/
def take (a : I → Prop) : I × Fin 16 → Prop :=
  let p := privateMask f a
  fun e => a e.1 ∧ p e.1 e.2 ∧ ∀ k, p e.1 k → e.2 ≤ k

/-- Remaining sources hit only multiple hits, hence few by expansion. -/
lemma drop [Finite I] [Finite J] (hf : Fan f) {a} (ha : pop a ≤ sparse I) :
    2 * pop (nextMask f a) ≤ pop a := by
  let b := nextMask f a
  have hb : pop b ≤ sparse I :=
    (pop_mono (a := b) (fun _ h => h.1)).trans ha
  have : 13 * pop a + 13 * pop b ≤ pop a * 16 := by
    apply (Nat.add_le_add (hf a ha) (hf b hb)).trans
    have e := pop_lift (J := Fin 16) a
    rw [Nat.card_fin] at e
    rw [← e]
    apply hits_excess
    rintro j ⟨⟨i, k⟩, rfl, _, h⟩ sing
    exact h ⟨k, sing⟩
  change 2 * pop b ≤ _
  omega

def rounds (I : Type) := Nat.clog 2 (Nat.card I) + 1

/-- Masks through time. -/
def states (a : I → Prop) :=
  run (rounds I) a fun _ u => nextMask f u

/-- Union of picks. -/
def pick (a : I → Prop) : I × Fin 16 → Prop :=
  let u := states f a
  let v := fun k : Fin (rounds I) => take f (u k.castSucc)
  fun e => ∃ k, v k e

set_option maxHeartbeats 4000000 in
lemma pick_gates [Finite I] [Finite J] :
    Gates (pick f) (2 ^ 100 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) := by
  (suffices q0 : OfNat.ofNat (nat_lit 0) + ∑ i : Fin (rounds I), (((tally fun (i : I × Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * Nat.card (I × Fin (OfNat.ofNat (nat_lit 16))) + tally fun
     (i : I) => tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + tally fun (i : I) => OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat
     (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)) + ((tally fun (i : Fin (rounds I)) => ((tally fun (i : I × Fin (OfNat.ofNat (nat_lit 16))) =>
     OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * Nat.card (I × Fin (OfNat.ofNat (nat_lit 16))) + tally fun (i : I) => tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + tally fun (i : I × Fin (OfNat.ofNat
     (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)) + tally fun (i : I × Fin (OfNat.ofNat (nat_lit 16))) => (tally fun (i : Fin (rounds I)) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat
     (nat_lit 1) + Nat.card (Fin (rounds I)))) ≤ OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 100) * Nat.card I * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (Nat.card I)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q2 := @Finite.instProd _ _ qi1 (@Finite.of_fintype (Fin 16) (Fin.fintype 16))
      have q18 := @Gates.existsFin _ (@Finite.of_fintype (Fin 16) (Fin.fintype 16))
      have q22 := fun (q1 : Fin (rounds I)) => have q4 := (@Cost.last (I → Prop) (I → Prop) instBusForall (Deck.own (I → Prop)) (fun s => run (rounds I) s (fun x u => nextMask f u) (Fin.castSucc q1)) :);
        have q5 := (@Cost.lam _ _ _ q2 _ _ _ _ (fun (q3 : I × Fin 16) => Cost.eval q4 q3.1) :); let q8 := (Deck.add (Deck.own (I → Prop)) fun s => run (rounds I) s (fun x u => nextMask f u) (Fin.castSucc q1) :); have q9 := (@Cost.last
        (I → Prop) (J → Prop) instBusForall q8 (fun s => solo f fun e => run (rounds I) s (fun x u => nextMask f u) (Fin.castSucc q1) e.1) :); have q11 := (fun (q6 : I) => @Cost.lam _ _ _ (@Finite.of_fintype (Fin 16)
        (Fin.fintype 16)) _ _ _ _ (fun (q7 : Fin 16) => Cost.eval q9 (f (q6, q7))) :); have q12 := (Cost.bind (Cost.map q5 (@solo_gates _ _ q2 qi2 f)) (@Cost.lam _ _ _ qi1 _ _ _ _ q11) :); have q15 := (@Cost.last (I → Prop)
        (I → Fin 16 → Prop) instBusForall q8 (fun s => privateMask f (run (rounds I) s (fun x u => nextMask f u) (Fin.castSucc q1))) :); have q20 := (fun (q13 : I) => have q16 := (fun (q14 : Fin 16) => Cost.eval (Cost.eval q15 q13) q14 :);
        have q17 := (@Cost.lam _ _ _ (@Finite.of_fintype (Fin 16) (Fin.fintype 16)) _ _ _ _ q16 :); have q19 := (Cost.pair (@Cost.eval _ _ _ I _ _ _ (@Cost.weaken _ _ _ _ _ _ q8 _ q4 _) q13) (Cost.map (Cost.map q17 q18) Gates.notProp) :);
        (Cost.map q19 Gates.andProp :) :); (@Cost.bind _ _ _ _ _ _ _ _ (fun s => privateMask f (run (rounds I) s (fun x u => nextMask f u) (Fin.castSucc q1))) _ q12 (@Cost.lam _ _ _ qi1 _ _ _ _ q20) :)
      have q23 := Cost.run_wire (fun s => s) _ (@Cost.own (I → Prop) instBusForall) q22
      have q24 := @Finite.of_fintype (Fin (rounds I)) (Fin.fintype (rounds I))
      have q27 := @Cost.last (I → Prop) (Fin (rounds I + 1) → I → Prop) instBusForall (Deck.own (I → Prop)) (fun s => states f s)
      let q33 := Deck.add (Deck.own (I → Prop)) fun s => states f s
      have q45 := @Gates.allFin _ (@Finite.of_fintype (Fin 16) (Fin.fintype 16))
      have q52 := fun (q25 : Fin (rounds I)) => have q29 := (fun (q26 : I × Fin 16) => Cost.eval (Cost.eval q27 (Fin.castSucc q25)) q26.1 :); have q30 := (Cost.map (@Cost.lam _ _ _ q2 _ _ _ _ q29) (@solo_gates _ _ q2 qi2 f) :);
        have q34 := (@Cost.last (I → Prop) (J → Prop) instBusForall q33 (fun s => solo f fun e => (fun s => states f s) s (Fin.castSucc q25) e.1) :); have q37 := (fun (q31 : I) => have q35 := (fun (q32 : Fin 16) => Cost.eval q34 (f
        (q31, q32)) :); (@Cost.lam _ _ _ (@Finite.of_fintype (Fin 16) (Fin.fintype 16)) _ _ _ _ q35 :) :); have q40 := (@Cost.last (I → Prop) (I → Fin 16 → Prop) instBusForall q33 (fun s => privateMask f ((fun s => states f s) s
        (Fin.castSucc q25))) :); have q47 := (@Cost.weaken _ _ _ (I → Fin 16 → Prop) _ instBusForall _ _ q27 (fun s => privateMask f ((fun s => states f s) s (Fin.castSucc q25))) :); have q50 := (fun (q38 : I × Fin 16) => have q43 := (fun
        (q39 : Fin 16) => have q41 := (@Cost.const (I → Prop) Prop instBusProp (Deck.add q33 fun s => privateMask f ((fun s => states f s) s (Fin.castSucc q25))) (q38.2 ≤ q39) :); have q42 := (Cost.pair (Cost.eval
        (Cost.eval q40 q38.1) q39) q41 :); (Cost.map q42 Gates.impProp :) :); have q44 := (@Cost.lam _ _ _ (@Finite.of_fintype (Fin 16) (Fin.fintype 16)) _ _ _ _ q43 :); have q46 := (Cost.pair (Cost.eval (Cost.eval q40 q38.1) q38.2)
        (Cost.map q44 q45) :); have q48 := (Cost.eval (Cost.eval q47 (Fin.castSucc q25)) q38.1 :); (Cost.map (Cost.pair q48 (Cost.map q46 Gates.andProp)) Gates.andProp :) :);
        (@Cost.bind _ _ _ _ _ _ _ _ (fun s => privateMask f ((fun s => states f s) s (Fin.castSucc q25))) _ (Cost.bind q30 (@Cost.lam _ _ _ qi1 _ _ _ _ q37)) (@Cost.lam _ _ _ q2 _ _ _ _ q50) :)
      have q53 := @Cost.lam _ _ _ q24 _ _ (fun s i => take f ((fun s => states f s) s (Fin.castSucc i))) _ q52
      have q56 := @Cost.last (I → Prop) (Fin (rounds I) → I × Fin 16 → Prop) instBusForall q33 (fun s i => take f ((fun s => states f s) s (Fin.castSucc i)))
      have q59 := fun (q54 : I × Fin 16) => have q57 := (fun (q55 : Fin (rounds I)) => Cost.eval (Cost.eval q56 q55) q54 :); (Cost.map (@Cost.lam _ _ _ q24 _ _ _ _ q57) (@Gates.existsFin _ q24) :)
      have q60 := @Cost.bind _ _ _ _ _ _ _ _ (fun s => states f s) _ q23 (Cost.bind q53 (@Cost.lam _ _ _ q2 _ _ _ _ q59))
      exact @Cost.le _ _ _ _ _ _ (pick f) q60 q0))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := Nat.clog 2 (Nat.card I)
   let q3 := 1 + q2
   let q4 := 2 ^ 100 * Nat.card I * q3
   let q5 := rounds I
   have q6 := @Finite.instProd _ _ qi1 (@Finite.of_fintype (Fin 16) (Fin.fintype 16))
   let q7 := Nat.card (I × Fin 16)
   let q8 := 4 * q7
   let q9 := (tally fun (i : I × Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + q8
   have q10 := @Finite.of_fintype (Fin 16) (Fin.fintype 16)
   let q11 := q9 + tally fun (i : I) => tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)
   let q12 := tally fun (i : I) => OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)
   let q13 := q11 + q12
   let q14 := ∑ i : Fin q5, q13
   let q15 := 0 + q14
   have q16 := @Finite.of_fintype (Fin q5) (Fin.fintype q5)
   let q17 := tally fun (i : I × Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)
   let q18 := q11 + q17
   let q19 := tally fun (i : Fin q5) => q18
   let q20 := Nat.card (Fin q5)
   let q21 := 1 + q20
   let q22 := 4 * q21
   let q23 := (tally fun (i : Fin q5) => OfNat.ofNat (nat_lit 0)) + q22
   let q24 := tally fun (i : I × Fin (OfNat.ofNat (nat_lit 16))) => q23
   let q25 := q19 + q24
   let q26 := q15 + q25
   let q28 := Oom.L (Nat.card I)
   let q29 := Oom.dot (Int.ofNat 1) q28 Oom.dotZ
   let q30 := Oom.dot (Int.negSucc 84) Oom.dotU q29
   let q32 := Oom.dot (Int.negSucc 0) q28 Oom.dotZ
   let q33 := Oom.dot (Int.negSucc 0) Oom.dotU q32
   have q36 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 86)
   have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.negSucc 0) (Int.negSucc 84) (Int.negSucc 0) rfl
   have q42 := fun (q27 : Oom.Miss true q30 → False) (q31 : Oom.Miss false q33 → False) => have q40 := (fun (q35 : Oom.Holds true q30) => have q39 := (Oom.fuse_pos _ _ _ _ _ _ q38 rfl rfl rfl false _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q35 :); (q31 q39 :) :); (Oom.pivot _ _ (fun (q34 : Oom.Miss true q30) => q27 q34) q40 :)
   let q44 := Oom.dot (Int.ofNat 0) Oom.dotU q29
   have q49 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q55 := fun (q43 : Oom.Miss false q44 → False) (q45 : Oom.Miss false q33 → Oom.Miss true q30 → False) (q46 : Oom.Miss true q30) => have q53 := (fun (q48 : Oom.Holds false q44) =>
     have q52 := (Oom.fuse_pos _ _ _ _ _ _ q51 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q48 :); (q45 q52 q46 :) :); (Oom.pivot _ _ (fun (q47 : Oom.Miss false q44) => q43 q47) q53 :)
   have q64 := fun (q56 : Oom.Miss false q44 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q57 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → False) (q58 : Oom.Miss false q44) => have q60 := (fun (q59 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q56 q58 q59 :); have q63 := (fun
     (q61 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q57 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
     (@Oom.fuse_cancel _ _ _ _ _ _ q49 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q61) :); (Oom.pivot _ _ q60 q63 :)
   let q66 := Oom.L q2
   let q67 := Oom.dot (Int.ofNat 1) q66 Oom.dotZ
   let q68 := Oom.dot (Int.ofNat 0) Oom.dotU q67
   have q75 := Oom.fuse_left _ _ _ _ _ _ q49 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 q66 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q80 := fun (q65 : Oom.Miss false q68 → Oom.Miss false q44 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q69 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q66 q29)) → False) (q70 : Oom.Miss false q44) (q71 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q73 := (fun (q72 : Oom.Miss false q68) => q65 q72 q70 q71 :);
     have q79 := (fun (q74 : Oom.Holds false q68) => have q78 := (Oom.fuse_pos _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q70 q74 :); (q69 q78 :) :); (Oom.pivot _ _ q73 q79 :)
   let q82 := Oom.L (q2 + 1)
   let q83 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q82 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))
   let q85 := Oom.dot (Int.ofNat 1) q82 Oom.dotZ
   have q91 := Oom.fuse_right _ _ _ _ _ _ q49 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 q82 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q97 := fun (q81 : Oom.Miss false q83 → Oom.Miss false q68 → False) (q84 : Oom.Miss false q44 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q85) → False) (q86 : Oom.Miss false q68) (q87 : Oom.Miss false q44)
     (q88 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q95 := (fun (q90 : Oom.Holds false q83) => have q94 := (Oom.fuse_pos _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q88 q90 :); (q84 q87 q94 :) :); (Oom.pivot _ _ (fun (q89 : Oom.Miss false q83) => q81 q89 q86) q95 :)
   have q98 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2 + 1)))
   let q100 := Oom.L q20
   let q101 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q100 q85)
   let q103 := Oom.dot (Int.ofNat 1) q100 Oom.dotZ
   let q104 := Oom.dot (Int.negSucc 0) Oom.dotU q103
   have q109 := Oom.fuse_right _ _ _ _ _ _ q49 q82 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 q100 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q115 := fun (q99 : Oom.Miss false q101 → False) (q102 : Oom.Miss false q44 → Oom.Miss false q104 → False) (q105 : Oom.Miss false q44) (q106 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q85)) => have q113 := (fun
     (q108 : Oom.Holds false q101) => have q112 := (Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q106 q108 :); (q102 q105 q112 :) :);
     (Oom.pivot _ _ (fun (q107 : Oom.Miss false q101) => q99 q107) q113 :)
   have q116 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q5))
   have q117 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q118 := Oom.fuse_right _ _ _ _ _ _ q117 q82 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q119 := Oom.fuse_left _ _ _ _ _ _ q118 (Oom.L q5) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 q100 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q122 := Oom.fuse_cancel _ _ _ _ _ _ q49 q82 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 (Oom.L q5) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q125 := Oom.Laws.L_leRow _ _ (Oom.eq_le q5 _ (@Eq.refl ℕ (q2 + 1)))
   have q126 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q5) q85)) q125
   have q127 := Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q126
   have q128 := Oom.fuse_neg _ _ _ _ _ _ q121 rfl rfl rfl false false q127
   have q129 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q100 (Oom.dot (Int.ofNat 1) (Oom.L q5) Oom.dotZ)))) _ q116 q128
   let q131 := Oom.L (Nat.card I * Nat.card (Fin 16))
   let q132 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q131 Oom.dotZ)
   let q134 := Oom.dot (Int.ofNat 1) q131 Oom.dotZ
   have q142 := fun (q130 : Oom.Miss false q132 → Oom.Miss false q44 → False) (q133 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q134) → Oom.Miss false q44 → Oom.Miss false q104 → False) (q135 : Oom.Miss false q44)
     (q136 : Oom.Miss false q104) => have q138 := (fun (q137 : Oom.Miss false q132) => q130 q137 q135 :); have q141 := (fun (q139 : Oom.Holds false q132) => q133 (@Oom.fuse_pos _ _ _ _ q132 _ (@Oom.fuse_both _ _ _ q134 _ _
     (@Oom.fuse_cancel _ _ _ _ _ _ q49 q131 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q139) q135 q136 :);
     (Oom.pivot _ _ q138 q141 :)
   have q143 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card I * Nat.card (Fin 16)))
   let q145 := Oom.L q7
   let q146 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q145 q134)
   let q148 := Oom.dot (Int.ofNat 1) q145 Oom.dotZ
   let q149 := Oom.dot (Int.ofNat 0) Oom.dotU q148
   have q155 := Oom.fuse_right _ _ _ _ _ _ q49 q131 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q145 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q161 := fun (q144 : Oom.Miss false q146 → False) (q147 : Oom.Miss false q149 → Oom.Miss false q44 → Oom.Miss false q104 → False) (q150 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q134)) (q151 : Oom.Miss false q44)
     (q152 : Oom.Miss false q104) => have q159 := (fun (q154 : Oom.Holds false q146) => have q158 := (Oom.fuse_pos _ _ _ _ _ _ q157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q150 q154 :);
     (q147 q158 q151 q152 :) :); (Oom.pivot _ _ (fun (q153 : Oom.Miss false q146) => q144 q153) q159 :)
   have q162 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod I (Fin 16)))
   let q164 := Oom.L (tally fun (i : I × Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))
   let q165 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q164 Oom.dotZ)
   let q167 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q164 q103)
   have q173 := Oom.fuse_left _ _ _ _ _ _ q49 q100 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q164 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q179 := fun (q163 : Oom.Miss false q165 → False) (q166 : Oom.Miss false q149 → Oom.Miss false q44 → Oom.Miss false q167 → False) (q168 : Oom.Miss false q149) (q169 : Oom.Miss false q44) (q170 : Oom.Miss false q104) =>
     have q177 := (fun (q172 : Oom.Holds false q165) => have q176 := (Oom.fuse_pos _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q170 q172 :); (q166 q168 q169 q176 :) :);
     (Oom.pivot _ _ (fun (q171 : Oom.Miss false q165) => q163 q171) q177 :)
   have q180 := @Eq.refl ℕ (@Finset.sum (I × Fin 16) ℕ _ (@Finset.univ (I × Fin 16) (Fintype.ofFinite (I × Fin 16))) (fun i => 0))
   have q181 := Oom.eq_le (tally fun (i : I × Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) _ q180
   let q182 := q7 * peak fun (i : I × Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)
   have q183 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q182))
   have q185 := peak_le (fun (q184 : I × Fin 16) => Nat.le_refl 0)
   have q186 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q187 := Oom.L (peak fun (i : I × Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))
   have q188 := Oom.fuse_cancel _ _ _ _ _ _ q186 q187 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q189 := Oom.fuse_both _ _ _ _ _ _ q188 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q190 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q192 := Oom.fuse_pos _ _ _ _ _ _ q191 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q193 := Oom.fuse_neg _ _ _ _ _ _ q189 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q192
   have q194 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q187 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _
     (Oom.Laws.L_leRow _ _ q185) q193
   have q195 := Oom.fuse_cancel _ _ _ _ _ _ q49 q187 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q197 := Oom.fuse_pos _ _ _ _ _ _ q196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q194)
   let q198 := Oom.L q182
   let q199 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q198 Oom.dotZ)
   have q200 := Oom.FM.Forward.constImp (Oom.Miss false q199) _ q197
   have q201 := Oom.FM.Forward.lift2 (Oom.Miss false q199) _ _ (And.right q183) (@Oom.FM.Forward.trivialImp _) q200
   have q202 := Oom.fuse_cancel _ _ _ _ _ _ q49 q198 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q204 := Oom.fuse_pos _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q201)
   have q205 := Oom.fuse_left _ _ _ _ _ _ q117 q198 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q206 := @Oom.L (@Finset.sum (I × Fin 16) ℕ _ (@Finset.univ (I × Fin 16) (Fintype.ofFinite (I × Fin 16))) (fun i => 0))
   have q207 := Oom.fuse_cancel _ _ _ _ _ _ q205 q206 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q209 := Oom.fuse_neg _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q204
   have q210 := @Oom.sum_bound (I × Fin 16) (Fintype.ofFinite (I × Fin 16)) (fun i => 0)
   have q211 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q206 (Oom.dot (Int.ofNat 1) q198 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q210) q209
   have q212 := Oom.fuse_cancel _ _ _ _ _ _ q49 q206 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q214 := Oom.fuse_pos _ _ _ _ _ _ q213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q211)
   have q215 := Oom.fuse_left _ _ _ _ _ _ q117 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q216 := Oom.fuse_cancel _ _ _ _ _ _ q215 q164 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q218 := Oom.fuse_neg _ _ _ _ _ _ q217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q214
   have q219 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q164 (Oom.dot (Int.ofNat 1) q206 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q181) q218
   let q221 := Oom.L q8
   let q222 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q221 Oom.dotZ)
   let q224 := Oom.dot (Int.ofNat 1) q221 Oom.dotZ
   have q233 := fun (q220 : Oom.Miss false q222 → Oom.Miss false q149 → False) (q223 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q224) → Oom.Miss false q44 → Oom.Miss false q149 → Oom.Miss false q167 → False)
     (q225 : Oom.Miss false q149) (q226 : Oom.Miss false q44) (q227 : Oom.Miss false q167) => have q229 := (fun (q228 : Oom.Miss false q222) => q220 q228 q225 :); have q232 := (fun (q230 : Oom.Holds false q222) => q223
     (@Oom.fuse_pos _ _ _ _ q222 _ (@Oom.fuse_both _ _ _ q224 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q49 q221 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false
     (Int.negSucc 0) rfl) q230) q226 q225 q227 :); (Oom.pivot _ _ q229 q232 :)
   have q234 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q8))
   let q236 := Oom.L q9
   let q237 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q236 (Oom.dot (Int.ofNat 1) q164 Oom.dotZ))
   let q239 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q236 q103)
   have q247 := Oom.fuse_right _ _ _ _ _ _ q173 q164 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 q236 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q252 := fun (q235 : Oom.Miss false q237 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q224) → False) (q238 : Oom.Miss false q44 → Oom.Miss false q149 → Oom.Miss false q239 → False) (q240 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU q224)) (q241 : Oom.Miss false q44) (q242 : Oom.Miss false q149) (q243 : Oom.Miss false q167) => have q245 := (fun (q244 : Oom.Miss false q237) => q235 q244 q240 :); have q251 := (fun
     (q246 : Oom.Holds false q237) => have q250 := (Oom.fuse_pos _ _ _ _ _ _ q249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q243 q246 :); (q238 q241 q242 q250 :) :); (Oom.pivot _ _ q245 q251 :)
   have q253 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
   let q255 := Oom.L (tally fun (i : I) => tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))
   let q256 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q255 Oom.dotZ)
   have q266 := fun (q254 : Oom.Miss false q256 → False) (q257 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q255 Oom.dotZ)) → Oom.Miss false q44 → Oom.Miss false q149 → Oom.Miss false q239 → False)
     (q258 : Oom.Miss false q44) (q259 : Oom.Miss false q149) (q260 : Oom.Miss false q239) => have q264 := (fun (q262 : Oom.Holds false q256) => q257 (@Oom.fuse_pos _ _ _ _ q256 _ (@Oom.fuse_both _ _ _ _ _ _
     (@Oom.fuse_cancel _ _ _ _ _ _ q49 q255 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q262) q258 q259 q260 :);
     (Oom.pivot _ _ (fun (q261 : Oom.Miss false q256) => q254 q261) q264 :)
   let q267 := Nat.card I * peak fun (i : I) => tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)
   have q268 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q267))
   have q270 := Nat.le_refl (tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))
   have q271 := Oom.Laws.L_leRow _ _ (peak_le (fun (q269 : I) => q270))
   have q272 := @Eq.refl ℕ (@Finset.sum (Fin 16) ℕ _ (@Finset.univ (Fin 16) (Fintype.ofFinite (Fin 16))) (fun i => 0))
   have q273 := Oom.eq_le (tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) _ q272
   have q274 := @Eq.refl ℕ (Nat.card (Fin (OfNat.ofNat (nat_lit 16))) * peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))
   have q275 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q274))
   have q277 := Oom.Laws.L_leRow _ _ (peak_le (fun (q276 : Fin 16) => Nat.le_refl 0))
   have q278 := Oom.fuse_cancel _ _ _ _ _ _ q186 (Oom.L (peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q280 := Oom.fuse_neg _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q192
   have q281 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat
     (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ q277 q280
   have q282 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q284 := Oom.fuse_pos _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q281)
   have q285 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (Nat.card (Fin (OfNat.ofNat (nat_lit 16))) * peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) =>
     OfNat.ofNat (nat_lit 0))) Oom.dotZ))) _ q284
   have q286 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.negSucc (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (Nat.card (Fin (OfNat.ofNat (nat_lit 16))) * peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) =>
     OfNat.ofNat (nat_lit 0))) Oom.dotZ))) _ _ q275 (@Oom.FM.Forward.trivialImp _) q285
   have q287 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (Nat.card (Fin (OfNat.ofNat (nat_lit 16))) * peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q289 := Oom.fuse_pos _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q286)
   have q290 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (Nat.card (Fin (OfNat.ofNat (nat_lit 16))) * peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 (@Oom.L (@Finset.sum (Fin 16) ℕ _ (@Finset.univ (Fin 16) (Fintype.ofFinite (Fin 16))) (fun i => 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q293 := Oom.fuse_neg _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q289
   have q294 := @Oom.sum_bound (Fin 16) (Fintype.ofFinite (Fin 16)) (fun i => 0)
   have q295 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin 16) ℕ _ (@Finset.univ (Fin 16) (Fintype.ofFinite (Fin 16))) (fun i => 0))) (Oom.dot (Int.ofNat
     (nat_lit 1)) (Oom.L (Nat.card (Fin (OfNat.ofNat (nat_lit 16))) * peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q294) q293
   have q296 := Oom.fuse_cancel _ _ _ _ _ _ q49 (@Oom.L (@Finset.sum (Fin 16) ℕ _ (@Finset.univ (Fin 16) (Fintype.ofFinite (Fin 16))) (fun i => 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q298 := Oom.fuse_pos _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q295)
   have q299 := Oom.fuse_left _ _ _ _ _ _ q117 (@Oom.L (@Finset.sum (Fin 16) ℕ _ (@Finset.univ (Fin 16) (Fintype.ofFinite (Fin 16))) (fun i => 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q300 := Oom.fuse_cancel _ _ _ _ _ _ q299 (Oom.L (tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q302 := Oom.fuse_neg _ _ _ _ _ _ q301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q298
   have q303 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))) (@Oom.dot (Int.ofNat 1) (@Oom.L
     (@Finset.sum (Fin 16) ℕ _ (@Finset.univ (Fin 16) (Fintype.ofFinite (Fin 16))) (fun i => 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q273) q302
   have q304 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q306 := Oom.fuse_pos _ _ _ _ _ _ q305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q303)
   have q307 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q308 := Oom.L (peak fun (i : I) => tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))
   have q309 := Oom.fuse_cancel _ _ _ _ _ _ q307 q308 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q310 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q311 := Oom.fuse_neg _ _ _ _ _ _ q310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q306
   have q312 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q308 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat
     (nat_lit 0))) Oom.dotZ)))) _ q271 q311
   have q313 := Oom.fuse_cancel _ _ _ _ _ _ q49 q308 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q314 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q315 := Oom.fuse_pos _ _ _ _ _ _ q314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q312)
   let q316 := Oom.L q267
   let q317 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q316 Oom.dotZ)
   have q318 := Oom.FM.Forward.constImp (Oom.Miss false q317) _ q315
   have q319 := Oom.FM.Forward.lift2 (Oom.Miss false q317) _ _ (And.right q268) (@Oom.FM.Forward.trivialImp _) q318
   have q320 := Oom.fuse_cancel _ _ _ _ _ _ q49 q316 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q322 := Oom.fuse_pos _ _ _ _ _ _ q321 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q319)
   have q323 := Oom.fuse_left _ _ _ _ _ _ q117 q316 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q324 := @Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun (i : I) => tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)))
   have q325 := Oom.fuse_cancel _ _ _ _ _ _ q323 q324 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q326 := Oom.fuse_both _ _ _ _ _ _ q325 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q327 := Oom.fuse_neg _ _ _ _ _ _ q326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q322
   have q328 := @Oom.sum_bound I (Fintype.ofFinite I) (fun (i : I) => tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0))
   have q329 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q324 (Oom.dot (Int.ofNat 1) q316 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q328) q327
   have q330 := Oom.fuse_cancel _ _ _ _ _ _ q49 q324 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q332 := Oom.fuse_pos _ _ _ _ _ _ q331 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q329)
   have q333 := Oom.fuse_left _ _ _ _ _ _ q117 q324 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q334 := Oom.fuse_cancel _ _ _ _ _ _ q333 q255 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q336 := Oom.fuse_neg _ _ _ _ _ _ q335 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q332
   have q337 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q255 (Oom.dot (Int.ofNat 1) q324 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q336
   let q339 := Oom.L q11
   let q340 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q339 (Oom.dot (Int.ofNat 1) q236 Oom.dotZ))
   let q342 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q339 q103)
   have q350 := Oom.fuse_right _ _ _ _ _ _ q173 q236 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q351 := Oom.fuse_cancel _ _ _ _ _ _ q350 q339 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q355 := fun (q338 : Oom.Miss false q340 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q255 Oom.dotZ)) → False) (q341 : Oom.Miss false q44 → Oom.Miss false q149 → Oom.Miss false q342 → False)
     (q343 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q255 Oom.dotZ))) (q344 : Oom.Miss false q44) (q345 : Oom.Miss false q149) (q346 : Oom.Miss false q239) => have q348 := (fun (q347 : Oom.Miss false q340) =>
     q338 q347 q343 :); have q354 := (fun (q349 : Oom.Holds false q340) => have q353 := (Oom.fuse_pos _ _ _ _ _ _ q352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q346 q349 :); (q341 q344 q345 q353 :) :);
     (Oom.pivot _ _ q348 q354 :)
   have q356 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
   let q358 := peak fun (i : I) => OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)
   let q359 := Nat.card I * q358
   let q360 := Oom.L q359
   let q361 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q360 Oom.dotZ)
   let q363 := Oom.dot (Int.ofNat 1) q360 Oom.dotZ
   have q372 := fun (q357 : Oom.Miss false q361 → Oom.Miss false q44 → False) (q362 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q363) → Oom.Miss false q149 → Oom.Miss false q342 → False) (q364 : Oom.Miss false q44)
     (q365 : Oom.Miss false q149) (q366 : Oom.Miss false q342) => have q368 := (fun (q367 : Oom.Miss false q361) => q357 q367 q364 :); have q371 := (fun (q369 : Oom.Holds false q361) => q362 (@Oom.fuse_pos _ _ _ _ q361 _
     (@Oom.fuse_both _ _ _ q363 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q49 q360 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false
     (Int.negSucc 0) rfl) q369) q365 q366 :); (Oom.pivot _ _ q368 q371 :)
   let q373 := Oom.L q358
   have q374 := @And.right (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q360 (Oom.dot 1 q28 (Oom.dot 1 q373 Oom.dotZ)))) → Oom.Miss false (Oom.dot (-1) Oom.dotU (Oom.dot (-1) q360 Oom.dotZ)) → False) ((Oom.Miss false (Oom.dot
     (-1) Oom.dotU (Oom.dot (-1) q360 Oom.dotZ)) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 q28 Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot (-1) Oom.dotU (Oom.dot (-1) q360 Oom.dotZ)) → Oom.Miss false (Oom.dot 0 Oom.dotU
     (Oom.dot 1 q373 Oom.dotZ)) → False)) (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q359))
   let q376 := @Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun (i : I) => OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat
     (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)))
   let q377 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q376 q363)
   let q379 := Oom.dot (Int.ofNat 1) q376 Oom.dotZ
   have q385 := Oom.fuse_right _ _ _ _ _ _ q49 q360 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q376 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q391 := fun (q375 : Oom.Miss false q377 → False) (q378 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q379) → Oom.Miss false q149 → Oom.Miss false q342 → False) (q380 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q363))
     (q381 : Oom.Miss false q149) (q382 : Oom.Miss false q342) => have q389 := (fun (q384 : Oom.Holds false q377) => have q388 := (Oom.fuse_pos _ _ _ _ _ _ q387 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q380 q384 :); (q378 q388 q381 q382 :) :); (Oom.pivot _ _ (fun (q383 : Oom.Miss false q377) => q375 q383) q389 :)
   let q393 := Oom.L q12
   let q394 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q393 q379)
   let q396 := Oom.dot (Int.ofNat 1) q393 Oom.dotZ
   have q402 := Oom.fuse_right _ _ _ _ _ _ q49 q376 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q403 := Oom.fuse_cancel _ _ _ _ _ _ q402 q393 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q408 := fun (q392 : Oom.Miss false q394 → False) (q395 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q396) → Oom.Miss false q149 → Oom.Miss false q342 → False) (q397 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q379))
     (q398 : Oom.Miss false q149) (q399 : Oom.Miss false q342) => have q406 := (fun (q401 : Oom.Holds false q394) => have q405 := (Oom.fuse_pos _ _ _ _ _ _ q404 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q397 q401 :); (q395 q405 q398 q399 :) :); (Oom.pivot _ _ (fun (q400 : Oom.Miss false q394) => q392 q400) q406 :)
   let q410 := Oom.L q13
   let q411 := Oom.dot (Int.ofNat 1) q339 Oom.dotZ
   let q412 := Oom.dot (Int.negSucc 0) q410 q411
   let q413 := Oom.dot (Int.ofNat 0) Oom.dotU q412
   have q421 := Oom.fuse_right _ _ _ _ _ _ q173 q339 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q422 := Oom.fuse_cancel _ _ _ _ _ _ q421 q410 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q423 := Oom.fuse_both _ _ _ _ _ _ q422 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q426 := fun (q409 : Oom.Miss false q413 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q396) → False) (q414 : Oom.Miss false q149 → Oom.Miss false q342 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.ofNat 1) q410 q103)) → False) (q415 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q396)) (q416 : Oom.Miss false q149) (q417 : Oom.Miss false q342) => have q419 := (fun (q418 : Oom.Miss false q413) => q409 q418 q415 :);
     have q425 := (fun (q420 : Oom.Holds false q413) => have q424 := (Oom.fuse_pos _ _ _ _ _ _ q423 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q417 q420 :); (q414 q416 q417 q424 :) :); (Oom.pivot _ _ q419 q425 :)
   have q427 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q13))
   let q429 := peak fun (i : Fin q5) => q13
   let q430 := Oom.L q429
   let q431 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q430 (Oom.dot (Int.ofNat 1) q410 Oom.dotZ))
   let q433 := Oom.dot (Int.ofNat 1) q430 q103
   have q439 := Oom.fuse_right _ _ _ _ _ _ q173 q410 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q440 := Oom.fuse_cancel _ _ _ _ _ _ q439 q430 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q441 := Oom.fuse_both _ _ _ _ _ _ q440 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q445 := fun (q428 : Oom.Miss false q431 → False) (q432 : Oom.Miss false q149 → Oom.Miss false q342 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q433) → False) (q434 : Oom.Miss false q149) (q435 : Oom.Miss false q342)
     (q436 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q410 q103))) => have q443 := (fun (q438 : Oom.Holds false q431) => have q442 := (Oom.fuse_pos _ _ _ _ _ _ q441 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q436 q438 :); (q432 q434 q435 q442 :) :); (Oom.pivot _ _ (fun (q437 : Oom.Miss false q431) => q428 q437) q443 :)
   have q447 := Oom.Laws.L_leRow _ _ (peak_le (fun (q446 : Fin q5) => Nat.le_refl q13))
   let q449 := Oom.L (q20 * q429)
   let q450 := Oom.dot (Int.ofNat 1) q449 Oom.dotZ
   let q451 := Oom.dot (Int.ofNat 0) Oom.dotU q450
   have q459 := Oom.fuse_left _ _ _ _ _ _ q173 q430 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q465 := fun (q448 : Oom.Miss false q149 → Oom.Miss false q451 → Oom.Miss false q342 → False) (q452 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q449 q433)) → Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q449 Oom.dotZ)) → False) (q453 : Oom.Miss false q149) (q454 : Oom.Miss false q342) (q455 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q433)) => have q457 := (fun
     (q456 : Oom.Miss false q451) => q448 q453 q456 q454 :); have q464 := (fun (q458 : Oom.Holds false q451) => have q462 := (Oom.fuse_pos _ _ _ _ _ _ q461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q455 q458 :);
     (q452 q462 (@Oom.fuse_pos _ _ _ _ q451 _ (@Oom.fuse_both _ _ _ _ q450 _ (@Oom.fuse_cancel _ _ _ _ _ _ q49 q449 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
     (Oom.miss_neg false (Int.negSucc 0) rfl) q458) :) :); (Oom.pivot _ _ q457 q464 :)
   let q467 := Oom.L q15
   let q468 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q467 q450)
   let q470 := Oom.dot (Int.ofNat 1) q467 Oom.dotZ
   let q471 := Oom.dot (Int.ofNat 0) Oom.dotU q470
   have q477 := Oom.fuse_right _ _ _ _ _ _ q49 q449 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q478 := Oom.fuse_cancel _ _ _ _ _ _ q477 q467 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q479 := Oom.fuse_both _ _ _ _ _ _ q478 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q483 := fun (q466 : Oom.Miss false q468 → False) (q469 : Oom.Miss false q149 → Oom.Miss false q471 → Oom.Miss false q342 → False) (q472 : Oom.Miss false q149) (q473 : Oom.Miss false q451) (q474 : Oom.Miss false q342) =>
     have q481 := (fun (q476 : Oom.Holds false q468) => have q480 := (Oom.fuse_pos _ _ _ _ _ _ q479 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q473 q476 :); (q469 q472 q480 q474 :) :);
     (Oom.pivot _ _ (fun (q475 : Oom.Miss false q468) => q466 q475) q481 :)
   have q484 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q15))
   have q485 := Oom.fuse_right _ _ _ _ _ _ q117 q449 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q486 := Oom.L q14
   have q487 := Oom.fuse_left _ _ _ _ _ _ q485 q486 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q488 := Oom.fuse_cancel _ _ _ _ _ _ q487 q467 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q489 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q490 := Oom.fuse_cancel _ _ _ _ _ _ q49 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q491 := Oom.fuse_cancel _ _ _ _ _ _ q490 q486 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q492 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q493 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q486 q450)) (@Oom.Laws.L_leRow q14 _ (@Oom.sum_bound _ _ _))
   have q494 := Oom.fuse_pos _ _ _ _ _ _ q492 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q493
   have q495 := Oom.fuse_neg _ _ _ _ _ _ q489 rfl rfl rfl false false q494
   have q496 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q497 := Oom.fuse_pos _ _ _ _ _ _ q496 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q498 := Oom.FM.Forward.constImp (Oom.Miss false q468) _ q497
   have q499 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q467 (Oom.dot (Int.ofNat 1) q486 Oom.dotZ)))) _ _ (And.right q484) q495 q498
   let q501 := peak fun (i : I × Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)
   let q502 := Oom.L (q7 * q501)
   let q503 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q502 Oom.dotZ)
   let q505 := Oom.dot (Int.ofNat 1) q502 Oom.dotZ
   have q514 := fun (q500 : Oom.Miss false q503 → Oom.Miss false q149 → False) (q504 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q505) → Oom.Miss false q149 → Oom.Miss false q471 → Oom.Miss false q342 → False)
     (q506 : Oom.Miss false q149) (q507 : Oom.Miss false q471) (q508 : Oom.Miss false q342) => have q510 := (fun (q509 : Oom.Miss false q503) => q500 q509 q506 :); have q513 := (fun (q511 : Oom.Holds false q503) => q504
     (@Oom.fuse_pos _ _ _ _ q503 _ (@Oom.fuse_both _ _ _ q505 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q49 q502 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false
     (Int.negSucc 0) rfl) q511) q506 q507 q508 :); (Oom.pivot _ _ q510 q513 :)
   have q515 := And.left (And.right (@Oom.Laws.L_mulRow_up q7 q501 _ rfl))
   let q517 := @Oom.L (@Finset.sum (I × Fin 16) ℕ _ (@Finset.univ (I × Fin 16) (Fintype.ofFinite (I × Fin 16))) (fun (i : I × Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin
     (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)))
   let q518 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q517 q505)
   let q520 := Oom.dot (Int.ofNat 1) q517 Oom.dotZ
   have q527 := Oom.fuse_right _ _ _ _ _ _ q49 q502 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q528 := Oom.fuse_cancel _ _ _ _ _ _ q527 q517 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q533 := fun (q516 : Oom.Miss false q518 → False) (q519 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q520) → Oom.Miss false q149 → Oom.Miss false q471 → Oom.Miss false q342 → False) (q521 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU q505)) (q522 : Oom.Miss false q149) (q523 : Oom.Miss false q471) (q524 : Oom.Miss false q342) => have q531 := (fun (q526 : Oom.Holds false q518) => have q530 := (Oom.fuse_pos _ _ _ _ _ _ q529 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q521 q526 :); (q519 q530 q522 q523 q524 :) :); (Oom.pivot _ _ (fun (q525 : Oom.Miss false q518) => q516 q525) q531 :)
   let q535 := Oom.L q17
   let q536 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q535 q520)
   let q538 := Oom.dot (Int.ofNat 1) q535 Oom.dotZ
   have q545 := Oom.fuse_right _ _ _ _ _ _ q49 q517 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q546 := Oom.fuse_cancel _ _ _ _ _ _ q545 q535 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q547 := Oom.fuse_both _ _ _ _ _ _ q546 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q551 := fun (q534 : Oom.Miss false q536 → False) (q537 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q538) → Oom.Miss false q149 → Oom.Miss false q471 → Oom.Miss false q342 → False) (q539 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU q520)) (q540 : Oom.Miss false q149) (q541 : Oom.Miss false q471) (q542 : Oom.Miss false q342) => have q549 := (fun (q544 : Oom.Holds false q536) => have q548 := (Oom.fuse_pos _ _ _ _ _ _ q547 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q539 q544 :); (q537 q548 q540 q541 q542 :) :); (Oom.pivot _ _ (fun (q543 : Oom.Miss false q536) => q534 q543) q549 :)
   let q553 := Oom.L q18
   let q554 := Oom.dot (Int.negSucc 0) q553 q411
   let q555 := Oom.dot (Int.ofNat 0) Oom.dotU q554
   have q566 := fun (q552 : Oom.Miss false q555 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q538) → False) (q556 : Oom.Miss false q149 → Oom.Miss false q471 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.ofNat 1) q553 q103)) → False) (q557 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q538)) (q558 : Oom.Miss false q149) (q559 : Oom.Miss false q471) (q560 : Oom.Miss false q342) => have q562 := (fun
     (q561 : Oom.Miss false q555) => q552 q561 q557 :); have q565 := (fun (q563 : Oom.Holds false q555) => q556 q558 q559 (@Oom.fuse_pos _ _ _ _ q555 q342 (@Oom.fuse_both _ _ _ _ q554 _ (@Oom.fuse_cancel _ _ _ q103 q411 _ q421 q553 _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q560 q563) :); (Oom.pivot _ _ q562 q565 :)
   have q567 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q18))
   let q569 := peak fun (i : Fin q5) => q18
   let q570 := Oom.L q569
   let q571 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q570 (Oom.dot (Int.ofNat 1) q553 Oom.dotZ))
   let q573 := Oom.dot (Int.ofNat 1) q570 q103
   have q579 := Oom.fuse_right _ _ _ _ _ _ q173 q553 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q580 := Oom.fuse_cancel _ _ _ _ _ _ q579 q570 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q581 := Oom.fuse_both _ _ _ _ _ _ q580 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q585 := fun (q568 : Oom.Miss false q571 → False) (q572 : Oom.Miss false q149 → Oom.Miss false q471 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q573) → False) (q574 : Oom.Miss false q149) (q575 : Oom.Miss false q471)
     (q576 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q553 q103))) => have q583 := (fun (q578 : Oom.Holds false q571) => have q582 := (Oom.fuse_pos _ _ _ _ _ _ q581 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q576 q578 :); (q572 q574 q575 q582 :) :); (Oom.pivot _ _ (fun (q577 : Oom.Miss false q571) => q568 q577) q583 :)
   have q587 := Oom.Laws.L_leRow _ _ (peak_le (fun (q586 : Fin q5) => Nat.le_refl q18))
   let q589 := Oom.L (q20 * q569)
   let q590 := Oom.dot (Int.ofNat 1) q589 Oom.dotZ
   let q591 := Oom.dot (Int.ofNat 0) Oom.dotU q590
   have q599 := Oom.fuse_left _ _ _ _ _ _ q173 q570 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q600 := Oom.fuse_cancel _ _ _ _ _ _ q599 q589 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q601 := Oom.fuse_both _ _ _ _ _ _ q600 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q605 := fun (q588 : Oom.Miss false q149 → Oom.Miss false q591 → Oom.Miss false q471 → False) (q592 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q589 q573)) → Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q589 Oom.dotZ)) → False) (q593 : Oom.Miss false q149) (q594 : Oom.Miss false q471) (q595 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q573)) => have q597 := (fun
     (q596 : Oom.Miss false q591) => q588 q593 q596 q594 :); have q604 := (fun (q598 : Oom.Holds false q591) => have q602 := (Oom.fuse_pos _ _ _ _ _ _ q601 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q595 q598 :);
     (q592 q602 (@Oom.fuse_pos _ _ _ _ q591 _ (@Oom.fuse_both _ _ _ _ q590 _ (@Oom.fuse_cancel _ _ _ _ _ _ q49 q589 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
     (Oom.miss_neg false (Int.negSucc 0) rfl) q598) :) :); (Oom.pivot _ _ q597 q604 :)
   let q607 := Oom.L q19
   let q608 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q607 q590)
   let q610 := Oom.dot (Int.ofNat 1) q607 Oom.dotZ
   let q611 := Oom.dot (Int.ofNat 0) Oom.dotU q610
   have q617 := Oom.fuse_right _ _ _ _ _ _ q49 q589 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q618 := Oom.fuse_cancel _ _ _ _ _ _ q617 q607 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q619 := Oom.fuse_both _ _ _ _ _ _ q618 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q623 := fun (q606 : Oom.Miss false q608 → False) (q609 : Oom.Miss false q149 → Oom.Miss false q611 → Oom.Miss false q471 → False) (q612 : Oom.Miss false q149) (q613 : Oom.Miss false q591) (q614 : Oom.Miss false q471) =>
     have q621 := (fun (q616 : Oom.Holds false q608) => have q620 := (Oom.fuse_pos _ _ _ _ _ _ q619 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q613 q616 :); (q609 q612 q620 q614 :) :);
     (Oom.pivot _ _ (fun (q615 : Oom.Miss false q608) => q606 q615) q621 :)
   have q624 := Oom.fuse_right _ _ _ _ _ _ q117 q589 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q625 := @Oom.L (@Finset.sum (Fin q5) ℕ _ (@Finset.univ (Fin q5) (Fintype.ofFinite (Fin q5))) (fun i => q18))
   have q626 := Oom.fuse_left _ _ _ _ _ _ q624 q625 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q627 := Oom.fuse_cancel _ _ _ _ _ _ q626 q607 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q628 := Oom.fuse_both _ _ _ _ _ _ q627 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q629 := Oom.fuse_cancel _ _ _ _ _ _ q49 q589 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q630 := Oom.fuse_cancel _ _ _ _ _ _ q629 q625 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q631 := Oom.fuse_both _ _ _ _ _ _ q630 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q632 := @Oom.sum_bound (Fin q5) (Fintype.ofFinite (Fin q5)) (fun i => q18)
   have q633 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q625 q590)) (Oom.Laws.L_leRow _ _ q632)
   have q634 := Oom.fuse_pos _ _ _ _ _ _ q631 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q633
   have q635 := Oom.fuse_neg _ _ _ _ _ _ q628 rfl rfl rfl false false q634
   have q636 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q607 (Oom.dot (Int.ofNat 1) q625 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q19 _ (@Oom.eq_le q19 _ rfl)) q635
   let q638 := peak fun (i : I × Fin (OfNat.ofNat (nat_lit 16))) => q23
   let q639 := Oom.L (q7 * q638)
   let q640 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q639 Oom.dotZ)
   let q642 := Oom.dot (Int.ofNat 1) q639 Oom.dotZ
   have q651 := fun (q637 : Oom.Miss false q640 → Oom.Miss false q149 → False) (q641 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q642) → Oom.Miss false q611 → Oom.Miss false q471 → False) (q643 : Oom.Miss false q149)
     (q644 : Oom.Miss false q611) (q645 : Oom.Miss false q471) => have q647 := (fun (q646 : Oom.Miss false q640) => q637 q646 q643 :); have q650 := (fun (q648 : Oom.Holds false q640) => q641 (@Oom.fuse_pos _ _ _ _ q640 _
     (@Oom.fuse_both _ _ _ q642 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q49 q639 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false
     (Int.negSucc 0) rfl) q648) q644 q645 :); (Oom.pivot _ _ q647 q650 :)
   have q652 := And.left (And.right (@Oom.Laws.L_mulRow_up q7 q638 _ rfl))
   let q654 := Oom.L q24
   let q655 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q654 q642)
   have q662 := Oom.fuse_right _ _ _ _ _ _ q49 q639 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q663 := Oom.fuse_cancel _ _ _ _ _ _ q662 q654 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q664 := Oom.fuse_both _ _ _ _ _ _ q663 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q668 := fun (q653 : Oom.Miss false q655 → False) (q656 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q654 Oom.dotZ)) → Oom.Miss false q611 → Oom.Miss false q471 → False) (q657 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU q642)) (q658 : Oom.Miss false q611) (q659 : Oom.Miss false q471) => have q666 := (fun (q661 : Oom.Holds false q655) => have q665 := (Oom.fuse_pos _ _ _ _ _ _ q664 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q657 q661 :); (q656 q665 q658 q659 :) :); (Oom.pivot _ _ (fun (q660 : Oom.Miss false q655) => q653 q660) q666 :)
   have q669 := Oom.fuse_right _ _ _ _ _ _ q117 q639 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q670 := @Oom.L (@Finset.sum (I × Fin 16) ℕ _ (@Finset.univ (I × Fin 16) (Fintype.ofFinite (I × Fin 16))) (fun i => q23))
   have q671 := Oom.fuse_left _ _ _ _ _ _ q669 q670 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q672 := Oom.fuse_cancel _ _ _ _ _ _ q671 q654 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q673 := Oom.fuse_both _ _ _ _ _ _ q672 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q674 := Oom.fuse_cancel _ _ _ _ _ _ q49 q639 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q675 := Oom.fuse_cancel _ _ _ _ _ _ q674 q670 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q677 := @Oom.sum_bound (I × Fin 16) (Fintype.ofFinite (I × Fin 16)) (fun i => q23)
   have q678 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q670 q642)) (Oom.Laws.L_leRow _ _ q677)
   have q679 := Oom.fuse_pos _ _ _ _ _ _ q676 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q678
   have q680 := Oom.fuse_neg _ _ _ _ _ _ q673 rfl rfl rfl false false q679
   have q681 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q654 (Oom.dot (Int.ofNat 1) q670 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q24 _ (@Oom.eq_le q24 _ rfl)) q680
   let q683 := Oom.L q25
   let q684 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q683 q610)
   have q692 := Oom.fuse_right _ _ _ _ _ _ q49 q607 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q693 := Oom.fuse_cancel _ _ _ _ _ _ q692 q683 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q694 := Oom.fuse_both _ _ _ _ _ _ q693 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q697 := fun (q682 : Oom.Miss false q684 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q654 Oom.dotZ)) → False) (q685 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.ofNat 1) q683 Oom.dotZ)) → Oom.Miss false q471 → False) (q686 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q654 Oom.dotZ))) (q687 : Oom.Miss false q611) (q688 : Oom.Miss false q471) => have q690 := (fun
     (q689 : Oom.Miss false q684) => q682 q689 q686 :); have q696 := (fun (q691 : Oom.Holds false q684) => have q695 := (Oom.fuse_pos _ _ _ _ _ _ q694 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q687 q691 :);
     (q685 q695 q688 :) :); (Oom.pivot _ _ q690 q696 :)
   have q698 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q25))
   let q700 := Oom.L q26
   let q701 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q700 q470)
   have q708 := Oom.fuse_right _ _ _ _ _ _ q49 q467 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q709 := Oom.fuse_cancel _ _ _ _ _ _ q708 q700 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q710 := Oom.fuse_both _ _ _ _ _ _ q709 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q713 := fun (q699 : Oom.Miss false q701 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q683 Oom.dotZ)) → False) (q702 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.ofNat 1) q700 Oom.dotZ)) → False) (q703 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q683 Oom.dotZ))) (q704 : Oom.Miss false q471) => have q706 := (fun (q705 : Oom.Miss false q701) => q699 q705 q703 :);
     have q712 := (fun (q707 : Oom.Holds false q701) => have q711 := (Oom.fuse_pos _ _ _ _ _ _ q710 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q704 q707 :); (q702 q711 :) :); (Oom.pivot _ _ q706 q712 :)
   have q714 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q26))
   have q721 := fun (q718 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q589 q573))) (q719 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q589 Oom.dotZ))) => And.left
     (@Oom.Laws.L_mulRow_up q20 q569 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q589 _ q573 _ (@Oom.Order.step _ _ q100 q570 _ q103 rfl) rfl) q718) q719
   have q724 := @Oom.sum_bound (I × Fin 16) (Fintype.ofFinite (I × Fin 16)) (fun (i : I × Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) =>
     OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))
   have q730 := fun (q727 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q449 q433))) (q728 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q449 Oom.dotZ))) => And.left
     (@Oom.Laws.L_mulRow_up q20 q429 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q449 _ q433 _ (@Oom.Order.step _ _ q100 q430 _ q103 rfl) rfl) q727) q728
   have q733 := @Oom.sum_bound I (Fintype.ofFinite I) (fun (i : I) => OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card
     (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))
   have q741 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   have q749 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 85)
   have q750 := Oom.fuse_cancel _ _ _ _ _ _ q749 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q751 := Oom.fuse_both _ _ _ _ _ _ q750 Oom.dotU (Int.ofNat 0) (Int.negSucc 84) (Int.negSucc 0) rfl
   have q754 := fun (q742 : Oom.Miss false q33 → Oom.Miss true (Oom.dot (Int.negSucc 84) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q30 → False) (q743 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q744 : Oom.Miss false q33) (q745 : Oom.Miss true q30) => have q747 := (fun (q746 : Oom.Miss true (Oom.dot (Int.negSucc 84) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) =>
     q742 q744 q746 q745 :); have q753 := (fun (q748 : Oom.Holds true (Oom.dot (Int.negSucc 84) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q752 := (Oom.fuse_pos _ _ _ _ _ _ q751 rfl rfl rfl false _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q748 :); (q743 q752 :) :); (Oom.pivot _ _ q747 q753 :)
   let q756 := Oom.dot (Int.negSucc 84) Oom.dotU q67
   have q766 := fun (q755 : Oom.Miss false q33 → Oom.Miss true (Oom.dot (Int.negSucc 84) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q756 → False) (q757 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q66 q29)) → False) (q758 : Oom.Miss false q33) (q759 : Oom.Miss true (Oom.dot (Int.negSucc 84) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q760 : Oom.Miss true q30) => have q762 := (fun
     (q761 : Oom.Miss true q756) => q755 q758 q759 q761 :); have q765 := (fun (q763 : Oom.Holds true q756) => q757 (@Oom.fuse_pos _ _ _ _ q756 q30 (@Oom.fuse_both _ _ _ _ q67 q29 q76 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q760 q763) :); (Oom.pivot _ _ q762 q765 :)
   let q769 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) q32
   have q776 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 95)
   have q777 := Oom.fuse_cancel _ _ _ _ _ _ q776 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q778 := Oom.fuse_both _ _ _ _ _ _ q777 Oom.dotU (Int.ofNat 5) (Int.negSucc 99) (Int.negSucc 0) rfl
   have q781 := Oom.fuse_left _ _ _ _ _ _ q49 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q782 := Oom.fuse_cancel _ _ _ _ _ _ q781 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q783 := Oom.fuse_both _ _ _ _ _ _ q782 Oom.dotU (Int.ofNat 1) (Int.negSucc 99) (Int.negSucc 98) rfl
   have q785 := Oom.fuse_left _ _ _ _ _ _ q49 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q786 := Oom.fuse_cancel _ _ _ _ _ _ q785 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q787 := Oom.fuse_both _ _ _ _ _ _ q786 Oom.dotU (Int.ofNat 15) (Int.negSucc 99) (Int.negSucc 84) rfl
   have q789 := Oom.fuse_left _ _ _ _ _ _ q49 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q790 := Oom.fuse_cancel _ _ _ _ _ _ q789 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.ofNat 15) (Int.negSucc 99) (Int.negSucc 84) rfl
   have q794 := fun (q767 : Oom.Miss false (Oom.dot (Int.negSucc 99) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 100)) Oom.dotZ)) → False) (q768 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 100)) Oom.dotZ)) → Oom.Miss false q33 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q769) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) q67)) → False) (q770 : Oom.Miss false q33) (q771 : Oom.Miss true (Oom.dot (Int.negSucc 84) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q772 : Oom.Miss true q756) => have q774 := (fun (q773 : Oom.Miss false (Oom.dot (Int.negSucc 99) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 100)) Oom.dotZ))) => q767 q773 :);
     have q780 := (Oom.weaken true false (Int.negSucc 98) (Int.negSucc 0) q32 rfl q770 :); have q793 := (fun (q775 : Oom.Holds false (Oom.dot (Int.negSucc 99) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 100)) Oom.dotZ))) =>
     have q779 := (Oom.fuse_pos _ _ _ _ _ _ q778 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q775 :); have q784 := (Oom.fuse_pos _ _ _ _ _ _ q783 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q780 q775 :); have q788 := (Oom.fuse_pos _ _ _ _ _ _ q787 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q771 q775 :); have q792 := (Oom.fuse_pos _ _ _ _ _ _ q791
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q772 q775 :); (q768 q779 q770 q784 q788 q792 :) :); (Oom.pivot _ _ q774 q793 :)
   have q795 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.V 100) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q796 := Oom.fuse_both _ _ _ _ _ _ q795 Oom.dotU (Int.ofNat 100) (Int.negSucc 99) (Int.ofNat 0) rfl
   have q797 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 99) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 100) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 100)))
   have q798 := Oom.fuse_pos _ _ _ _ _ _ q796 rfl rfl rfl true _ Oom.miss_zero q797
   have q799 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.V 100) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q800 := Oom.fuse_cancel _ _ _ _ _ _ q799 (Oom.L (2 ^ 100)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q801 := Oom.fuse_both _ _ _ _ _ _ q800 Oom.dotU (Int.ofNat 0) (Int.negSucc 99) (Int.ofNat 100) rfl
   have q802 := Oom.fuse_neg _ _ _ _ _ _ q801 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q798
   have q803 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 100)) (Oom.dot (Int.negSucc 0) (Oom.V 100) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ 100))) q802
   let q805 := Oom.L (2 ^ 100 * Nat.card I)
   let q806 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q805 q769)
   let q808 := Oom.dot (Int.negSucc 0) q805 Oom.dotZ
   let q809 := Oom.dot (Int.negSucc 0) q805 q29
   let q810 := Oom.dot (Int.ofNat 1) (Oom.L 1) q29
   let q811 := Oom.dot (Int.negSucc 0) q805 q810
   let q812 := Oom.dot (Int.ofNat 1) q66 q29
   let q813 := Oom.dot (Int.negSucc 0) q805 q812
   have q823 := Oom.fuse_right _ _ _ _ _ _ q49 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q824 := Oom.fuse_right _ _ _ _ _ _ q823 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q825 := Oom.fuse_cancel _ _ _ _ _ _ q824 q805 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q826 := Oom.fuse_both _ _ _ _ _ _ q825 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q828 := Oom.fuse_cancel _ _ _ _ _ _ q49 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q829 := Oom.fuse_right _ _ _ _ _ _ q828 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q830 := Oom.fuse_cancel _ _ _ _ _ _ q829 q805 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q831 := Oom.fuse_both _ _ _ _ _ _ q830 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q833 := Oom.fuse_left _ _ _ _ _ _ q828 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q834 := Oom.fuse_right _ _ _ _ _ _ q833 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q835 := Oom.fuse_cancel _ _ _ _ _ _ q834 q805 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q836 := Oom.fuse_both _ _ _ _ _ _ q835 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q838 := Oom.fuse_left _ _ _ _ _ _ q828 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q839 := Oom.fuse_right _ _ _ _ _ _ q838 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q840 := Oom.fuse_cancel _ _ _ _ _ _ q839 q805 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q841 := Oom.fuse_both _ _ _ _ _ _ q840 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q844 := fun (q804 : Oom.Miss false q806 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) Oom.dotZ)) → Oom.Miss false q33 → False) (q807 : Oom.Miss true (Oom.dot
     (Int.ofNat 1) Oom.dotU q808) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q809) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q811) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q813) → False) (q814 : Oom.Miss true (Oom.dot
     (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) Oom.dotZ))) (q815 : Oom.Miss false q33) (q816 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q769)) (q817 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ 100)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q818 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) q67))) => have q820 := (Oom.weaken false true
     (Int.negSucc 0) (Int.ofNat 5) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) Oom.dotZ) rfl q814 :); have q821 := (fun (q819 : Oom.Miss false q806) => q804 q819 q820 q815 :); have q843 := (fun (q822 : Oom.Holds false q806) =>
     have q827 := (Oom.fuse_pos _ _ _ _ _ _ q826 rfl rfl rfl true _ q816 q822 :); have q832 := (Oom.fuse_pos _ _ _ _ _ _ q831 rfl rfl rfl true _ q814 q822 :); have q837 := (Oom.fuse_pos _ _ _ _ _ _ q836 rfl rfl rfl true _ q817 q822 :);
     have q842 := (Oom.fuse_pos _ _ _ _ _ _ q841 rfl rfl rfl true _ q818 q822 :); (q807 q827 q832 q837 q842 :) :); (Oom.pivot _ _ q821 q843 :)
   let q846 := Oom.L q3
   let q847 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q846 Oom.dotZ)
   let q849 := Oom.dot (Int.negSucc 0) Oom.dotU q808
   let q850 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q846 Oom.dotZ)
   let q851 := Oom.dot (Int.negSucc 0) q846 q808
   have q859 := Oom.fuse_cancel _ _ _ _ _ _ q49 q846 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q860 := Oom.fuse_both _ _ _ _ _ _ q859 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q862 := Oom.fuse_left _ _ _ _ _ _ q49 q805 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q863 := Oom.fuse_cancel _ _ _ _ _ _ q862 q846 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q864 := Oom.fuse_both _ _ _ _ _ _ q863 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q866 := Oom.fuse_left _ _ _ _ _ _ q75 q805 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q867 := Oom.fuse_cancel _ _ _ _ _ _ q866 q846 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q868 := Oom.fuse_both _ _ _ _ _ _ q867 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
   have q870 := Oom.fuse_left _ _ _ _ _ _ q75 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q871 := Oom.fuse_left _ _ _ _ _ _ q870 q805 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q872 := Oom.fuse_cancel _ _ _ _ _ _ q871 q846 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q873 := Oom.fuse_both _ _ _ _ _ _ q872 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q875 := Oom.fuse_left _ _ _ _ _ _ q75 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q876 := Oom.fuse_left _ _ _ _ _ _ q875 q805 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q877 := Oom.fuse_cancel _ _ _ _ _ _ q876 q846 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q878 := Oom.fuse_both _ _ _ _ _ _ q877 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q882 := fun (q845 : Oom.Miss false q847 → False) (q848 : Oom.Miss false q849 → Oom.Miss false q850 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q851) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
     (Int.negSucc 0) q846 q809)) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q846 q811)) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q846 q813)) → False) (q852 : Oom.Miss true
     (Oom.dot (Int.ofNat 1) Oom.dotU q808)) (q853 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q809)) (q854 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q811)) (q855 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q813)) =>
     have q858 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 1) q808 rfl q852 :); have q880 := (fun (q857 : Oom.Holds false q847) => have q861 := (Oom.fuse_pos _ _ _ _ _ _ q860 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q857 :); have q865 := (Oom.fuse_pos _ _ _ _ _ _ q864 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q852 q857 :);
     have q869 := (Oom.fuse_pos _ _ _ _ _ _ q868 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q853 q857 :); have q874 := (Oom.fuse_pos _ _ _ _ _ _ q873 rfl rfl rfl true _ q854 q857 :);
     have q879 := (Oom.fuse_pos _ _ _ _ _ _ q878 rfl rfl rfl true _ q855 q857 :); (q848 q858 q861 q865 q869 q874 q879 :) :); (Oom.pivot _ _ (fun (q856 : Oom.Miss false q847) => q845 q856) q880 :)
   have q883 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q3))
   have q884 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q885 := Oom.fuse_cancel _ _ _ _ _ _ q884 q846 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q886 := Oom.fuse_both _ _ _ _ _ _ q885 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q887 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q888 := Oom.fuse_both _ _ _ _ _ _ q887 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q889 := Oom.fuse_pos _ _ _ _ _ _ q888 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)))
   have q890 := Oom.fuse_neg _ _ _ _ _ _ q886 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q889
   have q891 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q846 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q883 q890
   let q893 := Oom.L q4
   let q894 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q893 q851)
   let q896 := Oom.dot (Int.negSucc 0) q893 Oom.dotZ
   let q897 := Oom.dot (Int.ofNat 1) Oom.dotU q896
   let q898 := Oom.dot (Int.negSucc 0) q893 q29
   let q899 := Oom.dot (Int.ofNat 5) Oom.dotU q898
   let q900 := Oom.dot (Int.negSucc 0) q893 q810
   have q910 := Oom.fuse_right _ _ _ _ _ _ q49 q805 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q911 := Oom.fuse_right _ _ _ _ _ _ q910 q846 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q912 := Oom.fuse_cancel _ _ _ _ _ _ q911 q893 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q913 := Oom.fuse_both _ _ _ _ _ _ q912 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q915 := Oom.fuse_right _ _ _ _ _ _ q75 q805 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q916 := Oom.fuse_right _ _ _ _ _ _ q915 q846 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q917 := Oom.fuse_cancel _ _ _ _ _ _ q916 q893 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q918 := Oom.fuse_both _ _ _ _ _ _ q917 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q920 := Oom.fuse_right _ _ _ _ _ _ q870 q805 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q921 := Oom.fuse_right _ _ _ _ _ _ q920 q846 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q922 := Oom.fuse_cancel _ _ _ _ _ _ q921 q893 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q923 := Oom.fuse_both _ _ _ _ _ _ q922 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q925 := Oom.fuse_right _ _ _ _ _ _ q875 q805 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q926 := Oom.fuse_right _ _ _ _ _ _ q925 q846 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q927 := Oom.fuse_cancel _ _ _ _ _ _ q926 q893 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q928 := Oom.fuse_both _ _ _ _ _ _ q927 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q931 := fun (q892 : Oom.Miss false q894 → Oom.Miss false q849 → Oom.Miss false q850 → False) (q895 : Oom.Miss true q897 → Oom.Miss true q899 → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q900) → Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q893 q812)) → False) (q901 : Oom.Miss false q849) (q902 : Oom.Miss false q850) (q903 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q851)) (q904 : Oom.Miss true (Oom.dot
     (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q846 q809))) (q905 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q846 q811))) (q906 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot
     (Int.negSucc 0) q846 q813))) => have q908 := (fun (q907 : Oom.Miss false q894) => q892 q907 q901 q902 :); have q930 := (fun (q909 : Oom.Holds false q894) => have q914 := (Oom.fuse_pos _ _ _ _ _ _ q913 rfl rfl rfl true _ q903 q909 :);
     have q919 := (Oom.fuse_pos _ _ _ _ _ _ q918 rfl rfl rfl true _ q904 q909 :); have q924 := (Oom.fuse_pos _ _ _ _ _ _ q923 rfl rfl rfl true _ q905 q909 :); have q929 := (Oom.fuse_pos _ _ _ _ _ _ q928 rfl rfl rfl true _ q906 q909 :);
     (q895 q914 q919 q924 q929 :) :); (Oom.pivot _ _ q908 q930 :)
   have q936 := fun (q932 : Oom.Miss false q894) (q933 : Oom.Miss false q849) (q934 : Oom.Miss false q850) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q893 _ q851 _
     (@Oom.Order.step _ _ q805 q846 _ q808 rfl) rfl) q932) q933 q934
   let q938 := Oom.dot (Int.ofNat 9) Oom.dotU q900
   let q939 := Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.ofNat 1) q82 q898)
   have q949 := Oom.fuse_right _ _ _ _ _ _ q49 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q950 := Oom.fuse_left _ _ _ _ _ _ q949 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q951 := Oom.fuse_right _ _ _ _ _ _ q950 q893 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q952 := Oom.fuse_cancel _ _ _ _ _ _ q951 q82 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q953 := Oom.fuse_both _ _ _ _ _ _ q952 Oom.dotU (Int.ofNat 1) (Int.ofNat 14) (Int.ofNat 15) rfl
   have q955 := Oom.fuse_left _ _ _ _ _ _ q949 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q956 := Oom.fuse_right _ _ _ _ _ _ q955 q893 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q957 := Oom.fuse_cancel _ _ _ _ _ _ q956 q82 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q958 := Oom.fuse_both _ _ _ _ _ _ q957 Oom.dotU (Int.ofNat 1) (Int.ofNat 14) (Int.ofNat 15) rfl
   have q961 := fun (q937 : Oom.Miss true q897 → Oom.Miss true q899 → Oom.Miss true q938 → Oom.Miss true q939 → False) (q940 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q82 q67)) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q82 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q941 : Oom.Miss true q897) (q942 : Oom.Miss true q899) (q943 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q900))
     (q944 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q893 q812))) => have q946 := (Oom.weaken true true (Int.ofNat 9) (Int.ofNat 15) q900 rfl q943 :); have q947 := (fun (q945 : Oom.Miss true q939) =>
     q937 q941 q942 q946 q945 :); have q960 := (fun (q948 : Oom.Holds true q939) => have q954 := (Oom.fuse_pos _ _ _ _ _ _ q953 rfl rfl rfl false _ q944 q948 :); have q959 := (Oom.fuse_pos _ _ _ _ _ _ q958 rfl rfl rfl false _ q943 q948 :);
     (q940 q954 q959 :) :); (Oom.pivot _ _ q947 q960 :)
   let q964 := Oom.dot (Int.ofNat 1) q100 q898
   let q965 := Oom.dot (Int.ofNat 14) Oom.dotU q964
   have q972 := Oom.fuse_left _ _ _ _ _ _ q75 q893 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q973 := Oom.fuse_right _ _ _ _ _ _ q972 q82 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q974 := Oom.fuse_cancel _ _ _ _ _ _ q973 q100 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q975 := Oom.fuse_both _ _ _ _ _ _ q974 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
   have q979 := fun (q962 : Oom.Miss false q101 → False) (q963 : Oom.Miss true q897 → Oom.Miss true q899 → Oom.Miss true q938 → Oom.Miss true q965 → False) (q966 : Oom.Miss true q897) (q967 : Oom.Miss true q899) (q968 : Oom.Miss true q938)
     (q969 : Oom.Miss true q939) => have q977 := (fun (q971 : Oom.Holds false q101) => have q976 := (Oom.fuse_pos _ _ _ _ _ _ q975 rfl rfl rfl true _ q969 q971 :); (q963 q966 q967 q968 q976 :) :);
     (Oom.pivot _ _ (fun (q970 : Oom.Miss false q101) => q962 q970) q977 :)
   let q981 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q145 q29)
   let q983 := Oom.dot (Int.ofNat 1) q145 q896
   let q984 := Oom.dot (Int.ofNat 1) Oom.dotU q983
   let q985 := Oom.dot (Int.ofNat 1) q145 (Oom.dot (Int.negSucc 0) q893 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))
   let q986 := Oom.dot (Int.ofNat 1) q100 q896
   let q987 := Oom.dot (Int.ofNat 1) q145 q986
   have q994 := Oom.fuse_left _ _ _ _ _ _ q949 q893 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q995 := Oom.fuse_cancel _ _ _ _ _ _ q994 q145 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q996 := Oom.fuse_both _ _ _ _ _ _ q995 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) rfl
   have q998 := Oom.fuse_left _ _ _ _ _ _ q955 q893 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q999 := Oom.fuse_cancel _ _ _ _ _ _ q998 q145 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1000 := Oom.fuse_both _ _ _ _ _ _ q999 Oom.dotU (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q1003 := Oom.fuse_left _ _ _ _ _ _ q994 q100 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1004 := Oom.fuse_cancel _ _ _ _ _ _ q1003 q145 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1005 := Oom.fuse_both _ _ _ _ _ _ q1004 Oom.dotU (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q1009 := fun (q980 : Oom.Miss false q981 → False) (q982 : Oom.Miss true q897 → Oom.Miss true q984 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q985) → Oom.Miss true (Oom.dot
     (Int.ofNat 5) Oom.dotU q987) → Oom.Miss true q965 → False) (q988 : Oom.Miss true q897) (q989 : Oom.Miss true q899) (q990 : Oom.Miss true q938) (q991 : Oom.Miss true q965) => have q1002 := (Oom.weaken true true (Int.ofNat 9)
     (Int.ofNat 14) q964 rfl q991 :); have q1007 := (fun (q993 : Oom.Holds false q981) => have q997 := (Oom.fuse_pos _ _ _ _ _ _ q996 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q989 q993 :);
     have q1001 := (Oom.fuse_pos _ _ _ _ _ _ q1000 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q990 q993 :); have q1006 := (Oom.fuse_pos _ _ _ _ _ _ q1005 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1002 q993 :); (q982 q988 q997 q1001 q1006 q991 :) :); (Oom.pivot _ _ (fun (q992 : Oom.Miss false q981) => q980 q992) q1007 :)
   have q1010 := Oom.fuse_right _ _ _ _ _ _ q117 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1011 := Oom.fuse_left _ _ _ _ _ _ q1010 q131 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q1011 q145 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1013 := Oom.fuse_both _ _ _ _ _ _ q1012 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q1017 := fun (q1014 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q131 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin 16))) q29)))) (q1015 : Oom.Miss false q132) => And.left q143 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.ins _ q131 _ _ _ (@Oom.Order.step _ _ q28 _ _ q29 rfl) rfl) q1014) q1015
   have q1018 := Oom.fuse_cancel _ _ _ _ _ _ q117 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1019 := Oom.fuse_left _ _ _ _ _ _ q1018 (Oom.L (Nat.card (Fin 16))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1020 := Oom.fuse_cancel _ _ _ _ _ _ q1019 q131 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1021 := Oom.fuse_both _ _ _ _ _ _ q1020 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q1022 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin 16))
   have q1023 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1024 := Oom.fuse_cancel _ _ _ _ _ _ q1023 (Oom.L (Nat.card (Fin 16))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1025 := Oom.fuse_both _ _ _ _ _ _ q1024 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) rfl
   have q1026 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1027 := Oom.fuse_both _ _ _ _ _ _ q1026 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
   have q1028 := Oom.fuse_pos _ _ _ _ _ _ q1027 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 16 rfl 4 (@Eq.refl Bool true)))
   have q1029 := Oom.fuse_neg _ _ _ _ _ _ q1025 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1028
   have q1030 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin 16))) (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) _ q1022 q1029
   have q1031 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (Nat.card (Fin 16))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1032 := Oom.fuse_both _ _ _ _ _ _ q1031 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
   have q1033 := Oom.fuse_pos _ _ _ _ _ _ q1032 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1030)
   have q1034 := Oom.fuse_neg _ _ _ _ _ _ q1021 rfl rfl rfl false false q1033
   have q1035 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
   have q1036 := Oom.fuse_cancel _ _ _ _ _ _ q1035 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1037 := Oom.fuse_both _ _ _ _ _ _ q1036 Oom.dotU (Int.negSucc 4) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1038 := Oom.fuse_pos _ _ _ _ _ _ q1037 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
   have q1039 := Oom.fuse_cancel _ _ _ _ _ _ q1010 q131 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1040 := Oom.fuse_both _ _ _ _ _ _ q1039 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) rfl
   have q1041 := Oom.fuse_neg _ _ _ _ _ _ q1040 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1038
   have q1042 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1017 q1034 q1041)
   have q1043 := Oom.fuse_cancel _ _ _ _ _ _ q50 q131 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1044 := Oom.fuse_both _ _ _ _ _ _ q1043 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
   have q1045 := Oom.fuse_pos _ _ _ _ _ _ q1044 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1042
   have q1046 := Oom.fuse_neg _ _ _ _ _ _ q1013 rfl rfl rfl false false q1045
   have q1047 := Oom.FM.Forward.lift1 (Oom.Miss false q146) _ q162 q1046
   let q1050 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q985)
   let q1051 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q987)
   have q1060 := Oom.fuse_left _ _ _ _ _ _ q785 q893 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1061 := Oom.fuse_left _ _ _ _ _ _ q1060 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q1061 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 5) rfl
   have q1065 := Oom.fuse_left _ _ _ _ _ _ q49 q893 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1066 := Oom.fuse_left _ _ _ _ _ _ q1065 q100 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1067 := Oom.fuse_left _ _ _ _ _ _ q1066 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1068 := Oom.fuse_cancel _ _ _ _ _ _ q1067 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1069 := Oom.fuse_both _ _ _ _ _ _ q1068 Oom.dotU (Int.ofNat 3) (Int.ofNat 2) (Int.ofNat 5) rfl
   have q1072 := fun (q1048 : Oom.Miss false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ)) → False)
     (q1049 : Oom.Miss true q897 → Oom.Miss true q984 → Oom.Miss true q1050 → Oom.Miss true q1051 → Oom.Miss true q965 → False) (q1052 : Oom.Miss true q897) (q1053 : Oom.Miss true q984) (q1054 : Oom.Miss true (Oom.dot
     (Int.ofNat 5) Oom.dotU q985)) (q1055 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q987)) (q1056 : Oom.Miss true q965) => have q1058 := (fun (q1057 : Oom.Miss false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 4) Oom.dotZ))) => q1048 q1057 :); have q1071 := (fun (q1059 : Oom.Holds false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))) =>
     have q1064 := (Oom.fuse_pos _ _ _ _ _ _ q1063 rfl rfl rfl true _ q1054 q1059 :); have q1070 := (Oom.fuse_pos _ _ _ _ _ _ q1069 rfl rfl rfl true _ q1055 q1059 :); (q1049 q1052 q1053 q1064 q1070 q1056 :) :); (Oom.pivot _ _ q1058 q1071 :)
   have q1073 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 4) 2 (@Eq.refl Bool true)
   let q1075 := Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q430 q29)
   have q1086 := Oom.fuse_cancel _ _ _ _ _ _ q1003 q430 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1087 := Oom.fuse_both _ _ _ _ _ _ q1086 Oom.dotU (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 11))
   have q1090 := fun (q1074 : Oom.Miss false q1075 → False) (q1076 : Oom.Miss true q897 → Oom.Miss true q984 → Oom.Miss true q1050 → Oom.Miss true q1051 → Oom.Miss true q965 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.ofNat 1) q430 q986)) → False) (q1077 : Oom.Miss true q897) (q1078 : Oom.Miss true q984) (q1079 : Oom.Miss true q1050) (q1080 : Oom.Miss true q1051) (q1081 : Oom.Miss true q965) => have q1083 := (fun
     (q1082 : Oom.Miss false q1075) => q1074 q1082 :); have q1085 := (Oom.weaken true true (Int.ofNat 11) (Int.ofNat 14) q964 rfl q1081 :); have q1089 := (fun (q1084 : Oom.Holds false q1075) => have q1088 := (Oom.fuse_pos _ _ _ _ _ _ q1087
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1085 q1084 :); (q1076 q1077 q1078 q1079 q1080 q1081 q1088 :) :); (Oom.pivot _ _ q1083 q1089 :)
   have q1091 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q13))
   have q1092 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
   have q1093 := Oom.fuse_cancel _ _ _ _ _ _ q1092 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1094 := Oom.fuse_cancel _ _ _ _ _ _ q1093 q339 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1095 := Oom.fuse_both _ _ _ _ _ _ q1094 Oom.dotU (Int.negSucc 8) (Int.ofNat 6) (Int.negSucc 0) rfl
   have q1096 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q8))
   have q1097 := Oom.fuse_left _ _ _ _ _ _ q1010 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1098 := Oom.fuse_left _ _ _ _ _ _ q1097 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1099 := Oom.fuse_cancel _ _ _ _ _ _ q1098 q221 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1100 := Oom.fuse_both _ _ _ _ _ _ q1099 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
   have q1101 := Oom.fuse_left _ _ _ _ _ _ q781 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1102 := Oom.fuse_cancel _ _ _ _ _ _ q1101 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1103 := Oom.fuse_both _ _ _ _ _ _ q1102 Oom.dotU (Int.negSucc 5) (Int.ofNat 2) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q1104 := Oom.fuse_cancel _ _ _ _ _ _ q50 q145 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1105 := Oom.fuse_both _ _ _ _ _ _ q1104 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
   have q1106 := Oom.fuse_pos _ _ _ _ _ _ q1105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1047)
   have q1107 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ)) q1073
   have q1108 := Oom.fuse_pos _ _ _ _ _ _ q1103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1106 q1107
   have q1109 := Oom.fuse_neg _ _ _ _ _ _ q1100 rfl rfl rfl false false q1108
   have q1110 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 6)
   have q1111 := Oom.fuse_cancel _ _ _ _ _ _ q1110 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1112 := Oom.fuse_both _ _ _ _ _ _ q1111 Oom.dotU (Int.negSucc 6) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1113 := Oom.fuse_pos _ _ _ _ _ _ q1112 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
   have q1114 := Oom.fuse_cancel _ _ _ _ _ _ q1010 q221 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1115 := Oom.fuse_both _ _ _ _ _ _ q1114 Oom.dotU (Int.negSucc 0) (Int.ofNat 6) (Int.negSucc 6) rfl
   have q1116 := Oom.fuse_neg _ _ _ _ _ _ q1115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1113
   have q1117 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q221 (Oom.dot (Int.ofNat 1) (Oom.L 4) q148)))) (Oom.Miss false q222) _ q1096 q1109 q1116
   have q1118 := Oom.fuse_cancel _ _ _ _ _ _ q50 q221 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1119 := Oom.fuse_both _ _ _ _ _ _ q1118 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
   have q1120 := Oom.fuse_pos _ _ _ _ _ _ q1119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1117)
   have q1121 := Oom.fuse_left _ _ _ _ _ _ q1010 q221 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1122 := Oom.fuse_cancel _ _ _ _ _ _ q1121 q236 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1123 := Oom.fuse_both _ _ _ _ _ _ q1122 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
   have q1124 := Oom.fuse_neg _ _ _ _ _ _ q1123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1120
   have q1125 := Oom.fuse_cancel _ _ _ _ _ _ q49 q164 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1126 := Oom.fuse_both _ _ _ _ _ _ q1125 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1127 := Oom.fuse_pos _ _ _ _ _ _ q1126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q219)
   have q1128 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q236 q29))) _ q1127
   have q1129 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q236 q224))) _ _ (And.right q253) q1124 q1128
   have q1130 := Oom.fuse_cancel _ _ _ _ _ _ q50 q236 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1131 := Oom.fuse_both _ _ _ _ _ _ q1130 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
   have q1132 := Oom.fuse_pos _ _ _ _ _ _ q1131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1129)
   have q1133 := Oom.fuse_left _ _ _ _ _ _ q1010 q236 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1134 := Oom.fuse_cancel _ _ _ _ _ _ q1133 q339 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1135 := Oom.fuse_both _ _ _ _ _ _ q1134 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
   have q1136 := Oom.fuse_neg _ _ _ _ _ _ q1135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1132
   have q1137 := Oom.fuse_cancel _ _ _ _ _ _ q49 q255 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1138 := Oom.fuse_both _ _ _ _ _ _ q1137 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1139 := Oom.fuse_pos _ _ _ _ _ _ q1138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q337)
   have q1140 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q339 q29))) _ q1139
   have q1141 := Oom.FM.Forward.lift2 (Oom.Miss false q340) _ _ (And.left q356) q1136 q1140
   have q1142 := Oom.fuse_pos _ _ _ _ _ _ q1095 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1141)
   have q1143 := Oom.fuse_left _ _ _ _ _ _ q1010 q339 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1144 := Oom.fuse_cancel _ _ _ _ _ _ q1143 q410 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1145 := Oom.fuse_both _ _ _ _ _ _ q1144 Oom.dotU (Int.ofNat 1) (Int.ofNat 10) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
   have q1146 := Oom.fuse_neg _ _ _ _ _ _ q1145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1142
   have q1150 := fun (q1147 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q360 (Oom.dot (Int.ofNat 1) q373 q29)))) (q1148 : Oom.Miss false q361) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q359))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q360 _ _ _ (@Oom.Order.step _ _ q28 q373 _ q29 rfl) rfl) q1147) q1148
   have q1152 := Nat.le_refl (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))
   have q1153 := Oom.Laws.L_leRow _ _ (peak_le (fun (q1151 : I) => q1152))
   have q1154 := @Eq.refl ℕ (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))
   have q1155 := @Eq.refl ℕ (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)))
   have q1156 := And.right (And.right (Oom.Laws.L_add_up _ _ _ q1155))
   have q1157 := @Eq.refl ℕ ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1))
   have q1158 := @Eq.refl ℕ ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))))
   have q1159 := And.right (And.right (Oom.Laws.L_add_up _ _ _ q1158))
   have q1163 := fun (q1160 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * (1 + Nat.card (Fin 16)))) (Oom.dot (Int.ofNat 1) (Oom.L (1 + Nat.card (Fin 16))) (Oom.dot (Int.ofNat 1)
     (Oom.L 4) Oom.dotZ))))) (q1161 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * (1 + Nat.card (Fin 16)))) Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1160) q1161
   have q1164 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1165 := Oom.fuse_left _ _ _ _ _ _ q1164 (Oom.L (1 + Nat.card (Fin 16))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1166 := Oom.fuse_cancel _ _ _ _ _ _ q1165 (Oom.L (4 * (1 + Nat.card (Fin 16)))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1167 := Oom.fuse_both _ _ _ _ _ _ q1166 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q1168 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + Nat.card (Fin 16)))
   have q1169 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1170 := Oom.fuse_cancel _ _ _ _ _ _ q1169 (Oom.L (1 + Nat.card (Fin 16))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1171 := Oom.fuse_both _ _ _ _ _ _ q1170 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) rfl
   have q1172 := Oom.fuse_cancel _ _ _ _ _ _ q1035 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1173 := Oom.fuse_both _ _ _ _ _ _ q1172 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1174 := Oom.fuse_pos _ _ _ _ _ _ q1173 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ q741)
   have q1175 := Oom.fuse_neg _ _ _ _ _ _ q1171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1174
   have q1176 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (Nat.card (Fin 16))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1177 := Oom.fuse_cancel _ _ _ _ _ _ q1176 (Oom.L (1 + Nat.card (Fin 16))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1178 := Oom.fuse_both _ _ _ _ _ _ q1177 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q1179 := Oom.fuse_neg _ _ _ _ _ _ q1178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1033
   have q1180 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + Nat.card (Fin 16))) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L (1 + Nat.card (Fin 16))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin 16))) Oom.dotZ)))) _ (And.left q1168) q1175 q1179
   have q1181 := Oom.fuse_left _ _ _ _ _ _ q49 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1182 := Oom.fuse_cancel _ _ _ _ _ _ q1181 (Oom.L (1 + Nat.card (Fin 16))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1183 := Oom.fuse_both _ _ _ _ _ _ q1182 Oom.dotU (Int.negSucc 6) (Int.ofNat 5) (Int.negSucc 1) rfl
   have q1184 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1185 := Oom.fuse_both _ _ _ _ _ _ q1184 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q1186 := Oom.fuse_pos _ _ _ _ _ _ q1185 rfl rfl rfl true _ Oom.miss_zero q1107
   have q1187 := Oom.fuse_pos _ _ _ _ _ _ q1183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1186 (Oom.FM.Forward.toHolds _ _ q1180)
   have q1188 := Oom.fuse_neg _ _ _ _ _ _ q1167 rfl rfl rfl false false q1187
   have q1189 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 8)
   have q1190 := Oom.fuse_cancel _ _ _ _ _ _ q1189 (Oom.L (4 * (1 + Nat.card (Fin 16)))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1191 := Oom.fuse_both _ _ _ _ _ _ q1190 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 7))
   have q1192 := Oom.fuse_neg _ _ _ _ _ _ q1191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q1193 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1163 q1188 q1192)
   have q1194 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (4 * (1 + Nat.card (Fin 16)))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1195 := Oom.fuse_both _ _ _ _ _ _ q1194 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1196 := Oom.fuse_pos _ _ _ _ _ _ q1195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1193
   have q1197 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (4 * (1 + Nat.card (Fin 16)))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1198 := Oom.fuse_cancel _ _ _ _ _ _ q1197 (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16))))))
     (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1199 := Oom.fuse_both _ _ _ _ _ _ q1198 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q1200 := Oom.fuse_neg _ _ _ _ _ _ q1199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1196
   have q1201 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat
     (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))))) Oom.dotZ)))) _ _ q1159 q1200 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q304 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
     (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q303)))
   have q1202 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16))))))
     (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1203 := Oom.fuse_both _ _ _ _ _ _ q1202 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1204 := Oom.fuse_pos _ _ _ _ _ _ q1203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1201)
   have q1205 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16))))))
     (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1206 := Oom.fuse_cancel _ _ _ _ _ _ q1205 (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1207 := Oom.fuse_both _ _ _ _ _ _ q1206 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q1208 := Oom.fuse_neg _ _ _ _ _ _ q1207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1204
   have q1209 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 7)
   have q1210 := Oom.fuse_cancel _ _ _ _ _ _ q1209 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1211 := Oom.fuse_both _ _ _ _ _ _ q1210 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1212 := Oom.fuse_pos _ _ _ _ _ _ q1211 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ q741)
   have q1213 := Oom.fuse_cancel _ _ _ _ _ _ q1169 (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1214 := Oom.fuse_both _ _ _ _ _ _ q1213 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q1215 := Oom.fuse_neg _ _ _ _ _ _ q1214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1212
   have q1216 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 1)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat
     (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))))) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 1)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L ((tally
     fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
     (OfNat.ofNat (nat_lit 1))) Oom.dotZ)))) _ (And.left (Oom.Laws.L_add_up _ _ _ q1157)) q1208 q1215
   have q1217 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1218 := Oom.fuse_both _ _ _ _ _ _ q1217 Oom.dotU (Int.negSucc 7) (Int.ofNat 8) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1219 := Oom.fuse_pos _ _ _ _ _ _ q1218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1216)
   have q1220 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1221 := Oom.fuse_cancel _ _ _ _ _ _ q1220 (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin
     (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1222 := Oom.fuse_both _ _ _ _ _ _ q1221 Oom.dotU (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
   have q1223 := Oom.fuse_neg _ _ _ _ _ _ q1222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1219
   have q1224 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) =>
     OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1))) Oom.dotZ)))) _ _ q1156 q1223 (@Oom.FM.Forward.constImp _ _ q497)
   have q1225 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin
     (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1226 := Oom.fuse_both _ _ _ _ _ _ q1225 Oom.dotU (Int.negSucc 7) (Int.ofNat 8) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1227 := Oom.fuse_pos _ _ _ _ _ _ q1226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1224)
   have q1228 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1229 := Oom.fuse_cancel _ _ _ _ _ _ q1228 (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin
     (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1230 := Oom.fuse_both _ _ _ _ _ _ q1229 Oom.dotU (Int.ofNat 1) (Int.ofNat 9) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
   have q1231 := Oom.fuse_neg _ _ _ _ _ _ q1230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1227
   have q1232 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
   have q1233 := Oom.fuse_cancel _ _ _ _ _ _ q1232 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1234 := Oom.fuse_both _ _ _ _ _ _ q1233 Oom.dotU (Int.negSucc 7) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1235 := Oom.fuse_pos _ _ _ _ _ _ q1234 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ q741)
   have q1236 := Oom.fuse_cancel _ _ _ _ _ _ q1169 (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin
     (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1237 := Oom.fuse_both _ _ _ _ _ _ q1236 Oom.dotU (Int.ofNat 1) (Int.ofNat 9) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
   have q1238 := Oom.fuse_neg _ _ _ _ _ _ q1237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1235
   have q1239 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 1)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat
     (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)))) Oom.dotZ))))
     (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 1)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat
     (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 1))) Oom.dotZ)))) _ (And.left
     (Oom.Laws.L_add_up _ _ _ q1154)) q1231 q1238
   have q1240 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin
     (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1241 := Oom.fuse_both _ _ _ _ _ _ q1240 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1242 := Oom.fuse_pos _ _ _ _ _ _ q1241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1239)
   have q1243 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1244 := Oom.fuse_cancel _ _ _ _ _ _ q1243 q373 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1245 := Oom.fuse_both _ _ _ _ _ _ q1244 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
   have q1246 := Oom.fuse_neg _ _ _ _ _ _ q1245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1242
   have q1247 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q373 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat
     (nat_lit 16))) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))) Oom.dotZ)))) _ q1153 q1246
   have q1248 := Oom.fuse_cancel _ _ _ _ _ _ q49 q373 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1249 := Oom.fuse_both _ _ _ _ _ _ q1248 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) rfl
   have q1250 := Oom.fuse_pos _ _ _ _ _ _ q1249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1247)
   have q1251 := Oom.fuse_left _ _ _ _ _ _ q1018 q373 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1252 := Oom.fuse_cancel _ _ _ _ _ _ q1251 q360 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1253 := Oom.fuse_both _ _ _ _ _ _ q1252 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
   have q1254 := Oom.fuse_neg _ _ _ _ _ _ q1253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1250
   have q1255 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 9)
   have q1256 := Oom.fuse_cancel _ _ _ _ _ _ q1255 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1257 := Oom.fuse_both _ _ _ _ _ _ q1256 Oom.dotU (Int.negSucc 9) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1258 := Oom.fuse_pos _ _ _ _ _ _ q1257 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
   have q1259 := Oom.fuse_cancel _ _ _ _ _ _ q1010 q360 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1260 := Oom.fuse_both _ _ _ _ _ _ q1259 Oom.dotU (Int.negSucc 0) (Int.ofNat 9) (Int.negSucc 9) rfl
   have q1261 := Oom.fuse_neg _ _ _ _ _ _ q1260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1258
   have q1262 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1150 q1254 q1261)
   have q1263 := Oom.fuse_cancel _ _ _ _ _ _ q50 q360 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1264 := Oom.fuse_both _ _ _ _ _ _ q1263 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) rfl
   have q1265 := Oom.fuse_pos _ _ _ _ _ _ q1264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1262
   have q1266 := Oom.fuse_left _ _ _ _ _ _ q1010 q360 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1267 := Oom.fuse_cancel _ _ _ _ _ _ q1266 q376 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1268 := Oom.fuse_both _ _ _ _ _ _ q1267 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
   have q1269 := Oom.fuse_neg _ _ _ _ _ _ q1268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1265
   have q1270 := Oom.FM.Forward.lift1 (Oom.Miss false q377) _ (Oom.Laws.L_leRow _ _ q733) q1269
   have q1271 := Oom.fuse_cancel _ _ _ _ _ _ q50 q376 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1272 := Oom.fuse_both _ _ _ _ _ _ q1271 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) rfl
   have q1273 := Oom.fuse_pos _ _ _ _ _ _ q1272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1270)
   have q1274 := Oom.fuse_left _ _ _ _ _ _ q1010 q376 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1275 := Oom.fuse_cancel _ _ _ _ _ _ q1274 q393 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1276 := Oom.fuse_both _ _ _ _ _ _ q1275 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
   have q1277 := Oom.fuse_neg _ _ _ _ _ _ q1276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1273
   have q1278 := Oom.FM.Forward.lift1 (Oom.Miss false q394) _ (@Oom.Laws.L_leRow q12 _ (@Oom.eq_le q12 _ rfl)) q1277
   have q1279 := Oom.fuse_cancel _ _ _ _ _ _ q50 q393 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1280 := Oom.fuse_both _ _ _ _ _ _ q1279 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) rfl
   have q1281 := Oom.fuse_pos _ _ _ _ _ _ q1280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1278)
   have q1282 := Oom.fuse_left _ _ _ _ _ _ q1010 q393 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1283 := Oom.fuse_cancel _ _ _ _ _ _ q1282 q410 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1284 := Oom.fuse_both _ _ _ _ _ _ q1283 Oom.dotU (Int.ofNat 1) (Int.ofNat 10) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
   have q1285 := Oom.fuse_neg _ _ _ _ _ _ q1284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1281
   have q1286 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU q412)) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q410 q396))) _ q1091 q1146 q1285
   have q1287 := Oom.fuse_cancel _ _ _ _ _ _ q50 q410 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1288 := Oom.fuse_both _ _ _ _ _ _ q1287 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
   have q1289 := Oom.fuse_pos _ _ _ _ _ _ q1288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1286)
   have q1290 := Oom.fuse_left _ _ _ _ _ _ q1010 q410 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1291 := Oom.fuse_cancel _ _ _ _ _ _ q1290 q430 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1292 := Oom.fuse_both _ _ _ _ _ _ q1291 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q1293 := Oom.fuse_neg _ _ _ _ _ _ q1292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1289
   have q1294 := Oom.FM.Forward.lift1 (Oom.Miss false q431) _ q447 q1293
   let q1296 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q449 q896)
   have q1307 := Oom.fuse_right _ _ _ _ _ _ q49 q893 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1308 := Oom.fuse_left _ _ _ _ _ _ q1307 q100 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1309 := Oom.fuse_left _ _ _ _ _ _ q1308 q430 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1310 := Oom.fuse_cancel _ _ _ _ _ _ q1309 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1311 := Oom.fuse_both _ _ _ _ _ _ q1310 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1314 := Oom.fuse_cancel _ _ _ _ _ _ q1307 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1315 := Oom.fuse_both _ _ _ _ _ _ q1314 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1318 := fun (q1295 : Oom.Miss true q1296 → Oom.Miss true q897 → Oom.Miss true q984 → Oom.Miss true q1050 → Oom.Miss true q1051 → Oom.Miss true q965 → False) (q1297 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q449 q433)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q449 Oom.dotZ)) → False) (q1298 : Oom.Miss true q897) (q1299 : Oom.Miss true q984) (q1300 : Oom.Miss true q1050)
     (q1301 : Oom.Miss true q1051) (q1302 : Oom.Miss true q965) (q1303 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q430 q986))) => have q1305 := (fun (q1304 : Oom.Miss true q1296) =>
     q1295 q1304 q1298 q1299 q1300 q1301 q1302 :); have q1313 := (Oom.weaken true true (Int.ofNat 0) (Int.ofNat 1) q896 rfl q1298 :); have q1317 := (fun (q1306 : Oom.Holds true q1296) =>
     have q1312 := (Oom.fuse_pos _ _ _ _ _ _ q1311 rfl rfl rfl false _ q1303 q1306 :); have q1316 := (Oom.fuse_pos _ _ _ _ _ _ q1315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1313 q1306 :);
     (q1297 q1312 q1316 :) :); (Oom.pivot _ _ q1305 q1317 :)
   let q1321 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q467 q896)
   have q1330 := Oom.fuse_right _ _ _ _ _ _ q1065 q449 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1331 := Oom.fuse_cancel _ _ _ _ _ _ q1330 q467 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1332 := Oom.fuse_both _ _ _ _ _ _ q1331 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1336 := fun (q1319 : Oom.Miss false q468 → False) (q1320 : Oom.Miss true q1321 → Oom.Miss true q897 → Oom.Miss true q984 → Oom.Miss true q1050 → Oom.Miss true q1051 → Oom.Miss true q965 → False) (q1322 : Oom.Miss true q1296)
     (q1323 : Oom.Miss true q897) (q1324 : Oom.Miss true q984) (q1325 : Oom.Miss true q1050) (q1326 : Oom.Miss true q1051) (q1327 : Oom.Miss true q965) => have q1334 := (fun (q1329 : Oom.Holds false q468) =>
     have q1333 := (Oom.fuse_pos _ _ _ _ _ _ q1332 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1322 q1329 :); (q1320 q1333 q1323 q1324 q1325 q1326 q1327 :) :);
     (Oom.pivot _ _ (fun (q1328 : Oom.Miss false q468) => q1319 q1328) q1334 :)
   let q1338 := Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q570 q29)
   have q1351 := fun (q1337 : Oom.Miss false q1338 → False) (q1339 : Oom.Miss true q1321 → Oom.Miss true q897 → Oom.Miss true q984 → Oom.Miss true q1050 → Oom.Miss true q1051 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) q570 q986)) → False) (q1340 : Oom.Miss true q1321) (q1341 : Oom.Miss true q897) (q1342 : Oom.Miss true q984) (q1343 : Oom.Miss true q1050) (q1344 : Oom.Miss true q1051) (q1345 : Oom.Miss true q965) => have q1347 := (fun
     (q1346 : Oom.Miss false q1338) => q1337 q1346 :); have q1350 := (fun (q1348 : Oom.Holds false q1338) => q1339 q1340 q1341 q1342 q1343 q1344 (@Oom.fuse_pos _ _ _ _ q1338 q965 (@Oom.fuse_both _ _ _ _ _ q964
     (@Oom.fuse_cancel _ _ _ q986 q29 q964 q1003 q570 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 14))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1345 q1348) :); (Oom.pivot _ _ q1347 q1350 :)
   have q1352 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q18))
   have q1353 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
   have q1354 := Oom.fuse_cancel _ _ _ _ _ _ q1353 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1355 := Oom.fuse_cancel _ _ _ _ _ _ q1354 q339 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1356 := Oom.fuse_both _ _ _ _ _ _ q1355 Oom.dotU (Int.negSucc 10) (Int.ofNat 6) (Int.negSucc 0) rfl
   have q1357 := Oom.fuse_pos _ _ _ _ _ _ q1356 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1141)
   have q1358 := Oom.fuse_cancel _ _ _ _ _ _ q1143 q553 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1359 := Oom.fuse_both _ _ _ _ _ _ q1358 Oom.dotU (Int.ofNat 1) (Int.ofNat 12) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
   have q1360 := Oom.fuse_neg _ _ _ _ _ _ q1359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1357
   let q1362 := Oom.L q501
   have q1365 := fun (q1361 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q502 (Oom.dot (Int.ofNat 1) q1362 q148)))) (q1363 : Oom.Miss false q503) => And.left (@Oom.Laws.L_mulRow_up q7 q501 _ rfl)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q502 _ _ _ (@Oom.Order.step _ _ q145 q1362 _ q148 rfl) rfl) q1361) q1363
   have q1367 := Nat.le_refl (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))
   have q1368 := Oom.Laws.L_leRow _ _ (peak_le (fun (q1366 : I × Fin 16) => q1367))
   have q1369 := @Eq.refl ℕ (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))
   have q1370 := @Eq.refl ℕ (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)))
   have q1371 := And.right (And.right (Oom.Laws.L_add_up _ _ _ q1370))
   have q1372 := @Eq.refl ℕ (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1))
   have q1373 := @Eq.refl ℕ (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))))
   have q1374 := And.right (And.right (Oom.Laws.L_add_up _ _ _ q1373))
   have q1375 := @Eq.refl ℕ ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16))))
   have q1379 := fun (q1376 : Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (Nat.card (Fin (OfNat.ofNat (nat_lit 16))) * peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)))
     (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (Nat.card (Fin (OfNat.ofNat (nat_lit 16))))) Oom.dotZ))))) (q1377 : Oom.Miss false (Oom.dot (Int.negSucc (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (Nat.card (Fin
     (OfNat.ofNat (nat_lit 16))) * peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1))) Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1376) q1377
   have q1381 := peak_le (fun (q1380 : Fin 16) => Nat.le_refl (0 + 0 + 1))
   have q1382 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 1)))
   have q1383 := Oom.fuse_cancel _ _ _ _ _ _ q1169 (Oom.L (0 + 0 + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1384 := Oom.fuse_both _ _ _ _ _ _ q1383 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1385 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1386 := Oom.fuse_both _ _ _ _ _ _ q1385 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1387 := Oom.fuse_pos _ _ _ _ _ _ q1386 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q741)
   have q1388 := Oom.fuse_neg _ _ _ _ _ _ q1384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1387
   have q1389 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
   have q1390 := Oom.fuse_cancel _ _ _ _ _ _ q186 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1391 := Oom.fuse_both _ _ _ _ _ _ q1390 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1392 := Oom.fuse_neg _ _ _ _ _ _ q1391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q192
   have q1393 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q497
   have q1394 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1389) q1392 q1393
   have q1395 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1396 := Oom.fuse_both _ _ _ _ _ _ q1395 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1397 := Oom.fuse_pos _ _ _ _ _ _ q1396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1394)
   have q1398 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 1)) Oom.dotZ))) _ q1397
   have q1399 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ _ (And.right q1382) q1388 q1398
   have q1400 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (0 + 0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1401 := Oom.fuse_both _ _ _ _ _ _ q1400 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1402 := Oom.fuse_pos _ _ _ _ _ _ q1401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1399)
   have q1403 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (0 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1404 := Oom.fuse_cancel _ _ _ _ _ _ q1403 (Oom.L (peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ
     (Int.ofNat 0))
   have q1405 := Oom.fuse_both _ _ _ _ _ _ q1404 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1406 := Oom.fuse_neg _ _ _ _ _ _ q1405 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1402
   have q1407 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 1))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1381) q1406
   have q1408 := Oom.fuse_left _ _ _ _ _ _ q49 (Oom.L (Nat.card (Fin 16))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1409 := Oom.fuse_cancel _ _ _ _ _ _ q1408 (Oom.L (peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1410 := Oom.fuse_both _ _ _ _ _ _ q1409 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q1411 := Oom.fuse_pos _ _ _ _ _ _ q1410 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1033 (Oom.FM.Forward.toHolds _ _ q1407)
   have q1412 := Oom.fuse_left _ _ _ _ _ _ q1176 (Oom.L (peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1413 := Oom.fuse_cancel _ _ _ _ _ _ q1412 (Oom.L (Nat.card (Fin (OfNat.ofNat (nat_lit 16))) * peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)))
     (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1414 := Oom.fuse_both _ _ _ _ _ _ q1413 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q1415 := Oom.fuse_neg _ _ _ _ _ _ q1414 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1411
   have q1416 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 5)
   have q1417 := Oom.fuse_cancel _ _ _ _ _ _ q1416 (Oom.L (Nat.card (Fin (OfNat.ofNat (nat_lit 16))) * peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)))
     (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1418 := Oom.fuse_both _ _ _ _ _ _ q1417 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 4))
   have q1419 := Oom.fuse_neg _ _ _ _ _ _ q1418 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q1420 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1379 q1415 q1419)
   have q1421 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (Nat.card (Fin (OfNat.ofNat (nat_lit 16))) * peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)))
     (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1422 := Oom.fuse_both _ _ _ _ _ _ q1421 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1423 := Oom.fuse_pos _ _ _ _ _ _ q1422 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1420
   have q1424 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (Nat.card (Fin (OfNat.ofNat (nat_lit 16))) * peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1))) (Int.ofNat 1)
     (Int.ofNat 1) rfl
   have q1425 := Oom.fuse_cancel _ _ _ _ _ _ q1424 (@Oom.L (@Finset.sum (Fin 16) ℕ _ (@Finset.univ (Fin 16) (Fintype.ofFinite (Fin 16))) (fun i => 0 + 0 + 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1426 := Oom.fuse_both _ _ _ _ _ _ q1425 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q1427 := Oom.fuse_neg _ _ _ _ _ _ q1426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1423
   have q1428 := @Oom.sum_bound (Fin 16) (Fintype.ofFinite (Fin 16)) (fun i => 0 + 0 + 1)
   have q1429 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin 16) ℕ _ (@Finset.univ (Fin 16) (Fintype.ofFinite (Fin 16))) (fun i => 0 + 0 + 1))) (Oom.dot
     (Int.ofNat (nat_lit 1)) (Oom.L (Nat.card (Fin (OfNat.ofNat (nat_lit 16))) * peak fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1))) Oom.dotZ)))) _
     (Oom.Laws.L_leRow _ _ q1428) q1427
   have q1430 := Oom.fuse_cancel _ _ _ _ _ _ q49 (@Oom.L (@Finset.sum (Fin 16) ℕ _ (@Finset.univ (Fin 16) (Fintype.ofFinite (Fin 16))) (fun i => 0 + 0 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1431 := Oom.fuse_both _ _ _ _ _ _ q1430 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1432 := Oom.fuse_pos _ _ _ _ _ _ q1431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1429)
   have q1433 := Oom.fuse_left _ _ _ _ _ _ q117 (@Oom.L (@Finset.sum (Fin 16) ℕ _ (@Finset.univ (Fin 16) (Fintype.ofFinite (Fin 16))) (fun i => 0 + 0 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1434 := Oom.fuse_cancel _ _ _ _ _ _ q1433 (Oom.L (tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ
     (Int.ofNat 0))
   have q1435 := Oom.fuse_both _ _ _ _ _ _ q1434 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q1436 := Oom.fuse_neg _ _ _ _ _ _ q1435 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1432
   have q1437 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 1))) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin 16) ℕ _ (@Finset.univ (Fin 16) (Fintype.ofFinite (Fin 16))) (fun i => 0 + 0 + 1))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1436
   have q1438 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1439 := Oom.fuse_both _ _ _ _ _ _ q1438 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1440 := Oom.fuse_pos _ _ _ _ _ _ q1439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1437)
   have q1441 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1442 := Oom.fuse_cancel _ _ _ _ _ _ q1441 (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))))
     (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1443 := Oom.fuse_both _ _ _ _ _ _ q1442 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q1444 := Oom.fuse_neg _ _ _ _ _ _ q1443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1440
   have q1445 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 1)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16))))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 1))) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 1)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16))))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (Nat.card (Fin (OfNat.ofNat (nat_lit 16))))) Oom.dotZ)))) _ (And.left
     (Oom.Laws.L_add_up _ _ _ q1375)) q1444 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q1176 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 3))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1033)
   have q1446 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))))
     (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1447 := Oom.fuse_both _ _ _ _ _ _ q1446 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1448 := Oom.fuse_pos _ _ _ _ _ _ q1447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1445)
   have q1449 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))))
     (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1450 := Oom.fuse_cancel _ _ _ _ _ _ q1449 (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin
     (OfNat.ofNat (nat_lit 16)))))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1451 := Oom.fuse_both _ _ _ _ _ _ q1450 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q1452 := Oom.fuse_neg _ _ _ _ _ _ q1451 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1448
   have q1453 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16))))) Oom.dotZ)))) _ _ q1374 q1452 (@Oom.FM.Forward.constImp _ _ q497)
   have q1454 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1455 := Oom.fuse_both _ _ _ _ _ _ q1454 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1456 := Oom.fuse_pos _ _ _ _ _ _ q1455 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1453)
   have q1457 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1458 := Oom.fuse_cancel _ _ _ _ _ _ q1457 (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin
     (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1459 := Oom.fuse_both _ _ _ _ _ _ q1458 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q1460 := Oom.fuse_neg _ _ _ _ _ _ q1459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1456
   have q1461 := Oom.fuse_cancel _ _ _ _ _ _ q1169 (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin
     (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1462 := Oom.fuse_both _ _ _ _ _ _ q1461 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q1463 := Oom.fuse_cancel _ _ _ _ _ _ q1353 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1464 := Oom.fuse_both _ _ _ _ _ _ q1463 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1465 := Oom.fuse_pos _ _ _ _ _ _ q1464 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ q741)
   have q1466 := Oom.fuse_neg _ _ _ _ _ _ q1462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1465
   have q1467 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 1)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin
     (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))))) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 1)) Oom.dotU (Oom.dot
     (Int.negSucc (nat_lit 0)) (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 1))) Oom.dotZ)))) _ (And.left (Oom.Laws.L_add_up _ _ _ q1372)) q1460 q1466
   have q1468 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1469 := Oom.fuse_both _ _ _ _ _ _ q1468 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1470 := Oom.fuse_pos _ _ _ _ _ _ q1469 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1467)
   have q1471 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1472 := Oom.fuse_cancel _ _ _ _ _ _ q1471 (Oom.L (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1473 := Oom.fuse_both _ _ _ _ _ _ q1472 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
   have q1474 := Oom.fuse_neg _ _ _ _ _ _ q1473 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1470
   have q1475 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat
     (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat
     (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat
     (nat_lit 1))) Oom.dotZ)))) _ _ q1371 q1474 (@Oom.FM.Forward.constImp _ _ q497)
   have q1476 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1477 := Oom.fuse_both _ _ _ _ _ _ q1476 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1478 := Oom.fuse_pos _ _ _ _ _ _ q1477 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1475)
   have q1479 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1480 := Oom.fuse_cancel _ _ _ _ _ _ q1479 (Oom.L (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1481 := Oom.fuse_both _ _ _ _ _ _ q1480 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
   have q1482 := Oom.fuse_neg _ _ _ _ _ _ q1481 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1478
   have q1483 := Oom.fuse_cancel _ _ _ _ _ _ q1169 (Oom.L (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1484 := Oom.fuse_both _ _ _ _ _ _ q1483 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
   have q1485 := Oom.fuse_cancel _ _ _ _ _ _ q1110 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1486 := Oom.fuse_both _ _ _ _ _ _ q1485 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1487 := Oom.fuse_pos _ _ _ _ _ _ q1486 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ q741)
   have q1488 := Oom.fuse_neg _ _ _ _ _ _ q1484 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1487
   have q1489 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 1)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat
     (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
     (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat
     (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)))) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 1)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin
     (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))) (Oom.dot (Int.ofNat
     (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 1))) Oom.dotZ)))) _ (And.left (Oom.Laws.L_add_up _ _ _ q1369)) q1482 q1488
   have q1490 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1491 := Oom.fuse_both _ _ _ _ _ _ q1490 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1492 := Oom.fuse_pos _ _ _ _ _ _ q1491 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1489)
   have q1493 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1494 := Oom.fuse_cancel _ _ _ _ _ _ q1493 q1362 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1495 := Oom.fuse_both _ _ _ _ _ _ q1494 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q1496 := Oom.fuse_neg _ _ _ _ _ _ q1495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1492
   have q1497 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1362 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + ((tally
     fun (i : Fin (OfNat.ofNat (nat_lit 16))) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (OfNat.ofNat (nat_lit 16)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat
     (nat_lit 1))) Oom.dotZ)))) _ q1368 q1496
   have q1498 := Oom.fuse_cancel _ _ _ _ _ _ q1101 q1362 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1499 := Oom.fuse_both _ _ _ _ _ _ q1498 Oom.dotU (Int.negSucc 10) (Int.ofNat 7) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q1500 := Oom.fuse_pos _ _ _ _ _ _ q1499 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1106 (Oom.FM.Forward.toHolds _ _ q1497)
   have q1501 := Oom.fuse_left _ _ _ _ _ _ q1097 q1362 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1502 := Oom.fuse_cancel _ _ _ _ _ _ q1501 q502 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1503 := Oom.fuse_both _ _ _ _ _ _ q1502 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
   have q1504 := Oom.fuse_neg _ _ _ _ _ _ q1503 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1500
   have q1505 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 11)
   have q1506 := Oom.fuse_cancel _ _ _ _ _ _ q1505 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1507 := Oom.fuse_both _ _ _ _ _ _ q1506 Oom.dotU (Int.negSucc 11) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1508 := Oom.fuse_pos _ _ _ _ _ _ q1507 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
   have q1509 := Oom.fuse_cancel _ _ _ _ _ _ q1010 q502 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1510 := Oom.fuse_both _ _ _ _ _ _ q1509 Oom.dotU (Int.negSucc 0) (Int.ofNat 11) (Int.negSucc 11) rfl
   have q1511 := Oom.fuse_neg _ _ _ _ _ _ q1510 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1508
   have q1512 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1365 q1504 q1511)
   have q1513 := Oom.fuse_cancel _ _ _ _ _ _ q50 q502 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1514 := Oom.fuse_both _ _ _ _ _ _ q1513 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) rfl
   have q1515 := Oom.fuse_pos _ _ _ _ _ _ q1514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1512
   have q1516 := Oom.fuse_left _ _ _ _ _ _ q1010 q502 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1517 := Oom.fuse_cancel _ _ _ _ _ _ q1516 q517 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1518 := Oom.fuse_both _ _ _ _ _ _ q1517 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
   have q1519 := Oom.fuse_neg _ _ _ _ _ _ q1518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1515
   have q1520 := Oom.FM.Forward.lift1 (Oom.Miss false q518) _ (Oom.Laws.L_leRow _ _ q724) q1519
   have q1521 := Oom.fuse_cancel _ _ _ _ _ _ q50 q517 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1522 := Oom.fuse_both _ _ _ _ _ _ q1521 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) rfl
   have q1523 := Oom.fuse_pos _ _ _ _ _ _ q1522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1520)
   have q1524 := Oom.fuse_left _ _ _ _ _ _ q1010 q517 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1525 := Oom.fuse_cancel _ _ _ _ _ _ q1524 q535 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1526 := Oom.fuse_both _ _ _ _ _ _ q1525 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
   have q1527 := Oom.fuse_neg _ _ _ _ _ _ q1526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1523
   have q1528 := Oom.FM.Forward.lift1 (Oom.Miss false q536) _ (@Oom.Laws.L_leRow q17 _ (@Oom.eq_le q17 _ rfl)) q1527
   have q1529 := Oom.fuse_cancel _ _ _ _ _ _ q50 q535 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1530 := Oom.fuse_both _ _ _ _ _ _ q1529 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) rfl
   have q1531 := Oom.fuse_pos _ _ _ _ _ _ q1530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1528)
   have q1532 := Oom.fuse_left _ _ _ _ _ _ q1010 q535 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1533 := Oom.fuse_cancel _ _ _ _ _ _ q1532 q553 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1534 := Oom.fuse_both _ _ _ _ _ _ q1533 Oom.dotU (Int.ofNat 1) (Int.ofNat 12) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
   have q1535 := Oom.fuse_neg _ _ _ _ _ _ q1534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1531
   have q1536 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU q554)) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q553 q538))) _ q1352 q1360 q1535
   have q1537 := Oom.fuse_cancel _ _ _ _ _ _ q50 q553 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1538 := Oom.fuse_both _ _ _ _ _ _ q1537 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) rfl
   have q1539 := Oom.fuse_pos _ _ _ _ _ _ q1538 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1536)
   have q1540 := Oom.fuse_left _ _ _ _ _ _ q1010 q553 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1541 := Oom.fuse_cancel _ _ _ _ _ _ q1540 q570 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1542 := Oom.fuse_both _ _ _ _ _ _ q1541 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
   have q1543 := Oom.fuse_neg _ _ _ _ _ _ q1542 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1539
   have q1544 := Oom.FM.Forward.lift1 (Oom.Miss false q571) _ q587 q1543
   let q1546 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q589 q896)
   have q1557 := Oom.fuse_left _ _ _ _ _ _ q1308 q570 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1558 := Oom.fuse_cancel _ _ _ _ _ _ q1557 q589 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1559 := Oom.fuse_both _ _ _ _ _ _ q1558 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1563 := fun (q1545 : Oom.Miss true q1321 → Oom.Miss true q1546 → Oom.Miss true q897 → Oom.Miss true q984 → Oom.Miss true q1050 → Oom.Miss true q1051 → False) (q1547 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q589 q573)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q589 Oom.dotZ)) → False) (q1548 : Oom.Miss true q1321) (q1549 : Oom.Miss true q897) (q1550 : Oom.Miss true q984)
     (q1551 : Oom.Miss true q1050) (q1552 : Oom.Miss true q1051) (q1553 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q570 q986))) => have q1555 := (fun (q1554 : Oom.Miss true q1546) =>
     q1545 q1548 q1554 q1549 q1550 q1551 q1552 :); have q1562 := (fun (q1556 : Oom.Holds true q1546) => have q1560 := (Oom.fuse_pos _ _ _ _ _ _ q1559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1553 q1556 :);
     (q1547 q1560 (@Oom.fuse_pos _ _ _ _ q1546 q897 (@Oom.fuse_both _ _ _ _ _ q896 (@Oom.fuse_cancel _ _ _ _ q896 q896 q1307 q589 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q1549 q1556) :) :); (Oom.pivot _ _ q1555 q1562 :)
   let q1566 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q607 q896)
   have q1575 := Oom.fuse_right _ _ _ _ _ _ q1065 q589 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1576 := Oom.fuse_cancel _ _ _ _ _ _ q1575 q607 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1577 := Oom.fuse_both _ _ _ _ _ _ q1576 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1581 := fun (q1564 : Oom.Miss false q608 → False) (q1565 : Oom.Miss true q1321 → Oom.Miss true q1566 → Oom.Miss true q897 → Oom.Miss true q984 → Oom.Miss true q1050 → Oom.Miss true q1051 → False) (q1567 : Oom.Miss true q1321)
     (q1568 : Oom.Miss true q1546) (q1569 : Oom.Miss true q897) (q1570 : Oom.Miss true q984) (q1571 : Oom.Miss true q1050) (q1572 : Oom.Miss true q1051) => have q1579 := (fun (q1574 : Oom.Holds false q608) =>
     have q1578 := (Oom.fuse_pos _ _ _ _ _ _ q1577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1568 q1574 :); (q1565 q1567 q1578 q1569 q1570 q1571 q1572 :) :);
     (Oom.pivot _ _ (fun (q1573 : Oom.Miss false q608) => q1564 q1573) q1579 :)
   let q1583 := Oom.L q21
   let q1584 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1583 (Oom.dot (Int.ofNat 1) (Oom.L 4) q983))
   have q1595 := Oom.fuse_right _ _ _ _ _ _ q785 q893 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1596 := Oom.fuse_right _ _ _ _ _ _ q1595 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1597 := Oom.fuse_right _ _ _ _ _ _ q1596 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1598 := Oom.fuse_cancel _ _ _ _ _ _ q1597 q1583 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1599 := Oom.fuse_both _ _ _ _ _ _ q1598 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
   have q1601 := Oom.fuse_right _ _ _ _ _ _ q1308 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1602 := Oom.fuse_right _ _ _ _ _ _ q1601 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1603 := Oom.fuse_cancel _ _ _ _ _ _ q1602 q1583 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1604 := Oom.fuse_both _ _ _ _ _ _ q1603 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1607 := fun (q1582 : Oom.Miss true q1321 → Oom.Miss true q1566 → Oom.Miss true q897 → Oom.Miss true q1584 → Oom.Miss true q984 → False) (q1585 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1583 (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1583 q103)) → False) (q1586 : Oom.Miss true q1321) (q1587 : Oom.Miss true q1566) (q1588 : Oom.Miss true q897)
     (q1589 : Oom.Miss true q984) (q1590 : Oom.Miss true q1050) (q1591 : Oom.Miss true q1051) => have q1593 := (fun (q1592 : Oom.Miss true q1584) => q1582 q1586 q1587 q1588 q1592 q1589 :); have q1606 := (fun
     (q1594 : Oom.Holds true q1584) => have q1600 := (Oom.fuse_pos _ _ _ _ _ _ q1599 rfl rfl rfl false _ q1590 q1594 :); have q1605 := (Oom.fuse_pos _ _ _ _ _ _ q1604 rfl rfl rfl false _ q1591 q1594 :); (q1585 q1600 q1605 :) :);
     (Oom.pivot _ _ q1593 q1606 :)
   let q1609 := Oom.L q22
   let q1610 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1609 q983)
   have q1620 := Oom.fuse_right _ _ _ _ _ _ q1307 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1621 := Oom.fuse_left _ _ _ _ _ _ q1620 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1622 := Oom.fuse_left _ _ _ _ _ _ q1621 q1583 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1623 := Oom.fuse_cancel _ _ _ _ _ _ q1622 q1609 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1624 := Oom.fuse_both _ _ _ _ _ _ q1623 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1628 := fun (q1608 : Oom.Miss true q1321 → Oom.Miss true q1566 → Oom.Miss true q1610 → Oom.Miss true q897 → False) (q1611 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1609 (Oom.dot (Int.ofNat 1) q1583
     (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1609 Oom.dotZ)) → False) (q1612 : Oom.Miss true q1321) (q1613 : Oom.Miss true q1566)
     (q1614 : Oom.Miss true q897) (q1615 : Oom.Miss true q1584) (q1616 : Oom.Miss true q984) => have q1618 := (fun (q1617 : Oom.Miss true q1610) => q1608 q1612 q1613 q1617 q1614 :); have q1627 := (fun (q1619 : Oom.Holds true q1610) =>
     have q1625 := (Oom.fuse_pos _ _ _ _ _ _ q1624 rfl rfl rfl false _ q1615 q1619 :); (q1611 q1625 (@Oom.fuse_pos _ _ _ _ q1610 q984 (@Oom.fuse_both _ _ _ _ _ q983 (@Oom.fuse_cancel _ _ _ _ q983 q983 q1620 q1609 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1616 q1619) :) :); (Oom.pivot _ _ q1618 q1627 :)
   let q1630 := Oom.L q638
   let q1631 := Oom.dot (Int.ofNat 1) q1609 Oom.dotZ
   let q1632 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1630 q1631)
   have q1641 := Oom.fuse_left _ _ _ _ _ _ q1065 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1642 := Oom.fuse_right _ _ _ _ _ _ q1641 q1609 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1643 := Oom.fuse_cancel _ _ _ _ _ _ q1642 q1630 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1644 := Oom.fuse_both _ _ _ _ _ _ q1643 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1647 := fun (q1629 : Oom.Miss false q1632 → False) (q1633 : Oom.Miss true q1321 → Oom.Miss true q1566 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1630 q983)) → Oom.Miss true q897 → False)
     (q1634 : Oom.Miss true q1321) (q1635 : Oom.Miss true q1566) (q1636 : Oom.Miss true q1610) (q1637 : Oom.Miss true q897) => have q1639 := (fun (q1638 : Oom.Miss false q1632) => q1629 q1638 :); have q1646 := (fun
     (q1640 : Oom.Holds false q1632) => have q1645 := (Oom.fuse_pos _ _ _ _ _ _ q1644 rfl rfl rfl true _ q1636 q1640 :); (q1633 q1634 q1635 q1645 q1637 :) :); (Oom.pivot _ _ q1639 q1646 :)
   have q1649 := peak_le (fun (q1648 : I × Fin 16) => Nat.le_refl q23)
   have q1650 := Oom.fuse_right _ _ _ _ _ _ q117 q1609 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1651 := Oom.L q23
   have q1652 := Oom.fuse_left _ _ _ _ _ _ q1650 q1651 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1653 := Oom.fuse_cancel _ _ _ _ _ _ q1652 q1630 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1654 := Oom.fuse_both _ _ _ _ _ _ q1653 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1655 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q23))
   have q1656 := @Eq.refl ℕ (@Finset.sum (Fin q5) ℕ _ (@Finset.univ (Fin q5) (Fintype.ofFinite (Fin q5))) (fun i => 0))
   have q1657 := Oom.eq_le (tally fun (i : Fin q5) => OfNat.ofNat (nat_lit 0)) _ q1656
   let q1658 := q20 * peak fun (i : Fin q5) => OfNat.ofNat (nat_lit 0)
   have q1659 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1658))
   have q1661 := Oom.Laws.L_leRow _ _ (peak_le (fun (q1660 : Fin q5) => Nat.le_refl 0))
   let q1662 := Oom.L (peak fun (i : Fin q5) => OfNat.ofNat (nat_lit 0))
   have q1663 := Oom.fuse_cancel _ _ _ _ _ _ q186 q1662 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1664 := Oom.fuse_both _ _ _ _ _ _ q1663 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1665 := Oom.fuse_neg _ _ _ _ _ _ q1664 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q192
   have q1666 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1662 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ q1661 q1665
   have q1667 := Oom.fuse_cancel _ _ _ _ _ _ q49 q1662 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1668 := Oom.fuse_both _ _ _ _ _ _ q1667 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1669 := Oom.fuse_pos _ _ _ _ _ _ q1668 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1666)
   let q1670 := Oom.L q1658
   let q1671 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1670 Oom.dotZ)
   have q1672 := Oom.FM.Forward.constImp (Oom.Miss false q1671) _ q1669
   have q1673 := Oom.FM.Forward.lift2 (Oom.Miss false q1671) _ _ (And.right q1659) (@Oom.FM.Forward.trivialImp _) q1672
   have q1674 := Oom.fuse_cancel _ _ _ _ _ _ q49 q1670 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1675 := Oom.fuse_both _ _ _ _ _ _ q1674 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1676 := Oom.fuse_pos _ _ _ _ _ _ q1675 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1673)
   have q1677 := Oom.fuse_left _ _ _ _ _ _ q117 q1670 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1678 := @Oom.L (@Finset.sum (Fin q5) ℕ _ (@Finset.univ (Fin q5) (Fintype.ofFinite (Fin q5))) (fun i => 0))
   have q1679 := Oom.fuse_cancel _ _ _ _ _ _ q1677 q1678 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1680 := Oom.fuse_both _ _ _ _ _ _ q1679 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1681 := Oom.fuse_neg _ _ _ _ _ _ q1680 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1676
   have q1682 := @Oom.sum_bound (Fin q5) (Fintype.ofFinite (Fin q5)) (fun i => 0)
   have q1683 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1678 (Oom.dot (Int.ofNat 1) q1670 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1682) q1681
   have q1684 := Oom.fuse_cancel _ _ _ _ _ _ q49 q1678 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1685 := Oom.fuse_both _ _ _ _ _ _ q1684 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1686 := Oom.fuse_pos _ _ _ _ _ _ q1685 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1683)
   have q1687 := Oom.fuse_left _ _ _ _ _ _ q117 q1678 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1688 := Oom.L (tally fun (i : Fin q5) => OfNat.ofNat (nat_lit 0))
   have q1689 := Oom.fuse_cancel _ _ _ _ _ _ q1687 q1688 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1690 := Oom.fuse_both _ _ _ _ _ _ q1689 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1691 := Oom.fuse_neg _ _ _ _ _ _ q1690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1686
   have q1692 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1688 (Oom.dot (Int.ofNat 1) q1678 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1657) q1691
   have q1693 := Oom.fuse_cancel _ _ _ _ _ _ q49 q1688 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1694 := Oom.fuse_both _ _ _ _ _ _ q1693 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1695 := Oom.fuse_pos _ _ _ _ _ _ q1694 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1692)
   let q1696 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1651 q1631)
   have q1697 := Oom.FM.Forward.constImp (Oom.Miss false q1696) _ q1695
   have q1698 := Oom.FM.Forward.lift2 (Oom.Miss false q1696) _ _ (And.right q1655) (@Oom.FM.Forward.trivialImp _) q1697
   have q1699 := Oom.fuse_cancel _ _ _ _ _ _ q49 q1609 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1700 := Oom.fuse_cancel _ _ _ _ _ _ q1699 q1651 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1701 := Oom.fuse_both _ _ _ _ _ _ q1700 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1702 := Oom.fuse_pos _ _ _ _ _ _ q1701 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1698)
   have q1703 := Oom.fuse_neg _ _ _ _ _ _ q1654 rfl rfl rfl false false q1702
   have q1704 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1630 (Oom.dot (Int.ofNat 1) q1651 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1649) q1703
   let q1706 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q639 q896)
   have q1715 := Oom.fuse_left _ _ _ _ _ _ q1307 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1716 := Oom.fuse_left _ _ _ _ _ _ q1715 q1630 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1717 := Oom.fuse_cancel _ _ _ _ _ _ q1716 q639 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1718 := Oom.fuse_both _ _ _ _ _ _ q1717 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1720 := Oom.fuse_cancel _ _ _ _ _ _ q1307 q639 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1721 := Oom.fuse_both _ _ _ _ _ _ q1720 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q1724 := fun (q1705 : Oom.Miss true q1321 → Oom.Miss true q1566 → Oom.Miss true q1706 → False) (q1707 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q639 (Oom.dot
     (Int.ofNat 1) q1630 q148))) → Oom.Miss false q640 → False) (q1708 : Oom.Miss true q1321) (q1709 : Oom.Miss true q1566) (q1710 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1630 q983)))
     (q1711 : Oom.Miss true q897) => have q1713 := (fun (q1712 : Oom.Miss true q1706) => q1705 q1708 q1709 q1712 :); have q1723 := (fun (q1714 : Oom.Holds true q1706) =>
     have q1719 := (Oom.fuse_pos _ _ _ _ _ _ q1718 rfl rfl rfl false _ q1710 q1714 :); have q1722 := (Oom.fuse_pos _ _ _ _ _ _ q1721 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1711 q1714 :);
     (q1707 q1719 q1722 :) :); (Oom.pivot _ _ q1713 q1723 :)
   have q1732 := Oom.fuse_right _ _ _ _ _ _ q1065 q639 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1733 := Oom.fuse_cancel _ _ _ _ _ _ q1732 q654 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1734 := Oom.fuse_both _ _ _ _ _ _ q1733 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1738 := fun (q1725 : Oom.Miss false q655 → False) (q1726 : Oom.Miss true q1321 → Oom.Miss true q1566 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q654 q896)) → False) (q1727 : Oom.Miss true q1321)
     (q1728 : Oom.Miss true q1566) (q1729 : Oom.Miss true q1706) => have q1736 := (fun (q1731 : Oom.Holds false q655) => have q1735 := (Oom.fuse_pos _ _ _ _ _ _ q1734 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1729 q1731 :); (q1726 q1727 q1728 q1735 :) :); (Oom.pivot _ _ (fun (q1730 : Oom.Miss false q655) => q1725 q1730) q1736 :)
   let q1740 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q683 q896)
   have q1748 := Oom.fuse_left _ _ _ _ _ _ q1307 q607 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1749 := Oom.fuse_cancel _ _ _ _ _ _ q1748 q683 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1750 := Oom.fuse_both _ _ _ _ _ _ q1749 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1752 := Oom.fuse_left _ _ _ _ _ _ q1307 q654 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1753 := Oom.fuse_cancel _ _ _ _ _ _ q1752 q683 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1754 := Oom.fuse_both _ _ _ _ _ _ q1753 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1757 := fun (q1739 : Oom.Miss true q1321 → Oom.Miss true q1740 → False) (q1741 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q683 q610)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q683 (Oom.dot (Int.ofNat 1) q654 Oom.dotZ))) → False) (q1742 : Oom.Miss true q1321) (q1743 : Oom.Miss true q1566) (q1744 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q654 q896))) =>
     have q1746 := (fun (q1745 : Oom.Miss true q1740) => q1739 q1742 q1745 :); have q1756 := (fun (q1747 : Oom.Holds true q1740) => have q1751 := (Oom.fuse_pos _ _ _ _ _ _ q1750 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1743 q1747 :); have q1755 := (Oom.fuse_pos _ _ _ _ _ _ q1754 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1744 q1747 :); (q1741 q1751 q1755 :) :); (Oom.pivot _ _ q1746 q1756 :)
   let q1759 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q700 q896)
   have q1765 := Oom.fuse_left _ _ _ _ _ _ q1307 q467 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1766 := Oom.fuse_cancel _ _ _ _ _ _ q1765 q700 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1767 := Oom.fuse_both _ _ _ _ _ _ q1766 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1769 := Oom.fuse_left _ _ _ _ _ _ q1307 q683 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1770 := Oom.fuse_cancel _ _ _ _ _ _ q1769 q700 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1771 := Oom.fuse_both _ _ _ _ _ _ q1770 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1775 := fun (q1758 : Oom.Miss true q1759 → False) (q1760 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q700 q470)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q700 (Oom.dot
     (Int.ofNat 1) q683 Oom.dotZ))) → False) (q1761 : Oom.Miss true q1321) (q1762 : Oom.Miss true q1740) => have q1773 := (fun (q1764 : Oom.Holds true q1759) => have q1768 := (Oom.fuse_pos _ _ _ _ _ _ q1767 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1761 q1764 :); have q1772 := (Oom.fuse_pos _ _ _ _ _ _ q1771 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1762 q1764 :); (q1760 q1768 q1772 :) :);
     (Oom.pivot _ _ (fun (q1763 : Oom.Miss true q1759) => q1758 q1763) q1773 :)
   have q1779 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q26))
   have q1780 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q25))
   have q1785 := fun (q1782 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q639 (Oom.dot (Int.ofNat 1) q1630 q148)))) (q1783 : Oom.Miss false q640) => And.left (@Oom.Laws.L_mulRow_up q7 q638 _ rfl)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q639 _ _ _ (@Oom.Order.step _ _ q145 q1630 _ q148 rfl) rfl) q1782) q1783
   have q1790 := fun (q1787 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1609 (Oom.dot (Int.ofNat 1) q1583 (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ))))) (q1788 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1609 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q22)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1609 _ _ _
     (@Oom.Order.step _ _ _ q1583 _ _ rfl) rfl) q1787) q1788
   have q1792 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q21))
   have q1798 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2 + 1)))
   have q1811 := fun (q1803 : Oom.Miss false q33 → Oom.Miss true (Oom.dot (Int.negSucc 84) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q1804 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → False) (q1805 : Oom.Miss false q33) => have q1807 := (fun (q1806 : Oom.Miss true (Oom.dot (Int.negSucc 84) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q1803 q1805 q1806 :); have q1810 := (fun
     (q1808 : Oom.Holds true (Oom.dot (Int.negSucc 84) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q1804 (@Oom.fuse_pos _ _ _ _ _ _ q751 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q1808) :); (Oom.pivot _ _ q1807 q1810 :)
   let q1814 := Oom.dot (Int.negSucc 0) q66 Oom.dotZ
   let q1815 := Oom.dot (Int.negSucc 0) Oom.dotU q1814
   let q1816 := Oom.dot (Int.negSucc 0) q66 q32
   let q1817 := Oom.dot (Int.negSucc 0) q66 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   have q1823 := Oom.fuse_cancel _ _ _ _ _ _ q36 q66 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1824 := Oom.fuse_both _ _ _ _ _ _ q1823 Oom.dotU (Int.negSucc 0) (Int.negSucc 84) (Int.negSucc 0) rfl
   have q1826 := Oom.fuse_cancel _ _ _ _ _ _ q781 q66 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1827 := Oom.fuse_both _ _ _ _ _ _ q1826 Oom.dotU (Int.negSucc 98) (Int.negSucc 84) (Int.negSucc 183) rfl
   have q1830 := Oom.fuse_cancel _ _ _ _ _ _ q785 q66 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1831 := Oom.fuse_both _ _ _ _ _ _ q1830 Oom.dotU (Int.negSucc 84) (Int.negSucc 84) (Int.negSucc 169) rfl
   have q1835 := fun (q1812 : Oom.Miss false q33 → Oom.Miss true (Oom.dot (Int.negSucc 84) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q756 → False) (q1813 : Oom.Miss false q33 → Oom.Miss false q1815 → Oom.Miss true
     (Oom.dot (Int.negSucc 98) Oom.dotU q1816) → Oom.Miss true (Oom.dot (Int.negSucc 84) Oom.dotU q1817) → False) (q1818 : Oom.Miss false q33) (q1819 : Oom.Miss true (Oom.dot (Int.negSucc 84) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) => have q1821 := (fun (q1820 : Oom.Miss true q756) => q1812 q1818 q1819 q1820 :); have q1828 := (Oom.weaken true false (Int.negSucc 183) (Int.negSucc 0) q32 rfl q1818 :); have q1832 := (Oom.weaken true true
     (Int.negSucc 169) (Int.negSucc 84) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q1819 :); have q1834 := (fun (q1822 : Oom.Holds true q756) => have q1825 := (Oom.fuse_pos _ _ _ _ _ _ q1824 rfl rfl rfl false _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q1822 :); have q1829 := (Oom.fuse_pos _ _ _ _ _ _ q1827 rfl rfl rfl true _ q1828 q1822 :); have q1833 := (Oom.fuse_pos _ _ _ _ _ _ q1831 rfl rfl rfl true _ q1832 q1822 :); (q1813 q1818 q1825 q1829 q1833 :) :);
     (Oom.pivot _ _ q1821 q1834 :)
   have q1845 := Oom.fuse_left _ _ _ _ _ _ q781 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1846 := Oom.fuse_cancel _ _ _ _ _ _ q1845 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1847 := Oom.fuse_both _ _ _ _ _ _ q1846 Oom.dotU (Int.ofNat 1) (Int.negSucc 99) (Int.negSucc 98) rfl
   have q1850 := Oom.fuse_left _ _ _ _ _ _ q49 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1851 := Oom.fuse_cancel _ _ _ _ _ _ q1850 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1852 := Oom.fuse_both _ _ _ _ _ _ q1851 Oom.dotU (Int.ofNat 5) (Int.negSucc 99) (Int.negSucc 94) rfl
   have q1854 := Oom.fuse_left _ _ _ _ _ _ q785 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1855 := Oom.fuse_cancel _ _ _ _ _ _ q1854 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1856 := Oom.fuse_both _ _ _ _ _ _ q1855 Oom.dotU (Int.ofNat 15) (Int.negSucc 99) (Int.negSucc 84) rfl
   have q1858 := Oom.fuse_cancel _ _ _ _ _ _ q749 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1859 := Oom.fuse_both _ _ _ _ _ _ q1858 Oom.dotU (Int.ofNat 15) (Int.negSucc 99) (Int.negSucc 0) rfl
   have q1862 := Oom.fuse_both _ _ _ _ _ _ q782 Oom.dotU (Int.negSucc 0) (Int.negSucc 99) (Int.negSucc 100) rfl
   have q1865 := fun (q1836 : Oom.Miss false (Oom.dot (Int.negSucc 99) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 100)) Oom.dotZ)) → False) (q1837 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 100)) Oom.dotZ)) → Oom.Miss false q33 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q769) → Oom.Miss false q1815 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 100)) q1816)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) q1814)) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) q1817)) → False)
     (q1838 : Oom.Miss false q33) (q1839 : Oom.Miss false q1815) (q1840 : Oom.Miss true (Oom.dot (Int.negSucc 98) Oom.dotU q1816)) (q1841 : Oom.Miss true (Oom.dot (Int.negSucc 84) Oom.dotU q1817)) => have q1843 := (fun
     (q1842 : Oom.Miss false (Oom.dot (Int.negSucc 99) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 100)) Oom.dotZ))) => q1836 q1842 :); have q1849 := (Oom.weaken true false (Int.negSucc 94) (Int.negSucc 0) q1814 rfl q1839 :);
     have q1861 := (Oom.weaken false false (Int.negSucc 100) (Int.negSucc 0) q32 rfl q1838 :); have q1864 := (fun (q1844 : Oom.Holds false (Oom.dot (Int.negSucc 99) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 100)) Oom.dotZ))) =>
     have q1848 := (Oom.fuse_pos _ _ _ _ _ _ q1847 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1840 q1844 :); have q1853 := (Oom.fuse_pos _ _ _ _ _ _ q1852 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1849 q1844 :); have q1857 := (Oom.fuse_pos _ _ _ _ _ _ q1856 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1841 q1844 :); have q1860 := (Oom.fuse_pos _ _ _ _ _ _ q1859
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1844 :); have q1863 := (Oom.fuse_pos _ _ _ _ _ _ q1862 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1861 q1844 :); (q1837 q1860 q1838 q1863 q1839 q1848 q1853 q1857 :) :); (Oom.pivot _ _ q1843 q1864 :)
   have q1879 := Oom.fuse_left _ _ _ _ _ _ q823 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1880 := Oom.fuse_right _ _ _ _ _ _ q1879 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1881 := Oom.fuse_cancel _ _ _ _ _ _ q1880 q805 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1882 := Oom.fuse_both _ _ _ _ _ _ q1881 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1884 := Oom.fuse_left _ _ _ _ _ _ q828 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1885 := Oom.fuse_right _ _ _ _ _ _ q1884 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1886 := Oom.fuse_cancel _ _ _ _ _ _ q1885 q805 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1887 := Oom.fuse_both _ _ _ _ _ _ q1886 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1889 := Oom.fuse_left _ _ _ _ _ _ q833 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1890 := Oom.fuse_right _ _ _ _ _ _ q1889 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1891 := Oom.fuse_cancel _ _ _ _ _ _ q1890 q805 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1892 := Oom.fuse_both _ _ _ _ _ _ q1891 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q1896 := fun (q1866 : Oom.Miss false q806 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) Oom.dotZ)) → Oom.Miss false q33 → False)
     (q1867 : Oom.Miss false q849 → Oom.Miss false q1815 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q805 q1814)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q805 (Oom.dot
     (Int.negSucc 0) q66 q29))) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q805 (Oom.dot (Int.negSucc 0) q66 q810))) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q809) → False) (q1868 : Oom.Miss true
     (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) Oom.dotZ))) (q1869 : Oom.Miss false q33) (q1870 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q769)) (q1871 : Oom.Miss false q1815) (q1872 : Oom.Miss true
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) q1816))) (q1873 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) q1814))) (q1874 : Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) q1817))) => have q1876 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 15) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) Oom.dotZ) rfl q1868 :); have q1877 := (fun
     (q1875 : Oom.Miss false q806) => q1866 q1875 q1876 q1869 :); have q1895 := (fun (q1878 : Oom.Holds false q806) => have q1883 := (Oom.fuse_pos _ _ _ _ _ _ q1882 rfl rfl rfl true _ q1872 q1878 :);
     have q1888 := (Oom.fuse_pos _ _ _ _ _ _ q1887 rfl rfl rfl true _ q1873 q1878 :); have q1893 := (Oom.fuse_pos _ _ _ _ _ _ q1892 rfl rfl rfl true _ q1874 q1878 :); (q1867 (@Oom.fuse_pos _ _ _ q849 q806 _
     (@Oom.fuse_both _ _ _ q808 _ q769 q825 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1870 q1878) q1871 q1883 q1888 q1893 (@Oom.fuse_pos _ _ _ _ q806 _ (@Oom.fuse_both _ _ _ q809 _ _ q830 _ _ _ _
     (@Eq.refl ℤ (Int.ofNat 15))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1868 q1878) :) :); (Oom.pivot _ _ q1877 q1895 :)
   let q1898 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q846 q1814)
   have q1909 := Oom.fuse_right _ _ _ _ _ _ q49 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1910 := Oom.fuse_cancel _ _ _ _ _ _ q1909 q846 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1911 := Oom.fuse_both _ _ _ _ _ _ q1910 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1913 := Oom.fuse_left _ _ _ _ _ _ q1909 q805 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1914 := Oom.fuse_cancel _ _ _ _ _ _ q1913 q846 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1915 := Oom.fuse_both _ _ _ _ _ _ q1914 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1917 := Oom.fuse_right _ _ _ _ _ _ q75 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1918 := Oom.fuse_left _ _ _ _ _ _ q1917 q805 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1919 := Oom.fuse_cancel _ _ _ _ _ _ q1918 q846 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1920 := Oom.fuse_both _ _ _ _ _ _ q1919 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1922 := Oom.fuse_right _ _ _ _ _ _ q870 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1923 := Oom.fuse_left _ _ _ _ _ _ q1922 q805 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1924 := Oom.fuse_cancel _ _ _ _ _ _ q1923 q846 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1925 := Oom.fuse_both _ _ _ _ _ _ q1924 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q1927 := Oom.fuse_cancel _ _ _ _ _ _ q75 q66 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1928 := Oom.fuse_left _ _ _ _ _ _ q1927 q805 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1929 := Oom.fuse_cancel _ _ _ _ _ _ q1928 q846 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1930 := Oom.fuse_both _ _ _ _ _ _ q1929 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q1933 := fun (q1897 : Oom.Miss false q1898 → False) (q1899 : Oom.Miss false q849 → Oom.Miss false q850 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q851) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
     (Int.negSucc 0) q846 q809)) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q846 q811)) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q846 q813)) → False)
     (q1900 : Oom.Miss false q849) (q1901 : Oom.Miss false q1815) (q1902 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q805 q1814))) (q1903 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
     (Int.negSucc 0) q805 (Oom.dot (Int.negSucc 0) q66 q29)))) (q1904 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q805 (Oom.dot (Int.negSucc 0) q66 q810)))) (q1905 : Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU q809)) => have q1907 := (fun (q1906 : Oom.Miss false q1898) => q1897 q1906 :); have q1932 := (fun (q1908 : Oom.Holds false q1898) => have q1912 := (Oom.fuse_pos _ _ _ _ _ _ q1911 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1901 q1908 :); have q1916 := (Oom.fuse_pos _ _ _ _ _ _ q1915 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1902 q1908 :);
     have q1921 := (Oom.fuse_pos _ _ _ _ _ _ q1920 rfl rfl rfl true _ q1903 q1908 :); have q1926 := (Oom.fuse_pos _ _ _ _ _ _ q1925 rfl rfl rfl true _ q1904 q1908 :);
     have q1931 := (Oom.fuse_pos _ _ _ _ _ _ q1930 rfl rfl rfl true _ q1905 q1908 :); (q1899 q1900 q1912 q1916 q1921 q1926 q1931 :) :); (Oom.pivot _ _ q1907 q1932 :)
   have q1934 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q3))
   have q1938 := fun (q1 : Nat.lt q4 q26) => have q715 := (Oom.combine _ _ _ q713 (And.left q714) (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q716 := (Oom.combine _ _ _ q668 q681 (Oom.combine _ _ _ q697 (And.left q698) q715) :);
     have q717 := (Oom.combine _ _ _ q623 q636 (Oom.combine _ _ _ q651 q652 q716) :); have q722 := (Oom.combine _ _ _ q585 q587 (Oom.combine _ _ _ q605 q717 q721) :); have q723 := (Oom.combine _ _ _ q551 (@Oom.Laws.L_leRow q17 _
     (@Oom.eq_le q17 _ rfl)) (Oom.combine _ _ _ q566 (And.left q567) q722) :); have q725 := (Oom.combine _ _ _ q533 (Oom.Laws.L_leRow _ _ q724) q723 :); have q726 := (Oom.combine _ _ _ q483 q499 (Oom.combine _ _ _ q514 q515 q725) :);
     have q731 := (Oom.combine _ _ _ q445 q447 (Oom.combine _ _ _ q465 q726 q730) :); have q732 := (Oom.combine _ _ _ q408 (@Oom.Laws.L_leRow q12 _ (@Oom.eq_le q12 _ rfl)) (Oom.combine _ _ _ q426 (And.left q427) q731) :);
     have q734 := (Oom.combine _ _ _ q391 (Oom.Laws.L_leRow _ _ q733) q732 :); have q735 := (Oom.combine _ _ _ q355 (And.left q356) (Oom.combine _ _ _ q372 (And.left q374) q734) :); have q736 := (Oom.combine _ _ _ q252 (And.left q253)
     (Oom.combine _ _ _ q266 q337 q735) :); have q737 := (Oom.combine _ _ _ q179 q219 (Oom.combine _ _ _ q233 (And.right q234) q736) :); have q738 := (Oom.combine _ _ _ q142 (And.left (And.right q143)) (Oom.combine _ _ _ q161 q162 q737) :);
     have q739 := (Oom.combine _ _ _ q97 (And.right q98) (Oom.combine _ _ _ q115 q129 q738) :); have q740 := (Oom.combine _ _ _ q80 q739 (Oom.Laws.L_leRow _ _ (Oom.C.self (Nat.card I))) :); have q1778 := (fun
     (q1776 : Oom.Miss true q1759) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q893 q700 _ q896 rfl) q1776) :); have q1781 := (Oom.combine _ _ _ q1757
     (Oom.combine _ _ _ q1775 q1778 q1779) q1780 :); have q1786 := (Oom.combine _ _ _ q1724 (Oom.combine _ _ _ q1738 q681 q1781) q1785 :); have q1791 := (Oom.combine _ _ _ q1628 (Oom.combine _ _ _ q1647 q1704 q1786) q1790 :);
     have q1793 := (Oom.combine _ _ _ q1581 q636 (Oom.combine _ _ _ q1607 q1791 q1792) :); have q1794 := (Oom.combine _ _ _ q1351 q1544 (Oom.combine _ _ _ q1563 q1793 q721) :); have q1795 := (Oom.combine _ _ _ q1318
     (Oom.combine _ _ _ q1336 q499 q1794) q730 :); have q1796 := (Oom.combine _ _ _ q1072 q1073 (Oom.combine _ _ _ q1090 q1294 q1795) :); have q1797 := (Oom.combine _ _ _ q979 q129 (Oom.combine _ _ _ q1009 q1047 q1796) :);
     have q1799 := (Oom.combine _ _ _ q931 q936 (Oom.combine _ _ _ q961 q1797 q1798) :); have q1800 := (Oom.combine _ _ _ q844 (@Oom.Laws.L_mulRow_lo _ _ _ rfl) (Oom.combine _ _ _ q882 q891 q1799) :); have q1801 := (Oom.combine _ _ _ q766
     (Oom.combine _ _ _ q794 q803 q1800) (Oom.Laws.L_leRow _ _ (Oom.C.self (Nat.card I))) :); have q1802 := (Oom.combine _ _ _ q55 (Oom.combine _ _ _ q64 q740 q741) (Oom.combine _ _ _ q754 q1801 q741) :);
     have q1935 := (Oom.combine _ _ _ q1896 (@Oom.Laws.L_mulRow_lo _ _ _ rfl) (Oom.combine _ _ _ q1933 q1934 q1799) :); have q1936 := (Oom.combine _ _ _ q1835 (Oom.combine _ _ _ q794 q803 q1800) (Oom.combine _ _ _ q1865 q803 q1935) :);
     (Oom.combine _ _ _ q42 q1802 (Oom.combine _ _ _ q1811 q1936 q741) :)
   exact Nat.le_of_not_gt q1938)

lemma step (a) (k : Fin (rounds I)) : states f a k.succ = nextMask f (states f a k.castSucc) := by
  rw [states, run_succ]

lemma anti (a) : Antitone (states f a) := by
  apply Fin.antitone_iff_succ_le.mpr; intro k
  rw [step]
  exact fun _ h => h.1

/-- Final mask is empty. -/
lemma finish [Finite I] [Finite J] (hf : Fan f) {a} (ha : pop a ≤ sparse I) :
    ∀ i, ¬ states f a (Fin.last _) i := by
  have g (k) : 2 ^ k.val * pop (states f a k) ≤ pop a := by
    induction k using Fin.induction with
    | zero => simp [states, run_zero]
    | succ k ih =>
      rw [step, Fin.val_succ, pow_succ, mul_assoc]
      apply le_trans _ ih
      exact Nat.mul_le_mul_left _ (drop f hf ((pop_mono (anti f a (Fin.zero_le _))).trans ha))
  rw [← pop_zero]
  by_contra h
  have h1 := g (Fin.last _)
  rw [Fin.val_last] at h1
  have h2 : 2 ^ rounds I ≤ Nat.card I := by
    exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)).trans (h1.trans (pop_le _))
  exact (not_lt_of_ge h2) (by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := 2 ^ rounds I
                               have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                               have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q13 := fun (q3 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ)) → False) (q4 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                 (Oom.V 1) Oom.dotZ)) → False) => have q6 := (fun (q5 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))) => q3 q5 :); have q12 := (fun (q7 : Oom.Holds false
                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))) => have q11 := (Oom.fuse_pos _ _ _ _ _ _ q10 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q7 :); (q4 q11 :) :);
                                 (Oom.pivot _ _ q6 q12 :)
                               let q15 := Oom.V (Nat.clog 2 (Nat.card I) + 1)
                               let q16 := Oom.V (Nat.clog 2 (Nat.card I))
                               let q17 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q15 (Oom.dot (Int.negSucc 0) (Oom.V 1) (Oom.dot (Int.negSucc 0) q16 Oom.dotZ)))
                               let q19 := Oom.dot (Int.ofNat 1) q16 Oom.dotZ
                               have q23 := Oom.fuse_cancel _ _ _ _ _ _ q8 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q24 := Oom.fuse_right _ _ _ _ _ _ q23 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q30 := fun (q14 : Oom.Miss false q17 → False) (q18 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q15 q19)) → False) (q20 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                 (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ))) => have q28 := (fun (q22 : Oom.Holds false q17) => have q27 := (Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl false _ q20 q22 :); (q18 q27 :) :);
                                 (Oom.pivot _ _ (fun (q21 : Oom.Miss false q17) => q14 q21) q28 :)
                               have q33 := fun (q31 : Oom.Miss false q17) => Oom.Laws.V_add_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q15 _ _ _ (@Oom.Order.step _ _ q16 _ _ _ rfl) rfl) q31)
                               let q35 := Oom.V (rounds I)
                               let q36 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q35 (Oom.dot (Int.negSucc 0) q15 Oom.dotZ))
                               have q41 := Oom.fuse_left _ _ _ _ _ _ q8 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q42 := Oom.fuse_right _ _ _ _ _ _ q41 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q48 := fun (q34 : Oom.Miss false q36 → False) (q37 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q35 q19)) → False) (q38 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                 (Oom.dot (Int.negSucc 0) q15 q19))) => have q46 := (fun (q40 : Oom.Holds false q36) => have q45 := (Oom.fuse_pos _ _ _ _ _ _ q44 rfl rfl rfl false _ q38 q40 :); (q37 q45 :) :);
                                 (Oom.pivot _ _ (fun (q39 : Oom.Miss false q36) => q34 q39) q46 :)
                               have q50 := Oom.eq_le _ (rounds I) (@Eq.refl ℕ (Nat.clog 2 (Nat.card I) + 1))
                               have q52 := fun (q49 : Oom.Miss false q36) => Oom.Laws.V_le _ _ q50 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q15 q35 _ _ rfl) q49)
                               let q54 := Oom.L q2
                               let q55 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q54 (Oom.dot (Int.negSucc 0) q35 Oom.dotZ))
                               have q60 := Oom.fuse_right _ _ _ _ _ _ q41 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q66 := fun (q53 : Oom.Miss false q55 → False) (q56 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 q19)) → False) (q57 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                 (Oom.dot (Int.negSucc 0) q35 q19))) => have q64 := (fun (q59 : Oom.Holds false q55) => have q63 := (Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q57 q59 :); (q56 q63 :) :); (Oom.pivot _ _ (fun (q58 : Oom.Miss false q55) => q53 q58) q64 :)
                               let q68 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card I)) (Oom.dot (Int.negSucc 0) q54 Oom.dotZ))
                               have q73 := Oom.fuse_right _ _ _ _ _ _ q41 q54 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q79 := fun (q67 : Oom.Miss false q68 → False) (q69 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card I)) q19)) → False) (q70 : Oom.Miss false (Oom.dot
                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 q19))) => have q77 := (fun (q72 : Oom.Holds false q68) => have q76 := (Oom.fuse_pos _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q70 q72 :); (q69 q76 :) :); (Oom.pivot _ _ (fun (q71 : Oom.Miss false q68) => q67 q71) q77 :)
                               have q85 := fun (q83 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card I)) q19))) => Oom.Laws.V_clog_lo _ _ rfl (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ q16 _ _ q19 rfl) q83)
                               have q89 := fun (q1 : Nat.le q2 (Nat.card I)) => have q82 := (fun (q80 : Oom.Miss false q68) => Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q54 _ _ _ rfl) q80) :);
                                 have q86 := (Oom.combine _ _ _ q66 (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q2)) (Oom.combine _ _ _ q79 q82 q85) :); have q87 := (Oom.combine _ _ _ q30 q33 (Oom.combine _ _ _ q48 q52 q86) :);
                                 (Oom.combine _ _ _ q13 (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1))) q87 :)
                               exact Nat.lt_of_not_ge q89))

lemma fall {a e k} (h : take f (states f a k.castSucc) e) :
    Fall (fun m => states f a m e.1) k :=
  ⟨h.1, by dsimp; rw [step]; exact fun g => g.2 ⟨_, h.2.1⟩⟩

/-- Sources are removed at most once and edges chosen are private
wrt active sources when chosen (so no later collisions). -/
lemma matching (a) : (edge Prod.fst f (pick f a)).Matching where
  right_unique := by
    rintro i j j' ⟨⟨i, k⟩, ⟨s, h⟩, rfl, rfl⟩ ⟨⟨i', k'⟩, ⟨s', g⟩, eq, rfl⟩
    change i' = i at eq
    subst i'
    cases fall_unique (fun _ _ le => anti f a le i) (fall f h) (fall f g)
    have : k = k' := le_antisymm (h.2.2 _ g.2.1) (g.2.2 _ h.2.1)
    cases this; rfl
  left_unique := by
    rintro _ _ _ ⟨e, ⟨s, h⟩, rfl, rfl⟩ ⟨e', ⟨s', g⟩, rfl, eq⟩
    apply congrArg Prod.fst
    rcases le_total s.castSucc s'.castSucc with le | le
    · exact h.2.1 e e' rfl h.1 eq (anti f a le _ g.1)
    · exact g.2.1 e e' eq.symm (anti f a le _ h.1) rfl g.1

lemma dom [Finite I] [Finite J] (hf : Fan f) {a} (ha : pop a ≤ sparse I) :
    (edge Prod.fst f (pick f a)).dom = a := by
  ext i
  constructor
  · rintro ⟨_, e, ⟨s, h⟩, rfl, _⟩
    exact anti f a (Fin.zero_le s.castSucc) _ h.1
  intro hi
  by_contra no
  refine finish f hf ha i (stay (p := fun m => states f a m i) hi ?_ _)
  intro s
  simp only [Fall, step]
  rintro ⟨b, c⟩
  let P := privateMask f (states f a s.castSucc) i
  have : ∃ k, P k := by_contra fun g => c ⟨b, g⟩
  obtain ⟨k, h, min⟩ := Finset.exists_min_image (Finset.univ.filter P) id
    (by simpa [Finset.Nonempty])
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq] at h min
  exact no ⟨_, (i, k), ⟨s, b, h, min⟩, rfl, rfl⟩

end Peel

/-- The packing fabric. -/
lemma peel [Finite I] [Finite J] [Nonempty J] (size : Nat.card J = children I) :
    ∃ (f : Fabric I J) (pick : (I → Prop) → f.Knob),
      f.toll ≤ 2 ^ 100 * Nat.card I ∧
      Gates pick (2 ^ 100 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) ∧
      ∀ a, pop a ≤ sparse I → (f.get (pick a)).Matches a (f.get (pick a)).ran := by
  obtain ⟨t, h⟩ := fan_exists size
  exact ⟨.edges Prod.fst t, Peel.pick t, by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 qi2 _
                                             have q2 := @Finite.instProd _ _ qi1 (@Finite.of_fintype (Fin 16) (Fin.fintype 16))
                                             let q4 := Oom.L (Nat.card I)
                                             let q5 := Oom.dot (Int.ofNat 1) q4 Oom.dotZ
                                             let q6 := Oom.dot (Int.ofNat 0) Oom.dotU q5
                                             let q8 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q4 Oom.dotZ)
                                             have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                             have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                             have q17 := fun (q3 : Oom.Miss false q6 → False) (q7 : Oom.Miss false q8 → False) => have q15 := (fun (q10 : Oom.Holds false q6) => have q14 := (Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl false _
                                               (Oom.miss_neg false (Int.negSucc 0) rfl) q10 :); (q7 q14 :) :); (Oom.pivot _ _ (fun (q9 : Oom.Miss false q6) => q3 q9) q15 :)
                                             let q19 := Oom.L (Nat.card I * Nat.card (Fin 16))
                                             let q20 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 Oom.dotZ)
                                             let q22 := Oom.dot (Int.ofNat 1) q19 Oom.dotZ
                                             have q29 := fun (q18 : Oom.Miss false q20 → Oom.Miss false q6 → False) (q21 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q22) → False) (q23 : Oom.Miss false q6) => have q27 := (fun
                                               (q25 : Oom.Holds false q20) => q21 (@Oom.fuse_pos _ _ _ _ q20 _ (@Oom.fuse_both _ _ _ q22 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q11 q19 _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ (Oom.miss_neg false
                                               (Int.negSucc 0) rfl) q25) :); (Oom.pivot _ _ (fun (q24 : Oom.Miss false q20) => q18 q24 q23) q27 :)
                                             have q30 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card I * Nat.card (Fin 16)))
                                             let q32 := Nat.card (I × Fin 16)
                                             let q33 := Oom.L q32
                                             let q34 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q33 q22)
                                             have q39 := Oom.fuse_right _ _ _ _ _ _ q11 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q45 := fun (q31 : Oom.Miss false q34 → False) (q35 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q33 Oom.dotZ)) → False) (q36 : Oom.Miss false (Oom.dot
                                               (Int.ofNat 0) Oom.dotU q22)) => have q43 := (fun (q38 : Oom.Holds false q34) => have q42 := (Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                               (@Eq.refl Bool true) false _ q36 q38 :); (q35 q42 :) :); (Oom.pivot _ _ (fun (q37 : Oom.Miss false q34) => q31 q37) q43 :)
                                             have q46 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod I (Fin 16)))
                                             let q48 := Oom.L (128 * q32)
                                             let q49 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q48 Oom.dotZ)
                                             let q51 := Oom.dot (Int.ofNat 1) q48 Oom.dotZ
                                             have q58 := fun (q47 : Oom.Miss false q49 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q33 Oom.dotZ)) → False) (q50 : Oom.Miss false (Oom.dot
                                               (Int.ofNat 0) Oom.dotU q51) → False) (q52 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q33 Oom.dotZ))) => have q56 := (fun (q54 : Oom.Holds false q49) => q50
                                               (@Oom.fuse_pos _ _ _ _ q49 _ (@Oom.fuse_both _ _ _ q51 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q11 q48 _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
                                               (Oom.miss_neg false (Int.negSucc 0) rfl) q54) :); (Oom.pivot _ _ (fun (q53 : Oom.Miss false q49) => q47 q53 q52) q56 :)
                                             have q59 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (128 * q32))
                                             let q61 := Oom.L (Fabric.edges Prod.fst t).toll
                                             let q62 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q61 q51)
                                             have q67 := Oom.fuse_right _ _ _ _ _ _ q11 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q61 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q73 := fun (q60 : Oom.Miss false q62 → False) (q63 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q61 Oom.dotZ)) → False) (q64 : Oom.Miss false (Oom.dot
                                               (Int.ofNat 0) Oom.dotU q51)) => have q71 := (fun (q66 : Oom.Holds false q62) => have q70 := (Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                               (@Eq.refl Bool true) false _ q64 q66 :); (q63 q70 :) :); (Oom.pivot _ _ (fun (q65 : Oom.Miss false q62) => q60 q65) q71 :)
                                             have q83 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 89)
                                             have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 11) (Int.negSucc 99) (Int.negSucc 0) rfl
                                             have q88 := fun (q77 : Oom.Miss false (Oom.dot (Int.negSucc 99) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 100)) Oom.dotZ)) → False) (q78 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU
                                               (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) Oom.dotZ)) → Oom.Miss false q8 → False) (q79 : Oom.Miss false q8) => have q81 := (fun (q80 : Oom.Miss false (Oom.dot (Int.negSucc 99) Oom.dotU
                                               (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 100)) Oom.dotZ))) => q77 q80 :); have q87 := (fun (q82 : Oom.Holds false (Oom.dot (Int.negSucc 99) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                               (2 ^ 100)) Oom.dotZ))) => have q86 := (Oom.fuse_pos _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q82 :);
                                               (q78 q86 q79 :) :); (Oom.pivot _ _ q81 q87 :)
                                             have q89 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                             have q90 := Oom.fuse_left _ _ _ _ _ _ q89 (Oom.V 100) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 (Oom.L (2 ^ 100)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.negSucc 99) (Int.ofNat 100) rfl
                                             have q93 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V 100) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 100) (Int.negSucc 99) (Int.ofNat 0) rfl
                                             have q95 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 99) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 100) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 100)))
                                             have q96 := Oom.fuse_pos _ _ _ _ _ _ q94 rfl rfl rfl true _ Oom.miss_zero q95
                                             have q97 := Oom.fuse_neg _ _ _ _ _ _ q92 rfl rfl rfl false false q96
                                             have q98 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 100)) (Oom.dot (Int.negSucc 0) (Oom.V 100) Oom.dotZ)))) _
                                               (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ 100))) q97
                                             let q100 := Oom.L (2 ^ 100 * Nat.card I)
                                             let q101 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q100 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) (Oom.dot (Int.negSucc 0) q4 Oom.dotZ)))
                                             have q109 := Oom.fuse_cancel _ _ _ _ _ _ q11 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q110 := Oom.fuse_right _ _ _ _ _ _ q109 (Oom.L (2 ^ 100)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 q100 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 11))
                                             have q115 := fun (q99 : Oom.Miss false q101 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) Oom.dotZ)) → Oom.Miss false q8 → False)
                                               (q102 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q100 q5)) → False) (q103 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                               (2 ^ 100)) Oom.dotZ))) (q104 : Oom.Miss false q8) => have q106 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 11) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 100)) Oom.dotZ) rfl q103 :);
                                               have q107 := (fun (q105 : Oom.Miss false q101) => q99 q105 q106 q104 :); have q114 := (fun (q108 : Oom.Holds false q101) =>
                                               have q113 := (Oom.fuse_pos _ _ _ _ _ _ q112 rfl rfl rfl true _ q103 q108 :); (q102 q113 :) :); (Oom.pivot _ _ q107 q114 :)
                                             let q117 := Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q61 q5)
                                             have q122 := Oom.fuse_right _ _ _ _ _ _ q11 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q123 := Oom.fuse_left _ _ _ _ _ _ q122 q100 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q61 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 11))
                                             have q129 := fun (q116 : Oom.Miss false q117 → False) (q118 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q61 (Oom.dot (Int.negSucc 0) q100 Oom.dotZ))) → False)
                                               (q119 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q100 q5))) => have q127 := (fun (q121 : Oom.Holds false q117) =>
                                               have q126 := (Oom.fuse_pos _ _ _ _ _ _ q125 rfl rfl rfl true _ q119 q121 :); (q118 q126 :) :); (Oom.pivot _ _ (fun (q120 : Oom.Miss false q117) => q116 q120) q127 :)
                                             have q130 := Oom.fuse_right _ _ _ _ _ _ q89 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q131 := Oom.fuse_left _ _ _ _ _ _ q130 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 q61 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                             have q137 := fun (q134 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q48 (Oom.dot (Int.ofNat 1) q33 (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ)))))
                                               (q135 : Oom.Miss false q49) => And.left q59 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q48 _ _ _ (@Oom.Order.step _ _ _ q33 _ _ rfl) rfl) q134) q135
                                             have q138 := Oom.fuse_left _ _ _ _ _ _ q130 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q139 := Oom.fuse_left _ _ _ _ _ _ q138 q33 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q48 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                             have q145 := fun (q142 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin 16))) q5)))) (q143 : Oom.Miss false q20) =>
                                               And.left q30 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q19 _ _ _ (@Oom.Order.step _ _ q4 _ _ q5 rfl) rfl) q142) q143
                                             have q146 := Oom.fuse_cancel _ _ _ _ _ _ q89 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q147 := Oom.fuse_left _ _ _ _ _ _ q146 (Oom.L (Nat.card (Fin 16))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q148 := Oom.fuse_cancel _ _ _ _ _ _ q147 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                             have q150 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin 16))
                                             have q151 := Oom.fuse_left _ _ _ _ _ _ q89 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q152 := Oom.fuse_cancel _ _ _ _ _ _ q151 (Oom.L (Nat.card (Fin 16))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) rfl
                                             have q154 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                             have q156 := Oom.fuse_pos _ _ _ _ _ _ q155 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 16 rfl 4 (@Eq.refl Bool true)))
                                             have q157 := Oom.fuse_neg _ _ _ _ _ _ q153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q156
                                             have q158 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin 16))) (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) _ q150 q157
                                             have q159 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (Nat.card (Fin 16))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                             have q161 := Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q158)
                                             have q162 := Oom.fuse_neg _ _ _ _ _ _ q149 rfl rfl rfl false false q161
                                             have q163 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                                             have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.negSucc 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q166 := Oom.fuse_pos _ _ _ _ _ _ q165 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                                             have q167 := Oom.fuse_cancel _ _ _ _ _ _ q130 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) rfl
                                             have q169 := Oom.fuse_neg _ _ _ _ _ _ q168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q166
                                             have q170 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q145 q162 q169)
                                             have q171 := Oom.fuse_cancel _ _ _ _ _ _ q12 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                             have q173 := Oom.fuse_pos _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q170
                                             have q174 := Oom.fuse_left _ _ _ _ _ _ q130 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q175 := Oom.fuse_cancel _ _ _ _ _ _ q174 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                             have q177 := Oom.fuse_neg _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q173
                                             have q178 := Oom.FM.Forward.lift1 (Oom.Miss false q34) _ q46 q177
                                             have q179 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.negSucc 10) (Int.ofNat 4) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                             have q182 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 128) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                             have q184 := Oom.fuse_pos _ _ _ _ _ _ q183 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 128 rfl 7 (@Eq.refl Bool true)))
                                             have q185 := Oom.fuse_pos _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q184 (Oom.FM.Forward.toHolds _ _ q178)
                                             have q186 := Oom.fuse_neg _ _ _ _ _ _ q141 rfl rfl rfl false false q185
                                             have q187 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 11)
                                             have q188 := Oom.fuse_cancel _ _ _ _ _ _ q187 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q189 := Oom.fuse_both _ _ _ _ _ _ q188 Oom.dotU (Int.negSucc 11) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q190 := Oom.fuse_pos _ _ _ _ _ _ q189 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                                             have q191 := Oom.fuse_cancel _ _ _ _ _ _ q130 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.negSucc 0) (Int.ofNat 11) (Int.negSucc 11) rfl
                                             have q193 := Oom.fuse_neg _ _ _ _ _ _ q192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q190
                                             have q194 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q137 q186 q193)
                                             have q195 := Oom.fuse_cancel _ _ _ _ _ _ q12 q48 (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) rfl
                                             have q197 := Oom.fuse_pos _ _ _ _ _ _ q196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q194
                                             have q198 := Oom.fuse_neg _ _ _ _ _ _ q133 rfl rfl rfl false false q197
                                             have q199 := Oom.FM.Forward.lift1 (Oom.Miss false q62) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Fabric.toll_edges _ I J q2 qi1 qi2 _ t))) q198
                                             have q205 := fun (q1 : Nat.lt (2 ^ 100 * Nat.card I) (Fabric.edges Prod.fst t).toll) => have q74 := (Oom.combine _ _ _ q73 (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                               (@Fabric.toll_edges _ I J q2 qi1 qi2 _ t))) (And.right (@Oom.Laws.L_ltRow _ _ q1)) :); have q75 := (Oom.combine _ _ _ q58 (And.right (And.right q59)) q74 :); have q76 := (Oom.combine _ _ _ q29
                                               (And.left (And.right q30)) (Oom.combine _ _ _ q45 q46 q75) :); have q202 := (fun (q200 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q61 (Oom.dot
                                               (Int.negSucc 0) q100 Oom.dotZ)))) => And.left (@Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q100 q61 _ _ rfl) q200) :); have q203 := (Oom.combine _ _ _ q115
                                               (@Oom.Laws.L_mulRow_lo _ _ _ rfl) (Oom.combine _ _ _ q129 q199 q202) :); (Oom.combine _ _ _ q17 q76 (Oom.combine _ _ _ q88 q98 q203) :)
                                             exact Nat.le_of_not_gt q205), Peel.pick_gates t,
    fun a ha => ⟨Peel.matching t a, Peel.dom t h ha, rfl⟩⟩

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
