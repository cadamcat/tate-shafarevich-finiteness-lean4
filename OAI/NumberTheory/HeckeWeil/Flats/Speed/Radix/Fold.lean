-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Fabric

/-!
# Fibre stats and the edge fabric

Even with high in-degrees we can compute our masks, and route
payloads along a fixed graph, for linear costs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {E I J α : Type}

/-- Write at a static location (free). -/
def writeAt (j : J) (y : J → α) (a : α) : J → α :=
  fun k => if k = j then a else y k

lemma write_gates [Finite J] [Bus α] (j : J) :
    Gates (fun p : (J → α) × α => writeAt j p.1 p.2) 0 := by
  unfold writeAt; (suffices q0 : (tally fun i => if i = j then 0 else 0) ≤ 0 from (by
                      set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 qi2
                      have q2 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own ((J → α) × α) instBusProd)
                      have q3 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own ((J → α) × α) instBusProd)
                      have q5 := fun (q1 : J) => @Cost.static _ _ _ _ _ _ _ _ (q1 = j) (Classical.propDecidable (q1 = j)) q2 (Cost.eval q3 q1)
                      exact Cost.le (@Cost.lam _ _ _ qi1 _ _ _ _ q5) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                                            rename_i qi1 _
                                                                            have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                            let q3 := @Oom.L (@Finset.sum J ℕ _ (@Finset.univ J (Fintype.ofFinite J)) (fun i => if i = j then 0 else 0))
                                                                            have q4 := Oom.fuse_left _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                            have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L (tally fun i => if i = j then 0 else 0)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                            have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                            have q7 := @Eq.refl ℕ (Nat.card J * peak fun i => if i = j then 0 else 0)
                                                                            have q8 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q7))
                                                                            have q11 := fun (q9 : J) => have q10 := (@Oom.ite_up (q9 = j) (Classical.propDecidable (q9 = j)) 0 0 :); (Nat.le_trans q10 (Nat.le_refl (max 0 0)) :)
                                                                            have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                            have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                            have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                            have q15 := Oom.fuse_pos _ _ _ _ _ _ q14 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                                            have q16 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                            have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L (max 0 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                            have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                            have q19 := Oom.fuse_neg _ _ _ _ _ _ q18 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q15
                                                                            have q20 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1)
                                                                              (Oom.L 0) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _
                                                                              (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max 0 0))) q19 q19
                                                                            have q21 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                            have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                            have q23 := Oom.fuse_pos _ _ _ _ _ _ q22 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q20)
                                                                            have q24 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                            have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L (peak fun i => if i = j then 0 else 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                            have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                            have q27 := Oom.fuse_neg _ _ _ _ _ _ q26 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q23
                                                                            have q28 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (peak fun i => if i = j then 0 else 0)) (Oom.dot
                                                                              (Int.ofNat 1) (Oom.L (max 0 0)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q11)) q27
                                                                            have q29 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (peak fun i => if i = j then 0 else 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                            have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                            have q31 := Oom.fuse_pos _ _ _ _ _ _ q30 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                              (Oom.FM.Forward.toHolds _ _ q28)
                                                                            let q32 := Oom.L (Nat.card J * peak fun i => if i = j then 0 else 0)
                                                                            let q33 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 Oom.dotZ)
                                                                            have q34 := Oom.FM.Forward.constImp (Oom.Miss false q33) _ q31
                                                                            have q35 := Oom.FM.Forward.lift2 (Oom.Miss false q33) _ _ q8 (@Oom.FM.Forward.trivialImp _) q34
                                                                            have q36 := Oom.fuse_cancel _ _ _ _ _ _ q12 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                            have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                            have q38 := Oom.fuse_pos _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q35)
                                                                            have q39 := Oom.fuse_left _ _ _ _ _ _ q2 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                            have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                            have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                            have q42 := Oom.fuse_neg _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q38
                                                                            have q43 := @Oom.sum_bound J (Fintype.ofFinite J) (fun i => if i = j then 0 else 0)
                                                                            have q44 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3 (Oom.dot (Int.ofNat 1) q32 Oom.dotZ)))) _
                                                                              (Oom.Laws.L_leRow _ _ q43) q42
                                                                            have q45 := Oom.fuse_cancel _ _ _ _ _ _ q12 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                            have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                            have q47 := Oom.fuse_pos _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q44)
                                                                            have q48 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl false false q47
                                                                            have q50 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (tally fun i => if i = j then 0 else 0)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                            have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                            have q54 := fun (q1 : Nat.lt 0 (tally fun i => if i = j then 0 else 0)) => have q49 := (Oom.FM.Forward.toHolds _ _ (And.right (@Oom.Laws.L_ltRow _ _ q1)) :);
                                                                              have q52 := (Oom.fuse_pos _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q49 :);
                                                                              (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (tally fun i => if i = j then 0 else 0)) (Oom.dot
                                                                                 (Int.ofNat 1) q3 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q48 q52 :)
                                                                            exact Nat.le_of_not_gt q54)

section Fold

/-- At least one hit among enabled edges. -/
def hits (t : E → J) (x : E → Prop) (j : J) := ∃ e, t e = j ∧ x e

/-- At most one. -/
def solo (t : E → J) (x : E → Prop) (j : J) :=
  ∀ e e', t e = j → x e → t e' = j → x e' → e = e'

/-- Compute both stats jointly (`solo` requires knowing `hits` for update). -/
def stats (t : E → J) (x : E → Prop) : J → Prop × Prop :=
  fun j => (hits t x j, solo t x j)

private def accum (y : Prop × Prop) (b : Prop) :=
  (y.1 ∨ b, y.2 ∧ ¬ (y.1 ∧ b))

private def small (t : E → J) (S : Finset E) (x : E → Prop) :=
  stats t (fun e => e ∈ S ∧ x e)

private lemma small_insert (t : E → J) {e : E} {S : Finset E} (he : e ∉ S) (x : E → Prop) :
    small t (insert e S) x =
      let y := small t S x
      writeAt (t e) y (accum (y (t e)) (x e)) := by
  funext j
  dsimp [writeAt]
  split
  · subst j
    simp only [small, stats, accum, hits, solo, Finset.mem_insert, Prod.mk.injEq, eq_iff_iff]
    constructor <;> grind -verbose
  · simp only [small, stats, hits, solo, Finset.mem_insert, Prod.mk.injEq, eq_iff_iff]
    constructor <;> grind -verbose

lemma stats_gates [Finite E] [Finite J] (t : E → J) :
    Gates (stats t) (4 * Nat.card E) := by
  suffices h : ∀ S, Gates (small t S) (4 * S.card) by
    let := Fintype.ofFinite E
    rw [← show small t Finset.univ = stats t by funext x; simp [small]]
    simpa [Nat.card_eq_fintype_card] using h Finset.univ
  intro S
  induction S using Finset.induction with
  | empty =>
    rw [show small t ∅ = fun _ _ => (False, True) by funext; simp [small, stats, hits, solo]]
    (suffices q0 : OfNat.ofNat (nat_lit 0) ≤ OfNat.ofNat (nat_lit 4) * Finset.card (α := E) ∅ from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Cost.const (E → Prop) (J → Prop × Prop) instBusForall (Deck.own (E → Prop)) (fun x => (False, True))
        exact Cost.le q1 q0)); (set_option backward.isDefEq.respectTransparency false in
                                have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q4 := Oom.fuse_both _ _ _ _ _ _ q3 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                have q7 := fun (q1 : Nat.lt (OfNat.ofNat (nat_lit 4) * Finset.card (α := E) ∅) (OfNat.ofNat (nat_lit 0))) => have q5 := (Oom.FM.Forward.toHolds _ _ (And.right (@Oom.Laws.L_ltRow _ _ q1)) :);
                                  have q6 := (Oom.fuse_pos _ _ _ _ _ _ q4 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5 :); (Oom.Laws.L_zeroRow _ rfl q6 :)
                                exact Nat.le_of_not_gt q7)
  | @insert e S he ih =>
    rw [funext (small_insert t he), Finset.card_insert_of_notMem he]
    (suffices q0 : 0 + 4 * Finset.card S + (0 + (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1)) + 0) ≤ 4 * (Finset.card S + 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @Cost.map _ _ _ _ _ _ _ _ (fun s => s) _ (@Cost.own (E → Prop) instBusForall) ih
        have q2 := @Cost.last (E → Prop) (J → Prop × Prop) instBusForall (Deck.own (E → Prop)) (fun s => small t S s)
        have q3 := @Cost.weaken _ _ _ (J → Prop × Prop) _ instBusForall _ (fun s => s) (@Cost.own (E → Prop) instBusForall) (fun s => small t S s)
        have q4 := Cost.pair (Cost.fst (Cost.eval q2 (t e))) (Cost.eval q3 e)
        have q5 := Cost.map (@Cost.pair _ _ _ Prop Prop _ _ _ _ _ (@Cost.snd _ _ Prop Prop _ _ _ _ (Cost.eval q2 (t e))) (@Cost.map _ _ _ Prop Prop _ _ _ _ _ (@Cost.map _ _ _ _ Prop _ _ _ _ _ q4 Gates.andProp) Gates.notProp)) Gates.andProp
        have q6 := @Cost.pair _ _ _ _ _ _ _ _ _ (fun s => accum ((fun s => small t S s) s (t e)) (s e)) q2 (Cost.pair (Cost.map q4 Gates.orProp) q5)
        have q7 := @write_gates _ (Prop × Prop) qi1 instBusProd (t e)
        exact Cost.le (Cost.bind q1 (Cost.map q6 q7)) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := Finset.card S + 1
                                                             let q3 := 4 * Finset.card S
                                                             let q4 := 0 + q3 + (0 + (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1)) + 0)
                                                             let q6 := Oom.V q4
                                                             let q7 := Oom.V (0 + q3)
                                                             have q9 := fun (q5 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) (Oom.V (0 + (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1)) + 0))
                                                               (Oom.dot (Int.ofNat 1) q7 Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q6 _ _ _ (@Oom.Order.step _ _ q7 _ _ _ rfl) rfl) q5)
                                                             have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                             have q11 := Oom.fuse_right _ _ _ _ _ _ q10 (Oom.V (Finset.card S)) (Int.ofNat 4) (Int.negSucc 3) rfl
                                                             have q12 := Oom.fuse_left _ _ _ _ _ _ q11 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q13 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.V (0 + (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1)) + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) rfl
                                                             have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                             have q17 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V (Finset.card S)) (Int.negSucc 3) (Int.negSucc 3) rfl
                                                             have q18 := Oom.fuse_left _ _ _ _ _ _ q17 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.V (0 + (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1)) + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                             let q22 := Oom.V q3
                                                             have q24 := fun (q21 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 (Oom.dot (Int.ofNat 1) q22 (Oom.dot (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) =>
                                                               Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q7 _ _ _ (@Oom.Order.step _ _ _ q22 _ _ rfl) rfl) q21)
                                                             have q25 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q26 := Oom.fuse_left _ _ _ _ _ _ q25 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q7 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q29 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V (Finset.card S)) (Int.negSucc 3) (Int.ofNat 4) rfl
                                                             have q30 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q33 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q35 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 0)))
                                                             have q36 := Oom.fuse_pos _ _ _ _ _ _ q34 rfl rfl rfl true _ Oom.miss_zero q35
                                                             have q37 := Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ q36 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_mul_l_up _ _ q3 rfl 4 rfl))
                                                             have q38 := Oom.fuse_neg _ _ _ _ _ _ q28 rfl rfl rfl false false q37
                                                             have q39 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q24 q38)
                                                             have q40 := Oom.fuse_cancel _ _ _ _ _ _ q29 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q42 := Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q39
                                                             have q43 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q44 := Oom.fuse_left _ _ _ _ _ _ q43 (Oom.V (0 + (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1)))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V (0 + (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1)) + 0)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                             have q49 := fun (q47 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1)))) (Oom.dot (Int.ofNat 1) (Oom.V
                                                               (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1))) (Oom.dot (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
                                                               (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q47)
                                                             have q52 := fun (q50 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1))) (Oom.dot (Int.ofNat 1) (Oom.V
                                                               (0 + (0 + 0 + 1 + 1) + 1)) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0 + 1)) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
                                                               (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q50)
                                                             have q53 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.V (0 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q54 := Oom.fuse_left _ _ _ _ _ _ q53 (Oom.V (0 + (0 + 0 + 1 + 1) + 1)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 (Oom.V (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                             have q57 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q58 := Oom.fuse_left _ _ _ _ _ _ q57 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V (0 + 0 + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q61 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                             have q63 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                                                             have q64 := Oom.fuse_pos _ _ _ _ _ _ q62 rfl rfl rfl true _ Oom.miss_zero q63
                                                             have q67 := fun (q65 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0)) (Oom.dot (Int.ofNat 2) (Oom.V 0) Oom.dotZ)))) =>
                                                               Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q65)
                                                             have q68 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                             have q69 := Oom.fuse_left _ _ _ _ _ _ q68 (Oom.V 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                                                             have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.V (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q72 := Oom.fuse_neg _ _ _ _ _ _ q71 rfl rfl rfl false false q36
                                                             have q73 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q67 q72)
                                                             have q74 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q77 := Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q64 q73
                                                             have q78 := Oom.fuse_neg _ _ _ _ _ _ q60 rfl rfl rfl false false q77
                                                             have q79 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0)) (Oom.dot
                                                               (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q78
                                                             have q80 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V (0 + 0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q82 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q79)
                                                             have q85 := fun (q83 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + 1 + 1))) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0 + 1 + 1))
                                                               (Oom.dot (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q83)
                                                             have q86 := Oom.fuse_left _ _ _ _ _ _ q57 (Oom.V (0 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 (Oom.V (0 + 0 + 1 + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                             have q89 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.V (0 + 0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q91 := Oom.fuse_pos _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q64 (Oom.FM.Forward.toHolds _ _ q79)
                                                             have q92 := Oom.fuse_neg _ _ _ _ _ _ q88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q91
                                                             have q93 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + 1 + 1)) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0 + 1))
                                                               (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q92
                                                             have q94 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 (Oom.V (0 + 0 + 1 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q97 := Oom.fuse_pos _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q36 (Oom.FM.Forward.toHolds _ _ q93)
                                                             have q98 := Oom.fuse_left _ _ _ _ _ _ q43 (Oom.V (0 + 0 + 1 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 (Oom.V (0 + (0 + 0 + 1 + 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                             have q101 := Oom.fuse_neg _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q97
                                                             have q102 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q85 q101)
                                                             have q103 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.V (0 + (0 + 0 + 1 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q105 := Oom.fuse_pos _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q64 q102
                                                             have q106 := Oom.fuse_left _ _ _ _ _ _ q57 (Oom.V (0 + (0 + 0 + 1 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 (Oom.V (0 + (0 + 0 + 1 + 1) + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                             have q109 := Oom.fuse_neg _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q105
                                                             have q110 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + 1 + 1) + 1)) (Oom.dot (Int.ofNat 1) (Oom.V
                                                               (0 + (0 + 0 + 1 + 1))) (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q109
                                                             have q111 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V (0 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q112 := Oom.fuse_cancel _ _ _ _ _ _ q111 (Oom.V (0 + (0 + 0 + 1 + 1) + 1)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.negSucc 3) (Int.ofNat 3) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q114 := Oom.fuse_pos _ _ _ _ _ _ q113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q82 (Oom.FM.Forward.toHolds _ _ q110)
                                                             have q115 := Oom.fuse_neg _ _ _ _ _ _ q56 rfl rfl rfl false false q114
                                                             have q116 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q52 q115)
                                                             have q117 := Oom.fuse_cancel _ _ _ _ _ _ q94 (Oom.V (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q119 := Oom.fuse_pos _ _ _ _ _ _ q118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q36 q116
                                                             have q120 := Oom.fuse_left _ _ _ _ _ _ q43 (Oom.V (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 (Oom.V (0 + (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1)))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                             have q123 := Oom.fuse_neg _ _ _ _ _ _ q122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q119
                                                             have q124 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q49 q123)
                                                             have q125 := Oom.fuse_cancel _ _ _ _ _ _ q94 (Oom.V (0 + (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1)))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q127 := Oom.fuse_pos _ _ _ _ _ _ q126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q36 q124
                                                             have q128 := Oom.fuse_neg _ _ _ _ _ _ q46 rfl rfl rfl false false q127
                                                             have q129 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1)) + 0)) (Oom.dot
                                                               (Int.ofNat 1) (Oom.V (0 + (0 + 0 + 1 + (0 + (0 + 0 + 1 + 1) + 1)))) (Oom.dot (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q128
                                                             have q130 := Oom.fuse_pos _ _ _ _ _ _ q20 rfl rfl rfl true _ q42 (Oom.FM.Forward.toHolds _ _ q129)
                                                             have q131 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q130
                                                             let q133 := Oom.V (4 * q2)
                                                             have q136 := Oom.fuse_right _ _ _ _ _ _ q10 (Oom.V (Finset.card S)) (Int.negSucc 3) (Int.ofNat 4) rfl
                                                             have q137 := Oom.fuse_left _ _ _ _ _ _ q136 q133 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.negSucc 0) (Int.negSucc 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                                                             have q140 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                                             have q141 := Oom.fuse_right _ _ _ _ _ _ q140 (Oom.V (Finset.card S)) (Int.negSucc 3) (Int.ofNat 1) rfl
                                                             let q142 := Oom.V q2
                                                             have q143 := Oom.fuse_left _ _ _ _ _ _ q141 q142 (Int.negSucc 3) (Int.negSucc 0) rfl
                                                             have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q133 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.negSucc 3) (Int.ofNat 1) rfl
                                                             have q148 := fun (q146 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q142 (Oom.dot (Int.negSucc 0) (Oom.V 1) (Oom.dot (Int.negSucc 0) (Oom.V
                                                               (Finset.card S)) Oom.dotZ))))) => Oom.Laws.V_add_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q142 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q146)
                                                             have q149 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V (Finset.card S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q150 := Oom.fuse_left _ _ _ _ _ _ q149 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 q142 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q153 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                             have q155 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                                                             have q156 := Oom.fuse_pos _ _ _ _ _ _ q154 rfl rfl rfl true _ Oom.miss_zero q155
                                                             have q157 := Oom.fuse_neg _ _ _ _ _ _ q152 rfl rfl rfl false false q156
                                                             have q158 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q148 q157)
                                                             have q159 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V (Finset.card S)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 q142 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                             have q162 := Oom.fuse_pos _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q158
                                                             have q163 := Oom.fuse_neg _ _ _ _ _ _ q145 rfl rfl rfl false false q162
                                                             have q164 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q133 (Oom.dot (Int.negSucc 3) q142 Oom.dotZ)))) _
                                                               (@Oom.Laws.V_mul_l_lo q2 _ _ rfl 4 rfl) q163
                                                             have q165 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V (Finset.card S)) (Int.ofNat 4) (Int.negSucc 3) rfl
                                                             have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q133 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 4) (Int.negSucc 3) (Int.ofNat 0) rfl
                                                             have q168 := Oom.fuse_pos _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q164)
                                                             have q169 := Oom.fuse_neg _ _ _ _ _ _ q139 rfl rfl rfl false false q168
                                                             have q171 := Oom.fuse_cancel _ _ _ _ _ _ q165 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 4) (Int.negSucc 4) (Int.negSucc 0) rfl
                                                             have q174 := fun (q1 : Nat.lt (4 * q2) q4) => have q135 := (fun (q132 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot
                                                               (Int.negSucc 0) q133 Oom.dotZ)))) => Oom.Laws.V_lt _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q133 q6 _ _ rfl) q132) :); have q170 := (Oom.FM.Forward.toHolds _ _
                                                               (Oom.FM.Forward.lift1 _ _ q135 q169) :); have q173 := (Oom.fuse_pos _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                                                               (Int.negSucc 0) rfl) q170 :); (Oom.FM.Forward.lift1 _ _ q9 q131 q173 :)
                                                             exact Nat.le_of_not_gt q174)

lemma hits_gates [Finite E] [Finite J] (t : E → J) :
    Gates (hits t) (4 * Nat.card E) := by
  change Gates (fun x =>
    let y := stats t x
    fun j => (y j).1) _
  (suffices q0 : (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 4) * Nat.card E + tally fun (i : J) => OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat (nat_lit 4) * Nat.card E from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q1 := @Cost.map _ _ _ _ _ _ _ _ (fun s => s) _ (@Cost.own (E → Prop) instBusForall) (@stats_gates _ _ qi1 qi2 t)
      have q3 := @Cost.last (E → Prop) (J → Prop × Prop) instBusForall (Deck.own (E → Prop)) (fun s => stats t s)
      have q4 := @Cost.lam _ _ _ qi2 _ _ _ _ (fun (q2 : J) => Cost.fst (Cost.eval q3 q2))
      exact Cost.le (Cost.bind q1 q4) q0)); (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1
                                             let q2 := 4 * Nat.card E
                                             let q3 := 0 + q2
                                             let q4 := q3 + tally fun (i : J) => OfNat.ofNat (nat_lit 0)
                                             have q5 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                                             let q6 := Oom.L q4
                                             have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                             have q8 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q9 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L q3) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 q6 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                             have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L q3) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q16 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                                             let q17 := Oom.dot (Int.ofNat 1) (Oom.L q2) Oom.dotZ
                                             let q18 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) q17)
                                             have q19 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q21 := Oom.fuse_pos _ _ _ _ _ _ q20 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                             have q22 := Oom.FM.Forward.constImp (Oom.Miss false q18) _ q21
                                             have q23 := Oom.FM.Forward.lift2 (Oom.Miss false q18) _ _ (And.right q16) (@Oom.FM.Forward.trivialImp _) q22
                                             have q24 := Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q23)
                                             have q25 := Oom.fuse_neg _ _ _ _ _ _ q11 rfl rfl rfl false false q24
                                             have q26 := @Eq.refl ℕ (@Finset.sum J ℕ _ (@Finset.univ J (Fintype.ofFinite J)) (fun i => 0))
                                             have q27 := Oom.eq_le (tally fun (i : J) => OfNat.ofNat (nat_lit 0)) _ q26
                                             have q28 := @Oom.sum_bound J (Fintype.ofFinite J) (fun i => 0)
                                             let q29 := peak fun (i : J) => OfNat.ofNat (nat_lit 0)
                                             have q30 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card J * q29))
                                             have q32 := Oom.Laws.L_leRow _ _ (peak_le (fun (q31 : J) => Nat.le_refl 0))
                                             have q33 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L q29) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q36 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                             have q37 := Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                             have q38 := Oom.fuse_neg _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q37
                                             have q39 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q29) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ q32 q38
                                             have q40 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L q29) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q42 := Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q39)
                                             let q43 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card J * q29)) Oom.dotZ)
                                             have q44 := Oom.FM.Forward.constImp (Oom.Miss false q43) _ q42
                                             have q45 := Oom.FM.Forward.lift2 (Oom.Miss false q43) _ _ (And.right (And.right q30)) (@Oom.FM.Forward.trivialImp _) q44
                                             have q46 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (Nat.card J * q29)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q48 := Oom.fuse_pos _ _ _ _ _ _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q45)
                                             have q49 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L (Nat.card J * q29)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 (@Oom.L (@Finset.sum J ℕ _ (@Finset.univ J (Fintype.ofFinite J)) (fun i => 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                             have q52 := Oom.fuse_neg _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q48
                                             have q53 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum J ℕ _ (@Finset.univ J (Fintype.ofFinite J)) (fun i => 0)))
                                               (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card J * q29)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q28) q52
                                             have q54 := Oom.fuse_cancel _ _ _ _ _ _ q12 (@Oom.L (@Finset.sum J ℕ _ (@Finset.univ J (Fintype.ofFinite J)) (fun i => 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                             have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q53)
                                             have q57 := Oom.fuse_left _ _ _ _ _ _ q7 (@Oom.L (@Finset.sum J ℕ _ (@Finset.univ J (Fintype.ofFinite J)) (fun i => 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.L (tally fun (i : J) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                             have q60 := Oom.fuse_neg _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q56
                                             have q61 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : J) => OfNat.ofNat (nat_lit 0))) (@Oom.dot (Int.ofNat 1) (@Oom.L
                                               (@Finset.sum J ℕ _ (@Finset.univ J (Fintype.ofFinite J)) (fun i => 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q27) q60
                                             have q62 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (tally fun (i : J) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q64 := Oom.fuse_pos _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q61)
                                             have q65 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 q17))) _ q64
                                             have q69 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q74 := fun (q1 : Nat.lt q2 q4) => have q68 := (fun (q66 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ)))) => And.left
                                               (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q6 _ _ rfl) q66) :); have q72 := (Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                               (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q68) :);
                                               (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) (Oom.L q3) Oom.dotZ)))) _ _ (And.left q5) q25 q65 q72 :)
                                             exact Nat.le_of_not_gt q74)

lemma solo_gates [Finite E] [Finite J] (t : E → J) :
    Gates (solo t) (4 * Nat.card E) := by
  change Gates (fun x =>
    let y := stats t x
    fun j => (y j).2) _
  (suffices q0 : (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 4) * Nat.card E + tally fun (i : J) => OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat (nat_lit 4) * Nat.card E from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q1 := @Cost.map _ _ _ _ _ _ _ _ (fun s => s) _ (@Cost.own (E → Prop) instBusForall) (@stats_gates _ _ qi1 qi2 t)
      have q3 := @Cost.last (E → Prop) (J → Prop × Prop) instBusForall (Deck.own (E → Prop)) (fun s => stats t s)
      have q4 := @Cost.lam _ _ _ qi2 _ _ _ _ (fun (q2 : J) => Cost.snd (Cost.eval q3 q2))
      exact Cost.le (Cost.bind q1 q4) q0)); (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1
                                             let q2 := 4 * Nat.card E
                                             let q3 := 0 + q2
                                             let q4 := q3 + tally fun (i : J) => OfNat.ofNat (nat_lit 0)
                                             have q5 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                                             let q6 := Oom.L q4
                                             have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                             have q8 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q9 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L q3) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 q6 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                             have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                             have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L q3) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q16 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                                             let q17 := Oom.dot (Int.ofNat 1) (Oom.L q2) Oom.dotZ
                                             let q18 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) q17)
                                             have q19 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q21 := Oom.fuse_pos _ _ _ _ _ _ q20 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                             have q22 := Oom.FM.Forward.constImp (Oom.Miss false q18) _ q21
                                             have q23 := Oom.FM.Forward.lift2 (Oom.Miss false q18) _ _ (And.right q16) (@Oom.FM.Forward.trivialImp _) q22
                                             have q24 := Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q23)
                                             have q25 := Oom.fuse_neg _ _ _ _ _ _ q11 rfl rfl rfl false false q24
                                             have q26 := @Eq.refl ℕ (@Finset.sum J ℕ _ (@Finset.univ J (Fintype.ofFinite J)) (fun i => 0))
                                             have q27 := Oom.eq_le (tally fun (i : J) => OfNat.ofNat (nat_lit 0)) _ q26
                                             have q28 := @Oom.sum_bound J (Fintype.ofFinite J) (fun i => 0)
                                             let q29 := peak fun (i : J) => OfNat.ofNat (nat_lit 0)
                                             have q30 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card J * q29))
                                             have q32 := Oom.Laws.L_leRow _ _ (peak_le (fun (q31 : J) => Nat.le_refl 0))
                                             have q33 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L q29) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q36 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                             have q37 := Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                             have q38 := Oom.fuse_neg _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q37
                                             have q39 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q29) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ q32 q38
                                             have q40 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L q29) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q42 := Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q39)
                                             let q43 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card J * q29)) Oom.dotZ)
                                             have q44 := Oom.FM.Forward.constImp (Oom.Miss false q43) _ q42
                                             have q45 := Oom.FM.Forward.lift2 (Oom.Miss false q43) _ _ (And.right (And.right q30)) (@Oom.FM.Forward.trivialImp _) q44
                                             have q46 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (Nat.card J * q29)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q48 := Oom.fuse_pos _ _ _ _ _ _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q45)
                                             have q49 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L (Nat.card J * q29)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 (@Oom.L (@Finset.sum J ℕ _ (@Finset.univ J (Fintype.ofFinite J)) (fun i => 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                             have q52 := Oom.fuse_neg _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q48
                                             have q53 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum J ℕ _ (@Finset.univ J (Fintype.ofFinite J)) (fun i => 0)))
                                               (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card J * q29)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q28) q52
                                             have q54 := Oom.fuse_cancel _ _ _ _ _ _ q12 (@Oom.L (@Finset.sum J ℕ _ (@Finset.univ J (Fintype.ofFinite J)) (fun i => 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                             have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q53)
                                             have q57 := Oom.fuse_left _ _ _ _ _ _ q7 (@Oom.L (@Finset.sum J ℕ _ (@Finset.univ J (Fintype.ofFinite J)) (fun i => 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                             have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.L (tally fun (i : J) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                             have q60 := Oom.fuse_neg _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q56
                                             have q61 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : J) => OfNat.ofNat (nat_lit 0))) (@Oom.dot (Int.ofNat 1) (@Oom.L
                                               (@Finset.sum J ℕ _ (@Finset.univ J (Fintype.ofFinite J)) (fun i => 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q27) q60
                                             have q62 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (tally fun (i : J) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                             have q64 := Oom.fuse_pos _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q61)
                                             have q65 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 q17))) _ q64
                                             have q69 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                             have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                             have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                             have q74 := fun (q1 : Nat.lt q2 q4) => have q68 := (fun (q66 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ)))) => And.left
                                               (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q6 _ _ rfl) q66) :); have q72 := (Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                               (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q68) :);
                                               (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) (Oom.L q3) Oom.dotZ)))) _ _ (And.left q5) q25 q65 q72 :)
                                             exact Nat.le_of_not_gt q74)

end Fold

/-- Relation harvested from enabled edges. -/
def edge (s : E → I) (t : E → J) (x : E → Prop) : Link I J :=
  ⟨fun i j => ∃ e, x e ∧ s e = i ∧ t e = j⟩

lemma post_edge (s : E → I) (t : E → J) (x : E → Prop) (a) :
    (edge s t x).post a = hits t (fun e => x e ∧ a (s e)) := by
  ext j
  exact ⟨by rintro ⟨_, ⟨e, p, rfl, rfl⟩, q⟩; exact ⟨e, rfl, p, q⟩,
         fun ⟨e, h, p, q⟩ => ⟨_, ⟨e, p, rfl, h⟩, q⟩⟩

lemma pre_edge (s : E → I) (t : E → J) (x : E → Prop) (b) :
    (edge s t x).pre b = hits s (fun e => x e ∧ b (t e)) := by
  ext i
  exact ⟨by rintro ⟨_, ⟨e, p, rfl, rfl⟩, q⟩; exact ⟨e, rfl, p, q⟩,
         fun ⟨e, h, p, q⟩ => ⟨_, ⟨e, p, h, rfl⟩, q⟩⟩

/-- Basic programmable fabric; one send per enabled edge, OR at receiver. -/
@[implicit_reducible]
def Fabric.edges [Finite E] [Finite I] [Finite J] (s : E → I) (t : E → J) : Fabric I J where
  Knob := E → Prop
  get := edge s t
  toll := 128 * Nat.card E
  post := by simp only [post_edge]; (suffices q0 : (tally fun (i : E) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 4) * Nat.card E ≤ OfNat.ofNat (nat_lit 128) * Nat.card E from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1 _ qi2
                                        have q2 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own ((E → Prop) × (I → Prop)) instBusProd)
                                        have q3 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own ((E → Prop) × (I → Prop)) instBusProd)
                                        have q5 := fun (q1 : E) => have q4 := (Cost.pair (Cost.eval q2 q1) (Cost.eval q3 (s q1)) :); (Cost.map q4 Gates.andProp :)
                                        have q6 := Cost.map (@Cost.lam _ _ _ qi1 _ _ _ _ q5) (@hits_gates _ _ qi1 qi2 t)
                                        exact Cost.le q6 q0)); (set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 _ _
                                                                let q2 := tally fun (i : E) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)
                                                                let q3 := q2 + 4 * Nat.card E
                                                                let q5 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.card E)) Oom.dotZ
                                                                let q6 := Oom.dot (Int.ofNat 0) Oom.dotU q5
                                                                let q8 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card E)) Oom.dotZ)
                                                                have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (Nat.card E)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                have q17 := fun (q4 : Oom.Miss false q6 → False) (q7 : Oom.Miss false q8 → False) => have q15 := (fun (q10 : Oom.Holds false q6) =>
                                                                  have q14 := (Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q10 :); (q7 q14 :) :);
                                                                  (Oom.pivot _ _ (fun (q9 : Oom.Miss false q6) => q4 q9) q15 :)
                                                                let q19 := Oom.L q2
                                                                let q20 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 q5)
                                                                let q22 := Oom.dot (Int.ofNat 1) q19 Oom.dotZ
                                                                let q23 := Oom.dot (Int.ofNat 0) Oom.dotU q22
                                                                have q27 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.L (Nat.card E)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                have q33 := fun (q18 : Oom.Miss false q20 → False) (q21 : Oom.Miss false q6 → Oom.Miss false q23 → False) (q24 : Oom.Miss false q6) => have q31 := (fun
                                                                  (q26 : Oom.Holds false q20) => have q30 := (Oom.fuse_pos _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q24 q26 :);
                                                                  (q21 q24 q30 :) :); (Oom.pivot _ _ (fun (q25 : Oom.Miss false q20) => q18 q25) q31 :)
                                                                have q34 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                have q35 := Oom.fuse_right _ _ _ _ _ _ q34 (Oom.L (Nat.card E)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                let q36 := @Oom.L (@Finset.sum E ℕ _ (@Finset.univ E (Fintype.ofFinite E)) (fun i => 0 + 0 + 1))
                                                                have q37 := Oom.fuse_left _ _ _ _ _ _ q35 q36 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q19 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                let q41 := peak fun (i : E) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)
                                                                let q42 := Oom.L (Nat.card E * q41)
                                                                let q43 := Oom.L q41
                                                                have q46 := fun (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 (Oom.dot (Int.ofNat 1) q43 q5)))) (q44 : Oom.Miss false (Oom.dot
                                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q41 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q42 _ _ _
                                                                  (@Oom.Order.step _ _ _ q43 _ q5 rfl) rfl) q40) q44
                                                                have q47 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (Nat.card E)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q48 := Oom.fuse_left _ _ _ _ _ _ q47 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q42 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                have q52 := peak_le (fun (q51 : E) => Nat.le_refl (0 + 0 + 1))
                                                                have q53 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 1)))
                                                                have q54 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 (Oom.L (0 + 0 + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                have q57 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                have q59 := Oom.fuse_pos _ _ _ _ _ _ q58 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                                                have q60 := Oom.fuse_neg _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q59
                                                                have q61 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                                have q62 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q65 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                have q67 := Oom.fuse_pos _ _ _ _ _ _ q66 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                                have q68 := Oom.fuse_neg _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q67
                                                                have q69 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q70 := Oom.fuse_pos _ _ _ _ _ _ q69 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                                have q71 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q70
                                                                have q72 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                                  (And.right q61) q68 q71
                                                                have q73 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q75 := Oom.fuse_pos _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                  (Oom.FM.Forward.toHolds _ _ q72)
                                                                have q76 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 1)) Oom.dotZ))) _ q75
                                                                have q77 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ _
                                                                  (And.right q53) q60 q76
                                                                have q78 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (0 + 0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                have q80 := Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q77)
                                                                have q81 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.L (0 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q43 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                have q84 := Oom.fuse_neg _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q80
                                                                have q85 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 1)) Oom.dotZ)))) _
                                                                  (Oom.Laws.L_leRow _ _ q52) q84
                                                                have q86 := Oom.fuse_cancel _ _ _ _ _ _ q11 q43 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                have q88 := Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q85)
                                                                have q89 := Oom.fuse_neg _ _ _ _ _ _ q50 rfl rfl rfl false false q88
                                                                have q90 := Oom.fuse_cancel _ _ _ _ _ _ q35 q42 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                have q92 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                have q93 := Oom.fuse_pos _ _ _ _ _ _ q92 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                                                                have q94 := Oom.fuse_neg _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q93
                                                                have q95 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q46 q89 q94)
                                                                have q96 := Oom.fuse_cancel _ _ _ _ _ _ q12 q42 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                have q98 := Oom.fuse_pos _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q95
                                                                have q99 := Oom.fuse_left _ _ _ _ _ _ q35 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q36 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                have q102 := Oom.fuse_neg _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q98
                                                                have q103 := @Oom.sum_bound E (Fintype.ofFinite E) (fun i => 0 + 0 + 1)
                                                                have q104 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q36 (Oom.dot (Int.ofNat 1) q42 Oom.dotZ)))) _
                                                                  (Oom.Laws.L_leRow _ _ q103) q102
                                                                have q105 := Oom.fuse_cancel _ _ _ _ _ _ q12 q36 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                have q107 := Oom.fuse_pos _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q104)
                                                                have q108 := Oom.fuse_neg _ _ _ _ _ _ q39 rfl rfl rfl false false q107
                                                                have q109 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q36 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q2 _
                                                                  (@Oom.eq_le q2 _ rfl)) q108
                                                                let q111 := Oom.L (4 * Nat.card E)
                                                                let q112 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q111 Oom.dotZ)
                                                                let q114 := Oom.dot (Int.ofNat 1) q111 Oom.dotZ
                                                                have q122 := fun (q110 : Oom.Miss false q112 → Oom.Miss false q6 → False) (q113 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q114) → Oom.Miss false q23 → False)
                                                                  (q115 : Oom.Miss false q6) (q116 : Oom.Miss false q23) => have q118 := (fun (q117 : Oom.Miss false q112) => q110 q117 q115 :); have q121 := (fun
                                                                  (q119 : Oom.Holds false q112) => q113 (@Oom.fuse_pos _ _ _ _ q112 _ (@Oom.fuse_both _ _ _ q114 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q11 q111 _ _ (@Eq.refl ℤ
                                                                  (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q119) q116 :);
                                                                  (Oom.pivot _ _ q118 q121 :)
                                                                have q123 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4 * Nat.card E))
                                                                let q125 := Oom.L q3
                                                                let q126 := Oom.dot (Int.negSucc 0) q125 q22
                                                                let q127 := Oom.dot (Int.ofNat 0) Oom.dotU q126
                                                                have q134 := Oom.fuse_right _ _ _ _ _ _ q11 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q135 := Oom.fuse_cancel _ _ _ _ _ _ q134 q125 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                have q139 := fun (q124 : Oom.Miss false q127 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q114) → False) (q128 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                                  (Int.ofNat 1) q125 Oom.dotZ)) → False) (q129 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q114)) (q130 : Oom.Miss false q23) => have q132 := (fun
                                                                  (q131 : Oom.Miss false q127) => q124 q131 q129 :); have q138 := (fun (q133 : Oom.Holds false q127) => have q137 := (Oom.fuse_pos _ _ _ _ _ _ q136 (@Eq.refl Bool true)
                                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q130 q133 :); (q128 q137 :) :); (Oom.pivot _ _ q132 q138 :)
                                                                have q140 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                                                                have q149 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                                                                have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 (Oom.L 128) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 3) (Int.negSucc 6) (Int.negSucc 0) rfl
                                                                have q154 := fun (q143 : Oom.Miss false (Oom.dot (Int.negSucc 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ)) → False) (q144 : Oom.Miss true (Oom.dot
                                                                  (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ)) → Oom.Miss false q8 → False) (q145 : Oom.Miss false q8) => have q147 := (fun (q146 : Oom.Miss false
                                                                  (Oom.dot (Int.negSucc 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ))) => q143 q146 :); have q153 := (fun (q148 : Oom.Holds false (Oom.dot (Int.negSucc 6) Oom.dotU
                                                                  (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ))) => have q152 := (Oom.fuse_pos _ _ _ _ _ _ q151 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q148 :);
                                                                  (q144 q152 q145 :) :); (Oom.pivot _ _ q147 q153 :)
                                                                have q155 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 128) 7 (@Eq.refl Bool true)
                                                                let q157 := Oom.L (128 * Nat.card E)
                                                                let q158 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q157 (Oom.dot (Int.negSucc 0) (Oom.L 128) (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card E)) Oom.dotZ)))
                                                                have q166 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (Nat.card E)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q167 := Oom.fuse_right _ _ _ _ _ _ q166 (Oom.L 128) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q157 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                                have q172 := fun (q156 : Oom.Miss false q158 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ)) → Oom.Miss false q8 → False)
                                                                  (q159 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q157 q5)) → False) (q160 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
                                                                  (Int.negSucc 0) (Oom.L 128) Oom.dotZ))) (q161 : Oom.Miss false q8) => have q163 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 3) (Oom.dot (Int.negSucc 0)
                                                                  (Oom.L 128) Oom.dotZ) rfl q160 :); have q164 := (fun (q162 : Oom.Miss false q158) => q156 q162 q163 q161 :); have q171 := (fun (q165 : Oom.Holds false q158) =>
                                                                  have q170 := (Oom.fuse_pos _ _ _ _ _ _ q169 rfl rfl rfl true _ q160 q165 :); (q159 q170 :) :); (Oom.pivot _ _ q164 q171 :)
                                                                have q173 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (128 * Nat.card E))
                                                                let q175 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q125 q5)
                                                                have q180 := Oom.fuse_left _ _ _ _ _ _ q27 q157 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 q125 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                                have q186 := fun (q174 : Oom.Miss false q175 → False) (q176 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q125 (Oom.dot
                                                                  (Int.negSucc 0) q157 Oom.dotZ))) → False) (q177 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q157 q5))) => have q184 := (fun
                                                                  (q179 : Oom.Holds false q175) => have q183 := (Oom.fuse_pos _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q177 q179 :);
                                                                  (q176 q183 :) :); (Oom.pivot _ _ (fun (q178 : Oom.Miss false q175) => q174 q178) q184 :)
                                                                have q187 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                                                                have q188 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                                                have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 (Oom.L (Nat.card E)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                have q192 := Oom.fuse_pos _ _ _ _ _ _ q191 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q109)
                                                                have q193 := Oom.fuse_left _ _ _ _ _ _ q35 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q125 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                have q196 := Oom.fuse_neg _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q192
                                                                have q197 := Oom.fuse_left _ _ _ _ _ _ q47 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q111 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                have q200 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                                have q202 := Oom.fuse_pos _ _ _ _ _ _ q201 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 rfl 2 (@Eq.refl Bool true)))
                                                                have q203 := Oom.fuse_neg _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q202
                                                                have q204 := Oom.fuse_cancel _ _ _ _ _ _ q35 q111 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
                                                                have q206 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q207 := Oom.fuse_pos _ _ _ _ _ _ q206 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                                                                have q208 := Oom.fuse_neg _ _ _ _ _ _ q205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q207
                                                                have q209 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q111 (Oom.dot (Int.ofNat 1) (Oom.L 4) q5)))) (Oom.Miss false q112) _
                                                                  (And.left q123) q203 q208
                                                                have q210 := Oom.fuse_cancel _ _ _ _ _ _ q12 q111 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                                have q212 := Oom.fuse_pos _ _ _ _ _ _ q211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q209)
                                                                have q213 := Oom.fuse_left _ _ _ _ _ _ q35 q111 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 q125 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                have q216 := Oom.fuse_neg _ _ _ _ _ _ q215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q212
                                                                have q217 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU q126)) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                  (Int.negSucc 0) q125 q114))) _ q187 q196 q216
                                                                have q223 := fun (q1 : Nat.lt (128 * Nat.card E) q3) => have q141 := (Oom.combine _ _ _ q139 (And.left q140) (And.right (Oom.Laws.L_ltRow _ _ q1)) :);
                                                                  have q142 := (Oom.combine _ _ _ q122 (And.right (And.right q123)) q141 :); have q220 := (fun (q218 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q125
                                                                  (Oom.dot (Int.negSucc 0) q157 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q157 q125 _ _ rfl) q218) :);
                                                                  have q221 := (Oom.combine _ _ _ q172 q173 (Oom.combine _ _ _ q186 q217 q220) :);
                                                                  (Oom.combine _ _ _ q17 (Oom.combine _ _ _ q33 q109 q142) (Oom.combine _ _ _ q154 q155 q221) :)
                                                                exact Nat.le_of_not_gt q223)
  pre := by simp only [pre_edge]; (suffices q0 : (tally fun (i : E) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 4) * Nat.card E ≤ OfNat.ofNat (nat_lit 128) * Nat.card E from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 qi2 _
                                      have q2 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own ((E → Prop) × (J → Prop)) instBusProd)
                                      have q3 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own ((E → Prop) × (J → Prop)) instBusProd)
                                      have q5 := fun (q1 : E) => have q4 := (Cost.pair (Cost.eval q2 q1) (Cost.eval q3 (t q1)) :); (Cost.map q4 Gates.andProp :)
                                      have q6 := Cost.map (@Cost.lam _ _ _ qi1 _ _ _ _ q5) (@hits_gates _ _ qi1 qi2 s)
                                      exact Cost.le q6 q0)); (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1 _ _
                                                              let q2 := tally fun (i : E) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)
                                                              let q3 := q2 + 4 * Nat.card E
                                                              let q5 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.card E)) Oom.dotZ
                                                              let q6 := Oom.dot (Int.ofNat 0) Oom.dotU q5
                                                              let q8 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card E)) Oom.dotZ)
                                                              have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                              have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (Nat.card E)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                              have q17 := fun (q4 : Oom.Miss false q6 → False) (q7 : Oom.Miss false q8 → False) => have q15 := (fun (q10 : Oom.Holds false q6) =>
                                                                have q14 := (Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q10 :); (q7 q14 :) :);
                                                                (Oom.pivot _ _ (fun (q9 : Oom.Miss false q6) => q4 q9) q15 :)
                                                              let q19 := Oom.L q2
                                                              let q20 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 q5)
                                                              let q22 := Oom.dot (Int.ofNat 1) q19 Oom.dotZ
                                                              let q23 := Oom.dot (Int.ofNat 0) Oom.dotU q22
                                                              have q27 := Oom.fuse_right _ _ _ _ _ _ q11 (Oom.L (Nat.card E)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q33 := fun (q18 : Oom.Miss false q20 → False) (q21 : Oom.Miss false q6 → Oom.Miss false q23 → False) (q24 : Oom.Miss false q6) => have q31 := (fun
                                                                (q26 : Oom.Holds false q20) => have q30 := (Oom.fuse_pos _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q24 q26 :); (q21 q24 q30 :) :);
                                                                (Oom.pivot _ _ (fun (q25 : Oom.Miss false q20) => q18 q25) q31 :)
                                                              have q34 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                              have q35 := Oom.fuse_right _ _ _ _ _ _ q34 (Oom.L (Nat.card E)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              let q36 := @Oom.L (@Finset.sum E ℕ _ (@Finset.univ E (Fintype.ofFinite E)) (fun i => 0 + 0 + 1))
                                                              have q37 := Oom.fuse_left _ _ _ _ _ _ q35 q36 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q19 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              let q41 := peak fun (i : E) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)
                                                              let q42 := Oom.L (Nat.card E * q41)
                                                              let q43 := Oom.L q41
                                                              have q46 := fun (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 (Oom.dot (Int.ofNat 1) q43 q5)))) (q44 : Oom.Miss false (Oom.dot
                                                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q41 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q42 _ _ _
                                                                (@Oom.Order.step _ _ _ q43 _ q5 rfl) rfl) q40) q44
                                                              have q47 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (Nat.card E)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q48 := Oom.fuse_left _ _ _ _ _ _ q47 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q42 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q52 := peak_le (fun (q51 : E) => Nat.le_refl (0 + 0 + 1))
                                                              have q53 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 1)))
                                                              have q54 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 (Oom.L (0 + 0 + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q57 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q59 := Oom.fuse_pos _ _ _ _ _ _ q58 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                                              have q60 := Oom.fuse_neg _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q59
                                                              have q61 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                              have q62 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q65 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                              have q67 := Oom.fuse_pos _ _ _ _ _ _ q66 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                              have q68 := Oom.fuse_neg _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q67
                                                              have q69 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q70 := Oom.fuse_pos _ _ _ _ _ _ q69 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                              have q71 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q70
                                                              have q72 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                                (And.right q61) q68 q71
                                                              have q73 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q75 := Oom.fuse_pos _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                (Oom.FM.Forward.toHolds _ _ q72)
                                                              have q76 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 1)) Oom.dotZ))) _ q75
                                                              have q77 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ _
                                                                (And.right q53) q60 q76
                                                              have q78 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (0 + 0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q80 := Oom.fuse_pos _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q77)
                                                              have q81 := Oom.fuse_left _ _ _ _ _ _ q34 (Oom.L (0 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q43 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q84 := Oom.fuse_neg _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q80
                                                              have q85 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 1)) Oom.dotZ)))) _
                                                                (Oom.Laws.L_leRow _ _ q52) q84
                                                              have q86 := Oom.fuse_cancel _ _ _ _ _ _ q11 q43 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q88 := Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q85)
                                                              have q89 := Oom.fuse_neg _ _ _ _ _ _ q50 rfl rfl rfl false false q88
                                                              have q90 := Oom.fuse_cancel _ _ _ _ _ _ q35 q42 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                              have q92 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                              have q93 := Oom.fuse_pos _ _ _ _ _ _ q92 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                                                              have q94 := Oom.fuse_neg _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q93
                                                              have q95 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q46 q89 q94)
                                                              have q96 := Oom.fuse_cancel _ _ _ _ _ _ q12 q42 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q98 := Oom.fuse_pos _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q95
                                                              have q99 := Oom.fuse_left _ _ _ _ _ _ q35 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q36 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q102 := Oom.fuse_neg _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q98
                                                              have q103 := @Oom.sum_bound E (Fintype.ofFinite E) (fun i => 0 + 0 + 1)
                                                              have q104 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q36 (Oom.dot (Int.ofNat 1) q42 Oom.dotZ)))) _
                                                                (Oom.Laws.L_leRow _ _ q103) q102
                                                              have q105 := Oom.fuse_cancel _ _ _ _ _ _ q12 q36 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q107 := Oom.fuse_pos _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q104)
                                                              have q108 := Oom.fuse_neg _ _ _ _ _ _ q39 rfl rfl rfl false false q107
                                                              have q109 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q36 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q2 _
                                                                (@Oom.eq_le q2 _ rfl)) q108
                                                              let q111 := Oom.L (4 * Nat.card E)
                                                              let q112 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q111 Oom.dotZ)
                                                              let q114 := Oom.dot (Int.ofNat 1) q111 Oom.dotZ
                                                              have q122 := fun (q110 : Oom.Miss false q112 → Oom.Miss false q6 → False) (q113 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q114) → Oom.Miss false q23 → False)
                                                                (q115 : Oom.Miss false q6) (q116 : Oom.Miss false q23) => have q118 := (fun (q117 : Oom.Miss false q112) => q110 q117 q115 :); have q121 := (fun
                                                                (q119 : Oom.Holds false q112) => q113 (@Oom.fuse_pos _ _ _ _ q112 _ (@Oom.fuse_both _ _ _ q114 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q11 q111 _ _ (@Eq.refl ℤ
                                                                (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q119) q116 :);
                                                                (Oom.pivot _ _ q118 q121 :)
                                                              have q123 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4 * Nat.card E))
                                                              let q125 := Oom.L q3
                                                              let q126 := Oom.dot (Int.negSucc 0) q125 q22
                                                              let q127 := Oom.dot (Int.ofNat 0) Oom.dotU q126
                                                              have q134 := Oom.fuse_right _ _ _ _ _ _ q11 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q135 := Oom.fuse_cancel _ _ _ _ _ _ q134 q125 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q139 := fun (q124 : Oom.Miss false q127 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q114) → False) (q128 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                                (Int.ofNat 1) q125 Oom.dotZ)) → False) (q129 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q114)) (q130 : Oom.Miss false q23) => have q132 := (fun
                                                                (q131 : Oom.Miss false q127) => q124 q131 q129 :); have q138 := (fun (q133 : Oom.Holds false q127) => have q137 := (Oom.fuse_pos _ _ _ _ _ _ q136 (@Eq.refl Bool true)
                                                                (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q130 q133 :); (q128 q137 :) :); (Oom.pivot _ _ q132 q138 :)
                                                              have q140 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                                                              have q149 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                                                              have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 (Oom.L 128) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 3) (Int.negSucc 6) (Int.negSucc 0) rfl
                                                              have q154 := fun (q143 : Oom.Miss false (Oom.dot (Int.negSucc 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ)) → False) (q144 : Oom.Miss true (Oom.dot
                                                                (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ)) → Oom.Miss false q8 → False) (q145 : Oom.Miss false q8) => have q147 := (fun (q146 : Oom.Miss false
                                                                (Oom.dot (Int.negSucc 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ))) => q143 q146 :); have q153 := (fun (q148 : Oom.Holds false (Oom.dot (Int.negSucc 6) Oom.dotU
                                                                (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ))) => have q152 := (Oom.fuse_pos _ _ _ _ _ _ q151 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q148 :);
                                                                (q144 q152 q145 :) :); (Oom.pivot _ _ q147 q153 :)
                                                              have q155 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 128) 7 (@Eq.refl Bool true)
                                                              let q157 := Oom.L (128 * Nat.card E)
                                                              let q158 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q157 (Oom.dot (Int.negSucc 0) (Oom.L 128) (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card E)) Oom.dotZ)))
                                                              have q166 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (Nat.card E)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q167 := Oom.fuse_right _ _ _ _ _ _ q166 (Oom.L 128) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q157 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                              have q172 := fun (q156 : Oom.Miss false q158 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ)) → Oom.Miss false q8 → False)
                                                                (q159 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q157 q5)) → False) (q160 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                                (Oom.L 128) Oom.dotZ))) (q161 : Oom.Miss false q8) => have q163 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 3) (Oom.dot (Int.negSucc 0)
                                                                (Oom.L 128) Oom.dotZ) rfl q160 :); have q164 := (fun (q162 : Oom.Miss false q158) => q156 q162 q163 q161 :); have q171 := (fun (q165 : Oom.Holds false q158) =>
                                                                have q170 := (Oom.fuse_pos _ _ _ _ _ _ q169 rfl rfl rfl true _ q160 q165 :); (q159 q170 :) :); (Oom.pivot _ _ q164 q171 :)
                                                              have q173 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (128 * Nat.card E))
                                                              let q175 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q125 q5)
                                                              have q180 := Oom.fuse_left _ _ _ _ _ _ q27 q157 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 q125 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                              have q186 := fun (q174 : Oom.Miss false q175 → False) (q176 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q125 (Oom.dot
                                                                (Int.negSucc 0) q157 Oom.dotZ))) → False) (q177 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q157 q5))) => have q184 := (fun
                                                                (q179 : Oom.Holds false q175) => have q183 := (Oom.fuse_pos _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q177 q179 :);
                                                                (q176 q183 :) :); (Oom.pivot _ _ (fun (q178 : Oom.Miss false q175) => q174 q178) q184 :)
                                                              have q187 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                                                              have q188 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                                              have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 (Oom.L (Nat.card E)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                              have q192 := Oom.fuse_pos _ _ _ _ _ _ q191 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q109)
                                                              have q193 := Oom.fuse_left _ _ _ _ _ _ q35 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q125 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                              have q196 := Oom.fuse_neg _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q192
                                                              have q197 := Oom.fuse_left _ _ _ _ _ _ q47 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q111 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                              have q200 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                              have q202 := Oom.fuse_pos _ _ _ _ _ _ q201 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 rfl 2 (@Eq.refl Bool true)))
                                                              have q203 := Oom.fuse_neg _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q202
                                                              have q204 := Oom.fuse_cancel _ _ _ _ _ _ q35 q111 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
                                                              have q206 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q207 := Oom.fuse_pos _ _ _ _ _ _ q206 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                                                              have q208 := Oom.fuse_neg _ _ _ _ _ _ q205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q207
                                                              have q209 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q111 (Oom.dot (Int.ofNat 1) (Oom.L 4) q5)))) (Oom.Miss false q112) _
                                                                (And.left q123) q203 q208
                                                              have q210 := Oom.fuse_cancel _ _ _ _ _ _ q12 q111 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                              have q212 := Oom.fuse_pos _ _ _ _ _ _ q211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q209)
                                                              have q213 := Oom.fuse_left _ _ _ _ _ _ q35 q111 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 q125 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                              have q216 := Oom.fuse_neg _ _ _ _ _ _ q215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q212
                                                              have q217 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU q126)) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                (Int.negSucc 0) q125 q114))) _ q187 q196 q216
                                                              have q223 := fun (q1 : Nat.lt (128 * Nat.card E) q3) => have q141 := (Oom.combine _ _ _ q139 (And.left q140) (And.right (Oom.Laws.L_ltRow _ _ q1)) :);
                                                                have q142 := (Oom.combine _ _ _ q122 (And.right (And.right q123)) q141 :); have q220 := (fun (q218 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q125
                                                                (Oom.dot (Int.negSucc 0) q157 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q157 q125 _ _ rfl) q218) :);
                                                                have q221 := (Oom.combine _ _ _ q172 q173 (Oom.combine _ _ _ q186 q217 q220) :); (Oom.combine _ _ _ q17 (Oom.combine _ _ _ q33 q109 q142) (Oom.combine _ _ _ q154 q155 q221) :)
                                                              exact Nat.le_of_not_gt q223)

lemma Fabric.toll_edges [Finite E] [Finite I] [Finite J] (s : E → I) (t : E → J) :
    (Fabric.edges s t).toll = 128 * Nat.card E := rfl

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
