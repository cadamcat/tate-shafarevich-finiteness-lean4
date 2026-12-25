-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Tree

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical

variable {c : Scale} {α β : Type}

namespace Tree

/-- On given inbox, stays within given state pool. -/
def Stays (pool : Finset (Tree c α)) (x : Inbox c) : Tree c α → Prop
  | leaf a => leaf a ∈ pool
  | node i j s => node i j s ∈ pool ∧ Stays pool x (s (x i j))

lemma Stays.mono {pool pool' : Finset (Tree c α)} (sub : pool ⊆ pool') {x t}
    (h : Stays pool x t) : Stays pool' x t := by
  induction t with
  | leaf => exact sub h
  | node _ _ _ ih => exact ⟨sub h.1, ih _ h.2⟩

/-- State transition from query answer. -/
def next (t : Tree c α) (b : Bool) : Tree c α :=
  match t with
  | .leaf _ => t
  | .node _ _ s => s b

/-- Query index if active. -/
def test : Tree c α → Option (c.Size × Fin c.q)
  | leaf _ => none
  | node i j _ => some (i, j)

/-- Subtrees through depth `n-1`. -/
def hull : ℕ → Tree c α → Finset (Tree c α)
  | 0, _ => ∅
  | n + 1, t => insert t (hull n (t.next false) ∪ hull n (t.next true))

lemma card_hull (n : ℕ) (t : Tree c α) : #(hull n t) < 2 ^ n := by
  induction n generalizing t with
  | zero => simp [hull]
  | succ n ih =>
    rw [hull, pow_succ]
    refine lt_of_le_of_lt ((card_insert_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) 1)) ?_
    have := ih (t.next false)
    have := ih (t.next true)
    omega

/-- For querying `t` before continuing, can augment state pool by the hull to the query
limit. -/
lemma bind_stays {pool : Finset (Tree c β)} {t : Tree c α} {g : α → Tree c β}
    {x n} (sub : hull n (t.bind g) ⊆ pool)
    (ht : t.time x ≤ n) (hg : Stays pool x (g (t.eval x))) :
    Stays pool x (t.bind g) := by
  induction t generalizing n with
  | leaf => exact hg
  | node i j s ih =>
    rw [time] at ht
    cases n with
    | zero => omega
    | succ n =>
      rw [hull] at sub
      obtain ⟨a, e⟩ := insert_subset_iff.mp sub
      obtain ⟨l, r⟩ := union_subset_iff.mp e
      exact ⟨a, ih _ (by cases x i j <;> assumption) (Nat.le_of_succ_le_succ ht) hg⟩

/-- Readout (meaningful at leaves). -/
def value : Tree c SignType → SignType
  | leaf a => a
  | _ => 0

/-- Encode states from given pool. -/
lemma processor (t : Tree c SignType) (pool : Finset (Tree c SignType))
    (card : #pool ≤ 2 ^ c.stateBits) :
    ∃ p : c.Processor, ∀ ar x, t.time x ≤ 8 * ar * c.q → Stays pool x t →
      p.eval ar x = t.eval x := by
  obtain ⟨e⟩ : Nonempty (pool ↪ c.TaskState) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.stateBits c
     have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
     let q4 := Oom.V (c.p ^ shield 4096)
     have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L #pool) (Int.ofNat 1) (Int.ofNat 1) rfl
     let q7 := Oom.L (Fintype.card (Fin q2 → Bool))
     have q8 := Oom.fuse_cancel _ _ _ _ _ _ q6 q7 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
     have q11 := Oom.fuse_right _ _ _ _ _ _ q10 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q12 := Oom.L (2 ^ q2)
     have q13 := Oom.fuse_left _ _ _ _ _ _ q11 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L #pool) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q16 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
     let q17 := Oom.V q2
     have q18 := Oom.fuse_cancel _ _ _ _ _ _ q16 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q20 := Oom.Laws.V_le _ _ (Oom.eq_le q2 _ (@Eq.refl ℕ (c.p ^ shield 4096)))
     have q21 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q17 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))) q20
     have q22 := Oom.fuse_pos _ _ _ _ _ _ q19 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q21
     have q23 := Oom.fuse_left _ _ _ _ _ _ q11 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q12 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q26 := Oom.fuse_neg _ _ _ _ _ _ q25 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q22
     have q27 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q17 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ q2))) q26
     have q28 := Oom.fuse_cancel _ _ _ _ _ _ q16 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q30 := Oom.fuse_pos _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q27)
     have q31 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q30
     have q32 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L #pool) (Oom.dot (Int.ofNat 1) q12 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ card) q31
     have q33 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L #pool) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q35 := Oom.fuse_pos _ _ _ _ _ _ q34 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q32)
     let q37 := Oom.L (Nat.card (Fin q2 → Bool))
     have q38 := Oom.eq_bwd _ _ (@Oom.fcard (Fin q2 → Bool) Pi.instFintype)
     have q40 := fun (q36 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q37 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q38) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q37 q7 _ _ rfl) q36)
     have q41 := Oom.fuse_right _ _ _ _ _ _ q10 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q42 := Oom.fuse_left _ _ _ _ _ _ q41 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q47 := fun (q45 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.negSucc 0) q12 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@card_bits q2)))
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q12 q37 _ _ rfl) q45)
     have q50 := fun (q48 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) q4 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ q2 (@Eq.refl ℕ (c.p ^ shield 4096)))
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q4 q17 _ _ rfl) q48)
     have q51 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q50)
     have q55 := Oom.fuse_left _ _ _ _ _ _ q41 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q58 := Oom.fuse_neg _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q54
     have q59 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) q17 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ q2))) q58
     have q60 := Oom.fuse_cancel _ _ _ _ _ _ q51 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q62 := Oom.fuse_pos _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q59)
     have q63 := Oom.fuse_left _ _ _ _ _ _ q41 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 q37 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q66 := Oom.fuse_neg _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q62
     have q67 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q47 q66)
     have q68 := Oom.fuse_cancel _ _ _ _ _ _ q51 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q70 := Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q67
     have q71 := Oom.fuse_neg _ _ _ _ _ _ q44 rfl rfl rfl false false q70
     have q72 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q40 q71)
     have q73 := Oom.fuse_pos _ _ _ _ _ _ q9 rfl rfl rfl true _ q35 q72
     have q74 := fun (q1 : Nat.lt (Fintype.card (Fin q2 → Bool)) #pool) => And.left (Oom.Laws.L_ltRow _ _ q1) q73
     exact Nat.le_of_not_gt q74)
  let put (u : Tree c SignType) := if h : u ∈ pool then e ⟨u, h⟩ else default
  let get := Function.extend e (fun a => a.val) (fun _ => t)
  have id {u} (h : u ∈ pool) : get (put u) = u := by
    rw [show put u = e ⟨u, h⟩ by simp [put, h]]
    exact e.injective.extend_apply ..
  let p : c.Processor := {
    start := put t
    query := test ∘ get
    step s b := put ((get s).next b)
    finish := value ∘ get }
  refine ⟨p, fun ar x => ?_⟩
  change _ → _ → p.finish (((p.run x)^[8 * ar * c.q]) (put t)) = t.eval x
  generalize 8 * ar * c.q = n
  generalize t = u
  intro h hs
  induction n generalizing u with
  | zero =>
    cases u with
    | node => rw [time] at h; omega
    | leaf =>
      rw [Function.iterate_zero_apply]
      dsimp only [p, Function.comp_apply]
      rw [id hs]
      rfl
  | succ n ih =>
    have step (v) : p.run x v = put ((get v).next
        ((get v).test.elim false fun a => x a.1 a.2)) := rfl
    rw [Function.iterate_succ_apply, step]
    cases u with
    | leaf a =>
      rw [id hs]
      exact ih _ (show (leaf a).time x ≤ n from Nat.zero_le _) hs
    | node i j s =>
      rw [id hs.1]
      exact ih _ (Nat.le_of_succ_le_succ h) hs.2

end Tree

open _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Tree

/-- Scan through laps `I`, contributing values to accumulator (`B` codes its state). Each
lap built by queries (`Read`). On inputs obeying individual and total time bounds the
resulting processor gives the desired value. State count: add at most `2^limit` per
accumulator state per lap. -/
lemma scan {I A B : Type} [Fintype I] [AddCommMonoid A] [Finite B]
    (code : A → B) (step : B → A → B)
    (hstep : ∀ a v, step (code a) v = code (a + v))
    (finish : B → SignType)
    (f : I → Inbox c → A) (time : I → Inbox c → ℕ)
    (h : ∀ i, Read (f i) (time i))
    (limit : ℕ) (small : (1 + Nat.card I * 2 ^ limit) * Nat.card B ≤ 2 ^ c.stateBits) :
    ∃ p : c.Processor, ∀ ar x, (∀ i, time i x ≤ limit) →
      (∑ i, time i x) ≤ 8 * ar * c.q →
      p.eval ar x = finish (code (∑ i, f i x)) := by
  let := Fintype.ofFinite B
  have aux (s : Finset I) :
      ∃ (t : B → Tree c SignType) (p : Finset (Tree c SignType)),
        #p ≤ (1 + #s * 2 ^ limit) * Fintype.card B ∧
        ∀ a x, (∀ i, time i x ≤ limit) →
          (t (code a)).eval x = finish (code (a + ∑ i ∈ s, f i x)) ∧
          (t (code a)).time x ≤ ∑ i ∈ s, time i x ∧
          Stays p x (t (code a)) := by
    induction s using Finset.induction_on with
    | empty =>
      let t (b : B) : Tree c SignType := leaf (finish b)
      refine ⟨t, univ.image t, ?_, fun a x _ => ?_⟩
      · simpa using (card_image_le (s := univ) (f := t))
      · rw [sum_empty, sum_empty, add_zero]
        exact ⟨rfl, le_rfl, mem_image_of_mem _ (mem_univ (code a))⟩
    | @insert i s hi ih =>
      obtain ⟨t, p, cnt, ht⟩ := ih
      obtain ⟨u, hu⟩ := h i
      let v (b : B) := u.bind fun y => t (step b y)
      let d := univ.biUnion fun b => hull limit (v b)
      refine ⟨v, p ∪ d, ?_, fun a x hx => ?_⟩
      · have dc : #d ≤ ∑ _ : B, 2 ^ limit :=
          card_biUnion_le.trans (sum_le_sum fun _ _ => (card_hull ..).le)
        rw [sum_const, card_univ, smul_eq_mul] at dc
        refine (card_union_le ..).trans ((Nat.add_le_add cnt dc).trans ?_)
        rw [card_insert_of_notMem hi]
        apply le_of_eq
        ring
      · obtain ⟨e, r, w⟩ := ht (a + f i x) x hx
        rw [sum_insert hi, sum_insert hi, ← add_assoc]
        dsimp only [v]
        rw [eval_bind, time_bind, (hu x).1, hstep, add_comm (Tree.time x _)]
        refine ⟨e, Nat.add_le_add (hu x).2 r, bind_stays ?_ ((hu x).2.trans (hx i)) ?_⟩
        · intro z hz
          exact mem_union_right _ (mem_biUnion.mpr ⟨code a, mem_univ _, hz⟩)
        · rw [(hu x).1, hstep]
          exact w.mono subset_union_left
  obtain ⟨t, pool, cnt, ht⟩ := aux univ
  obtain ⟨p, hp⟩ := processor (t (code 0)) pool (cnt.trans (by
    simpa [Nat.card_eq_fintype_card] using small))
  refine ⟨p, fun ar x hx hr => ?_⟩
  obtain ⟨e, r, w⟩ := ht 0 x hx
  rw [hp _ _ (r.trans hr) w, e, zero_add]

end OAI.NumberTheory.HeckeWeil.Flats.Press
