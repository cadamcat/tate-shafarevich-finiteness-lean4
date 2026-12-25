-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Compact

/-!
# Programmable relations

A Fabric is the payload-carrying part of our matchings: given knobs it
applies a relation to a set (forwards and backwards) cheaply.

We keep it separate from compiling the matching (determining knobs).
Thus we can use static layouts, arbitrary payload widths, and e.g.
pay for compiling once per batch of bits transported.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {I J K : Type}

/-- Relation. -/
structure Link (I J : Type) where
  pairs : I → J → Prop

namespace Link

def flip (r : Link I J) : Link J I := ⟨fun j i => r.pairs i j⟩

/-- Set-image. -/
def post (r : Link I J) (x : I → Prop) : J → Prop :=
  fun j => ∃ i, r.pairs i j ∧ x i

/-- Set-image along converse. -/
def pre (r : Link I J) (y : J → Prop) : I → Prop :=
  fun i => ∃ j, r.pairs i j ∧ y j

def dom (r : Link I J) (i : I) := ∃ j, r.pairs i j

def ran (r : Link I J) (j : J) := ∃ i, r.pairs i j

/-- Sequential composition. -/
def seq (r : Link I J) (s : Link J K) : Link I K :=
  ⟨fun i k => ∃ j, r.pairs i j ∧ s.pairs j k⟩

/-- Union. -/
def join (r s : Link I J) : Link I J :=
  ⟨fun i j => r.pairs i j ∨ s.pairs i j⟩

lemma post_seq (r : Link I J) (s : Link J K) (x) :
    (r.seq s).post x = s.post (r.post x) := by
  funext k
  apply propext
  exact ⟨fun ⟨i, ⟨j, h, g⟩, e⟩ => ⟨j, g, i, h, e⟩, fun ⟨j, g, i, h, e⟩ => ⟨i, ⟨j, h, g⟩, e⟩⟩

lemma pre_seq (r : Link I J) (s : Link J K) (z) :
    (r.seq s).pre z = r.pre (s.pre z) := by
  funext i
  apply propext
  exact ⟨fun ⟨k, ⟨j, h, g⟩, e⟩ => ⟨j, h, k, g, e⟩, fun ⟨j, h, k, g, e⟩ => ⟨k, ⟨j, h, g⟩, e⟩⟩

lemma post_join (r s : Link I J) (x) :
    (r.join s).post x = fun j => r.post x j ∨ s.post x j := by
  funext; simp [post, join, or_and_right, exists_or]

lemma pre_join (r s : Link I J) (y) :
    (r.join s).pre y = fun i => r.pre y i ∨ s.pre y i :=
  post_join r.flip s.flip y

/-- Partial matching. -/
structure Matching (r : Link I J) : Prop where
  right_unique : ∀ {i j j'}, r.pairs i j → r.pairs i j' → j = j'
  left_unique : ∀ {i i' j}, r.pairs i j → r.pairs i' j → i = i'

/-- Matching of precisely these masks. -/
structure Matches (r : Link I J) (a : I → Prop) (b : J → Prop) : Prop where
  matching : r.Matching
  dom : r.dom = a
  ran : r.ran = b

variable {r : Link I J} {a : I → Prop} {b : J → Prop}

lemma Matching.flip (hr : r.Matching) : r.flip.Matching :=
  ⟨fun h g => hr.left_unique h g, fun h g => hr.right_unique h g⟩

lemma Matches.flip (hr : r.Matches a b) : r.flip.Matches b a :=
  ⟨hr.matching.flip, hr.ran, hr.dom⟩

lemma Matching.pop (hr : r.Matching) : pop r.dom = pop r.ran := by
  let f (i : Subtype r.dom) : Subtype r.ran :=
    ⟨i.2.choose, i, i.2.choose_spec⟩
  let g (j : Subtype r.ran) : Subtype r.dom :=
    ⟨j.2.choose, j, j.2.choose_spec⟩
  apply Nat.card_congr
  exact ⟨f, g,
    fun i => Subtype.ext (hr.left_unique (f i).2.choose_spec i.2.choose_spec),
    fun j => Subtype.ext (hr.right_unique (g j).2.choose_spec j.2.choose_spec)⟩

lemma Matching.seq (hr : r.Matching) {s : Link J K} (hs : s.Matching) :
    (r.seq s).Matching where
  right_unique := by
    rintro i k k' ⟨j, a, b⟩ ⟨j', a', b'⟩
    cases hr.right_unique a a'
    exact hs.right_unique b b'
  left_unique := by
    rintro i i' k ⟨j, a, b⟩ ⟨j', a', b'⟩
    cases hs.left_unique b b'
    exact hr.left_unique a a'

lemma Matches.seq (hr : r.Matches a b) {s : Link J K} {c} (hs : s.Matches b c) :
    (r.seq s).Matches a c where
  matching := hr.matching.seq hs.matching
  dom := by
    rw [← hr.dom]
    ext i
    refine ⟨fun ⟨k, j, p, _⟩ => ⟨j, p⟩, ?_⟩
    rintro ⟨j, p⟩
    have : s.dom j := by rw [hs.dom, ← hr.ran]; exact ⟨i, p⟩
    obtain ⟨k, q⟩ := this
    exact ⟨k, j, p, q⟩
  ran := by
    rw [← hs.ran]
    ext k
    refine ⟨fun ⟨i, j, _, q⟩ => ⟨j, q⟩, ?_⟩
    rintro ⟨j, q⟩
    have : r.ran j := by rw [hr.ran, ← hs.dom]; exact ⟨k, q⟩
    obtain ⟨i, p⟩ := this
    exact ⟨i, j, p, q⟩

private lemma Matching.right_join (hr : r.Matching) {s : Link I J} (hs : s.Matching)
    (disj : ∀ i, s.dom i → ¬ r.dom i) {i j j'}
    (h : (r.join s).pairs i j) (g : (r.join s).pairs i j') : j = j' := by
  rcases h with h | h <;> rcases g with g | g
  · exact hr.right_unique h g
  · exact (disj _ ⟨_, g⟩ ⟨_, h⟩).elim
  · exact (disj _ ⟨_, h⟩ ⟨_, g⟩).elim
  · exact hs.right_unique h g

private lemma dom_fill {s : Link I J} (hr : r.dom ≤ a)
    (hs : s.dom = fun i => a i ∧ ¬ r.dom i) :
    (r.join s).dom = a := by
  ext i
  simp only [dom, join, exists_or]
  change r.dom i ∨ s.dom i ↔ _
  rw [hs]
  by_cases h : r.dom i
  · simp [h, hr i h]
  · simp [h]

/-- Fill the misses of a matching. -/
lemma Matching.fill (hr : r.Matching) (ha : r.dom ≤ a) (hb : r.ran ≤ b)
    {s : Link I J}
    (hs : s.Matches (fun i => a i ∧ ¬ r.dom i) (fun j => b j ∧ ¬ r.ran j)) :
    (r.join s).Matches a b where
  matching :=
    { right_unique := fun h g =>
        hr.right_join hs.matching (by rw [hs.dom]; exact fun _ => And.right) h g
      left_unique := fun h g =>
        hr.flip.right_join hs.flip.matching (by rw [hs.flip.dom]; exact fun _ => And.right) h g }
  dom := dom_fill ha hs.dom
  ran := dom_fill (r := r.flip) hb hs.flip.dom

end Link

/-- Programmable relation, applicable at given toll per bit. -/
structure Fabric (I J : Type) where
  Knob : Type
  [bus : Bus Knob]
  get : Knob → Link I J
  toll : ℕ
  post : Gates (fun p : Knob × (I → Prop) => (get p.1).post p.2) toll
  pre : Gates (fun p : Knob × (J → Prop) => (get p.1).pre p.2) toll

attribute [instance] Fabric.bus

namespace Fabric

lemma dom (f : Fabric I J) :
    Gates (fun k => (f.get k).dom) f.toll := by
  have e : ∀ k, (f.get k).dom = (f.get k).pre (fun _ => True) := by
    intro; funext; simp [Link.dom, Link.pre]
  simp only [e]
  (suffices q0 : 0 + 0 + f.toll ≤ f.toll from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Cost.const f.Knob (J → Prop) instBusForall (Deck.own f.Knob) (fun x => True)
      have q2 := @Cost.pair _ _ _ _ _ _ _ _ (fun s => s) _ (@Cost.own f.Knob f.bus) q1
      exact Cost.le (Cost.map q2 (@pre I J f)) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + f.toll))
                                                      have q3 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                      have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                      have q5 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q6 := Oom.fuse_cancel _ _ _ _ _ _ q5 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q7 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                      have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                      have q11 := Oom.fuse_pos _ _ _ _ _ _ q10 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                      have q12 := Oom.fuse_neg _ _ _ _ _ _ q7 rfl rfl rfl false false q11
                                                      have q13 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q14 := Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                      have q15 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q14
                                                      have q16 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                        (And.right q3) q12 q15
                                                      have q17 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q19 := Oom.fuse_pos _ _ _ _ _ _ q18 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q16)
                                                      let q20 := Oom.L (0 + 0 + f.toll)
                                                      let q21 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.ofNat 1) (Oom.L f.toll) Oom.dotZ))
                                                      have q22 := Oom.FM.Forward.constImp (Oom.Miss false q21) _ q19
                                                      have q26 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L f.toll) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q31 := fun (q1 : Nat.lt f.toll (0 + 0 + f.toll)) => have q25 := (fun (q23 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.negSucc 0)
                                                        (Oom.L f.toll) Oom.dotZ)))) => And.left (@Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q20 _ _ rfl) q23) :); have q29 := (Oom.fuse_pos _ _ _ _ _ _ q28
                                                        (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q25) :);
                                                        (Oom.FM.Forward.lift2 (Oom.Miss false q21) _ _ (And.right (And.right q2)) (@Oom.FM.Forward.trivialImp _) q22 q29 :)
                                                      exact Nat.le_of_not_gt q31)

lemma ran (f : Fabric I J) :
    Gates (fun k => (f.get k).ran) f.toll := by
  have e : ∀ k, (f.get k).ran = (f.get k).post (fun _ => True) := by
    intro; funext; simp [Link.ran, Link.post]
  simp only [e]
  (suffices q0 : 0 + 0 + f.toll ≤ f.toll from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Cost.const f.Knob (I → Prop) instBusForall (Deck.own f.Knob) (fun x => True)
      have q2 := @Cost.pair _ _ _ _ _ _ _ _ (fun s => s) _ (@Cost.own f.Knob f.bus) q1
      exact Cost.le (Cost.map q2 (@post I J f)) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                       have q2 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + f.toll))
                                                       have q3 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                       have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                       have q5 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                       have q6 := Oom.fuse_cancel _ _ _ _ _ _ q5 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                       have q7 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                       have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                       have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                       have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                       have q11 := Oom.fuse_pos _ _ _ _ _ _ q10 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                       have q12 := Oom.fuse_neg _ _ _ _ _ _ q7 rfl rfl rfl false false q11
                                                       have q13 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                       have q14 := Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                       have q15 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q14
                                                       have q16 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                         (And.right q3) q12 q15
                                                       have q17 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                       have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                       have q19 := Oom.fuse_pos _ _ _ _ _ _ q18 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q16)
                                                       let q20 := Oom.L (0 + 0 + f.toll)
                                                       let q21 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.ofNat 1) (Oom.L f.toll) Oom.dotZ))
                                                       have q22 := Oom.FM.Forward.constImp (Oom.Miss false q21) _ q19
                                                       have q26 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L f.toll) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                       have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                       have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                       have q31 := fun (q1 : Nat.lt f.toll (0 + 0 + f.toll)) => have q25 := (fun (q23 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.negSucc 0)
                                                         (Oom.L f.toll) Oom.dotZ)))) => And.left (@Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q20 _ _ rfl) q23) :); have q29 := (Oom.fuse_pos _ _ _ _ _ _ q28
                                                         (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q25) :);
                                                         (Oom.FM.Forward.lift2 (Oom.Miss false q21) _ _ (And.right (And.right q2)) (@Oom.FM.Forward.trivialImp _) q22 q29 :)
                                                       exact Nat.le_of_not_gt q31)

@[implicit_reducible]
def flip (f : Fabric I J) : Fabric J I where
  Knob := f.Knob
  get k := (f.get k).flip
  toll := f.toll
  post := f.pre
  pre := f.post

@[implicit_reducible]
def seq (f : Fabric I J) (g : Fabric J K) : Fabric I K where
  Knob := f.Knob × g.Knob
  get k := (f.get k.1).seq (g.get k.2)
  toll := f.toll + g.toll
  post := by
    simp only [Link.post_seq]
    (suffices q0 : 0 + (0 + 0 + f.toll) + g.toll ≤ f.toll + g.toll from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Cost.own ((f.Knob × g.Knob) × (I → Prop)) instBusProd
        have q2 := Cost.fst (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q1)
        have q3 := Cost.pair q2 (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q1)
        have q4 := Cost.snd (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q1)
        have q5 := Cost.map (Cost.pair q4 (Cost.map q3 (@post I J f))) (@post J K g)
        exact Cost.le q5 q0)); (set_option backward.isDefEq.respectTransparency false in
                                let q2 := f.toll + g.toll
                                let q3 := 0 + (0 + 0 + f.toll)
                                let q4 := q3 + g.toll
                                have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                let q6 := Oom.V f.toll
                                have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                let q8 := Oom.V g.toll
                                have q9 := Oom.fuse_cancel _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                let q10 := Oom.V q3
                                have q11 := Oom.fuse_left _ _ _ _ _ _ q9 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                let q12 := Oom.V q4
                                have q13 := Oom.fuse_cancel _ _ _ _ _ _ q11 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q15 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                let q20 := Oom.V (0 + 0 + f.toll)
                                have q22 := fun (q19 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl
                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q10 _ _ _ (@Oom.Order.step _ _ _ q20 _ _ rfl) rfl) q19)
                                have q23 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q24 := Oom.fuse_left _ _ _ _ _ _ q23 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q10 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q27 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q29 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 0)))
                                have q30 := Oom.fuse_pos _ _ _ _ _ _ q28 rfl rfl rfl true _ Oom.miss_zero q29
                                have q31 := Oom.fuse_cancel _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q32 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q37 := fun (q35 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0)) (Oom.dot (Int.ofNat 2) (Oom.V 0) Oom.dotZ)))) => Oom.Laws.V_add_up _ _ _ rfl
                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q35)
                                have q38 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                have q39 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.V 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                                have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.V (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q42 := Oom.fuse_neg _ _ _ _ _ _ q41 rfl rfl rfl false false q30
                                have q43 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q37 q42)
                                have q44 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q46 := Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q43
                                have q47 := Oom.fuse_neg _ _ _ _ _ _ q34 rfl rfl rfl false false q46
                                have q48 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0)) (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))))) _
                                  (@Oom.Laws.V_add_up _ _ _ rfl) q47
                                have q49 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q52 := Oom.fuse_pos _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q30 (Oom.FM.Forward.toHolds _ _ q48)
                                have q53 := Oom.fuse_neg _ _ _ _ _ _ q26 rfl rfl rfl false false q52
                                have q54 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q22 q53)
                                have q55 := Oom.fuse_pos _ _ _ _ _ _ q18 rfl rfl rfl true _ Oom.miss_zero q54
                                have q56 := Oom.fuse_neg _ _ _ _ _ _ q14 rfl rfl rfl false false q55
                                have q57 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                let q62 := Oom.V q2
                                have q65 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q66 := Oom.fuse_right _ _ _ _ _ _ q65 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q67 := Oom.fuse_left _ _ _ _ _ _ q66 q62 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) rfl
                                have q72 := fun (q70 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q62 (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))))) => Oom.Laws.V_add_lo _ _ _ rfl
                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q62 _ _ _ (@Oom.Order.step _ _ q6 q8 _ _ rfl) rfl) q70)
                                have q73 := Oom.fuse_cancel _ _ _ _ _ _ q58 q62 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q75 := Oom.fuse_pos _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q72)
                                have q76 := Oom.fuse_neg _ _ _ _ _ _ q69 rfl rfl rfl false false q75
                                have q80 := fun (q1 : Nat.lt q2 q4) => have q64 := (fun (q61 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) q62 Oom.dotZ)))) => Oom.Laws.V_lt _ _ q1
                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q62 q12 _ _ rfl) q61) :); have q77 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q64 q76) :);
                                  have q78 := (Oom.fuse_pos _ _ _ _ _ _ q60 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q77 :);
                                  (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ))))) _ (Oom.Laws.V_add_up _ _ _
                                     (@Eq.refl ℕ q4)) q56 q78 :)
                                exact Nat.le_of_not_gt q80)
  pre := by
    simp only [Link.pre_seq]
    (suffices q0 : 0 + (0 + 0 + g.toll) + f.toll ≤ f.toll + g.toll from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Cost.own ((f.Knob × g.Knob) × (K → Prop)) instBusProd
        have q2 := Cost.snd (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q1)
        have q3 := Cost.pair q2 (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q1)
        have q4 := Cost.fst (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q1)
        have q5 := Cost.map (Cost.pair q4 (Cost.map q3 (@pre J K g))) (@pre I J f)
        exact Cost.le q5 q0)); (set_option backward.isDefEq.respectTransparency false in
                                let q2 := f.toll + g.toll
                                let q3 := 0 + (0 + 0 + g.toll)
                                let q4 := q3 + f.toll
                                have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                let q6 := Oom.V f.toll
                                have q7 := Oom.fuse_cancel _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                let q8 := Oom.V g.toll
                                have q9 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                let q10 := Oom.V q3
                                have q11 := Oom.fuse_left _ _ _ _ _ _ q9 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                let q12 := Oom.V q4
                                have q13 := Oom.fuse_cancel _ _ _ _ _ _ q11 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q15 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                let q20 := Oom.V (0 + 0 + g.toll)
                                have q22 := fun (q19 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.ofNat 1) (Oom.V 0) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl
                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q10 _ _ _ (@Oom.Order.step _ _ _ q20 _ _ rfl) rfl) q19)
                                have q23 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q24 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q25 := Oom.fuse_left _ _ _ _ _ _ q24 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q10 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q28 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q30 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 0)))
                                have q31 := Oom.fuse_pos _ _ _ _ _ _ q29 rfl rfl rfl true _ Oom.miss_zero q30
                                have q32 := Oom.fuse_cancel _ _ _ _ _ _ q5 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q33 := Oom.fuse_left _ _ _ _ _ _ q32 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q38 := fun (q36 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0)) (Oom.dot (Int.ofNat 2) (Oom.V 0) Oom.dotZ)))) => Oom.Laws.V_add_up _ _ _ rfl
                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q36)
                                have q39 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                have q40 := Oom.fuse_left _ _ _ _ _ _ q39 (Oom.V 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                                have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.V (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q43 := Oom.fuse_neg _ _ _ _ _ _ q42 rfl rfl rfl false false q31
                                have q44 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q38 q43)
                                have q45 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                have q47 := Oom.fuse_pos _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q44
                                have q48 := Oom.fuse_neg _ _ _ _ _ _ q35 rfl rfl rfl false false q47
                                have q49 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.ofNat 1) (Oom.V (0 + 0)) (Oom.dot (Int.ofNat 1) q8 Oom.dotZ))))) _
                                  (@Oom.Laws.V_add_up _ _ _ rfl) q48
                                have q50 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q53 := Oom.fuse_pos _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q31 (Oom.FM.Forward.toHolds _ _ q49)
                                have q54 := Oom.fuse_neg _ _ _ _ _ _ q27 rfl rfl rfl false false q53
                                have q55 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q22 q54)
                                have q56 := Oom.fuse_pos _ _ _ _ _ _ q18 rfl rfl rfl true _ Oom.miss_zero q55
                                have q57 := Oom.fuse_neg _ _ _ _ _ _ q14 rfl rfl rfl false false q56
                                have q58 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                let q63 := Oom.V q2
                                have q66 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q67 := Oom.fuse_right _ _ _ _ _ _ q66 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q68 := Oom.fuse_left _ _ _ _ _ _ q67 q63 (Int.negSucc 0) (Int.negSucc 0) rfl
                                have q69 := Oom.fuse_cancel _ _ _ _ _ _ q68 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) rfl
                                have q73 := fun (q71 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q63 (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))))) => Oom.Laws.V_add_lo _ _ _ rfl
                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q63 _ _ _ (@Oom.Order.step _ _ q6 q8 _ _ rfl) rfl) q71)
                                have q74 := Oom.fuse_cancel _ _ _ _ _ _ q59 q63 (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                have q76 := Oom.fuse_pos _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q73)
                                have q77 := Oom.fuse_neg _ _ _ _ _ _ q70 rfl rfl rfl false false q76
                                have q81 := fun (q1 : Nat.lt q2 q4) => have q65 := (fun (q62 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) q63 Oom.dotZ)))) => Oom.Laws.V_lt _ _ q1
                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q63 q12 _ _ rfl) q62) :); have q78 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q65 q77) :);
                                  have q79 := (Oom.fuse_pos _ _ _ _ _ _ q61 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q78 :);
                                  (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))))) _ (Oom.Laws.V_add_up _ _ _
                                     (@Eq.refl ℕ q4)) q57 q79 :)
                                exact Nat.le_of_not_gt q81)

set_option maxHeartbeats 4000000 in
@[implicit_reducible]
def join [Finite I] [Finite J] (f g : Fabric I J) : Fabric I J where
  Knob := f.Knob × g.Knob
  get k := (f.get k.1).join (g.get k.2)
  toll := 256 * (f.toll + g.toll + Nat.card I + Nat.card J)
  post := by
    simp only [Link.post_join]
    change Gates (fun p : (f.Knob × g.Knob) × _ =>
      let a := (f.get p.1.1).post p.2
      let b := (g.get p.1.2).post p.2
      fun j => a j ∨ b j) _
    (suffices q0 : OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + f.toll + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + g.toll + tally fun (i : J) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
       (nat_lit 1)) ≤ OfNat.ofNat (nat_lit 256) * (f.toll + g.toll + Nat.card I + Nat.card J) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q1 := @Cost.own ((f.Knob × g.Knob) × (I → Prop)) instBusProd
        have q2 := Cost.fst (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q1)
        have q3 := Cost.pair q2 (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q1)
        have q4 := @Cost.weaken _ _ _ (J → Prop) _ instBusForall _ (fun s => s) q1 (fun s => Link.post (f.get s.1.1) s.2)
        have q5 := Cost.map (Cost.pair (Cost.snd (Cost.fst q4)) (Cost.snd q4)) (@post I J g)
        have q7 := @Cost.last ((f.Knob × g.Knob) × (I → Prop)) (J → Prop) instBusForall (Deck.own ((f.Knob × g.Knob) × (I → Prop))) (fun s => Link.post (f.get s.1.1) s.2)
        have q8 := @Cost.weaken _ _ _ (J → Prop) _ instBusForall _ _ q7 (fun s => Link.post (g.get s.1.2) s.2)
        have q9 := @Cost.last ((f.Knob × g.Knob) × (I → Prop)) (J → Prop) instBusForall (Deck.add (Deck.own ((f.Knob × g.Knob) × (I → Prop))) fun s => Link.post (f.get s.1.1) s.2) (fun s => Link.post (g.get s.1.2) s.2)
        have q11 := fun (q6 : J) => Cost.map (Cost.pair (Cost.eval q8 q6) (Cost.eval q9 q6)) Gates.orProp
        have q12 := Cost.bind (Cost.map q3 (@post I J f)) (Cost.bind q5 (@Cost.lam _ _ _ qi1 _ _ _ _ q11))
        exact Cost.le q12 q0)); (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1
                                 let q2 := f.toll + g.toll
                                 let q3 := q2 + Nat.card I + Nat.card J
                                 let q4 := 256 * q3
                                 let q5 := tally fun (i : J) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)
                                 let q6 := 0 + 0 + g.toll + q5
                                 let q7 := 0 + 0 + f.toll + q6
                                 let q9 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.card J)) Oom.dotZ
                                 let q10 := Oom.dot (Int.negSucc 5) Oom.dotU q9
                                 let q12 := Oom.dot (Int.negSucc 0) (Oom.L (Nat.card J)) Oom.dotZ
                                 let q13 := Oom.dot (Int.negSucc 0) Oom.dotU q12
                                 have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 7)
                                 have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L (Nat.card J)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.negSucc 0) (Int.negSucc 5) (Int.negSucc 0) rfl
                                 have q22 := fun (q8 : Oom.Miss true q10 → False) (q11 : Oom.Miss false q13 → False) => have q20 := (fun (q15 : Oom.Holds true q10) => have q19 := (Oom.fuse_pos _ _ _ _ _ _ q18 rfl rfl rfl false _
                                   (Oom.miss_neg true (Int.negSucc 0) rfl) q15 :); (q11 q19 :) :); (Oom.pivot _ _ (fun (q14 : Oom.Miss true q10) => q8 q14) q20 :)
                                 let q24 := Oom.dot (Int.ofNat 0) Oom.dotU q9
                                 have q29 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                 have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.L (Nat.card J)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q35 := fun (q23 : Oom.Miss false q24 → False) (q25 : Oom.Miss false q13 → Oom.Miss true q10 → False) (q26 : Oom.Miss true q10) => have q33 := (fun (q28 : Oom.Holds false q24) =>
                                   have q32 := (Oom.fuse_pos _ _ _ _ _ _ q31 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q28 :); (q25 q32 q26 :) :); (Oom.pivot _ _ (fun (q27 : Oom.Miss false q24) => q23 q27) q33 :)
                                 let q37 := Oom.L f.toll
                                 let q38 := Oom.dot (Int.ofNat 1) q37 Oom.dotZ
                                 let q39 := Oom.dot (Int.ofNat 0) Oom.dotU q38
                                 let q41 := Oom.dot (Int.negSucc 0) q37 Oom.dotZ
                                 let q42 := Oom.dot (Int.negSucc 0) Oom.dotU q41
                                 have q46 := Oom.fuse_cancel _ _ _ _ _ _ q29 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q51 := fun (q36 : Oom.Miss false q24 → Oom.Miss false q39 → False) (q40 : Oom.Miss false q42 → Oom.Miss false q24 → False) (q43 : Oom.Miss false q24) => have q49 := (fun (q45 : Oom.Holds false q39) =>
                                   have q48 := (Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q45 :); (q40 q48 q43 :) :); (Oom.pivot _ _ (fun (q44 : Oom.Miss false q39) => q36 q43 q44) q49 :)
                                 let q53 := Oom.L g.toll
                                 let q54 := Oom.dot (Int.ofNat 1) q53 Oom.dotZ
                                 let q55 := Oom.dot (Int.ofNat 0) Oom.dotU q54
                                 let q57 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q53 Oom.dotZ)
                                 have q63 := Oom.fuse_cancel _ _ _ _ _ _ q29 q53 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q67 := fun (q52 : Oom.Miss false q24 → Oom.Miss false q55 → Oom.Miss false q39 → False) (q56 : Oom.Miss false q57 → Oom.Miss false q24 → Oom.Miss false q39 → False) (q58 : Oom.Miss false q24)
                                   (q59 : Oom.Miss false q39) => have q61 := (fun (q60 : Oom.Miss false q55) => q52 q58 q60 q59 :); have q66 := (fun (q62 : Oom.Holds false q55) =>
                                   have q65 := (Oom.fuse_pos _ _ _ _ _ _ q64 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q62 :); (q56 q65 q58 q59 :) :); (Oom.pivot _ _ q61 q66 :)
                                 let q69 := Oom.L (0 + 0 + f.toll)
                                 let q70 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q69 q38)
                                 let q72 := Oom.dot (Int.ofNat 1) q69 Oom.dotZ
                                 let q73 := Oom.dot (Int.ofNat 0) Oom.dotU q72
                                 have q79 := Oom.fuse_right _ _ _ _ _ _ q29 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 q69 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q85 := fun (q68 : Oom.Miss false q70 → False) (q71 : Oom.Miss false q24 → Oom.Miss false q55 → Oom.Miss false q73 → False) (q74 : Oom.Miss false q24) (q75 : Oom.Miss false q55)
                                   (q76 : Oom.Miss false q39) => have q83 := (fun (q78 : Oom.Holds false q70) => have q82 := (Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q76 q78 :);
                                   (q71 q74 q75 q82 :) :); (Oom.pivot _ _ (fun (q77 : Oom.Miss false q70) => q68 q77) q83 :)
                                 have q86 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + f.toll))
                                 have q87 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                 have q88 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                 have q89 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q92 := Oom.fuse_neg _ _ _ _ _ _ q91 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q29 _ _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl)))
                                 have q93 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q95 := Oom.fuse_pos _ _ _ _ _ _ q94 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                 have q96 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q95
                                 have q97 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q87) q92 q96
                                 have q98 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q100 := Oom.fuse_pos _ _ _ _ _ _ q99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q97)
                                 have q101 := Oom.FM.Forward.constImp (Oom.Miss false q70) _ q100
                                 have q102 := Oom.FM.Forward.lift2 (Oom.Miss false q70) _ _ (And.right (And.right q86)) (@Oom.FM.Forward.trivialImp _) q101
                                 let q104 := Oom.L (0 + 0 + g.toll)
                                 let q105 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q104 q54)
                                 let q107 := Oom.dot (Int.ofNat 1) q104 Oom.dotZ
                                 let q108 := Oom.dot (Int.ofNat 0) Oom.dotU q107
                                 have q114 := Oom.fuse_right _ _ _ _ _ _ q29 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q104 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q120 := fun (q103 : Oom.Miss false q105 → False) (q106 : Oom.Miss false q24 → Oom.Miss false q108 → Oom.Miss false q73 → False) (q109 : Oom.Miss false q24) (q110 : Oom.Miss false q55)
                                   (q111 : Oom.Miss false q73) => have q118 := (fun (q113 : Oom.Holds false q105) => have q117 := (Oom.fuse_pos _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q110 q113 :); (q106 q109 q117 q111 :) :); (Oom.pivot _ _ (fun (q112 : Oom.Miss false q105) => q103 q112) q118 :)
                                 have q121 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + g.toll))
                                 have q122 := Oom.FM.Forward.lift2 (Oom.Miss false q105) _ _ (And.right (And.right q121)) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q100)
                                 let q124 := Oom.L q5
                                 let q125 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q124 q9)
                                 let q127 := Oom.dot (Int.ofNat 1) q124 Oom.dotZ
                                 let q128 := Oom.dot (Int.ofNat 0) Oom.dotU q127
                                 have q134 := Oom.fuse_right _ _ _ _ _ _ q29 (Oom.L (Nat.card J)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q135 := Oom.fuse_cancel _ _ _ _ _ _ q134 q124 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q140 := fun (q123 : Oom.Miss false q125 → False) (q126 : Oom.Miss false q128 → Oom.Miss false q108 → Oom.Miss false q73 → False) (q129 : Oom.Miss false q24) (q130 : Oom.Miss false q108)
                                   (q131 : Oom.Miss false q73) => have q138 := (fun (q133 : Oom.Holds false q125) => have q137 := (Oom.fuse_pos _ _ _ _ _ _ q136 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q129 q133 :); (q126 q137 q130 q131 :) :); (Oom.pivot _ _ (fun (q132 : Oom.Miss false q125) => q123 q132) q138 :)
                                 have q141 := Oom.fuse_right _ _ _ _ _ _ q88 (Oom.L (Nat.card J)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 let q142 := @Oom.L (@Finset.sum J ℕ _ (@Finset.univ J (Fintype.ofFinite J)) (fun i => 0 + 0 + 1))
                                 have q143 := Oom.fuse_left _ _ _ _ _ _ q141 q142 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q124 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 let q147 := peak fun (i : J) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)
                                 let q148 := Oom.L (Nat.card J * q147)
                                 let q149 := Oom.L q147
                                 have q152 := fun (q146 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q148 (Oom.dot (Int.ofNat 1) q149 q9)))) (q150 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q148 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q147 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q148 _ _ _ (@Oom.Order.step _ _ _ q149 _ q9 rfl) rfl) q146) q150
                                 have q153 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.L (Nat.card J)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q154 := Oom.fuse_left _ _ _ _ _ _ q153 q149 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q148 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q158 := peak_le (fun (q157 : J) => Nat.le_refl (0 + 0 + 1))
                                 have q159 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 1)))
                                 have q160 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 (Oom.L (0 + 0 + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q163 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q165 := Oom.fuse_pos _ _ _ _ _ _ q164 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                 have q166 := Oom.fuse_neg _ _ _ _ _ _ q162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q165
                                 have q167 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ _ (And.right q159) q166
                                   (@Oom.FM.Forward.constImp _ _ q100)
                                 have q168 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.L (0 + 0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q170 := Oom.fuse_pos _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q167)
                                 have q171 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L (0 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 q149 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q174 := Oom.fuse_neg _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q170
                                 have q175 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q149 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 1)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q158) q174
                                 have q176 := Oom.fuse_cancel _ _ _ _ _ _ q29 q149 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q178 := Oom.fuse_pos _ _ _ _ _ _ q177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q175)
                                 have q179 := Oom.fuse_neg _ _ _ _ _ _ q156 rfl rfl rfl false false q178
                                 have q180 := Oom.fuse_cancel _ _ _ _ _ _ q141 q148 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q182 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q183 := Oom.fuse_pos _ _ _ _ _ _ q182 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                                 have q184 := Oom.fuse_neg _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q183
                                 have q185 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q152 q179 q184)
                                 have q186 := Oom.fuse_cancel _ _ _ _ _ _ q30 q148 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q188 := Oom.fuse_pos _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q185
                                 have q189 := Oom.fuse_left _ _ _ _ _ _ q141 q148 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 q142 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q192 := Oom.fuse_neg _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q188
                                 have q193 := @Oom.sum_bound J (Fintype.ofFinite J) (fun i => 0 + 0 + 1)
                                 have q194 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q142 (Oom.dot (Int.ofNat 1) q148 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q193) q192
                                 have q195 := Oom.fuse_cancel _ _ _ _ _ _ q30 q142 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q197 := Oom.fuse_pos _ _ _ _ _ _ q196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q194)
                                 have q198 := Oom.fuse_neg _ _ _ _ _ _ q145 rfl rfl rfl false false q197
                                 have q199 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q124 (Oom.dot (Int.ofNat 1) q142 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q5 _ (@Oom.eq_le q5 _ rfl)) q198
                                 let q201 := Oom.L q6
                                 let q202 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q201 q107)
                                 let q204 := Oom.dot (Int.ofNat 1) q201 Oom.dotZ
                                 have q211 := Oom.fuse_right _ _ _ _ _ _ q29 q104 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 q201 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q216 := fun (q200 : Oom.Miss false q202 → Oom.Miss false q128 → False) (q203 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q204) → Oom.Miss false q73 → False) (q205 : Oom.Miss false q128)
                                   (q206 : Oom.Miss false q108) (q207 : Oom.Miss false q73) => have q209 := (fun (q208 : Oom.Miss false q202) => q200 q208 q205 :); have q215 := (fun (q210 : Oom.Holds false q202) =>
                                   have q214 := (Oom.fuse_pos _ _ _ _ _ _ q213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q206 q210 :); (q203 q214 q207 :) :); (Oom.pivot _ _ q209 q215 :)
                                 have q217 := And.left (And.right (@Oom.Laws.L_add_up _ q5 q6 rfl))
                                 let q219 := Oom.L q7
                                 let q220 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q219 q72)
                                 have q227 := Oom.fuse_right _ _ _ _ _ _ q29 q69 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q219 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q232 := fun (q218 : Oom.Miss false q220 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q204) → False) (q221 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                   (Int.ofNat 1) q219 Oom.dotZ)) → False) (q222 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q204)) (q223 : Oom.Miss false q73) => have q225 := (fun (q224 : Oom.Miss false q220) => q218 q224 q222 :);
                                   have q231 := (fun (q226 : Oom.Holds false q220) => have q230 := (Oom.fuse_pos _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q223 q226 :); (q221 q230 :) :);
                                   (Oom.pivot _ _ q225 q231 :)
                                 have q233 := And.left (And.right (@Oom.Laws.L_add_up _ q6 q7 rfl))
                                 have q245 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
                                 have q246 := Oom.fuse_cancel _ _ _ _ _ _ q245 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 0) rfl
                                 have q250 := fun (q237 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q238 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q57 → Oom.Miss false q24 → Oom.Miss false q39 → False) (q239 : Oom.Miss false q57) (q240 : Oom.Miss false q24) (q241 : Oom.Miss false q39) => have q243 := (fun
                                   (q242 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q237 q242 :); have q249 := (fun (q244 : Oom.Holds false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot
                                   (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => have q248 := (Oom.fuse_pos _ _ _ _ _ _ q247 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q244 :); (q238 q248 q239 q240 q241 :) :);
                                   (Oom.pivot _ _ q243 q249 :)
                                 have q251 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 256) 8 (@Eq.refl Bool true)
                                 let q253 := Oom.L q2
                                 let q254 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q253 (Oom.dot (Int.negSucc 0) q53 Oom.dotZ))
                                 let q256 := Oom.dot (Int.negSucc 0) q253 Oom.dotZ
                                 let q257 := Oom.dot (Int.negSucc 0) Oom.dotU q256
                                 let q258 := Oom.dot (Int.negSucc 0) (Oom.L 256) q54
                                 let q259 := Oom.dot (Int.negSucc 0) q253 q258
                                 have q267 := Oom.fuse_right _ _ _ _ _ _ q29 q53 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 q253 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q271 := Oom.fuse_cancel _ _ _ _ _ _ q29 q53 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q272 := Oom.fuse_left _ _ _ _ _ _ q271 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q273 := Oom.fuse_cancel _ _ _ _ _ _ q272 q253 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q278 := fun (q252 : Oom.Miss false q254 → False) (q255 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q257 → Oom.Miss false q24 → Oom.Miss false q39 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q259) → False) (q260 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q261 : Oom.Miss false q57) (q262 : Oom.Miss false q24) (q263 : Oom.Miss false q39) => have q266 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0)
                                   (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ) rfl q260 :); have q276 := (fun (q265 : Oom.Holds false q254) => have q270 := (Oom.fuse_pos _ _ _ _ _ _ q269 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q261 q265 :); have q275 := (Oom.fuse_pos _ _ _ _ _ _ q274 rfl rfl rfl true _ q260 q265 :); (q255 q266 q270 q262 q263 q275 :) :);
                                   (Oom.pivot _ _ (fun (q264 : Oom.Miss false q254) => q252 q264) q276 :)
                                 have q279 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                 let q281 := Oom.L (q2 + Nat.card I)
                                 let q282 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q281 q256)
                                 let q284 := Oom.dot (Int.negSucc 0) q281 Oom.dotZ
                                 let q285 := Oom.dot (Int.negSucc 0) Oom.dotU q284
                                 let q286 := Oom.dot (Int.negSucc 0) q281 q258
                                 have q294 := Oom.fuse_right _ _ _ _ _ _ q29 q253 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 q281 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q298 := Oom.fuse_left _ _ _ _ _ _ q29 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q299 := Oom.fuse_left _ _ _ _ _ _ q298 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q300 := Oom.fuse_right _ _ _ _ _ _ q299 q253 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 q281 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q306 := fun (q280 : Oom.Miss false q282 → False) (q283 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q285 → Oom.Miss false q24 → Oom.Miss false q39 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q286) → False) (q287 : Oom.Miss false (Oom.dot
                                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q288 : Oom.Miss false q257) (q289 : Oom.Miss false q24) (q290 : Oom.Miss false q39) (q291 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 0) Oom.dotU q259)) => have q304 := (fun (q293 : Oom.Holds false q282) => have q297 := (Oom.fuse_pos _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q288 q293 :); have q303 := (Oom.fuse_pos _ _ _ _ _ _ q302 rfl rfl rfl true _ q291 q293 :); (q283 q287 q297 q289 q290 q303 :) :);
                                   (Oom.pivot _ _ (fun (q292 : Oom.Miss false q282) => q280 q292) q304 :)
                                 have q307 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (q2 + Nat.card I))
                                 let q309 := Oom.L q3
                                 let q310 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q309 q284)
                                 let q312 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q309 Oom.dotZ)
                                 let q313 := Oom.dot (Int.negSucc 0) q309 q258
                                 have q321 := Oom.fuse_right _ _ _ _ _ _ q29 q281 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q325 := Oom.fuse_right _ _ _ _ _ _ q299 q281 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q331 := fun (q308 : Oom.Miss false q310 → False) (q311 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q312 → Oom.Miss false q24 → Oom.Miss false q39 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q313) → False) (q314 : Oom.Miss false (Oom.dot
                                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q315 : Oom.Miss false q285) (q316 : Oom.Miss false q24) (q317 : Oom.Miss false q39) (q318 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 0) Oom.dotU q286)) => have q329 := (fun (q320 : Oom.Holds false q310) => have q324 := (Oom.fuse_pos _ _ _ _ _ _ q323 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q315 q320 :); have q328 := (Oom.fuse_pos _ _ _ _ _ _ q327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q318 q320 :);
                                   (q311 q314 q324 q316 q317 q328 :) :); (Oom.pivot _ _ (fun (q319 : Oom.Miss false q310) => q308 q319) q329 :)
                                 let q333 := Oom.L q4
                                 let q334 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q333 (Oom.dot (Int.negSucc 0) q309 (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))
                                 let q336 := Oom.dot (Int.negSucc 0) q333 q54
                                 let q337 := Oom.dot (Int.ofNat 0) Oom.dotU q336
                                 have q346 := Oom.fuse_right _ _ _ _ _ _ q298 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q347 := Oom.fuse_right _ _ _ _ _ _ q346 q309 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 q333 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q352 := fun (q332 : Oom.Miss false q334 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q312 → False)
                                   (q335 : Oom.Miss false q24 → Oom.Miss false q39 → Oom.Miss true q337 → False) (q338 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))
                                   (q339 : Oom.Miss false q312) (q340 : Oom.Miss false q24) (q341 : Oom.Miss false q39) (q342 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q313)) => have q344 := (fun (q343 : Oom.Miss false q334) =>
                                   q332 q343 q338 q339 :); have q351 := (fun (q345 : Oom.Holds false q334) => have q350 := (Oom.fuse_pos _ _ _ _ _ _ q349 rfl rfl rfl true _ q342 q345 :); (q335 q340 q341 q350 :) :);
                                   (Oom.pivot _ _ q344 q351 :)
                                 have q357 := fun (q353 : Oom.Miss false q334) (q354 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q355 : Oom.Miss false q312) =>
                                   Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q333 _ _ _ (@Oom.Order.step _ _ _ q309 _ _ rfl) rfl) q353) q354 q355
                                 have q368 := fun (q358 : Oom.Miss false q70 → False) (q359 : Oom.Miss false q24 → Oom.Miss false q73 → Oom.Miss true q337 → False) (q360 : Oom.Miss false q24) (q361 : Oom.Miss false q39)
                                   (q362 : Oom.Miss true q337) => have q366 := (fun (q364 : Oom.Holds false q70) => have q365 := (Oom.fuse_pos _ _ _ _ _ _ q81 rfl rfl rfl false _ q361 q364 :); (q359 q360 q365 q362 :) :);
                                   (Oom.pivot _ _ (fun (q363 : Oom.Miss false q70) => q358 q363) q366 :)
                                 let q371 := Oom.dot (Int.negSucc 0) q333 Oom.dotZ
                                 let q372 := Oom.dot (Int.ofNat 1) q104 q371
                                 let q373 := Oom.dot (Int.ofNat 0) Oom.dotU q372
                                 have q379 := Oom.fuse_left _ _ _ _ _ _ q114 q333 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q104 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q385 := fun (q369 : Oom.Miss false q105 → False) (q370 : Oom.Miss false q24 → Oom.Miss false q73 → Oom.Miss true q373 → False) (q374 : Oom.Miss false q24) (q375 : Oom.Miss false q73)
                                   (q376 : Oom.Miss true q337) => have q383 := (fun (q378 : Oom.Holds false q105) => have q382 := (Oom.fuse_pos _ _ _ _ _ _ q381 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q376 q378 :); (q370 q374 q375 q382 :) :); (Oom.pivot _ _ (fun (q377 : Oom.Miss false q105) => q369 q377) q383 :)
                                 have q396 := fun (q386 : Oom.Miss false q125 → False) (q387 : Oom.Miss false q128 → Oom.Miss false q73 → Oom.Miss true q373 → False) (q388 : Oom.Miss false q24) (q389 : Oom.Miss false q73)
                                   (q390 : Oom.Miss true q373) => have q394 := (fun (q392 : Oom.Holds false q125) => have q393 := (Oom.fuse_pos _ _ _ _ _ _ q136 rfl rfl rfl false _ q388 q392 :); (q387 q393 q389 q390 :) :);
                                   (Oom.pivot _ _ (fun (q391 : Oom.Miss false q125) => q386 q391) q394 :)
                                 let q399 := Oom.dot (Int.ofNat 1) q201 q371
                                 let q400 := Oom.dot (Int.ofNat 0) Oom.dotU q399
                                 have q407 := Oom.fuse_left _ _ _ _ _ _ q29 q333 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q408 := Oom.fuse_right _ _ _ _ _ _ q407 q104 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 q201 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q413 := fun (q397 : Oom.Miss false q202 → Oom.Miss false q128 → False) (q398 : Oom.Miss false q73 → Oom.Miss true q400 → False) (q401 : Oom.Miss false q128) (q402 : Oom.Miss false q73)
                                   (q403 : Oom.Miss true q373) => have q405 := (fun (q404 : Oom.Miss false q202) => q397 q404 q401 :); have q412 := (fun (q406 : Oom.Holds false q202) =>
                                   have q411 := (Oom.fuse_pos _ _ _ _ _ _ q410 rfl rfl rfl true _ q403 q406 :); (q398 q402 q411 :) :); (Oom.pivot _ _ q405 q412 :)
                                 let q415 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q219 q204)
                                 let q417 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q219 q371)
                                 have q423 := Oom.fuse_right _ _ _ _ _ _ q407 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q424 := Oom.fuse_cancel _ _ _ _ _ _ q423 q219 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q428 := fun (q414 : Oom.Miss false q415 → Oom.Miss false q73 → False) (q416 : Oom.Miss true q417 → False) (q418 : Oom.Miss false q73) (q419 : Oom.Miss true q400) => have q421 := (fun
                                   (q420 : Oom.Miss false q415) => q414 q420 q418 :); have q427 := (fun (q422 : Oom.Holds false q415) => have q426 := (Oom.fuse_pos _ _ _ _ _ _ q425 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q419 q422 :); (q416 q426 :) :); (Oom.pivot _ _ q421 q427 :)
                                 have q429 := And.right (And.right (@Oom.Laws.L_add_up _ q6 q7 rfl))
                                 let q440 := Oom.dot (Int.ofNat 1) q53 q41
                                 let q441 := Oom.dot (Int.negSucc 6) Oom.dotU q440
                                 let q443 := Oom.dot (Int.negSucc 0) q53 q38
                                 let q444 := Oom.dot (Int.negSucc 6) Oom.dotU q443
                                 have q450 := Oom.fuse_right _ _ _ _ _ _ q29 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q451 := Oom.fuse_cancel _ _ _ _ _ _ q450 q53 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q452 := Oom.fuse_both _ _ _ _ _ _ q451 Oom.dotU (Int.negSucc 0) (Int.negSucc 6) (Int.negSucc 7) rfl
                                 have q455 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 14)
                                 have q456 := Oom.fuse_cancel _ _ _ _ _ _ q455 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q457 := Oom.fuse_cancel _ _ _ _ _ _ q456 q53 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.negSucc 6) (Int.negSucc 6) (Int.negSucc 0) rfl
                                 have q461 := fun (q439 : Oom.Miss false q42 → Oom.Miss false q24 → Oom.Miss true q441 → False) (q442 : Oom.Miss false q57 → Oom.Miss false q24 → Oom.Miss true q444 → False) (q445 : Oom.Miss false q42)
                                   (q446 : Oom.Miss false q24) => have q448 := (fun (q447 : Oom.Miss true q441) => q439 q445 q446 q447 :); have q453 := (Oom.weaken true false (Int.negSucc 7) (Int.negSucc 0) q41 rfl q445 :);
                                   have q460 := (fun (q449 : Oom.Holds true q441) => have q454 := (Oom.fuse_pos _ _ _ _ _ _ q452 rfl rfl rfl false _ q453 q449 :); have q459 := (Oom.fuse_pos _ _ _ _ _ _ q458 rfl rfl rfl true _
                                   (Oom.miss_neg true (Int.negSucc 0) rfl) q449 :); (q442 q454 q446 q459 :) :); (Oom.pivot _ _ q448 q460 :)
                                 let q464 := Oom.dot (Int.negSucc 0) (Oom.L 256) q440
                                 have q471 := Oom.fuse_left _ _ _ _ _ _ q29 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q472 := Oom.fuse_left _ _ _ _ _ _ q471 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q473 := Oom.fuse_cancel _ _ _ _ _ _ q472 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q474 := Oom.fuse_both _ _ _ _ _ _ q473 Oom.dotU (Int.ofNat 1) (Int.negSucc 7) (Int.negSucc 6) rfl
                                 have q478 := fun (q462 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q463 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q42 → Oom.Miss false q24 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q464) → False) (q465 : Oom.Miss false q42) (q466 : Oom.Miss false q24)
                                   (q467 : Oom.Miss true q441) => have q469 := (fun (q468 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q462 q468 :); have q477 := (fun
                                   (q470 : Oom.Holds false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => have q475 := (Oom.fuse_pos _ _ _ _ _ _ q474 rfl rfl rfl true _ q467 q470 :); (q463
                                   (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q16 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
                                   (Oom.miss_neg true (Int.negSucc 0) rfl) q470) q465 q466 q475 :) :); (Oom.pivot _ _ q469 q477 :)
                                 let q480 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q309 q41)
                                 let q482 := Oom.dot (Int.negSucc 0) (Oom.L 256) q38
                                 let q483 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q309 q482)
                                 let q484 := Oom.dot (Int.ofNat 1) Oom.dotU q313
                                 have q492 := Oom.fuse_cancel _ _ _ _ _ _ q450 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q495 := Oom.fuse_cancel _ _ _ _ _ _ q29 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q496 := Oom.fuse_left _ _ _ _ _ _ q495 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q500 := Oom.fuse_left _ _ _ _ _ _ q450 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q501 := Oom.fuse_left _ _ _ _ _ _ q500 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q502 := Oom.fuse_cancel _ _ _ _ _ _ q501 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q503 := Oom.fuse_both _ _ _ _ _ _ q502 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q507 := fun (q479 : Oom.Miss false q480 → False) (q481 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q312 → Oom.Miss false q24 → Oom.Miss true q483 → Oom.Miss true q484 → False) (q485 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ))) (q486 : Oom.Miss false q42) (q487 : Oom.Miss false q24) (q488 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q464)) => have q491 := (Oom.weaken false true (Int.negSucc 0)
                                   (Int.ofNat 1) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ) rfl q485 :); have q505 := (fun (q490 : Oom.Holds false q480) => have q494 := (Oom.fuse_pos _ _ _ _ _ _ q493 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q486 q490 :); have q499 := (Oom.fuse_pos _ _ _ _ _ _ q498 rfl rfl rfl true _ q485 q490 :);
                                   have q504 := (Oom.fuse_pos _ _ _ _ _ _ q503 rfl rfl rfl true _ q488 q490 :); (q481 q491 q494 q487 q499 q504 :) :); (Oom.pivot _ _ (fun (q489 : Oom.Miss false q480) => q479 q489) q505 :)
                                 have q508 := Oom.fuse_right _ _ _ _ _ _ q88 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q509 := Oom.fuse_left _ _ _ _ _ _ q508 q281 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q510 := Oom.fuse_cancel _ _ _ _ _ _ q509 q309 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q511 := Oom.fuse_both _ _ _ _ _ _ q510 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q512 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                 have q513 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q253 q41)) q512
                                 have q514 := Oom.fuse_cancel _ _ _ _ _ _ q495 q253 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q516 := Oom.fuse_pos _ _ _ _ _ _ q515 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q513
                                 have q517 := Oom.fuse_left _ _ _ _ _ _ q508 q253 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q518 := Oom.fuse_cancel _ _ _ _ _ _ q517 q281 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q519 := Oom.fuse_both _ _ _ _ _ _ q518 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q520 := Oom.fuse_neg _ _ _ _ _ _ q519 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q516
                                 have q521 := Oom.FM.Forward.lift1 (Oom.Miss false q282) _ (And.left q307) q520
                                 have q522 := Oom.fuse_cancel _ _ _ _ _ _ q495 q281 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q523 := Oom.fuse_both _ _ _ _ _ _ q522 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q524 := Oom.fuse_pos _ _ _ _ _ _ q523 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q521)
                                 have q525 := Oom.fuse_neg _ _ _ _ _ _ q511 rfl rfl rfl false false q524
                                 have q526 := Oom.FM.Forward.lift1 (Oom.Miss false q310) _ (And.left (@Oom.Laws.L_add_lo _ _ q3 rfl)) q525
                                 let q529 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q333 q38)
                                 let q530 := Oom.dot (Int.ofNat 1) Oom.dotU q336
                                 have q539 := Oom.fuse_left _ _ _ _ _ _ q29 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q540 := Oom.fuse_right _ _ _ _ _ _ q539 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q541 := Oom.fuse_right _ _ _ _ _ _ q540 q309 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q542 := Oom.fuse_cancel _ _ _ _ _ _ q541 q333 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q545 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q548 := fun (q527 : Oom.Miss false q334 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q312 → False)
                                   (q528 : Oom.Miss false q24 → Oom.Miss true q529 → Oom.Miss true q530 → False) (q531 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))
                                   (q532 : Oom.Miss false q312) (q533 : Oom.Miss false q24) (q534 : Oom.Miss true q483) (q535 : Oom.Miss true q484) => have q537 := (fun (q536 : Oom.Miss false q334) => q527 q536 q531 q532 :);
                                   have q547 := (fun (q538 : Oom.Holds false q334) => have q544 := (Oom.fuse_pos _ _ _ _ _ _ q543 rfl rfl rfl true _ q534 q538 :); have q546 := (Oom.fuse_pos _ _ _ _ _ _ q545 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q535 q538 :); (q528 q533 q544 q546 :) :); (Oom.pivot _ _ q537 q547 :)
                                 let q551 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q69 q371)
                                 have q557 := Oom.fuse_left _ _ _ _ _ _ q79 q333 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q558 := Oom.fuse_cancel _ _ _ _ _ _ q557 q69 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q559 := Oom.fuse_both _ _ _ _ _ _ q558 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q563 := fun (q549 : Oom.Miss false q70 → False) (q550 : Oom.Miss false q24 → Oom.Miss true q551 → Oom.Miss true q530 → False) (q552 : Oom.Miss false q24) (q553 : Oom.Miss true q529)
                                   (q554 : Oom.Miss true q530) => have q561 := (fun (q556 : Oom.Holds false q70) => have q560 := (Oom.fuse_pos _ _ _ _ _ _ q559 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q553 q556 :); (q550 q552 q560 q554 :) :); (Oom.pivot _ _ (fun (q555 : Oom.Miss false q70) => q549 q555) q561 :)
                                 let q566 := Oom.dot (Int.ofNat 1) Oom.dotU q372
                                 have q572 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q576 := fun (q564 : Oom.Miss false q105 → False) (q565 : Oom.Miss false q24 → Oom.Miss true q551 → Oom.Miss true q566 → False) (q567 : Oom.Miss false q24) (q568 : Oom.Miss true q551)
                                   (q569 : Oom.Miss true q530) => have q574 := (fun (q571 : Oom.Holds false q105) => have q573 := (Oom.fuse_pos _ _ _ _ _ _ q572 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q569 q571 :); (q565 q567 q568 q573 :) :); (Oom.pivot _ _ (fun (q570 : Oom.Miss false q105) => q564 q570) q574 :)
                                 have q587 := fun (q577 : Oom.Miss false q125 → False) (q578 : Oom.Miss false q128 → Oom.Miss true q551 → Oom.Miss true q566 → False) (q579 : Oom.Miss false q24) (q580 : Oom.Miss true q551)
                                   (q581 : Oom.Miss true q566) => have q585 := (fun (q583 : Oom.Holds false q125) => have q584 := (Oom.fuse_pos _ _ _ _ _ _ q136 rfl rfl rfl false _ q579 q583 :); (q578 q584 q580 q581 :) :);
                                   (Oom.pivot _ _ (fun (q582 : Oom.Miss false q125) => q577 q582) q585 :)
                                 let q590 := Oom.dot (Int.ofNat 1) Oom.dotU q399
                                 have q597 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q600 := fun (q588 : Oom.Miss false q202 → Oom.Miss false q128 → False) (q589 : Oom.Miss true q551 → Oom.Miss true q590 → False) (q591 : Oom.Miss false q128) (q592 : Oom.Miss true q551)
                                   (q593 : Oom.Miss true q566) => have q595 := (fun (q594 : Oom.Miss false q202) => q588 q594 q591 :); have q599 := (fun (q596 : Oom.Holds false q202) => have q598 := (Oom.fuse_pos _ _ _ _ _ _ q597
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q593 q596 :); (q589 q592 q598 :) :); (Oom.pivot _ _ q595 q599 :)
                                 have q607 := Oom.fuse_right _ _ _ _ _ _ q29 q333 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q608 := Oom.fuse_left _ _ _ _ _ _ q607 q69 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q609 := Oom.fuse_cancel _ _ _ _ _ _ q608 q219 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q612 := Oom.fuse_left _ _ _ _ _ _ q607 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q613 := Oom.fuse_cancel _ _ _ _ _ _ q612 q219 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q614 := Oom.fuse_both _ _ _ _ _ _ q613 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q618 := fun (q601 : Oom.Miss true q417 → False) (q602 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q219 q72)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q219 q204)) → False) (q603 : Oom.Miss true q551) (q604 : Oom.Miss true q590) => have q616 := (fun (q606 : Oom.Holds true q417) =>
                                   have q611 := (Oom.fuse_pos _ _ _ _ _ _ q610 rfl rfl rfl false _ q603 q606 :); have q615 := (Oom.fuse_pos _ _ _ _ _ _ q614 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q604 q606 :); (q602 q611 q615 :) :); (Oom.pivot _ _ (fun (q605 : Oom.Miss true q417) => q601 q605) q616 :)
                                 let q625 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) q443)
                                 have q632 := Oom.fuse_left _ _ _ _ _ _ q539 q53 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q633 := Oom.fuse_cancel _ _ _ _ _ _ q632 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q634 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.ofNat 1) (Int.negSucc 7) (Int.negSucc 6) rfl
                                 have q638 := fun (q623 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q624 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q57 → Oom.Miss false q24 → Oom.Miss true q625 → False) (q626 : Oom.Miss false q57) (q627 : Oom.Miss false q24) (q628 : Oom.Miss true q444) => have q630 := (fun
                                   (q629 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q623 q629 :); have q637 := (fun (q631 : Oom.Holds false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot
                                   (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => have q635 := (Oom.fuse_pos _ _ _ _ _ _ q634 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q628 q631 :); (q624 (@Oom.fuse_pos _ _ _ _ _ _
                                   (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q16 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
                                   (Int.negSucc 0) rfl) q631) q626 q627 q635 :) :); (Oom.pivot _ _ q630 q637 :)
                                 let q641 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q253 q482)
                                 let q642 := Oom.dot (Int.ofNat 1) Oom.dotU q259
                                 have q651 := Oom.fuse_right _ _ _ _ _ _ q539 q53 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q652 := Oom.fuse_left _ _ _ _ _ _ q651 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q653 := Oom.fuse_cancel _ _ _ _ _ _ q652 q253 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q654 := Oom.fuse_both _ _ _ _ _ _ q653 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q656 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q660 := fun (q639 : Oom.Miss false q254 → False) (q640 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q257 → Oom.Miss false q24 → Oom.Miss true q641 → Oom.Miss true q642 → False) (q643 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ))) (q644 : Oom.Miss false q57) (q645 : Oom.Miss false q24) (q646 : Oom.Miss true q625) => have q649 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 1) (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ) rfl q643 :); have q658 := (fun (q648 : Oom.Holds false q254) => have q650 := (Oom.fuse_pos _ _ _ _ _ _ q269 rfl rfl rfl false _ q644 q648 :);
                                   have q655 := (Oom.fuse_pos _ _ _ _ _ _ q654 rfl rfl rfl true _ q646 q648 :); have q657 := (Oom.fuse_pos _ _ _ _ _ _ q656 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q643 q648 :);
                                   (q640 q649 q650 q645 q655 q657 :) :); (Oom.pivot _ _ (fun (q647 : Oom.Miss false q254) => q639 q647) q658 :)
                                 let q663 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q281 q482)
                                 let q664 := Oom.dot (Int.ofNat 1) Oom.dotU q286
                                 have q673 := Oom.fuse_left _ _ _ _ _ _ q539 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q674 := Oom.fuse_right _ _ _ _ _ _ q673 q253 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q675 := Oom.fuse_cancel _ _ _ _ _ _ q674 q281 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q678 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q682 := fun (q661 : Oom.Miss false q282 → False) (q662 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q285 → Oom.Miss false q24 → Oom.Miss true q663 → Oom.Miss true q664 → False) (q665 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ))) (q666 : Oom.Miss false q257) (q667 : Oom.Miss false q24) (q668 : Oom.Miss true q641) (q669 : Oom.Miss true q642) => have q680 := (fun (q671 : Oom.Holds false q282) =>
                                   have q672 := (Oom.fuse_pos _ _ _ _ _ _ q296 rfl rfl rfl false _ q666 q671 :); have q677 := (Oom.fuse_pos _ _ _ _ _ _ q676 rfl rfl rfl true _ q668 q671 :); have q679 := (Oom.fuse_pos _ _ _ _ _ _ q678
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q669 q671 :); (q662 q665 q672 q667 q677 q679 :) :); (Oom.pivot _ _ (fun (q670 : Oom.Miss false q282) => q661 q670) q680 :)
                                 have q693 := Oom.fuse_right _ _ _ _ _ _ q673 q281 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q694 := Oom.fuse_cancel _ _ _ _ _ _ q693 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q695 := Oom.fuse_both _ _ _ _ _ _ q694 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q697 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q701 := fun (q683 : Oom.Miss false q310 → False) (q684 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q312 → Oom.Miss false q24 → Oom.Miss true q483 → Oom.Miss true q484 → False) (q685 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ))) (q686 : Oom.Miss false q285) (q687 : Oom.Miss false q24) (q688 : Oom.Miss true q663) (q689 : Oom.Miss true q664) => have q699 := (fun (q691 : Oom.Holds false q310) =>
                                   have q692 := (Oom.fuse_pos _ _ _ _ _ _ q323 rfl rfl rfl false _ q686 q691 :); have q696 := (Oom.fuse_pos _ _ _ _ _ _ q695 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q688 q691 :);
                                   have q698 := (Oom.fuse_pos _ _ _ _ _ _ q697 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q689 q691 :); (q684 q685 q692 q687 q696 q698 :) :);
                                   (Oom.pivot _ _ (fun (q690 : Oom.Miss false q310) => q683 q690) q699 :)
                                 let q707 := Oom.dot (Int.negSucc 0) q37 q9
                                 let q708 := Oom.dot (Int.negSucc 5) Oom.dotU q707
                                 have q716 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.L (Nat.card J)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q717 := Oom.fuse_cancel _ _ _ _ _ _ q716 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q718 := Oom.fuse_both _ _ _ _ _ _ q717 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
                                 have q721 := fun (q705 : Oom.Miss false q13 → Oom.Miss false q39 → Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU q9) → False) (q706 : Oom.Miss false q42 → Oom.Miss true q708 → False)
                                   (q709 : Oom.Miss false q13) (q710 : Oom.Miss true q10) => have q712 := (Oom.weaken true true (Int.negSucc 6) (Int.negSucc 5) q9 rfl q710 :); have q713 := (fun (q711 : Oom.Miss false q39) =>
                                   q705 q709 q711 q712 :); have q720 := (fun (q714 : Oom.Holds false q39) => have q715 := (Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q714 :);
                                   have q719 := (Oom.fuse_pos _ _ _ _ _ _ q718 rfl rfl rfl true _ q710 q714 :); (q706 q715 q719 :) :); (Oom.pivot _ _ q713 q720 :)
                                 let q724 := Oom.dot (Int.negSucc 0) q53 q9
                                 have q734 := fun (q722 : Oom.Miss false q13 → Oom.Miss false q55 → Oom.Miss false q39 → False) (q723 : Oom.Miss false q57 → Oom.Miss false q39 → Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU q724) → False)
                                   (q725 : Oom.Miss false q13) (q726 : Oom.Miss false q39) (q727 : Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU q9)) => have q729 := (fun (q728 : Oom.Miss false q55) => q722 q725 q728 q726 :);
                                   have q733 := (fun (q730 : Oom.Holds false q55) => have q731 := (Oom.fuse_pos _ _ _ _ _ _ q64 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q730 :); (q723 q731 q726
                                   (@Oom.fuse_pos _ _ _ _ q55 _ (@Oom.fuse_both _ _ _ q724 q54 q9 (@Oom.fuse_cancel _ _ _ q9 _ q9 q716 q53 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) _ _ q727 q730) :) :); (Oom.pivot _ _ q729 q733 :)
                                 have q745 := fun (q735 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q736 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q13 → Oom.Miss false q55 → Oom.Miss false q39 → False) (q737 : Oom.Miss false q13) (q738 : Oom.Miss false q55) (q739 : Oom.Miss false q39) => have q741 := (fun
                                   (q740 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q735 q740 :); have q744 := (fun (q742 : Oom.Holds false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot
                                   (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q736 (@Oom.fuse_pos _ _ _ _ _ _ q247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
                                   (Int.negSucc 0) rfl) q742) q737 q738 q739 :); (Oom.pivot _ _ q741 q744 :)
                                 let q747 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q309 q12)
                                 let q749 := Oom.dot (Int.negSucc 0) (Oom.L 256) q9
                                 let q750 := Oom.dot (Int.negSucc 0) q309 q749
                                 have q758 := Oom.fuse_right _ _ _ _ _ _ q29 (Oom.L (Nat.card J)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q759 := Oom.fuse_cancel _ _ _ _ _ _ q758 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q760 := Oom.fuse_both _ _ _ _ _ _ q759 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q762 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.L (Nat.card J)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q763 := Oom.fuse_left _ _ _ _ _ _ q762 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q764 := Oom.fuse_cancel _ _ _ _ _ _ q763 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q765 := Oom.fuse_both _ _ _ _ _ _ q764 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q769 := fun (q746 : Oom.Miss false q747 → False) (q748 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q312 → Oom.Miss false q55 → Oom.Miss false q39 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q750) → False) (q751 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q752 : Oom.Miss false q13) (q753 : Oom.Miss false q55) (q754 : Oom.Miss false q39) => have q757 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0)
                                   (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ) rfl q751 :); have q767 := (fun (q756 : Oom.Holds false q747) => have q761 := (Oom.fuse_pos _ _ _ _ _ _ q760 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q752 q756 :); have q766 := (Oom.fuse_pos _ _ _ _ _ _ q765 rfl rfl rfl true _ q751 q756 :); (q748 q757 q761 q753 q754 q766 :) :);
                                   (Oom.pivot _ _ (fun (q755 : Oom.Miss false q747) => q746 q755) q767 :)
                                 let q772 := Oom.dot (Int.negSucc 0) q333 q9
                                 let q773 := Oom.dot (Int.ofNat 0) Oom.dotU q772
                                 have q782 := Oom.fuse_right _ _ _ _ _ _ q716 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q783 := Oom.fuse_right _ _ _ _ _ _ q782 q309 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q784 := Oom.fuse_cancel _ _ _ _ _ _ q783 q333 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q785 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q788 := fun (q770 : Oom.Miss false q334 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q312 → False)
                                   (q771 : Oom.Miss false q55 → Oom.Miss false q39 → Oom.Miss true q773 → False) (q774 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))
                                   (q775 : Oom.Miss false q312) (q776 : Oom.Miss false q55) (q777 : Oom.Miss false q39) (q778 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q750)) => have q780 := (fun (q779 : Oom.Miss false q334) =>
                                   q770 q779 q774 q775 :); have q787 := (fun (q781 : Oom.Holds false q334) => have q786 := (Oom.fuse_pos _ _ _ _ _ _ q785 rfl rfl rfl true _ q778 q781 :); (q771 q776 q777 q786 :) :);
                                   (Oom.pivot _ _ q780 q787 :)
                                 have q799 := fun (q789 : Oom.Miss false q70 → False) (q790 : Oom.Miss false q55 → Oom.Miss false q73 → Oom.Miss true q773 → False) (q791 : Oom.Miss false q55) (q792 : Oom.Miss false q39)
                                   (q793 : Oom.Miss true q773) => have q797 := (fun (q795 : Oom.Holds false q70) => have q796 := (Oom.fuse_pos _ _ _ _ _ _ q81 rfl rfl rfl false _ q792 q795 :); (q790 q791 q796 q793 :) :);
                                   (Oom.pivot _ _ (fun (q794 : Oom.Miss false q70) => q789 q794) q797 :)
                                 have q810 := fun (q800 : Oom.Miss false q105 → False) (q801 : Oom.Miss false q108 → Oom.Miss false q73 → Oom.Miss true q773 → False) (q802 : Oom.Miss false q55) (q803 : Oom.Miss false q73)
                                   (q804 : Oom.Miss true q773) => have q808 := (fun (q806 : Oom.Holds false q105) => have q807 := (Oom.fuse_pos _ _ _ _ _ _ q116 rfl rfl rfl false _ q802 q806 :); (q801 q807 q803 q804 :) :);
                                   (Oom.pivot _ _ (fun (q805 : Oom.Miss false q105) => q800 q805) q808 :)
                                 let q813 := Oom.dot (Int.ofNat 1) q124 q371
                                 have q819 := Oom.fuse_left _ _ _ _ _ _ q134 q333 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q820 := Oom.fuse_cancel _ _ _ _ _ _ q819 q124 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q821 := Oom.fuse_both _ _ _ _ _ _ q820 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q825 := fun (q811 : Oom.Miss false q125 → False) (q812 : Oom.Miss false q108 → Oom.Miss false q73 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q813) → False) (q814 : Oom.Miss false q108)
                                   (q815 : Oom.Miss false q73) (q816 : Oom.Miss true q773) => have q823 := (fun (q818 : Oom.Holds false q125) => have q822 := (Oom.fuse_pos _ _ _ _ _ _ q821 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q816 q818 :); (q812 q814 q815 q822 :) :); (Oom.pivot _ _ (fun (q817 : Oom.Miss false q125) => q811 q817) q823 :)
                                 let q827 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q201 q127)
                                 have q835 := Oom.fuse_right _ _ _ _ _ _ q407 q124 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q836 := Oom.fuse_cancel _ _ _ _ _ _ q835 q201 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q837 := Oom.fuse_both _ _ _ _ _ _ q836 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q840 := fun (q826 : Oom.Miss false q827 → Oom.Miss false q108 → False) (q828 : Oom.Miss false q73 → Oom.Miss true q400 → False) (q829 : Oom.Miss false q108) (q830 : Oom.Miss false q73)
                                   (q831 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q813)) => have q833 := (fun (q832 : Oom.Miss false q827) => q826 q832 q829 :); have q839 := (fun (q834 : Oom.Holds false q827) =>
                                   have q838 := (Oom.fuse_pos _ _ _ _ _ _ q837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q831 q834 :); (q828 q830 q838 :) :); (Oom.pivot _ _ q833 q839 :)
                                 have q841 := And.right (And.right (@Oom.Laws.L_add_up _ q5 q6 rfl))
                                 let q848 := Oom.dot (Int.negSucc 0) (Oom.L 256) q724
                                 have q855 := Oom.fuse_left _ _ _ _ _ _ q716 q53 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q856 := Oom.fuse_cancel _ _ _ _ _ _ q855 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.ofNat 1) (Int.negSucc 7) (Int.negSucc 6) rfl
                                 have q861 := fun (q846 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q847 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q57 → Oom.Miss false q39 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q848) → False) (q849 : Oom.Miss false q57) (q850 : Oom.Miss false q39) (q851 : Oom.Miss true
                                   (Oom.dot (Int.negSucc 6) Oom.dotU q724)) => have q853 := (fun (q852 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q846 q852 :); have q860 := (fun
                                   (q854 : Oom.Holds false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => have q858 := (Oom.fuse_pos _ _ _ _ _ _ q857 rfl rfl rfl true _ q851 q854 :); (q847
                                   (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q16 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
                                   (Oom.miss_neg true (Int.negSucc 0) rfl) q854) q849 q850 q858 :) :); (Oom.pivot _ _ q853 q860 :)
                                 let q864 := Oom.dot (Int.negSucc 0) q253 q749
                                 have q873 := Oom.fuse_right _ _ _ _ _ _ q716 q53 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q874 := Oom.fuse_left _ _ _ _ _ _ q873 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q875 := Oom.fuse_cancel _ _ _ _ _ _ q874 q253 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q876 := Oom.fuse_both _ _ _ _ _ _ q875 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q881 := fun (q862 : Oom.Miss false q254 → False) (q863 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q257 → Oom.Miss false q39 → Oom.Miss true q642 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q864) → False) (q865 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q866 : Oom.Miss false q57) (q867 : Oom.Miss false q39) (q868 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q848)) => have q871 := (Oom.weaken false true
                                   (Int.negSucc 0) (Int.ofNat 1) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ) rfl q865 :); have q879 := (fun (q870 : Oom.Holds false q254) =>
                                   have q872 := (Oom.fuse_pos _ _ _ _ _ _ q269 rfl rfl rfl false _ q866 q870 :); have q877 := (Oom.fuse_pos _ _ _ _ _ _ q876 rfl rfl rfl true _ q868 q870 :); (q863 q871 q872 q867
                                   (@Oom.fuse_pos _ _ _ q642 q254 _ q656 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q865 q870) q877 :) :); (Oom.pivot _ _ (fun (q869 : Oom.Miss false q254) => q862 q869) q879 :)
                                 let q884 := Oom.dot (Int.negSucc 0) q281 q749
                                 have q894 := Oom.fuse_left _ _ _ _ _ _ q716 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q895 := Oom.fuse_right _ _ _ _ _ _ q894 q253 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q896 := Oom.fuse_cancel _ _ _ _ _ _ q895 q281 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q897 := Oom.fuse_both _ _ _ _ _ _ q896 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q901 := fun (q882 : Oom.Miss false q282 → False) (q883 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q285 → Oom.Miss false q39 → Oom.Miss true q664 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q884) → False) (q885 : Oom.Miss false (Oom.dot
                                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q886 : Oom.Miss false q257) (q887 : Oom.Miss false q39) (q888 : Oom.Miss true q642) (q889 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 1) Oom.dotU q864)) => have q899 := (fun (q891 : Oom.Holds false q282) => have q892 := (Oom.fuse_pos _ _ _ _ _ _ q296 rfl rfl rfl false _ q886 q891 :);
                                   have q893 := (Oom.fuse_pos _ _ _ _ _ _ q678 rfl rfl rfl true _ q888 q891 :); have q898 := (Oom.fuse_pos _ _ _ _ _ _ q897 rfl rfl rfl true _ q889 q891 :); (q883 q885 q892 q887 q893 q898 :) :);
                                   (Oom.pivot _ _ (fun (q890 : Oom.Miss false q282) => q882 q890) q899 :)
                                 have q913 := Oom.fuse_right _ _ _ _ _ _ q894 q281 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q914 := Oom.fuse_cancel _ _ _ _ _ _ q913 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q915 := Oom.fuse_both _ _ _ _ _ _ q914 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q919 := fun (q902 : Oom.Miss false q310 → False) (q903 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q312 → Oom.Miss false q39 → Oom.Miss true q484 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q750) → False) (q904 : Oom.Miss false (Oom.dot
                                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q905 : Oom.Miss false q285) (q906 : Oom.Miss false q39) (q907 : Oom.Miss true q664) (q908 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 1) Oom.dotU q884)) => have q917 := (fun (q910 : Oom.Holds false q310) => have q911 := (Oom.fuse_pos _ _ _ _ _ _ q323 rfl rfl rfl false _ q905 q910 :);
                                   have q912 := (Oom.fuse_pos _ _ _ _ _ _ q697 rfl rfl rfl true _ q907 q910 :); have q916 := (Oom.fuse_pos _ _ _ _ _ _ q915 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q908 q910 :);
                                   (q903 q904 q911 q906 q912 q916 :) :); (Oom.pivot _ _ (fun (q909 : Oom.Miss false q310) => q902 q909) q917 :)
                                 let q922 := Oom.dot (Int.ofNat 1) Oom.dotU q772
                                 have q932 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q935 := fun (q920 : Oom.Miss false q334 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q312 → False)
                                   (q921 : Oom.Miss false q39 → Oom.Miss true q530 → Oom.Miss true q922 → False) (q923 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))
                                   (q924 : Oom.Miss false q312) (q925 : Oom.Miss false q39) (q926 : Oom.Miss true q484) (q927 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q750)) => have q929 := (fun (q928 : Oom.Miss false q334) =>
                                   q920 q928 q923 q924 :); have q934 := (fun (q930 : Oom.Holds false q334) => have q931 := (Oom.fuse_pos _ _ _ _ _ _ q545 rfl rfl rfl true _ q926 q930 :); have q933 := (Oom.fuse_pos _ _ _ _ _ _ q932
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q927 q930 :); (q921 q925 q931 q933 :) :); (Oom.pivot _ _ q929 q934 :)
                                 have q946 := fun (q936 : Oom.Miss false q70 → False) (q937 : Oom.Miss false q73 → Oom.Miss true q530 → Oom.Miss true q922 → False) (q938 : Oom.Miss false q39) (q939 : Oom.Miss true q530)
                                   (q940 : Oom.Miss true q922) => have q944 := (fun (q942 : Oom.Holds false q70) => have q943 := (Oom.fuse_pos _ _ _ _ _ _ q81 rfl rfl rfl false _ q938 q942 :); (q937 q943 q939 q940 :) :);
                                   (Oom.pivot _ _ (fun (q941 : Oom.Miss false q70) => q936 q941) q944 :)
                                 have q957 := fun (q947 : Oom.Miss false q105 → False) (q948 : Oom.Miss false q73 → Oom.Miss true q566 → Oom.Miss true q922 → False) (q949 : Oom.Miss false q73) (q950 : Oom.Miss true q530)
                                   (q951 : Oom.Miss true q922) => have q955 := (fun (q953 : Oom.Holds false q105) => have q954 := (Oom.fuse_pos _ _ _ _ _ _ q572 rfl rfl rfl true _ q950 q953 :); (q948 q949 q954 q951 :) :);
                                   (Oom.pivot _ _ (fun (q952 : Oom.Miss false q105) => q947 q952) q955 :)
                                 have q968 := fun (q958 : Oom.Miss false q125 → False) (q959 : Oom.Miss false q73 → Oom.Miss true q566 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q813) → False) (q960 : Oom.Miss false q73)
                                   (q961 : Oom.Miss true q566) (q962 : Oom.Miss true q922) => have q966 := (fun (q964 : Oom.Holds false q125) => q959 q960 q961 (@Oom.fuse_pos _ _ _ _ q125 q922 (@Oom.fuse_both _ _ _ q813 _ q772 q820 _ _ _ _
                                   (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q962 q964) :); (Oom.pivot _ _ (fun (q963 : Oom.Miss false q125) => q958 q963) q966 :)
                                 have q977 := Oom.fuse_left _ _ _ _ _ _ q607 q104 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q978 := Oom.fuse_cancel _ _ _ _ _ _ q977 q201 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q979 := Oom.fuse_both _ _ _ _ _ _ q978 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q981 := Oom.fuse_left _ _ _ _ _ _ q607 q124 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q982 := Oom.fuse_cancel _ _ _ _ _ _ q981 q201 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q983 := Oom.fuse_both _ _ _ _ _ _ q982 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q986 := fun (q969 : Oom.Miss false q73 → Oom.Miss true q400 → False) (q970 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q201 q107)) → Oom.Miss false (Oom.dot
                                   (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q201 q127)) → False) (q971 : Oom.Miss false q73) (q972 : Oom.Miss true q566) (q973 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q813)) =>
                                   have q975 := (fun (q974 : Oom.Miss true q400) => q969 q971 q974 :); have q985 := (fun (q976 : Oom.Holds true q400) => have q980 := (Oom.fuse_pos _ _ _ _ _ _ q979 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q972 q976 :); have q984 := (Oom.fuse_pos _ _ _ _ _ _ q983 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q973 q976 :); (q970 q980 q984 :) :);
                                   (Oom.pivot _ _ q975 q985 :)
                                 let q994 := Oom.dot (Int.negSucc 5) Oom.dotU q440
                                 have q1001 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 13)
                                 have q1002 := Oom.fuse_cancel _ _ _ _ _ _ q1001 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1003 := Oom.fuse_cancel _ _ _ _ _ _ q1002 q53 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1004 := Oom.fuse_both _ _ _ _ _ _ q1003 Oom.dotU (Int.negSucc 6) (Int.negSucc 5) (Int.negSucc 0) rfl
                                 have q1006 := Oom.fuse_right _ _ _ _ _ _ q716 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1007 := Oom.fuse_cancel _ _ _ _ _ _ q1006 q53 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1008 := Oom.fuse_both _ _ _ _ _ _ q1007 Oom.dotU (Int.negSucc 5) (Int.negSucc 5) (Int.negSucc 11) rfl
                                 have q1011 := Oom.fuse_both _ _ _ _ _ _ q451 Oom.dotU (Int.negSucc 0) (Int.negSucc 5) (Int.negSucc 6) rfl
                                 have q1015 := fun (q993 : Oom.Miss false q42 → Oom.Miss true q994 → Oom.Miss true q708 → False) (q995 : Oom.Miss false q57 → Oom.Miss true q444 → Oom.Miss true (Oom.dot
                                   (Int.negSucc 5) Oom.dotU q724) → False) (q996 : Oom.Miss false q42) (q997 : Oom.Miss true q708) => have q999 := (fun (q998 : Oom.Miss true q994) => q993 q996 q998 q997 :);
                                   have q1009 := (Oom.weaken true true (Int.negSucc 11) (Int.negSucc 5) q707 rfl q997 :); have q1012 := (Oom.weaken true false (Int.negSucc 6) (Int.negSucc 0) q41 rfl q996 :); have q1014 := (fun
                                   (q1000 : Oom.Holds true q994) => have q1005 := (Oom.fuse_pos _ _ _ _ _ _ q1004 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1000 :);
                                   have q1010 := (Oom.fuse_pos _ _ _ _ _ _ q1008 rfl rfl rfl true _ q1009 q1000 :); have q1013 := (Oom.fuse_pos _ _ _ _ _ _ q1011 rfl rfl rfl false _ q1012 q1000 :); (q995 q1013 q1005 q1010 :) :);
                                   (Oom.pivot _ _ q999 q1014 :)
                                 have q1024 := Oom.fuse_left _ _ _ _ _ _ q716 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1025 := Oom.fuse_cancel _ _ _ _ _ _ q1024 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1026 := Oom.fuse_both _ _ _ _ _ _ q1025 Oom.dotU (Int.ofNat 2) (Int.negSucc 7) (Int.negSucc 5) rfl
                                 have q1030 := fun (q1016 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q1017 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q42 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q464) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) q707)) → False) (q1018 : Oom.Miss false q42) (q1019 : Oom.Miss true q994) (q1020 : Oom.Miss true q708) => have q1022 := (fun (q1021 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot
                                   (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q1016 q1021 :); have q1029 := (fun (q1023 : Oom.Holds false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) =>
                                   have q1027 := (Oom.fuse_pos _ _ _ _ _ _ q1026 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1020 q1023 :); (q1017 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                   (@Oom.fuse_cancel _ _ _ _ _ _ q16 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1023) q1018
                                   (@Oom.fuse_pos _ _ _ _ _ q994 (@Oom.fuse_both _ _ _ q464 _ q440 q473 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1019 q1023) q1027 :) :); (Oom.pivot _ _ q1022 q1029 :)
                                 have q1041 := Oom.fuse_left _ _ _ _ _ _ q1006 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1042 := Oom.fuse_cancel _ _ _ _ _ _ q1041 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1043 := Oom.fuse_both _ _ _ _ _ _ q1042 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                 have q1048 := fun (q1031 : Oom.Miss false q480 → False) (q1032 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q312 → Oom.Miss true q483 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q313) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q750) → False) (q1033 : Oom.Miss true
                                   (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q1034 : Oom.Miss false q42) (q1035 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q464)) (q1036 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) q707))) => have q1039 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 1) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ) rfl q1033 :);
                                   have q1046 := (fun (q1038 : Oom.Holds false q480) => have q1040 := (Oom.fuse_pos _ _ _ _ _ _ q493 rfl rfl rfl false _ q1034 q1038 :); have q1044 := (Oom.fuse_pos _ _ _ _ _ _ q1043 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1036 q1038 :); (q1032 q1039 q1040 (@Oom.fuse_pos _ _ _ q483 q480 _ q498 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1033 q1038)
                                   (@Oom.fuse_pos _ _ _ _ q480 _ (@Oom.fuse_both _ _ _ q313 _ q464 q502 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1035 q1038) q1044 :) :);
                                   (Oom.pivot _ _ (fun (q1037 : Oom.Miss false q480) => q1031 q1037) q1046 :)
                                 let q1051 := Oom.dot (Int.ofNat 2) Oom.dotU q336
                                 let q1052 := Oom.dot (Int.ofNat 2) Oom.dotU q772
                                 have q1062 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                 have q1064 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                 have q1067 := fun (q1049 : Oom.Miss false q334 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q312 → False)
                                   (q1050 : Oom.Miss true q529 → Oom.Miss true q1051 → Oom.Miss true q1052 → False) (q1053 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))
                                   (q1054 : Oom.Miss false q312) (q1055 : Oom.Miss true q483) (q1056 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q313)) (q1057 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q750)) => have q1059 := (fun
                                   (q1058 : Oom.Miss false q334) => q1049 q1058 q1053 q1054 :); have q1066 := (fun (q1060 : Oom.Holds false q334) => have q1061 := (Oom.fuse_pos _ _ _ _ _ _ q543 rfl rfl rfl true _ q1055 q1060 :);
                                   have q1063 := (Oom.fuse_pos _ _ _ _ _ _ q1062 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1056 q1060 :); have q1065 := (Oom.fuse_pos _ _ _ _ _ _ q1064 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1057 q1060 :); (q1050 q1061 q1063 q1065 :) :); (Oom.pivot _ _ q1059 q1066 :)
                                 have q1078 := fun (q1068 : Oom.Miss false q70 → False) (q1069 : Oom.Miss true q551 → Oom.Miss true q1051 → Oom.Miss true q1052 → False) (q1070 : Oom.Miss true q529) (q1071 : Oom.Miss true q1051)
                                   (q1072 : Oom.Miss true q1052) => have q1076 := (fun (q1074 : Oom.Holds false q70) => have q1075 := (Oom.fuse_pos _ _ _ _ _ _ q559 rfl rfl rfl true _ q1070 q1074 :); (q1069 q1075 q1071 q1072 :) :);
                                   (Oom.pivot _ _ (fun (q1073 : Oom.Miss false q70) => q1068 q1073) q1076 :)
                                 let q1081 := Oom.dot (Int.ofNat 2) Oom.dotU q372
                                 have q1087 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                 have q1091 := fun (q1079 : Oom.Miss false q105 → False) (q1080 : Oom.Miss true q551 → Oom.Miss true q1081 → Oom.Miss true q1052 → False) (q1082 : Oom.Miss true q551) (q1083 : Oom.Miss true q1051)
                                   (q1084 : Oom.Miss true q1052) => have q1089 := (fun (q1086 : Oom.Holds false q105) => have q1088 := (Oom.fuse_pos _ _ _ _ _ _ q1087 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q1083 q1086 :); (q1080 q1082 q1088 q1084 :) :); (Oom.pivot _ _ (fun (q1085 : Oom.Miss false q105) => q1079 q1085) q1089 :)
                                 have q1102 := fun (q1092 : Oom.Miss false q125 → False) (q1093 : Oom.Miss true q551 → Oom.Miss true q1081 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q813) → False) (q1094 : Oom.Miss true q551)
                                   (q1095 : Oom.Miss true q1081) (q1096 : Oom.Miss true q1052) => have q1100 := (fun (q1098 : Oom.Holds false q125) => q1093 q1094 q1095 (@Oom.fuse_pos _ _ _ _ q125 q1052
                                   (@Oom.fuse_both _ _ _ q813 _ q772 q820 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1096 q1098) :);
                                   (Oom.pivot _ _ (fun (q1097 : Oom.Miss false q125) => q1092 q1097) q1100 :)
                                 have q1113 := fun (q1103 : Oom.Miss true q551 → Oom.Miss true q590 → False) (q1104 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q201 q107)) → Oom.Miss false (Oom.dot
                                   (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q201 q127)) → False) (q1105 : Oom.Miss true q551) (q1106 : Oom.Miss true q1081) (q1107 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q813)) =>
                                   have q1109 := (fun (q1108 : Oom.Miss true q590) => q1103 q1105 q1108 :); have q1112 := (fun (q1110 : Oom.Holds true q590) => q1104 (@Oom.fuse_pos _ _ _ _ q590 q1081
                                   (@Oom.fuse_both _ _ _ _ q399 q372 q978 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1106 q1110) (@Oom.fuse_pos _ _ _ _ q590 _
                                   (@Oom.fuse_both _ _ _ _ q399 q813 q982 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1107 q1110) :); (Oom.pivot _ _ q1109 q1112 :)
                                 have q1126 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 6)
                                 have q1127 := Oom.fuse_cancel _ _ _ _ _ _ q1126 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1128 := Oom.fuse_both _ _ _ _ _ _ q1127 Oom.dotU (Int.ofNat 2) (Int.negSucc 7) (Int.negSucc 0) rfl
                                 have q1132 := fun (q1118 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q1119 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q57 → Oom.Miss true q625 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q848) → False) (q1120 : Oom.Miss false q57) (q1121 : Oom.Miss true q444)
                                   (q1122 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU q724)) => have q1124 := (fun (q1123 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) =>
                                   q1118 q1123 :); have q1131 := (fun (q1125 : Oom.Holds false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) =>
                                   have q1129 := (Oom.fuse_pos _ _ _ _ _ _ q1128 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1125 :); (q1119 q1129 q1120 (@Oom.fuse_pos _ _ _ q625 _ q444 q634 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1121 q1125) (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q848 _ q724 q856 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) _ _ q1122 q1125) :) :); (Oom.pivot _ _ q1124 q1131 :)
                                 have q1147 := fun (q1133 : Oom.Miss false q254 → False) (q1134 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q257 → Oom.Miss true q641 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q259) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q864) → False) (q1135 : Oom.Miss true
                                   (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q1136 : Oom.Miss false q57) (q1137 : Oom.Miss true q625) (q1138 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q848)) =>
                                   have q1141 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 2) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ) rfl q1135 :); have q1145 := (fun (q1140 : Oom.Holds false q254) =>
                                   have q1142 := (Oom.fuse_pos _ _ _ _ _ _ q269 rfl rfl rfl false _ q1136 q1140 :); have q1143 := (Oom.fuse_pos _ _ _ _ _ _ q654 rfl rfl rfl true _ q1137 q1140 :); (q1134 q1141 q1142 q1143
                                   (@Oom.fuse_pos _ _ _ _ q254 _ (@Oom.fuse_both _ _ _ q259 _ _ q273 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1135 q1140)
                                   (@Oom.fuse_pos _ _ _ _ q254 _ (@Oom.fuse_both _ _ _ q864 _ q848 q875 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1138 q1140) :) :);
                                   (Oom.pivot _ _ (fun (q1139 : Oom.Miss false q254) => q1133 q1139) q1145 :)
                                 have q1162 := fun (q1148 : Oom.Miss false q282 → False) (q1149 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q285 → Oom.Miss true q663 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q286) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q884) → False)
                                   (q1150 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q1151 : Oom.Miss false q257) (q1152 : Oom.Miss true q641) (q1153 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 2) Oom.dotU q259)) (q1154 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q864)) => have q1160 := (fun (q1156 : Oom.Holds false q282) =>
                                   have q1157 := (Oom.fuse_pos _ _ _ _ _ _ q296 rfl rfl rfl false _ q1151 q1156 :); have q1158 := (Oom.fuse_pos _ _ _ _ _ _ q676 rfl rfl rfl true _ q1152 q1156 :); (q1149 q1150 q1157 q1158
                                   (@Oom.fuse_pos _ _ _ _ q282 _ (@Oom.fuse_both _ _ _ q286 _ q259 q301 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1153 q1156)
                                   (@Oom.fuse_pos _ _ _ _ q282 _ (@Oom.fuse_both _ _ _ q884 _ q864 q896 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1154 q1156) :) :);
                                   (Oom.pivot _ _ (fun (q1155 : Oom.Miss false q282) => q1148 q1155) q1160 :)
                                 have q1177 := fun (q1163 : Oom.Miss false q310 → False) (q1164 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q312 → Oom.Miss true q483 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q313) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q750) → False)
                                   (q1165 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q1166 : Oom.Miss false q285) (q1167 : Oom.Miss true q663) (q1168 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 2) Oom.dotU q286)) (q1169 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q884)) => have q1175 := (fun (q1171 : Oom.Holds false q310) =>
                                   have q1172 := (Oom.fuse_pos _ _ _ _ _ _ q323 rfl rfl rfl false _ q1166 q1171 :); have q1173 := (Oom.fuse_pos _ _ _ _ _ _ q695 rfl rfl rfl true _ q1167 q1171 :); (q1164 q1165 q1172 q1173
                                   (@Oom.fuse_pos _ _ _ _ q310 _ (@Oom.fuse_both _ _ _ q313 _ q286 q326 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1168 q1171)
                                   (@Oom.fuse_pos _ _ _ _ q310 _ (@Oom.fuse_both _ _ _ q750 _ q884 q914 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1169 q1171) :) :);
                                   (Oom.pivot _ _ (fun (q1170 : Oom.Miss false q310) => q1163 q1170) q1175 :)
                                 let q1183 := Oom.dot (Int.ofNat 1) q37 q12
                                 let q1184 := Oom.dot (Int.negSucc 6) Oom.dotU q1183
                                 have q1190 := Oom.fuse_cancel _ _ _ _ _ _ q1001 (Oom.L (Nat.card J)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1191 := Oom.fuse_cancel _ _ _ _ _ _ q1190 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1192 := Oom.fuse_both _ _ _ _ _ _ q1191 Oom.dotU (Int.negSucc 5) (Int.negSucc 6) (Int.negSucc 0) rfl
                                 have q1194 := Oom.fuse_cancel _ _ _ _ _ _ q758 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1195 := Oom.fuse_both _ _ _ _ _ _ q1194 Oom.dotU (Int.negSucc 0) (Int.negSucc 6) (Int.negSucc 7) rfl
                                 have q1199 := fun (q1182 : Oom.Miss false q13 → Oom.Miss true q1184 → False) (q1185 : Oom.Miss false q42 → Oom.Miss true q708 → False) (q1186 : Oom.Miss false q13) => have q1188 := (fun
                                   (q1187 : Oom.Miss true q1184) => q1182 q1186 q1187 :); have q1196 := (Oom.weaken true false (Int.negSucc 7) (Int.negSucc 0) q12 rfl q1186 :); have q1198 := (fun (q1189 : Oom.Holds true q1184) =>
                                   have q1193 := (Oom.fuse_pos _ _ _ _ _ _ q1192 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1189 :); have q1197 := (Oom.fuse_pos _ _ _ _ _ _ q1195 rfl rfl rfl false _ q1196 q1189 :);
                                   (q1185 q1197 q1193 :) :); (Oom.pivot _ _ q1188 q1198 :)
                                 let q1201 := Oom.dot (Int.ofNat 1) q53 q12
                                 let q1202 := Oom.dot (Int.negSucc 5) Oom.dotU q1201
                                 have q1209 := Oom.fuse_left _ _ _ _ _ _ q758 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1210 := Oom.fuse_cancel _ _ _ _ _ _ q1209 q53 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1211 := Oom.fuse_both _ _ _ _ _ _ q1210 Oom.dotU (Int.negSucc 6) (Int.negSucc 5) (Int.negSucc 12) rfl
                                 have q1214 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 12)
                                 have q1215 := Oom.fuse_cancel _ _ _ _ _ _ q1214 (Oom.L (Nat.card J)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1216 := Oom.fuse_cancel _ _ _ _ _ _ q1215 q53 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1217 := Oom.fuse_both _ _ _ _ _ _ q1216 Oom.dotU (Int.negSucc 5) (Int.negSucc 5) (Int.negSucc 0) rfl
                                 have q1219 := Oom.fuse_cancel _ _ _ _ _ _ q758 q53 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1220 := Oom.fuse_both _ _ _ _ _ _ q1219 Oom.dotU (Int.negSucc 0) (Int.negSucc 5) (Int.negSucc 6) rfl
                                 have q1224 := fun (q1200 : Oom.Miss false q13 → Oom.Miss true q1184 → Oom.Miss true q1202 → False) (q1203 : Oom.Miss false q57 → Oom.Miss true q444 → Oom.Miss true (Oom.dot
                                   (Int.negSucc 5) Oom.dotU q724) → False) (q1204 : Oom.Miss false q13) (q1205 : Oom.Miss true q1184) => have q1207 := (fun (q1206 : Oom.Miss true q1202) => q1200 q1204 q1205 q1206 :);
                                   have q1212 := (Oom.weaken true true (Int.negSucc 12) (Int.negSucc 6) q1183 rfl q1205 :); have q1221 := (Oom.weaken true false (Int.negSucc 6) (Int.negSucc 0) q12 rfl q1204 :); have q1223 := (fun
                                   (q1208 : Oom.Holds true q1202) => have q1213 := (Oom.fuse_pos _ _ _ _ _ _ q1211 rfl rfl rfl true _ q1212 q1208 :); have q1218 := (Oom.fuse_pos _ _ _ _ _ _ q1217 rfl rfl rfl true _ (Oom.miss_neg true
                                   (Int.negSucc 0) rfl) q1208 :); have q1222 := (Oom.fuse_pos _ _ _ _ _ _ q1220 rfl rfl rfl false _ q1221 q1208 :); (q1203 q1222 q1213 q1218 :) :); (Oom.pivot _ _ q1207 q1223 :)
                                 have q1233 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.L (Nat.card J)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1234 := Oom.fuse_left _ _ _ _ _ _ q1233 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1235 := Oom.fuse_cancel _ _ _ _ _ _ q1234 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1236 := Oom.fuse_both _ _ _ _ _ _ q1235 Oom.dotU (Int.ofNat 1) (Int.negSucc 7) (Int.negSucc 6) rfl
                                 have q1238 := Oom.fuse_left _ _ _ _ _ _ q1233 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1239 := Oom.fuse_cancel _ _ _ _ _ _ q1238 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1240 := Oom.fuse_both _ _ _ _ _ _ q1239 Oom.dotU (Int.ofNat 2) (Int.negSucc 7) (Int.negSucc 5) rfl
                                 have q1244 := fun (q1225 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q1226 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q13 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) q1183)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) (Oom.L 256) q1201)) → False) (q1227 : Oom.Miss false q13) (q1228 : Oom.Miss true q1184) (q1229 : Oom.Miss true q1202) => have q1231 := (fun (q1230 : Oom.Miss false (Oom.dot
                                   (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q1225 q1230 :); have q1243 := (fun (q1232 : Oom.Holds false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1)
                                   (Oom.L 256) Oom.dotZ))) => have q1237 := (Oom.fuse_pos _ _ _ _ _ _ q1236 rfl rfl rfl true _ q1228 q1232 :); have q1241 := (Oom.fuse_pos _ _ _ _ _ _ q1240 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q1229 q1232 :); (q1226 (@Oom.fuse_pos _ _ _ _ _ _ q1128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
                                   (Int.negSucc 0) rfl) q1232) q1227 q1237 q1241 :) :); (Oom.pivot _ _ q1231 q1243 :)
                                 have q1255 := Oom.fuse_left _ _ _ _ _ _ q1209 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1256 := Oom.fuse_cancel _ _ _ _ _ _ q1255 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1257 := Oom.fuse_both _ _ _ _ _ _ q1256 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q1259 := Oom.fuse_left _ _ _ _ _ _ q758 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1260 := Oom.fuse_left _ _ _ _ _ _ q1259 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1261 := Oom.fuse_cancel _ _ _ _ _ _ q1260 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1262 := Oom.fuse_both _ _ _ _ _ _ q1261 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                 have q1267 := fun (q1245 : Oom.Miss false q747 → False) (q1246 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q312 → Oom.Miss true q483 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q313) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q750) → False) (q1247 : Oom.Miss true
                                   (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q1248 : Oom.Miss false q13) (q1249 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) q1183))) (q1250 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) q1201))) => have q1253 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 2) (Oom.dot
                                   (Int.negSucc 0) (Oom.L 256) Oom.dotZ) rfl q1247 :); have q1265 := (fun (q1252 : Oom.Holds false q747) => have q1254 := (Oom.fuse_pos _ _ _ _ _ _ q760 rfl rfl rfl false _ q1248 q1252 :);
                                   have q1258 := (Oom.fuse_pos _ _ _ _ _ _ q1257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1249 q1252 :);
                                   have q1263 := (Oom.fuse_pos _ _ _ _ _ _ q1262 rfl rfl rfl true _ q1250 q1252 :); (q1246 q1253 q1254 q1258 q1263 (@Oom.fuse_pos _ _ _ _ q747 _ (@Oom.fuse_both _ _ _ q750 _ _ q764 _ _ _ _ (@Eq.refl ℤ
                                   (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1247 q1252) :) :); (Oom.pivot _ _ (fun (q1251 : Oom.Miss false q747) => q1245 q1251) q1265 :)
                                 have q1271 := fun (q1 : Nat.lt q4 q7) => have q234 := (Oom.combine _ _ _ q232 q233 (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q235 := (Oom.combine _ _ _ q140 q199 (Oom.combine _ _ _ q216 q217 q234) :);
                                   have q236 := (Oom.combine _ _ _ q85 q102 (Oom.combine _ _ _ q120 q122 q235) :); have q432 := (fun (q430 : Oom.Miss true q417) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                                   (@Oom.Order.step _ _ q333 q219 _ q371 rfl) q430) :); have q433 := (Oom.combine _ _ _ q413 q217 (Oom.combine _ _ _ q428 q429 q432) :); have q434 := (Oom.combine _ _ _ q385 q122
                                   (Oom.combine _ _ _ q396 q199 q433) :); have q435 := (Oom.combine _ _ _ q352 q357 (Oom.combine _ _ _ q368 q102 q434) :); have q436 := (Oom.combine _ _ _ q331 (And.left
                                   (@Oom.Laws.L_add_lo _ _ q3 rfl)) q435 :); have q437 := (Oom.combine _ _ _ q278 q279 (Oom.combine _ _ _ q306 (And.left q307) q436) :); have q438 := (Oom.combine _ _ _ q67 q236
                                   (Oom.combine _ _ _ q250 q251 q437) :); have q619 := (Oom.combine _ _ _ q618 q432 (And.left (@Oom.Laws.L_add_up _ q6 q7 rfl)) :); have q620 := (Oom.combine _ _ _ q587 q199
                                   (Oom.combine _ _ _ q600 q217 q619) :); have q621 := (Oom.combine _ _ _ q563 q102 (Oom.combine _ _ _ q576 q122 q620) :); have q622 := (Oom.combine _ _ _ q507 q526 (Oom.combine _ _ _ q548 q357 q621) :);
                                   have q702 := (Oom.combine _ _ _ q701 (And.left (@Oom.Laws.L_add_lo _ _ q3 rfl)) (Oom.combine _ _ _ q548 q357 q621) :); have q703 := (Oom.combine _ _ _ q660 q279 (Oom.combine _ _ _ q682
                                   (And.left q307) q702) :); have q704 := (Oom.combine _ _ _ q461 (Oom.combine _ _ _ q478 q251 q622) (Oom.combine _ _ _ q638 q251 q703) :); have q842 := (Oom.combine _ _ _ q840 q841
                                   (Oom.combine _ _ _ q428 q429 q432) :); have q843 := (Oom.combine _ _ _ q810 q122 (Oom.combine _ _ _ q825 q199 q842) :); have q844 := (Oom.combine _ _ _ q788 q357 (Oom.combine _ _ _ q799 q102 q843) :);
                                   have q845 := (Oom.combine _ _ _ q769 (And.right (@Oom.Laws.L_add_lo _ _ q3 rfl)) q844 :); have q987 := (Oom.combine _ _ _ q986 (Oom.combine _ _ _ q428 q429 q432) (And.left
                                   (@Oom.Laws.L_add_up _ q5 q6 rfl)) :); have q988 := (Oom.combine _ _ _ q957 q122 (Oom.combine _ _ _ q968 q199 q987) :); have q989 := (Oom.combine _ _ _ q935 q357 (Oom.combine _ _ _ q946 q102 q988) :);
                                   have q990 := (Oom.combine _ _ _ q919 (And.left (@Oom.Laws.L_add_lo _ _ q3 rfl)) q989 :); have q991 := (Oom.combine _ _ _ q881 q279 (Oom.combine _ _ _ q901 (And.left q307) q990) :);
                                   have q992 := (Oom.combine _ _ _ q734 (Oom.combine _ _ _ q745 q251 q845) (Oom.combine _ _ _ q861 q251 q991) :); have q1114 := (Oom.combine _ _ _ q1113 q619 (And.left (@Oom.Laws.L_add_up _ q5 q6 rfl)) :);
                                   have q1115 := (Oom.combine _ _ _ q1091 q122 (Oom.combine _ _ _ q1102 q199 q1114) :); have q1116 := (Oom.combine _ _ _ q1067 q357 (Oom.combine _ _ _ q1078 q102 q1115) :);
                                   have q1117 := (Oom.combine _ _ _ q1030 q251 (Oom.combine _ _ _ q1048 q526 q1116) :); have q1178 := (Oom.combine _ _ _ q1177 (And.left (@Oom.Laws.L_add_lo _ _ q3 rfl)) q1116 :);
                                   have q1179 := (Oom.combine _ _ _ q1147 q279 (Oom.combine _ _ _ q1162 (And.left q307) q1178) :); have q1180 := (Oom.combine _ _ _ q1015 q1117 (Oom.combine _ _ _ q1132 q251 q1179) :);
                                   have q1181 := (Oom.combine _ _ _ q35 (Oom.combine _ _ _ q51 q438 q704) (Oom.combine _ _ _ q721 q992 q1180) :); have q1268 := (Oom.combine _ _ _ q1267 (And.right (@Oom.Laws.L_add_lo _ _ q3 rfl)) q1116 :);
                                   have q1269 := (Oom.combine _ _ _ q1224 (Oom.combine _ _ _ q1244 q251 q1268) (Oom.combine _ _ _ q1132 q251 q1179) :); (Oom.combine _ _ _ q22 q1181 (Oom.combine _ _ _ q1199 q1269 q1180) :)
                                 exact Nat.le_of_not_gt q1271)
  pre := by
    simp only [Link.pre_join]
    change Gates (fun p : (f.Knob × g.Knob) × _ =>
      let a := (f.get p.1.1).pre p.2
      let b := (g.get p.1.2).pre p.2
      fun i => a i ∨ b i) _
    (suffices q0 : OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + f.toll + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + g.toll + tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
       (nat_lit 1)) ≤ OfNat.ofNat (nat_lit 256) * (f.toll + g.toll + Nat.card I + Nat.card J) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        have q1 := @Cost.own ((f.Knob × g.Knob) × (J → Prop)) instBusProd
        have q2 := Cost.fst (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q1)
        have q3 := Cost.pair q2 (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q1)
        have q4 := @Cost.weaken _ _ _ (I → Prop) _ instBusForall _ (fun s => s) q1 (fun s => Link.pre (f.get s.1.1) s.2)
        have q5 := Cost.map (Cost.pair (Cost.snd (Cost.fst q4)) (Cost.snd q4)) (@pre I J g)
        have q7 := @Cost.last ((f.Knob × g.Knob) × (J → Prop)) (I → Prop) instBusForall (Deck.own ((f.Knob × g.Knob) × (J → Prop))) (fun s => Link.pre (f.get s.1.1) s.2)
        have q8 := @Cost.weaken _ _ _ (I → Prop) _ instBusForall _ _ q7 (fun s => Link.pre (g.get s.1.2) s.2)
        have q9 := @Cost.last ((f.Knob × g.Knob) × (J → Prop)) (I → Prop) instBusForall (Deck.add (Deck.own ((f.Knob × g.Knob) × (J → Prop))) fun s => Link.pre (f.get s.1.1) s.2) (fun s => Link.pre (g.get s.1.2) s.2)
        have q11 := fun (q6 : I) => Cost.map (Cost.pair (Cost.eval q8 q6) (Cost.eval q9 q6)) Gates.orProp
        have q12 := Cost.bind (Cost.map q3 (@pre I J f)) (Cost.bind q5 (@Cost.lam _ _ _ qi1 _ _ _ _ q11))
        exact Cost.le q12 q0)); (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _
                                 let q2 := f.toll + g.toll
                                 let q3 := q2 + Nat.card I + Nat.card J
                                 let q4 := 256 * q3
                                 let q5 := tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)
                                 let q6 := 0 + 0 + g.toll + q5
                                 let q7 := 0 + 0 + f.toll + q6
                                 let q9 := Oom.dot (Int.ofNat 1) (Oom.L f.toll) Oom.dotZ
                                 let q10 := Oom.dot (Int.ofNat 0) Oom.dotU q9
                                 let q12 := Oom.dot (Int.negSucc 0) (Oom.L f.toll) Oom.dotZ
                                 let q13 := Oom.dot (Int.negSucc 0) Oom.dotU q12
                                 have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                 have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L f.toll) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q22 := fun (q8 : Oom.Miss false q10 → False) (q11 : Oom.Miss false q13 → False) => have q20 := (fun (q15 : Oom.Holds false q10) => have q19 := (Oom.fuse_pos _ _ _ _ _ _ q18 rfl rfl rfl false _
                                   (Oom.miss_neg false (Int.negSucc 0) rfl) q15 :); (q11 q19 :) :); (Oom.pivot _ _ (fun (q14 : Oom.Miss false q10) => q8 q14) q20 :)
                                 let q24 := Oom.L (Nat.card I)
                                 let q25 := Oom.dot (Int.ofNat 1) q24 Oom.dotZ
                                 let q26 := Oom.dot (Int.negSucc 6) Oom.dotU q25
                                 let q28 := Oom.dot (Int.negSucc 0) q24 Oom.dotZ
                                 let q29 := Oom.dot (Int.negSucc 0) Oom.dotU q28
                                 have q33 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
                                 have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.negSucc 0) (Int.negSucc 6) (Int.negSucc 0) rfl
                                 have q39 := fun (q23 : Oom.Miss false q10 → Oom.Miss true q26 → False) (q27 : Oom.Miss false q29 → Oom.Miss false q10 → False) (q30 : Oom.Miss false q10) => have q37 := (fun (q32 : Oom.Holds true q26) =>
                                   have q36 := (Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q32 :); (q27 q36 q30 :) :); (Oom.pivot _ _ (fun (q31 : Oom.Miss true q26) => q23 q30 q31) q37 :)
                                 let q41 := Oom.dot (Int.ofNat 0) Oom.dotU q25
                                 have q47 := Oom.fuse_cancel _ _ _ _ _ _ q16 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q52 := fun (q40 : Oom.Miss false q41 → Oom.Miss false q10 → False) (q42 : Oom.Miss false q29 → Oom.Miss false q10 → Oom.Miss true q26 → False) (q43 : Oom.Miss false q10) (q44 : Oom.Miss true q26) =>
                                   have q50 := (fun (q46 : Oom.Holds false q41) => have q49 := (Oom.fuse_pos _ _ _ _ _ _ q48 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q46 :); (q42 q49 q43 q44 :) :);
                                   (Oom.pivot _ _ (fun (q45 : Oom.Miss false q41) => q40 q45 q43) q50 :)
                                 let q54 := Oom.L g.toll
                                 let q55 := Oom.dot (Int.ofNat 1) q54 Oom.dotZ
                                 let q56 := Oom.dot (Int.ofNat 0) Oom.dotU q55
                                 let q58 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 Oom.dotZ)
                                 have q64 := Oom.fuse_cancel _ _ _ _ _ _ q16 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q68 := fun (q53 : Oom.Miss false q41 → Oom.Miss false q56 → Oom.Miss false q10 → False) (q57 : Oom.Miss false q58 → Oom.Miss false q41 → Oom.Miss false q10 → False) (q59 : Oom.Miss false q41)
                                   (q60 : Oom.Miss false q10) => have q62 := (fun (q61 : Oom.Miss false q56) => q53 q59 q61 q60 :); have q67 := (fun (q63 : Oom.Holds false q56) =>
                                   have q66 := (Oom.fuse_pos _ _ _ _ _ _ q65 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q63 :); (q57 q66 q59 q60 :) :); (Oom.pivot _ _ q62 q67 :)
                                 let q70 := Oom.L (0 + 0 + f.toll)
                                 let q71 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q70 q9)
                                 let q73 := Oom.dot (Int.ofNat 1) q70 Oom.dotZ
                                 let q74 := Oom.dot (Int.ofNat 0) Oom.dotU q73
                                 have q80 := Oom.fuse_right _ _ _ _ _ _ q16 (Oom.L f.toll) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q70 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q86 := fun (q69 : Oom.Miss false q71 → False) (q72 : Oom.Miss false q41 → Oom.Miss false q56 → Oom.Miss false q74 → False) (q75 : Oom.Miss false q41) (q76 : Oom.Miss false q56)
                                   (q77 : Oom.Miss false q10) => have q84 := (fun (q79 : Oom.Holds false q71) => have q83 := (Oom.fuse_pos _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q77 q79 :);
                                   (q72 q75 q76 q83 :) :); (Oom.pivot _ _ (fun (q78 : Oom.Miss false q71) => q69 q78) q84 :)
                                 have q87 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + f.toll))
                                 have q88 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                 have q89 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                 have q90 := Oom.fuse_left _ _ _ _ _ _ q89 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q93 := Oom.fuse_neg _ _ _ _ _ _ q92 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q16 _ _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl)))
                                 have q94 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q96 := Oom.fuse_pos _ _ _ _ _ _ q95 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                 have q97 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q96
                                 have q98 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q88) q93 q97
                                 have q99 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q101 := Oom.fuse_pos _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q98)
                                 have q102 := Oom.FM.Forward.constImp (Oom.Miss false q71) _ q101
                                 have q103 := Oom.FM.Forward.lift2 (Oom.Miss false q71) _ _ (And.right (And.right q87)) (@Oom.FM.Forward.trivialImp _) q102
                                 let q105 := Oom.L (0 + 0 + g.toll)
                                 let q106 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q105 q55)
                                 let q108 := Oom.dot (Int.ofNat 1) q105 Oom.dotZ
                                 let q109 := Oom.dot (Int.ofNat 0) Oom.dotU q108
                                 have q115 := Oom.fuse_right _ _ _ _ _ _ q16 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 q105 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q121 := fun (q104 : Oom.Miss false q106 → False) (q107 : Oom.Miss false q41 → Oom.Miss false q109 → Oom.Miss false q74 → False) (q110 : Oom.Miss false q41) (q111 : Oom.Miss false q56)
                                   (q112 : Oom.Miss false q74) => have q119 := (fun (q114 : Oom.Holds false q106) => have q118 := (Oom.fuse_pos _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q111 q114 :); (q107 q110 q118 q112 :) :); (Oom.pivot _ _ (fun (q113 : Oom.Miss false q106) => q104 q113) q119 :)
                                 have q122 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + g.toll))
                                 have q123 := Oom.FM.Forward.lift2 (Oom.Miss false q106) _ _ (And.right (And.right q122)) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q101)
                                 let q125 := Oom.L q5
                                 let q126 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q125 q25)
                                 let q128 := Oom.dot (Int.ofNat 1) q125 Oom.dotZ
                                 let q129 := Oom.dot (Int.ofNat 0) Oom.dotU q128
                                 have q135 := Oom.fuse_right _ _ _ _ _ _ q16 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 q125 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q141 := fun (q124 : Oom.Miss false q126 → False) (q127 : Oom.Miss false q129 → Oom.Miss false q109 → Oom.Miss false q74 → False) (q130 : Oom.Miss false q41) (q131 : Oom.Miss false q109)
                                   (q132 : Oom.Miss false q74) => have q139 := (fun (q134 : Oom.Holds false q126) => have q138 := (Oom.fuse_pos _ _ _ _ _ _ q137 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q130 q134 :); (q127 q138 q131 q132 :) :); (Oom.pivot _ _ (fun (q133 : Oom.Miss false q126) => q124 q133) q139 :)
                                 have q142 := Oom.fuse_right _ _ _ _ _ _ q89 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 let q143 := @Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => 0 + 0 + 1))
                                 have q144 := Oom.fuse_left _ _ _ _ _ _ q142 q143 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 q125 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 let q148 := peak fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)
                                 let q149 := Oom.L (Nat.card I * q148)
                                 let q150 := Oom.L q148
                                 have q153 := fun (q147 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q149 (Oom.dot (Int.ofNat 1) q150 q25)))) (q151 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q149 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q148 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q149 _ _ _ (@Oom.Order.step _ _ q24 q150 _ q25 rfl) rfl) q147) q151
                                 have q154 := Oom.fuse_cancel _ _ _ _ _ _ q89 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q155 := Oom.fuse_left _ _ _ _ _ _ q154 q150 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q149 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q159 := peak_le (fun (q158 : I) => Nat.le_refl (0 + 0 + 1))
                                 have q160 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 1)))
                                 have q161 := Oom.fuse_left _ _ _ _ _ _ q89 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q162 := Oom.fuse_cancel _ _ _ _ _ _ q161 (Oom.L (0 + 0 + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q164 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q166 := Oom.fuse_pos _ _ _ _ _ _ q165 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                 have q167 := Oom.fuse_neg _ _ _ _ _ _ q163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q166
                                 have q168 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ _ (And.right q160) q167
                                   (@Oom.FM.Forward.constImp _ _ q101)
                                 have q169 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L (0 + 0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q171 := Oom.fuse_pos _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q168)
                                 have q172 := Oom.fuse_left _ _ _ _ _ _ q89 (Oom.L (0 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q173 := Oom.fuse_cancel _ _ _ _ _ _ q172 q150 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q175 := Oom.fuse_neg _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q171
                                 have q176 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q150 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 1)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q159) q175
                                 have q177 := Oom.fuse_cancel _ _ _ _ _ _ q16 q150 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q179 := Oom.fuse_pos _ _ _ _ _ _ q178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q176)
                                 have q180 := Oom.fuse_neg _ _ _ _ _ _ q157 rfl rfl rfl false false q179
                                 have q181 := Oom.fuse_cancel _ _ _ _ _ _ q142 q149 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q183 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q184 := Oom.fuse_pos _ _ _ _ _ _ q183 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                                 have q185 := Oom.fuse_neg _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q184
                                 have q186 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q153 q180 q185)
                                 have q187 := Oom.fuse_cancel _ _ _ _ _ _ q47 q149 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q189 := Oom.fuse_pos _ _ _ _ _ _ q188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q186
                                 have q190 := Oom.fuse_left _ _ _ _ _ _ q142 q149 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q191 := Oom.fuse_cancel _ _ _ _ _ _ q190 q143 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q193 := Oom.fuse_neg _ _ _ _ _ _ q192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q189
                                 have q194 := @Oom.sum_bound I (Fintype.ofFinite I) (fun i => 0 + 0 + 1)
                                 have q195 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q143 (Oom.dot (Int.ofNat 1) q149 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q194) q193
                                 have q196 := Oom.fuse_cancel _ _ _ _ _ _ q47 q143 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q198 := Oom.fuse_pos _ _ _ _ _ _ q197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q195)
                                 have q199 := Oom.fuse_neg _ _ _ _ _ _ q146 rfl rfl rfl false false q198
                                 have q200 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q125 (Oom.dot (Int.ofNat 1) q143 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q5 _ (@Oom.eq_le q5 _ rfl)) q199
                                 let q202 := Oom.L q6
                                 let q203 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q202 q108)
                                 let q205 := Oom.dot (Int.ofNat 1) q202 Oom.dotZ
                                 have q212 := Oom.fuse_right _ _ _ _ _ _ q16 q105 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q213 := Oom.fuse_cancel _ _ _ _ _ _ q212 q202 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q217 := fun (q201 : Oom.Miss false q203 → Oom.Miss false q129 → False) (q204 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q205) → Oom.Miss false q74 → False) (q206 : Oom.Miss false q129)
                                   (q207 : Oom.Miss false q109) (q208 : Oom.Miss false q74) => have q210 := (fun (q209 : Oom.Miss false q203) => q201 q209 q206 :); have q216 := (fun (q211 : Oom.Holds false q203) =>
                                   have q215 := (Oom.fuse_pos _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q207 q211 :); (q204 q215 q208 :) :); (Oom.pivot _ _ q210 q216 :)
                                 have q218 := And.left (And.right (@Oom.Laws.L_add_up _ q5 q6 rfl))
                                 let q220 := Oom.L q7
                                 let q221 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q220 q73)
                                 have q228 := Oom.fuse_right _ _ _ _ _ _ q16 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q229 := Oom.fuse_cancel _ _ _ _ _ _ q228 q220 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q233 := fun (q219 : Oom.Miss false q221 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q205) → False) (q222 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                   (Int.ofNat 1) q220 Oom.dotZ)) → False) (q223 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q205)) (q224 : Oom.Miss false q74) => have q226 := (fun (q225 : Oom.Miss false q221) => q219 q225 q223 :);
                                   have q232 := (fun (q227 : Oom.Holds false q221) => have q231 := (Oom.fuse_pos _ _ _ _ _ _ q230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q224 q227 :); (q222 q231 :) :);
                                   (Oom.pivot _ _ q226 q232 :)
                                 have q234 := And.left (And.right (@Oom.Laws.L_add_up _ q6 q7 rfl))
                                 have q248 := fun (q238 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q239 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q58 → Oom.Miss false q41 → Oom.Miss false q10 → False) (q240 : Oom.Miss false q58) (q241 : Oom.Miss false q41) (q242 : Oom.Miss false q10) => have q244 := (fun
                                   (q243 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q238 q243 :); have q247 := (fun (q245 : Oom.Holds false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot
                                   (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q239 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q33 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q245) q240 q241 q242 :); (Oom.pivot _ _ q244 q247 :)
                                 have q249 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 256) 8 (@Eq.refl Bool true)
                                 let q251 := Oom.L q2
                                 let q252 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q251 (Oom.dot (Int.negSucc 0) q54 Oom.dotZ))
                                 let q254 := Oom.dot (Int.negSucc 0) q251 Oom.dotZ
                                 let q255 := Oom.dot (Int.negSucc 0) Oom.dotU q254
                                 let q256 := Oom.dot (Int.negSucc 0) (Oom.L 256) q55
                                 let q257 := Oom.dot (Int.negSucc 0) q251 q256
                                 have q265 := Oom.fuse_right _ _ _ _ _ _ q16 q54 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 q251 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q269 := Oom.fuse_cancel _ _ _ _ _ _ q16 q54 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q270 := Oom.fuse_left _ _ _ _ _ _ q269 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q271 := Oom.fuse_cancel _ _ _ _ _ _ q270 q251 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q276 := fun (q250 : Oom.Miss false q252 → False) (q253 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q255 → Oom.Miss false q41 → Oom.Miss false q10 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q257) → False) (q258 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q259 : Oom.Miss false q58) (q260 : Oom.Miss false q41) (q261 : Oom.Miss false q10) => have q264 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0)
                                   (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ) rfl q258 :); have q274 := (fun (q263 : Oom.Holds false q252) => have q268 := (Oom.fuse_pos _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q259 q263 :); have q273 := (Oom.fuse_pos _ _ _ _ _ _ q272 rfl rfl rfl true _ q258 q263 :); (q253 q264 q268 q260 q261 q273 :) :);
                                   (Oom.pivot _ _ (fun (q262 : Oom.Miss false q252) => q250 q262) q274 :)
                                 have q277 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                 let q279 := Oom.L (q2 + Nat.card I)
                                 let q280 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q279 q254)
                                 let q282 := Oom.dot (Int.negSucc 0) q279 Oom.dotZ
                                 let q283 := Oom.dot (Int.negSucc 0) Oom.dotU q282
                                 let q284 := Oom.dot (Int.negSucc 0) q279 q256
                                 have q292 := Oom.fuse_right _ _ _ _ _ _ q16 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q293 := Oom.fuse_cancel _ _ _ _ _ _ q292 q279 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q294 := Oom.fuse_both _ _ _ _ _ _ q293 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q296 := Oom.fuse_left _ _ _ _ _ _ q16 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q297 := Oom.fuse_left _ _ _ _ _ _ q296 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q298 := Oom.fuse_right _ _ _ _ _ _ q297 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q279 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q304 := fun (q278 : Oom.Miss false q280 → False) (q281 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q283 → Oom.Miss false q41 → Oom.Miss false q10 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q284) → False) (q285 : Oom.Miss false (Oom.dot
                                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q286 : Oom.Miss false q255) (q287 : Oom.Miss false q41) (q288 : Oom.Miss false q10) (q289 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 0) Oom.dotU q257)) => have q302 := (fun (q291 : Oom.Holds false q280) => have q295 := (Oom.fuse_pos _ _ _ _ _ _ q294 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q286 q291 :); have q301 := (Oom.fuse_pos _ _ _ _ _ _ q300 rfl rfl rfl true _ q289 q291 :); (q281 q285 q295 q287 q288 q301 :) :);
                                   (Oom.pivot _ _ (fun (q290 : Oom.Miss false q280) => q278 q290) q302 :)
                                 have q305 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (q2 + Nat.card I))
                                 let q307 := Oom.L q3
                                 let q308 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q307 q282)
                                 let q310 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q307 Oom.dotZ)
                                 let q311 := Oom.dot (Int.negSucc 0) q307 q256
                                 have q319 := Oom.fuse_right _ _ _ _ _ _ q16 q279 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 q307 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q323 := Oom.fuse_right _ _ _ _ _ _ q297 q279 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q324 := Oom.fuse_cancel _ _ _ _ _ _ q323 q307 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q325 := Oom.fuse_both _ _ _ _ _ _ q324 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q329 := fun (q306 : Oom.Miss false q308 → False) (q309 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q310 → Oom.Miss false q41 → Oom.Miss false q10 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q311) → False) (q312 : Oom.Miss false (Oom.dot
                                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q313 : Oom.Miss false q283) (q314 : Oom.Miss false q41) (q315 : Oom.Miss false q10) (q316 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 0) Oom.dotU q284)) => have q327 := (fun (q318 : Oom.Holds false q308) => have q322 := (Oom.fuse_pos _ _ _ _ _ _ q321 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q313 q318 :); have q326 := (Oom.fuse_pos _ _ _ _ _ _ q325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q316 q318 :);
                                   (q309 q312 q322 q314 q315 q326 :) :); (Oom.pivot _ _ (fun (q317 : Oom.Miss false q308) => q306 q317) q327 :)
                                 let q331 := Oom.L q4
                                 let q332 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q331 (Oom.dot (Int.negSucc 0) q307 (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))
                                 let q334 := Oom.dot (Int.negSucc 0) q331 q55
                                 let q335 := Oom.dot (Int.ofNat 0) Oom.dotU q334
                                 have q344 := Oom.fuse_right _ _ _ _ _ _ q296 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q345 := Oom.fuse_right _ _ _ _ _ _ q344 q307 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q346 := Oom.fuse_cancel _ _ _ _ _ _ q345 q331 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q350 := fun (q330 : Oom.Miss false q332 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q310 → False)
                                   (q333 : Oom.Miss false q41 → Oom.Miss false q10 → Oom.Miss true q335 → False) (q336 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))
                                   (q337 : Oom.Miss false q310) (q338 : Oom.Miss false q41) (q339 : Oom.Miss false q10) (q340 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q311)) => have q342 := (fun (q341 : Oom.Miss false q332) =>
                                   q330 q341 q336 q337 :); have q349 := (fun (q343 : Oom.Holds false q332) => have q348 := (Oom.fuse_pos _ _ _ _ _ _ q347 rfl rfl rfl true _ q340 q343 :); (q333 q338 q339 q348 :) :);
                                   (Oom.pivot _ _ q342 q349 :)
                                 have q355 := fun (q351 : Oom.Miss false q332) (q352 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q353 : Oom.Miss false q310) =>
                                   Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q331 _ _ _ (@Oom.Order.step _ _ _ q307 _ _ rfl) rfl) q351) q352 q353
                                 have q366 := fun (q356 : Oom.Miss false q71 → False) (q357 : Oom.Miss false q41 → Oom.Miss false q74 → Oom.Miss true q335 → False) (q358 : Oom.Miss false q41) (q359 : Oom.Miss false q10)
                                   (q360 : Oom.Miss true q335) => have q364 := (fun (q362 : Oom.Holds false q71) => have q363 := (Oom.fuse_pos _ _ _ _ _ _ q82 rfl rfl rfl false _ q359 q362 :); (q357 q358 q363 q360 :) :);
                                   (Oom.pivot _ _ (fun (q361 : Oom.Miss false q71) => q356 q361) q364 :)
                                 let q369 := Oom.dot (Int.negSucc 0) q331 Oom.dotZ
                                 let q370 := Oom.dot (Int.ofNat 1) q105 q369
                                 let q371 := Oom.dot (Int.ofNat 0) Oom.dotU q370
                                 have q377 := Oom.fuse_left _ _ _ _ _ _ q115 q331 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q378 := Oom.fuse_cancel _ _ _ _ _ _ q377 q105 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q383 := fun (q367 : Oom.Miss false q106 → False) (q368 : Oom.Miss false q41 → Oom.Miss false q74 → Oom.Miss true q371 → False) (q372 : Oom.Miss false q41) (q373 : Oom.Miss false q74)
                                   (q374 : Oom.Miss true q335) => have q381 := (fun (q376 : Oom.Holds false q106) => have q380 := (Oom.fuse_pos _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q374 q376 :); (q368 q372 q373 q380 :) :); (Oom.pivot _ _ (fun (q375 : Oom.Miss false q106) => q367 q375) q381 :)
                                 have q394 := fun (q384 : Oom.Miss false q126 → False) (q385 : Oom.Miss false q129 → Oom.Miss false q74 → Oom.Miss true q371 → False) (q386 : Oom.Miss false q41) (q387 : Oom.Miss false q74)
                                   (q388 : Oom.Miss true q371) => have q392 := (fun (q390 : Oom.Holds false q126) => have q391 := (Oom.fuse_pos _ _ _ _ _ _ q137 rfl rfl rfl false _ q386 q390 :); (q385 q391 q387 q388 :) :);
                                   (Oom.pivot _ _ (fun (q389 : Oom.Miss false q126) => q384 q389) q392 :)
                                 let q397 := Oom.dot (Int.ofNat 1) q202 q369
                                 let q398 := Oom.dot (Int.ofNat 0) Oom.dotU q397
                                 have q405 := Oom.fuse_left _ _ _ _ _ _ q16 q331 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q406 := Oom.fuse_right _ _ _ _ _ _ q405 q105 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 q202 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q411 := fun (q395 : Oom.Miss false q203 → Oom.Miss false q129 → False) (q396 : Oom.Miss false q74 → Oom.Miss true q398 → False) (q399 : Oom.Miss false q129) (q400 : Oom.Miss false q74)
                                   (q401 : Oom.Miss true q371) => have q403 := (fun (q402 : Oom.Miss false q203) => q395 q402 q399 :); have q410 := (fun (q404 : Oom.Holds false q203) =>
                                   have q409 := (Oom.fuse_pos _ _ _ _ _ _ q408 rfl rfl rfl true _ q401 q404 :); (q396 q400 q409 :) :); (Oom.pivot _ _ q403 q410 :)
                                 let q413 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q220 q205)
                                 let q415 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q220 q369)
                                 have q421 := Oom.fuse_right _ _ _ _ _ _ q405 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q422 := Oom.fuse_cancel _ _ _ _ _ _ q421 q220 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q423 := Oom.fuse_both _ _ _ _ _ _ q422 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q426 := fun (q412 : Oom.Miss false q413 → Oom.Miss false q74 → False) (q414 : Oom.Miss true q415 → False) (q416 : Oom.Miss false q74) (q417 : Oom.Miss true q398) => have q419 := (fun
                                   (q418 : Oom.Miss false q413) => q412 q418 q416 :); have q425 := (fun (q420 : Oom.Holds false q413) => have q424 := (Oom.fuse_pos _ _ _ _ _ _ q423 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q417 q420 :); (q414 q424 :) :); (Oom.pivot _ _ q419 q425 :)
                                 have q427 := And.right (And.right (@Oom.Laws.L_add_up _ q6 q7 rfl))
                                 let q439 := Oom.dot (Int.negSucc 0) q54 q25
                                 have q447 := Oom.fuse_left _ _ _ _ _ _ q16 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q448 := Oom.fuse_cancel _ _ _ _ _ _ q447 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) rfl
                                 have q452 := fun (q437 : Oom.Miss false q29 → Oom.Miss false q56 → Oom.Miss false q10 → False) (q438 : Oom.Miss false q58 → Oom.Miss false q10 → Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU q439) → False)
                                   (q440 : Oom.Miss false q29) (q441 : Oom.Miss false q10) (q442 : Oom.Miss true q26) => have q444 := (fun (q443 : Oom.Miss false q56) => q437 q440 q443 q441 :); have q451 := (fun
                                   (q445 : Oom.Holds false q56) => have q446 := (Oom.fuse_pos _ _ _ _ _ _ q65 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q445 :);
                                   have q450 := (Oom.fuse_pos _ _ _ _ _ _ q449 rfl rfl rfl true _ q442 q445 :); (q438 q446 q441 q450 :) :); (Oom.pivot _ _ q444 q451 :)
                                 have q463 := fun (q453 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q454 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q29 → Oom.Miss false q56 → Oom.Miss false q10 → False) (q455 : Oom.Miss false q29) (q456 : Oom.Miss false q56) (q457 : Oom.Miss false q10) => have q459 := (fun
                                   (q458 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q453 q458 :); have q462 := (fun (q460 : Oom.Holds false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot
                                   (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q454 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q33 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q460) q455 q456 q457 :); (Oom.pivot _ _ q459 q462 :)
                                 let q465 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q279 q28)
                                 let q467 := Oom.dot (Int.negSucc 0) (Oom.L 256) q25
                                 let q468 := Oom.dot (Int.negSucc 0) q279 q467
                                 have q476 := Oom.fuse_right _ _ _ _ _ _ q16 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q477 := Oom.fuse_cancel _ _ _ _ _ _ q476 q279 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q480 := Oom.fuse_cancel _ _ _ _ _ _ q16 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q481 := Oom.fuse_left _ _ _ _ _ _ q480 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q482 := Oom.fuse_cancel _ _ _ _ _ _ q481 q279 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q483 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q487 := fun (q464 : Oom.Miss false q465 → False) (q466 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q283 → Oom.Miss false q56 → Oom.Miss false q10 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q468) → False) (q469 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q470 : Oom.Miss false q29) (q471 : Oom.Miss false q56) (q472 : Oom.Miss false q10) => have q475 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0)
                                   (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ) rfl q469 :); have q485 := (fun (q474 : Oom.Holds false q465) => have q479 := (Oom.fuse_pos _ _ _ _ _ _ q478 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q470 q474 :); have q484 := (Oom.fuse_pos _ _ _ _ _ _ q483 rfl rfl rfl true _ q469 q474 :); (q466 q475 q479 q471 q472 q484 :) :);
                                   (Oom.pivot _ _ (fun (q473 : Oom.Miss false q465) => q464 q473) q485 :)
                                 let q490 := Oom.dot (Int.negSucc 0) q307 q467
                                 have q499 := Oom.fuse_left _ _ _ _ _ _ q447 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q500 := Oom.fuse_right _ _ _ _ _ _ q499 q279 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q501 := Oom.fuse_cancel _ _ _ _ _ _ q500 q307 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q502 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q506 := fun (q488 : Oom.Miss false q308 → False) (q489 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q310 → Oom.Miss false q56 → Oom.Miss false q10 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q490) → False) (q491 : Oom.Miss false (Oom.dot
                                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q492 : Oom.Miss false q283) (q493 : Oom.Miss false q56) (q494 : Oom.Miss false q10) (q495 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 0) Oom.dotU q468)) => have q504 := (fun (q497 : Oom.Holds false q308) => have q498 := (Oom.fuse_pos _ _ _ _ _ _ q321 rfl rfl rfl false _ q492 q497 :);
                                   have q503 := (Oom.fuse_pos _ _ _ _ _ _ q502 rfl rfl rfl true _ q495 q497 :); (q489 q491 q498 q493 q494 q503 :) :); (Oom.pivot _ _ (fun (q496 : Oom.Miss false q308) => q488 q496) q504 :)
                                 let q509 := Oom.dot (Int.negSucc 0) q331 q25
                                 let q510 := Oom.dot (Int.ofNat 0) Oom.dotU q509
                                 have q519 := Oom.fuse_right _ _ _ _ _ _ q447 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q520 := Oom.fuse_right _ _ _ _ _ _ q519 q307 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q521 := Oom.fuse_cancel _ _ _ _ _ _ q520 q331 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q525 := fun (q507 : Oom.Miss false q332 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q310 → False)
                                   (q508 : Oom.Miss false q56 → Oom.Miss false q10 → Oom.Miss true q510 → False) (q511 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))
                                   (q512 : Oom.Miss false q310) (q513 : Oom.Miss false q56) (q514 : Oom.Miss false q10) (q515 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q490)) => have q517 := (fun (q516 : Oom.Miss false q332) =>
                                   q507 q516 q511 q512 :); have q524 := (fun (q518 : Oom.Holds false q332) => have q523 := (Oom.fuse_pos _ _ _ _ _ _ q522 rfl rfl rfl true _ q515 q518 :); (q508 q513 q514 q523 :) :);
                                   (Oom.pivot _ _ q517 q524 :)
                                 have q536 := fun (q526 : Oom.Miss false q71 → False) (q527 : Oom.Miss false q56 → Oom.Miss false q74 → Oom.Miss true q510 → False) (q528 : Oom.Miss false q56) (q529 : Oom.Miss false q10)
                                   (q530 : Oom.Miss true q510) => have q534 := (fun (q532 : Oom.Holds false q71) => have q533 := (Oom.fuse_pos _ _ _ _ _ _ q82 rfl rfl rfl false _ q529 q532 :); (q527 q528 q533 q530 :) :);
                                   (Oom.pivot _ _ (fun (q531 : Oom.Miss false q71) => q526 q531) q534 :)
                                 have q547 := fun (q537 : Oom.Miss false q106 → False) (q538 : Oom.Miss false q109 → Oom.Miss false q74 → Oom.Miss true q510 → False) (q539 : Oom.Miss false q56) (q540 : Oom.Miss false q74)
                                   (q541 : Oom.Miss true q510) => have q545 := (fun (q543 : Oom.Holds false q106) => have q544 := (Oom.fuse_pos _ _ _ _ _ _ q117 rfl rfl rfl false _ q539 q543 :); (q538 q544 q540 q541 :) :);
                                   (Oom.pivot _ _ (fun (q542 : Oom.Miss false q106) => q537 q542) q545 :)
                                 let q550 := Oom.dot (Int.ofNat 1) q125 q369
                                 have q556 := Oom.fuse_left _ _ _ _ _ _ q135 q331 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q557 := Oom.fuse_cancel _ _ _ _ _ _ q556 q125 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q558 := Oom.fuse_both _ _ _ _ _ _ q557 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q562 := fun (q548 : Oom.Miss false q126 → False) (q549 : Oom.Miss false q109 → Oom.Miss false q74 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q550) → False) (q551 : Oom.Miss false q109)
                                   (q552 : Oom.Miss false q74) (q553 : Oom.Miss true q510) => have q560 := (fun (q555 : Oom.Holds false q126) => have q559 := (Oom.fuse_pos _ _ _ _ _ _ q558 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q553 q555 :); (q549 q551 q552 q559 :) :); (Oom.pivot _ _ (fun (q554 : Oom.Miss false q126) => q548 q554) q560 :)
                                 let q564 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q202 q128)
                                 have q572 := Oom.fuse_right _ _ _ _ _ _ q405 q125 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q573 := Oom.fuse_cancel _ _ _ _ _ _ q572 q202 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q574 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q577 := fun (q563 : Oom.Miss false q564 → Oom.Miss false q109 → False) (q565 : Oom.Miss false q74 → Oom.Miss true q398 → False) (q566 : Oom.Miss false q109) (q567 : Oom.Miss false q74)
                                   (q568 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q550)) => have q570 := (fun (q569 : Oom.Miss false q564) => q563 q569 q566 :); have q576 := (fun (q571 : Oom.Holds false q564) =>
                                   have q575 := (Oom.fuse_pos _ _ _ _ _ _ q574 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q568 q571 :); (q565 q567 q575 :) :); (Oom.pivot _ _ q570 q576 :)
                                 have q578 := And.right (And.right (@Oom.Laws.L_add_up _ q5 q6 rfl))
                                 let q586 := Oom.dot (Int.negSucc 0) (Oom.L 256) q439
                                 have q593 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 7)
                                 have q594 := Oom.fuse_cancel _ _ _ _ _ _ q593 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q595 := Oom.fuse_both _ _ _ _ _ _ q594 Oom.dotU (Int.ofNat 1) (Int.negSucc 7) (Int.negSucc 0) rfl
                                 have q597 := Oom.fuse_left _ _ _ _ _ _ q447 q54 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q598 := Oom.fuse_cancel _ _ _ _ _ _ q597 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q599 := Oom.fuse_both _ _ _ _ _ _ q598 Oom.dotU (Int.ofNat 1) (Int.negSucc 7) (Int.negSucc 6) rfl
                                 have q602 := fun (q584 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q585 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q58 → Oom.Miss false q10 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q586) → False) (q587 : Oom.Miss false q58) (q588 : Oom.Miss false q10) (q589 : Oom.Miss true
                                   (Oom.dot (Int.negSucc 6) Oom.dotU q439)) => have q591 := (fun (q590 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q584 q590 :); have q601 := (fun
                                   (q592 : Oom.Holds false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => have q596 := (Oom.fuse_pos _ _ _ _ _ _ q595 rfl rfl rfl true _ (Oom.miss_neg true
                                   (Int.negSucc 0) rfl) q592 :); have q600 := (Oom.fuse_pos _ _ _ _ _ _ q599 rfl rfl rfl true _ q589 q592 :); (q585 q596 q587 q588 q600 :) :); (Oom.pivot _ _ q591 q601 :)
                                 let q605 := Oom.dot (Int.negSucc 0) q251 q467
                                 have q614 := Oom.fuse_right _ _ _ _ _ _ q447 q54 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q615 := Oom.fuse_left _ _ _ _ _ _ q614 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q616 := Oom.fuse_cancel _ _ _ _ _ _ q615 q251 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q617 := Oom.fuse_both _ _ _ _ _ _ q616 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q622 := fun (q603 : Oom.Miss false q252 → False) (q604 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q255 → Oom.Miss false q10 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q257) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q605) → False) (q606 : Oom.Miss true
                                   (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q607 : Oom.Miss false q58) (q608 : Oom.Miss false q10) (q609 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q586)) =>
                                   have q612 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 1) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ) rfl q606 :); have q620 := (fun (q611 : Oom.Holds false q252) =>
                                   have q613 := (Oom.fuse_pos _ _ _ _ _ _ q267 rfl rfl rfl false _ q607 q611 :); have q618 := (Oom.fuse_pos _ _ _ _ _ _ q617 rfl rfl rfl true _ q609 q611 :); (q604 q612 q613 q608 (@Oom.fuse_pos _ _ _ _ q252 _
                                   (@Oom.fuse_both _ _ _ q257 _ _ q271 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q606 q611) q618 :) :);
                                   (Oom.pivot _ _ (fun (q610 : Oom.Miss false q252) => q603 q610) q620 :)
                                 have q633 := Oom.fuse_right _ _ _ _ _ _ q499 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q634 := Oom.fuse_cancel _ _ _ _ _ _ q633 q279 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q635 := Oom.fuse_both _ _ _ _ _ _ q634 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q640 := fun (q623 : Oom.Miss false q280 → False) (q624 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q283 → Oom.Miss false q10 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q284) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q468) → False) (q625 : Oom.Miss false
                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q626 : Oom.Miss false q255) (q627 : Oom.Miss false q10) (q628 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q257))
                                   (q629 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q605)) => have q638 := (fun (q631 : Oom.Holds false q280) => have q632 := (Oom.fuse_pos _ _ _ _ _ _ q294 rfl rfl rfl false _ q626 q631 :);
                                   have q636 := (Oom.fuse_pos _ _ _ _ _ _ q635 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q629 q631 :); (q624 q625 q632 q627 (@Oom.fuse_pos _ _ _ _ q280 _
                                   (@Oom.fuse_both _ _ _ q284 _ q257 q299 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q628 q631) q636 :) :);
                                   (Oom.pivot _ _ (fun (q630 : Oom.Miss false q280) => q623 q630) q638 :)
                                 have q654 := fun (q641 : Oom.Miss false q308 → False) (q642 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q310 → Oom.Miss false q10 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q311) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q490) → False) (q643 : Oom.Miss false
                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q644 : Oom.Miss false q283) (q645 : Oom.Miss false q10) (q646 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q284))
                                   (q647 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q468)) => have q652 := (fun (q649 : Oom.Holds false q308) => have q650 := (Oom.fuse_pos _ _ _ _ _ _ q321 rfl rfl rfl false _ q644 q649 :);
                                   (q642 q643 q650 q645 (@Oom.fuse_pos _ _ _ _ q308 _ (@Oom.fuse_both _ _ _ q311 _ q284 q324 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q646 q649)
                                   (@Oom.fuse_pos _ _ _ _ q308 _ (@Oom.fuse_both _ _ _ q490 _ q468 q501 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q647 q649) :) :);
                                   (Oom.pivot _ _ (fun (q648 : Oom.Miss false q308) => q641 q648) q652 :)
                                 let q657 := Oom.dot (Int.ofNat 1) Oom.dotU q334
                                 let q658 := Oom.dot (Int.ofNat 1) Oom.dotU q509
                                 have q669 := fun (q655 : Oom.Miss false q332 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q310 → False)
                                   (q656 : Oom.Miss false q10 → Oom.Miss true q657 → Oom.Miss true q658 → False) (q659 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)))
                                   (q660 : Oom.Miss false q310) (q661 : Oom.Miss false q10) (q662 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q311)) (q663 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q490)) => have q665 := (fun
                                   (q664 : Oom.Miss false q332) => q655 q664 q659 q660 :); have q668 := (fun (q666 : Oom.Holds false q332) => q656 q661 (@Oom.fuse_pos _ _ _ q657 q332 _ (@Oom.fuse_both _ _ _ q334 _ q311 q346 _ _ _ _ rfl)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q662 q666) (@Oom.fuse_pos _ _ _ q658 q332 _ (@Oom.fuse_both _ _ _ q509 _ q490 q521 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) _ _ q663 q666) :); (Oom.pivot _ _ q665 q668 :)
                                 have q680 := fun (q670 : Oom.Miss false q71 → False) (q671 : Oom.Miss false q74 → Oom.Miss true q657 → Oom.Miss true q658 → False) (q672 : Oom.Miss false q10) (q673 : Oom.Miss true q657)
                                   (q674 : Oom.Miss true q658) => have q678 := (fun (q676 : Oom.Holds false q71) => have q677 := (Oom.fuse_pos _ _ _ _ _ _ q82 rfl rfl rfl false _ q672 q676 :); (q671 q677 q673 q674 :) :);
                                   (Oom.pivot _ _ (fun (q675 : Oom.Miss false q71) => q670 q675) q678 :)
                                 let q683 := Oom.dot (Int.ofNat 1) Oom.dotU q370
                                 have q689 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q693 := fun (q681 : Oom.Miss false q106 → False) (q682 : Oom.Miss false q74 → Oom.Miss true q683 → Oom.Miss true q658 → False) (q684 : Oom.Miss false q74) (q685 : Oom.Miss true q657)
                                   (q686 : Oom.Miss true q658) => have q691 := (fun (q688 : Oom.Holds false q106) => have q690 := (Oom.fuse_pos _ _ _ _ _ _ q689 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q685 q688 :); (q682 q684 q690 q686 :) :); (Oom.pivot _ _ (fun (q687 : Oom.Miss false q106) => q681 q687) q691 :)
                                 have q704 := fun (q694 : Oom.Miss false q126 → False) (q695 : Oom.Miss false q74 → Oom.Miss true q683 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q550) → False) (q696 : Oom.Miss false q74)
                                   (q697 : Oom.Miss true q683) (q698 : Oom.Miss true q658) => have q702 := (fun (q700 : Oom.Holds false q126) => q695 q696 q697 (@Oom.fuse_pos _ _ _ _ q126 q658
                                   (@Oom.fuse_both _ _ _ q550 _ q509 q557 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q698 q700) :); (Oom.pivot _ _ (fun (q699 : Oom.Miss false q126) => q694 q699) q702 :)
                                 have q713 := Oom.fuse_right _ _ _ _ _ _ q16 q331 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q714 := Oom.fuse_left _ _ _ _ _ _ q713 q105 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q715 := Oom.fuse_cancel _ _ _ _ _ _ q714 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q718 := Oom.fuse_left _ _ _ _ _ _ q713 q125 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q719 := Oom.fuse_cancel _ _ _ _ _ _ q718 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q720 := Oom.fuse_both _ _ _ _ _ _ q719 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q723 := fun (q705 : Oom.Miss false q74 → Oom.Miss true q398 → False) (q706 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q202 q108)) → Oom.Miss false (Oom.dot
                                   (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q202 q128)) → False) (q707 : Oom.Miss false q74) (q708 : Oom.Miss true q683) (q709 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q550)) =>
                                   have q711 := (fun (q710 : Oom.Miss true q398) => q705 q707 q710 :); have q722 := (fun (q712 : Oom.Holds true q398) => have q717 := (Oom.fuse_pos _ _ _ _ _ _ q716 rfl rfl rfl false _ q708 q712 :);
                                   have q721 := (Oom.fuse_pos _ _ _ _ _ _ q720 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q709 q712 :); (q706 q717 q721 :) :); (Oom.pivot _ _ q711 q722 :)
                                 let q731 := Oom.dot (Int.ofNat 1) q54 q28
                                 let q732 := Oom.dot (Int.negSucc 6) Oom.dotU q731
                                 have q739 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 14)
                                 have q740 := Oom.fuse_cancel _ _ _ _ _ _ q739 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q741 := Oom.fuse_cancel _ _ _ _ _ _ q740 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q742 := Oom.fuse_both _ _ _ _ _ _ q741 Oom.dotU (Int.negSucc 6) (Int.negSucc 6) (Int.negSucc 0) rfl
                                 have q744 := Oom.fuse_cancel _ _ _ _ _ _ q476 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q745 := Oom.fuse_both _ _ _ _ _ _ q744 Oom.dotU (Int.negSucc 0) (Int.negSucc 6) (Int.negSucc 7) rfl
                                 have q749 := fun (q730 : Oom.Miss false q29 → Oom.Miss false q10 → Oom.Miss true q732 → False) (q733 : Oom.Miss false q58 → Oom.Miss false q10 → Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU q439) → False)
                                   (q734 : Oom.Miss false q29) (q735 : Oom.Miss false q10) => have q737 := (fun (q736 : Oom.Miss true q732) => q730 q734 q735 q736 :); have q746 := (Oom.weaken true false (Int.negSucc 7)
                                   (Int.negSucc 0) q28 rfl q734 :); have q748 := (fun (q738 : Oom.Holds true q732) => have q743 := (Oom.fuse_pos _ _ _ _ _ _ q742 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q738 :);
                                   have q747 := (Oom.fuse_pos _ _ _ _ _ _ q745 rfl rfl rfl false _ q746 q738 :); (q733 q747 q735 q743 :) :); (Oom.pivot _ _ q737 q748 :)
                                 let q752 := Oom.dot (Int.negSucc 0) (Oom.L 256) q731
                                 have q759 := Oom.fuse_left _ _ _ _ _ _ q16 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q760 := Oom.fuse_left _ _ _ _ _ _ q759 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q761 := Oom.fuse_cancel _ _ _ _ _ _ q760 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q762 := Oom.fuse_both _ _ _ _ _ _ q761 Oom.dotU (Int.ofNat 1) (Int.negSucc 7) (Int.negSucc 6) rfl
                                 have q766 := fun (q750 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q751 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q29 → Oom.Miss false q10 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q752) → False) (q753 : Oom.Miss false q29) (q754 : Oom.Miss false q10)
                                   (q755 : Oom.Miss true q732) => have q757 := (fun (q756 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q750 q756 :); have q765 := (fun
                                   (q758 : Oom.Holds false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => have q763 := (Oom.fuse_pos _ _ _ _ _ _ q762 rfl rfl rfl true _ q755 q758 :); (q751
                                   (@Oom.fuse_pos _ _ _ _ _ _ q595 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q758) q753 q754 q763 :) :); (Oom.pivot _ _ q757 q765 :)
                                 have q777 := Oom.fuse_left _ _ _ _ _ _ q476 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q778 := Oom.fuse_left _ _ _ _ _ _ q777 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q779 := Oom.fuse_cancel _ _ _ _ _ _ q778 q279 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q780 := Oom.fuse_both _ _ _ _ _ _ q779 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q785 := fun (q767 : Oom.Miss false q465 → False) (q768 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q283 → Oom.Miss false q10 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q284) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q468) → False) (q769 : Oom.Miss true
                                   (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q770 : Oom.Miss false q29) (q771 : Oom.Miss false q10) (q772 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q752)) =>
                                   have q775 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 1) (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ) rfl q769 :); have q783 := (fun (q774 : Oom.Holds false q465) =>
                                   have q776 := (Oom.fuse_pos _ _ _ _ _ _ q478 rfl rfl rfl false _ q770 q774 :); have q781 := (Oom.fuse_pos _ _ _ _ _ _ q780 rfl rfl rfl true _ q772 q774 :); (q768 q775 q776 q771 q781
                                   (@Oom.fuse_pos _ _ _ _ q465 _ (@Oom.fuse_both _ _ _ q468 _ _ q482 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q769 q774) :) :);
                                   (Oom.pivot _ _ (fun (q773 : Oom.Miss false q465) => q767 q773) q783 :)
                                 let q790 := Oom.dot (Int.ofNat 1) q24 q12
                                 let q791 := Oom.dot (Int.negSucc 5) Oom.dotU q790
                                 let q793 := Oom.dot (Int.negSucc 0) q24 q9
                                 let q794 := Oom.dot (Int.negSucc 6) Oom.dotU q793
                                 have q799 := Oom.fuse_right _ _ _ _ _ _ q16 (Oom.L f.toll) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q800 := Oom.fuse_cancel _ _ _ _ _ _ q799 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q801 := Oom.fuse_both _ _ _ _ _ _ q800 Oom.dotU (Int.negSucc 0) (Int.negSucc 5) (Int.negSucc 6) rfl
                                 have q804 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 13)
                                 have q805 := Oom.fuse_cancel _ _ _ _ _ _ q804 (Oom.L f.toll) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q806 := Oom.fuse_cancel _ _ _ _ _ _ q805 q24 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q807 := Oom.fuse_both _ _ _ _ _ _ q806 Oom.dotU (Int.negSucc 6) (Int.negSucc 5) (Int.negSucc 0) rfl
                                 have q810 := fun (q789 : Oom.Miss false q13 → Oom.Miss true q791 → False) (q792 : Oom.Miss false q29 → Oom.Miss true q794 → False) (q795 : Oom.Miss false q13) => have q797 := (fun
                                   (q796 : Oom.Miss true q791) => q789 q795 q796 :); have q802 := (Oom.weaken true false (Int.negSucc 6) (Int.negSucc 0) q12 rfl q795 :); have q809 := (fun (q798 : Oom.Holds true q791) =>
                                   have q803 := (Oom.fuse_pos _ _ _ _ _ _ q801 rfl rfl rfl false _ q802 q798 :); have q808 := (Oom.fuse_pos _ _ _ _ _ _ q807 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q798 :);
                                   (q792 q803 q808 :) :); (Oom.pivot _ _ q797 q809 :)
                                 let q812 := Oom.dot (Int.ofNat 1) q54 q12
                                 let q813 := Oom.dot (Int.negSucc 5) Oom.dotU q812
                                 let q815 := Oom.dot (Int.negSucc 0) q54 q9
                                 have q821 := Oom.fuse_left _ _ _ _ _ _ q799 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q822 := Oom.fuse_cancel _ _ _ _ _ _ q821 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q823 := Oom.fuse_both _ _ _ _ _ _ q822 Oom.dotU (Int.negSucc 5) (Int.negSucc 5) (Int.negSucc 11) rfl
                                 have q826 := Oom.fuse_cancel _ _ _ _ _ _ q799 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q827 := Oom.fuse_both _ _ _ _ _ _ q826 Oom.dotU (Int.negSucc 0) (Int.negSucc 5) (Int.negSucc 6) rfl
                                 have q830 := Oom.fuse_cancel _ _ _ _ _ _ q805 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q831 := Oom.fuse_both _ _ _ _ _ _ q830 Oom.dotU (Int.negSucc 6) (Int.negSucc 5) (Int.negSucc 0) rfl
                                 have q834 := fun (q811 : Oom.Miss false q13 → Oom.Miss true q813 → Oom.Miss true q791 → False) (q814 : Oom.Miss false q58 → Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU q815) → Oom.Miss true (Oom.dot
                                   (Int.negSucc 5) Oom.dotU q439) → False) (q816 : Oom.Miss false q13) (q817 : Oom.Miss true q791) => have q819 := (fun (q818 : Oom.Miss true q813) => q811 q816 q818 q817 :);
                                   have q824 := (Oom.weaken true true (Int.negSucc 11) (Int.negSucc 5) q790 rfl q817 :); have q828 := (Oom.weaken true false (Int.negSucc 6) (Int.negSucc 0) q12 rfl q816 :); have q833 := (fun
                                   (q820 : Oom.Holds true q813) => have q825 := (Oom.fuse_pos _ _ _ _ _ _ q823 rfl rfl rfl true _ q824 q820 :); have q829 := (Oom.fuse_pos _ _ _ _ _ _ q827 rfl rfl rfl false _ q828 q820 :);
                                   have q832 := (Oom.fuse_pos _ _ _ _ _ _ q831 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q820 :); (q814 q829 q832 q825 :) :); (Oom.pivot _ _ q819 q833 :)
                                 have q843 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.L f.toll) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q844 := Oom.fuse_left _ _ _ _ _ _ q843 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q845 := Oom.fuse_cancel _ _ _ _ _ _ q844 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q846 := Oom.fuse_both _ _ _ _ _ _ q845 Oom.dotU (Int.ofNat 2) (Int.negSucc 7) (Int.negSucc 5) rfl
                                 have q848 := Oom.fuse_left _ _ _ _ _ _ q843 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q849 := Oom.fuse_cancel _ _ _ _ _ _ q848 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q850 := Oom.fuse_both _ _ _ _ _ _ q849 Oom.dotU (Int.ofNat 2) (Int.negSucc 7) (Int.negSucc 5) rfl
                                 have q854 := fun (q835 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q836 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ)) → Oom.Miss false q13 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) q812)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) (Oom.L 256) q790)) → False) (q837 : Oom.Miss false q13) (q838 : Oom.Miss true q813) (q839 : Oom.Miss true q791) => have q841 := (fun (q840 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU
                                   (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q835 q840 :); have q853 := (fun (q842 : Oom.Holds false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) =>
                                   have q847 := (Oom.fuse_pos _ _ _ _ _ _ q846 rfl rfl rfl true _ q838 q842 :); have q851 := (Oom.fuse_pos _ _ _ _ _ _ q850 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q839 q842 :);
                                   (q836 (@Oom.fuse_pos _ _ _ _ _ _ q595 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q842) q837 q847 q851 :) :); (Oom.pivot _ _ q841 q853 :)
                                 let q856 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q307 q12)
                                 let q858 := Oom.dot (Int.negSucc 0) (Oom.L 256) q9
                                 have q866 := Oom.fuse_cancel _ _ _ _ _ _ q799 q307 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q867 := Oom.fuse_both _ _ _ _ _ _ q866 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q869 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L f.toll) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q870 := Oom.fuse_left _ _ _ _ _ _ q869 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q871 := Oom.fuse_cancel _ _ _ _ _ _ q870 q307 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q872 := Oom.fuse_both _ _ _ _ _ _ q871 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q874 := Oom.fuse_left _ _ _ _ _ _ q799 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q875 := Oom.fuse_left _ _ _ _ _ _ q874 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q876 := Oom.fuse_cancel _ _ _ _ _ _ q875 q307 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q877 := Oom.fuse_both _ _ _ _ _ _ q876 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                 have q879 := Oom.fuse_left _ _ _ _ _ _ q821 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q880 := Oom.fuse_cancel _ _ _ _ _ _ q879 q307 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q881 := Oom.fuse_both _ _ _ _ _ _ q880 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                 have q885 := fun (q855 : Oom.Miss false q856 → False) (q857 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q310 → Oom.Miss true (Oom.dot
                                   (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q307 q858)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q311) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q490) → False) (q859 : Oom.Miss true
                                   (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q860 : Oom.Miss false q13) (q861 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) q812))) (q862 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) q790))) => have q865 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 1) (Oom.dot
                                   (Int.negSucc 0) (Oom.L 256) Oom.dotZ) rfl q859 :); have q883 := (fun (q864 : Oom.Holds false q856) => have q868 := (Oom.fuse_pos _ _ _ _ _ _ q867 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q860 q864 :); have q873 := (Oom.fuse_pos _ _ _ _ _ _ q872 rfl rfl rfl true _ q859 q864 :); have q878 := (Oom.fuse_pos _ _ _ _ _ _ q877 rfl rfl rfl true _ q861 q864 :);
                                   have q882 := (Oom.fuse_pos _ _ _ _ _ _ q881 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q862 q864 :); (q857 q865 q868 q873 q878 q882 :) :);
                                   (Oom.pivot _ _ (fun (q863 : Oom.Miss false q856) => q855 q863) q883 :)
                                 have q886 := Oom.fuse_right _ _ _ _ _ _ q89 (Oom.L f.toll) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q887 := Oom.fuse_left _ _ _ _ _ _ q886 q279 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q888 := Oom.fuse_cancel _ _ _ _ _ _ q887 q307 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q889 := Oom.fuse_both _ _ _ _ _ _ q888 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q890 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                 have q891 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q251 q12)) q890
                                 have q892 := Oom.fuse_cancel _ _ _ _ _ _ q869 q251 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q893 := Oom.fuse_both _ _ _ _ _ _ q892 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q894 := Oom.fuse_pos _ _ _ _ _ _ q893 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q891
                                 have q895 := Oom.fuse_left _ _ _ _ _ _ q886 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q896 := Oom.fuse_cancel _ _ _ _ _ _ q895 q279 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q897 := Oom.fuse_both _ _ _ _ _ _ q896 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q898 := Oom.fuse_neg _ _ _ _ _ _ q897 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q894
                                 have q899 := Oom.FM.Forward.lift1 (Oom.Miss false q280) _ (And.left q305) q898
                                 have q900 := Oom.fuse_cancel _ _ _ _ _ _ q869 q279 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q901 := Oom.fuse_both _ _ _ _ _ _ q900 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q902 := Oom.fuse_pos _ _ _ _ _ _ q901 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q899)
                                 have q903 := Oom.fuse_neg _ _ _ _ _ _ q889 rfl rfl rfl false false q902
                                 have q904 := Oom.FM.Forward.lift1 (Oom.Miss false q308) _ (And.left (@Oom.Laws.L_add_lo _ _ q3 rfl)) q903
                                 let q907 := Oom.dot (Int.ofNat 2) Oom.dotU q334
                                 let q908 := Oom.dot (Int.ofNat 2) Oom.dotU q509
                                 have q917 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.L f.toll) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q918 := Oom.fuse_right _ _ _ _ _ _ q917 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q919 := Oom.fuse_right _ _ _ _ _ _ q918 q307 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q920 := Oom.fuse_cancel _ _ _ _ _ _ q919 q331 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q921 := Oom.fuse_both _ _ _ _ _ _ q920 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q923 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                 have q925 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                 have q928 := fun (q905 : Oom.Miss false q332 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q310 → False) (q906 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q331 q9)) → Oom.Miss true q907 → Oom.Miss true q908 → False) (q909 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ))) (q910 : Oom.Miss false q310) (q911 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q307 q858))) (q912 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q311))
                                   (q913 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q490)) => have q915 := (fun (q914 : Oom.Miss false q332) => q905 q914 q909 q910 :); have q927 := (fun (q916 : Oom.Holds false q332) =>
                                   have q922 := (Oom.fuse_pos _ _ _ _ _ _ q921 rfl rfl rfl true _ q911 q916 :); have q924 := (Oom.fuse_pos _ _ _ _ _ _ q923 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q912 q916 :);
                                   have q926 := (Oom.fuse_pos _ _ _ _ _ _ q925 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q913 q916 :); (q906 q922 q924 q926 :) :); (Oom.pivot _ _ q915 q927 :)
                                 let q931 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q70 q369)
                                 have q937 := Oom.fuse_left _ _ _ _ _ _ q80 q331 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q938 := Oom.fuse_cancel _ _ _ _ _ _ q937 q70 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q939 := Oom.fuse_both _ _ _ _ _ _ q938 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q943 := fun (q929 : Oom.Miss false q71 → False) (q930 : Oom.Miss true q931 → Oom.Miss true q907 → Oom.Miss true q908 → False) (q932 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q331 q9))) (q933 : Oom.Miss true q907) (q934 : Oom.Miss true q908) => have q941 := (fun (q936 : Oom.Holds false q71) => have q940 := (Oom.fuse_pos _ _ _ _ _ _ q939 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q932 q936 :); (q930 q940 q933 q934 :) :); (Oom.pivot _ _ (fun (q935 : Oom.Miss false q71) => q929 q935) q941 :)
                                 let q946 := Oom.dot (Int.ofNat 2) Oom.dotU q370
                                 have q952 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                 have q956 := fun (q944 : Oom.Miss false q106 → False) (q945 : Oom.Miss true q931 → Oom.Miss true q946 → Oom.Miss true q908 → False) (q947 : Oom.Miss true q931) (q948 : Oom.Miss true q907)
                                   (q949 : Oom.Miss true q908) => have q954 := (fun (q951 : Oom.Holds false q106) => have q953 := (Oom.fuse_pos _ _ _ _ _ _ q952 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q948 q951 :); (q945 q947 q953 q949 :) :); (Oom.pivot _ _ (fun (q950 : Oom.Miss false q106) => q944 q950) q954 :)
                                 have q967 := fun (q957 : Oom.Miss false q126 → False) (q958 : Oom.Miss true q931 → Oom.Miss true q946 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q550) → False) (q959 : Oom.Miss true q931)
                                   (q960 : Oom.Miss true q946) (q961 : Oom.Miss true q908) => have q965 := (fun (q963 : Oom.Holds false q126) => q958 q959 q960 (@Oom.fuse_pos _ _ _ _ q126 q908 (@Oom.fuse_both _ _ _ q550 _ q509 q557 _ _ _ _
                                   (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q961 q963) :); (Oom.pivot _ _ (fun (q962 : Oom.Miss false q126) => q957 q962) q965 :)
                                 let q969 := Oom.dot (Int.ofNat 1) Oom.dotU q397
                                 have q979 := fun (q968 : Oom.Miss true q931 → Oom.Miss true q969 → False) (q970 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q202 q108)) → Oom.Miss false (Oom.dot
                                   (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q202 q128)) → False) (q971 : Oom.Miss true q931) (q972 : Oom.Miss true q946) (q973 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q550)) =>
                                   have q975 := (fun (q974 : Oom.Miss true q969) => q968 q971 q974 :); have q978 := (fun (q976 : Oom.Holds true q969) => q970 (@Oom.fuse_pos _ _ _ _ q969 q946 (@Oom.fuse_both _ _ _ _ q397 q370 q715 _ _ _ _
                                   (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q972 q976) (@Oom.fuse_pos _ _ _ _ q969 _ (@Oom.fuse_both _ _ _ _ q397 q550 q719 _ _ _ _ (@Eq.refl ℤ
                                   (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q973 q976) :); (Oom.pivot _ _ q975 q978 :)
                                 have q986 := Oom.fuse_left _ _ _ _ _ _ q713 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q987 := Oom.fuse_cancel _ _ _ _ _ _ q986 q220 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q988 := Oom.fuse_both _ _ _ _ _ _ q987 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q990 := Oom.fuse_left _ _ _ _ _ _ q713 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q991 := Oom.fuse_cancel _ _ _ _ _ _ q990 q220 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q992 := Oom.fuse_both _ _ _ _ _ _ q991 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q996 := fun (q980 : Oom.Miss true q415 → False) (q981 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q220 q73)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q220 q205)) → False) (q982 : Oom.Miss true q931) (q983 : Oom.Miss true q969) => have q994 := (fun (q985 : Oom.Holds true q415) => have q989 := (Oom.fuse_pos _ _ _ _ _ _ q988
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q982 q985 :); have q993 := (Oom.fuse_pos _ _ _ _ _ _ q992 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q983 q985 :); (q981 q989 q993 :) :); (Oom.pivot _ _ (fun (q984 : Oom.Miss true q415) => q980 q984) q994 :)
                                 have q1010 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 6)
                                 have q1011 := Oom.fuse_cancel _ _ _ _ _ _ q1010 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1012 := Oom.fuse_both _ _ _ _ _ _ q1011 Oom.dotU (Int.ofNat 2) (Int.negSucc 7) (Int.negSucc 0) rfl
                                 have q1014 := Oom.fuse_left _ _ _ _ _ _ q917 q54 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1015 := Oom.fuse_cancel _ _ _ _ _ _ q1014 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1016 := Oom.fuse_both _ _ _ _ _ _ q1015 Oom.dotU (Int.ofNat 1) (Int.negSucc 7) (Int.negSucc 6) rfl
                                 have q1020 := fun (q1002 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q1003 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q58 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) q815)) → Oom.Miss true (Oom.dot
                                   (Int.ofNat 2) Oom.dotU q586) → False) (q1004 : Oom.Miss false q58) (q1005 : Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU q815)) (q1006 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU q439)) =>
                                   have q1008 := (fun (q1007 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q1002 q1007 :); have q1019 := (fun (q1009 : Oom.Holds false (Oom.dot
                                   (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => have q1013 := (Oom.fuse_pos _ _ _ _ _ _ q1012 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1009 :);
                                   have q1017 := (Oom.fuse_pos _ _ _ _ _ _ q1016 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1005 q1009 :); (q1003 q1013 q1004 q1017 (@Oom.fuse_pos _ _ _ _ _ _
                                   (@Oom.fuse_both _ _ _ q586 _ q439 q598 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1006 q1009) :) :); (Oom.pivot _ _ q1008 q1019 :)
                                 have q1031 := Oom.fuse_right _ _ _ _ _ _ q917 q54 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1032 := Oom.fuse_left _ _ _ _ _ _ q1031 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1033 := Oom.fuse_cancel _ _ _ _ _ _ q1032 q251 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1034 := Oom.fuse_both _ _ _ _ _ _ q1033 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q1039 := fun (q1021 : Oom.Miss false q252 → False) (q1022 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q255 → Oom.Miss true
                                   (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q251 q858)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q257) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q605) → False)
                                   (q1023 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q1024 : Oom.Miss false q58) (q1025 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) (Oom.L 256) q815))) (q1026 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q586)) => have q1029 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 2) (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ) rfl q1023 :); have q1037 := (fun (q1028 : Oom.Holds false q252) => have q1030 := (Oom.fuse_pos _ _ _ _ _ _ q267 rfl rfl rfl false _ q1024 q1028 :);
                                   have q1035 := (Oom.fuse_pos _ _ _ _ _ _ q1034 rfl rfl rfl true _ q1025 q1028 :); (q1022 q1029 q1030 q1035 (@Oom.fuse_pos _ _ _ _ q252 _ (@Oom.fuse_both _ _ _ q257 _ _ q271 _ _ _ _ (@Eq.refl ℤ
                                   (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1023 q1028) (@Oom.fuse_pos _ _ _ _ q252 _ (@Oom.fuse_both _ _ _ q605 _ q586 q616 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2)))
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1026 q1028) :) :); (Oom.pivot _ _ (fun (q1027 : Oom.Miss false q252) => q1021 q1027) q1037 :)
                                 have q1050 := Oom.fuse_left _ _ _ _ _ _ q917 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1051 := Oom.fuse_right _ _ _ _ _ _ q1050 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1052 := Oom.fuse_cancel _ _ _ _ _ _ q1051 q279 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1053 := Oom.fuse_both _ _ _ _ _ _ q1052 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q1058 := fun (q1040 : Oom.Miss false q280 → False) (q1041 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q283 → Oom.Miss true
                                   (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q279 q858)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q284) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q468) → False)
                                   (q1042 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q1043 : Oom.Miss false q255) (q1044 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q251 q858))) (q1045 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q257)) (q1046 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q605)) => have q1056 := (fun
                                   (q1048 : Oom.Holds false q280) => have q1049 := (Oom.fuse_pos _ _ _ _ _ _ q294 rfl rfl rfl false _ q1043 q1048 :); have q1054 := (Oom.fuse_pos _ _ _ _ _ _ q1053 rfl rfl rfl true _ q1044 q1048 :);
                                   (q1041 q1042 q1049 q1054 (@Oom.fuse_pos _ _ _ _ q280 _ (@Oom.fuse_both _ _ _ q284 _ q257 q299 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) _ _ q1045 q1048) (@Oom.fuse_pos _ _ _ _ q280 _ (@Oom.fuse_both _ _ _ q468 _ q605 q634 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) _ _ q1046 q1048) :) :); (Oom.pivot _ _ (fun (q1047 : Oom.Miss false q280) => q1040 q1047) q1056 :)
                                 have q1069 := Oom.fuse_right _ _ _ _ _ _ q1050 q279 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1070 := Oom.fuse_cancel _ _ _ _ _ _ q1069 q307 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1071 := Oom.fuse_both _ _ _ _ _ _ q1070 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q1076 := fun (q1059 : Oom.Miss false q308 → False) (q1060 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q310 → Oom.Miss true
                                   (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q307 q858)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q311) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q490) → False)
                                   (q1061 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q1062 : Oom.Miss false q283) (q1063 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q279 q858))) (q1064 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q284)) (q1065 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q468)) => have q1074 := (fun
                                   (q1067 : Oom.Holds false q308) => have q1068 := (Oom.fuse_pos _ _ _ _ _ _ q321 rfl rfl rfl false _ q1062 q1067 :); have q1072 := (Oom.fuse_pos _ _ _ _ _ _ q1071 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q1063 q1067 :); (q1060 q1061 q1068 q1072 (@Oom.fuse_pos _ _ _ _ q308 _ (@Oom.fuse_both _ _ _ q311 _ q284 q324 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1064 q1067) (@Oom.fuse_pos _ _ _ _ q308 _ (@Oom.fuse_both _ _ _ q490 _ q468 q501 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) _ _ q1065 q1067) :) :); (Oom.pivot _ _ (fun (q1066 : Oom.Miss false q308) => q1059 q1066) q1074 :)
                                 let q1081 := Oom.dot (Int.negSucc 5) Oom.dotU q731
                                 have q1088 := Oom.fuse_right _ _ _ _ _ _ q917 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1089 := Oom.fuse_cancel _ _ _ _ _ _ q1088 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1090 := Oom.fuse_both _ _ _ _ _ _ q1089 Oom.dotU (Int.negSucc 6) (Int.negSucc 5) (Int.negSucc 12) rfl
                                 have q1093 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 12)
                                 have q1094 := Oom.fuse_cancel _ _ _ _ _ _ q1093 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1095 := Oom.fuse_cancel _ _ _ _ _ _ q1094 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1096 := Oom.fuse_both _ _ _ _ _ _ q1095 Oom.dotU (Int.negSucc 5) (Int.negSucc 5) (Int.negSucc 0) rfl
                                 have q1098 := Oom.fuse_both _ _ _ _ _ _ q744 Oom.dotU (Int.negSucc 0) (Int.negSucc 5) (Int.negSucc 6) rfl
                                 have q1102 := fun (q1080 : Oom.Miss false q29 → Oom.Miss true q794 → Oom.Miss true q1081 → False) (q1082 : Oom.Miss false q58 → Oom.Miss true (Oom.dot (Int.negSucc 6) Oom.dotU q815) → Oom.Miss true (Oom.dot
                                   (Int.negSucc 5) Oom.dotU q439) → False) (q1083 : Oom.Miss false q29) (q1084 : Oom.Miss true q794) => have q1086 := (fun (q1085 : Oom.Miss true q1081) => q1080 q1083 q1084 q1085 :);
                                   have q1091 := (Oom.weaken true true (Int.negSucc 12) (Int.negSucc 6) q793 rfl q1084 :); have q1099 := (Oom.weaken true false (Int.negSucc 6) (Int.negSucc 0) q28 rfl q1083 :); have q1101 := (fun
                                   (q1087 : Oom.Holds true q1081) => have q1092 := (Oom.fuse_pos _ _ _ _ _ _ q1090 rfl rfl rfl true _ q1091 q1087 :); have q1097 := (Oom.fuse_pos _ _ _ _ _ _ q1096 rfl rfl rfl true _ (Oom.miss_neg true
                                   (Int.negSucc 0) rfl) q1087 :); have q1100 := (Oom.fuse_pos _ _ _ _ _ _ q1098 rfl rfl rfl false _ q1099 q1087 :); (q1082 q1100 q1092 q1097 :) :); (Oom.pivot _ _ q1086 q1101 :)
                                 have q1111 := Oom.fuse_left _ _ _ _ _ _ q917 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1112 := Oom.fuse_cancel _ _ _ _ _ _ q1111 (Oom.L 256) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1113 := Oom.fuse_both _ _ _ _ _ _ q1112 Oom.dotU (Int.ofNat 1) (Int.negSucc 7) (Int.negSucc 6) rfl
                                 have q1117 := fun (q1103 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ)) → False) (q1104 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q29 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) q793)) → Oom.Miss true (Oom.dot
                                   (Int.ofNat 2) Oom.dotU q752) → False) (q1105 : Oom.Miss false q29) (q1106 : Oom.Miss true q794) (q1107 : Oom.Miss true q1081) => have q1109 := (fun (q1108 : Oom.Miss false (Oom.dot (Int.negSucc 7) Oom.dotU
                                   (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) => q1103 q1108 :); have q1116 := (fun (q1110 : Oom.Holds false (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 256) Oom.dotZ))) =>
                                   have q1114 := (Oom.fuse_pos _ _ _ _ _ _ q1113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1106 q1110 :); (q1104 (@Oom.fuse_pos _ _ _ _ _ _ q1012 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1110) q1105 q1114 (@Oom.fuse_pos _ _ _ _ _ q1081 (@Oom.fuse_both _ _ _ q752 _ q731 q761 _ _ _ _ rfl)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1107 q1110) :) :); (Oom.pivot _ _ q1109 q1116 :)
                                 have q1128 := Oom.fuse_left _ _ _ _ _ _ q1088 (Oom.L 256) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1129 := Oom.fuse_cancel _ _ _ _ _ _ q1128 q279 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1130 := Oom.fuse_both _ _ _ _ _ _ q1129 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q1135 := fun (q1118 : Oom.Miss false q465 → False) (q1119 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) → Oom.Miss false q283 → Oom.Miss true
                                   (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q279 q858)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q284) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q468) → False)
                                   (q1120 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ))) (q1121 : Oom.Miss false q29) (q1122 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) (Oom.L 256) q793))) (q1123 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q752)) => have q1126 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 2) (Oom.dot (Int.negSucc 0)
                                   (Oom.L 256) Oom.dotZ) rfl q1120 :); have q1133 := (fun (q1125 : Oom.Holds false q465) => have q1127 := (Oom.fuse_pos _ _ _ _ _ _ q478 rfl rfl rfl false _ q1121 q1125 :);
                                   have q1131 := (Oom.fuse_pos _ _ _ _ _ _ q1130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1122 q1125 :); (q1119 q1126 q1127 q1131 (@Oom.fuse_pos _ _ _ _ q465 _
                                   (@Oom.fuse_both _ _ _ q284 _ q752 q779 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1123 q1125) (@Oom.fuse_pos _ _ _ _ q465 _
                                   (@Oom.fuse_both _ _ _ q468 _ _ q482 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1120 q1125) :) :);
                                   (Oom.pivot _ _ (fun (q1124 : Oom.Miss false q465) => q1118 q1124) q1133 :)
                                 have q1139 := fun (q1 : Nat.lt q4 q7) => have q235 := (Oom.combine _ _ _ q233 q234 (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q236 := (Oom.combine _ _ _ q141 q200 (Oom.combine _ _ _ q217 q218 q235) :);
                                   have q237 := (Oom.combine _ _ _ q86 q103 (Oom.combine _ _ _ q121 q123 q236) :); have q430 := (fun (q428 : Oom.Miss true q415) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                                   (@Oom.Order.step _ _ q331 q220 _ q369 rfl) q428) :); have q431 := (Oom.combine _ _ _ q411 q218 (Oom.combine _ _ _ q426 q427 q430) :); have q432 := (Oom.combine _ _ _ q383 q123
                                   (Oom.combine _ _ _ q394 q200 q431) :); have q433 := (Oom.combine _ _ _ q350 q355 (Oom.combine _ _ _ q366 q103 q432) :); have q434 := (Oom.combine _ _ _ q329 (And.left
                                   (@Oom.Laws.L_add_lo _ _ q3 rfl)) q433 :); have q435 := (Oom.combine _ _ _ q276 q277 (Oom.combine _ _ _ q304 (And.left q305) q434) :); have q436 := (Oom.combine _ _ _ q68 q237
                                   (Oom.combine _ _ _ q248 q249 q435) :); have q579 := (Oom.combine _ _ _ q577 q578 (Oom.combine _ _ _ q426 q427 q430) :); have q580 := (Oom.combine _ _ _ q547 q123 (Oom.combine _ _ _ q562 q200 q579) :);
                                   have q581 := (Oom.combine _ _ _ q525 q355 (Oom.combine _ _ _ q536 q103 q580) :); have q582 := (Oom.combine _ _ _ q506 (And.left (@Oom.Laws.L_add_lo _ _ q3 rfl)) q581 :);
                                   have q583 := (Oom.combine _ _ _ q463 q249 (Oom.combine _ _ _ q487 (And.right q305) q582) :); have q724 := (Oom.combine _ _ _ q723 (Oom.combine _ _ _ q426 q427 q430) (And.left
                                   (@Oom.Laws.L_add_up _ q5 q6 rfl)) :); have q725 := (Oom.combine _ _ _ q693 q123 (Oom.combine _ _ _ q704 q200 q724) :); have q726 := (Oom.combine _ _ _ q669 q355 (Oom.combine _ _ _ q680 q103 q725) :);
                                   have q727 := (Oom.combine _ _ _ q654 (And.left (@Oom.Laws.L_add_lo _ _ q3 rfl)) q726 :); have q728 := (Oom.combine _ _ _ q622 q277 (Oom.combine _ _ _ q640 (And.left q305) q727) :);
                                   have q729 := (Oom.combine _ _ _ q452 q583 (Oom.combine _ _ _ q602 q249 q728) :); have q786 := (Oom.combine _ _ _ q766 q249 (Oom.combine _ _ _ q785 (And.right q305) q727) :);
                                   have q787 := (Oom.combine _ _ _ q749 q786 (Oom.combine _ _ _ q602 q249 q728) :); have q788 := (Oom.combine _ _ _ q39 (Oom.combine _ _ _ q52 q436 q729) q787 :); have q997 := (Oom.combine _ _ _ q996 q430
                                   (And.left (@Oom.Laws.L_add_up _ q6 q7 rfl)) :); have q998 := (Oom.combine _ _ _ q979 q997 (And.left (@Oom.Laws.L_add_up _ q5 q6 rfl)) :); have q999 := (Oom.combine _ _ _ q956 q123
                                   (Oom.combine _ _ _ q967 q200 q998) :); have q1000 := (Oom.combine _ _ _ q928 q355 (Oom.combine _ _ _ q943 q103 q999) :); have q1001 := (Oom.combine _ _ _ q854 q249 (Oom.combine _ _ _ q885 q904 q1000) :);
                                   have q1077 := (Oom.combine _ _ _ q1076 (And.left (@Oom.Laws.L_add_lo _ _ q3 rfl)) q1000 :); have q1078 := (Oom.combine _ _ _ q1039 q277 (Oom.combine _ _ _ q1058 (And.left q305) q1077) :);
                                   have q1079 := (Oom.combine _ _ _ q834 q1001 (Oom.combine _ _ _ q1020 q249 q1078) :); have q1136 := (Oom.combine _ _ _ q1117 q249 (Oom.combine _ _ _ q1135 (And.right q305) q1077) :);
                                   have q1137 := (Oom.combine _ _ _ q1102 q1136 (Oom.combine _ _ _ q1020 q249 q1078) :); (Oom.combine _ _ _ q22 q788 (Oom.combine _ _ _ q810 q1079 q1137) :)
                                 exact Nat.le_of_not_gt q1139)

lemma toll_flip (f : Fabric I J) : f.flip.toll = f.toll := rfl

lemma toll_seq (f : Fabric I J) (g : Fabric J K) :
    (f.seq g).toll = f.toll + g.toll := rfl

lemma toll_join [Finite I] [Finite J] (f g : Fabric I J) :
    (f.join g).toll = 256 * (f.toll + g.toll + Nat.card I + Nat.card J) := rfl

end Fabric

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
