-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire.Tactic

/-!
# Basic circuit cost rules

Boolean and Prop logic; operations with pins; arrays; branches; loops.
Besides the usual Boolean identities, use semantic arguments freely (`Cost.congr`
etc.). For branching with a branch hypothesis we use the ability to extend
circuits computed on a promise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats


variable {σ τ ι α β : Type} {D : Deck σ} {k l m : ℕ}

lemma Cost.lam [Finite ι] {A : ι → Type} [∀ i, Bus (A i)]
    {x : σ → ∀ i, A i} {ks : ι → ℕ}
    (h : ∀ i, Cost D (fun s => x s i) (ks i)) :
    Cost D (fun s i => x s i) (tally ks) :=
  Cost.pi' x ks h

@[implicit_reducible] def Bus.induce [Bus β] (f : α → β) (hf : Function.Injective f) : Bus α where
  Pin := Pin β
  send a := send (f a)
  inj := Bus.inj.comp hf

@[implicit_reducible] def Bus.equiv [Bus β] (e : α ≃ β) : Bus α :=
  induce _ e.injective

@[implicit_reducible] def Bus.trivial (α : Type) [Subsingleton α] : Bus α where
  Pin := Empty
  send _ := Empty.elim
  inj _ _ _ := Subsingleton.elim ..

instance : Bus Unit := Bus.trivial Unit
instance : Finite (Pin Unit) := inferInstanceAs (Finite Empty)

lemma width_unit : width Unit = 0 :=
  show Nat.card Empty = 0 by simp

instance : Bus Bool where
  Pin := Unit
  send x _ := x
  inj _ _ h := congrFun h ()

instance : Finite (Pin Bool) := inferInstanceAs (Finite Unit)

lemma width_bool : width Bool = 1 :=
  show Nat.card Unit = 1 by simp

lemma signals_bool (b : σ → Bool) : signals b = {b} :=
  Set.ext fun _ => ⟨by rintro ⟨i, rfl⟩; rfl, by rintro rfl; exact ⟨(), rfl⟩⟩

lemma signals_bits (b : σ → ι → Bool) :
    signals b = Set.range fun i s => b s i :=
  Set.ext fun _ => ⟨by rintro ⟨⟨i, _⟩, rfl⟩; exact ⟨i, rfl⟩,
    by rintro ⟨i, rfl⟩; exact ⟨⟨i, ()⟩, rfl⟩⟩

lemma signals_send [Bus α] (x : σ → α) :
    signals (fun s => send (x s)) = signals x :=
  signals_bits _

lemma cost_send [Bus α] (x : σ → α) :
    Cost D (fun s => send (x s)) k ↔ Cost D x k := by rw [Cost, signals_send]; rfl

lemma Cost.send_wire [Bus α] {x : σ → α} (h : Cost D x k) :
    Cost D (fun s => send (x s)) k := (cost_send x).mpr h

lemma Cost.zero_bool {x : σ → Bool} :
    Cost D x 0 ↔ x ∈ D.wires.free := by
  rw [Cost, signals_bool]
  exact ⟨fun h => h.zero rfl, fun h => .free (Set.singleton_subset_iff.mpr h)⟩

lemma Gates.binary (f : Bool → Bool → Bool) :
    Gates (fun p : Bool × Bool => f p.1 p.2) 1 := by
  rw [Gates, Cost, signals_bool]
  exact Makes.of_op (.compute f (.inl ⟨Sum.inl (), rfl⟩) (.inl ⟨Sum.inr (), rfl⟩))

lemma Gates.unary (f : Bool → Bool) : Gates f 1 := by
  rw [Gates, Cost, signals_bool]
  exact Makes.of_op (.compute (fun x _ => f x) (.inl ⟨(), rfl⟩) (.inl ⟨(), rfl⟩))

lemma Cost.shiftBit {x : σ → Bool} {n : σ → σ} (h : Cost D x k) (hn : n ∈ D.moves) :
    Cost D (fun s => x (n s)) (k + 1) := by
  apply h.bind
  rw [Cost, signals_bool]
  exact Makes.of_op (.shift hn (.inl (.inr ⟨(), rfl⟩)))

section
open scoped Classical

instance : Bus Prop :=
  Bus.induce (fun p => decide p) (by intro p q h; simpa using h)

instance : Finite (Pin Prop) := inferInstanceAs (Finite Unit)

lemma width_prop : width Prop = 1 := width_bool

lemma Gates.binProp (f : Prop → Prop → Prop) :
    Gates (fun p : Prop × Prop => f p.1 p.2) 1 := by
  change Cost _ (fun p : Prop × Prop => decide (f p.1 p.2)) _
  have h := Gates.binary (fun b c => decide (f b c))
  have z : Cost (.own (Prop × Prop)) (fun p => (decide p.1, decide p.2)) 0 :=
    Cost.own (Prop × Prop)
  exact (z.map h).congr (by simp)

lemma Gates.unProp (f : Prop → Prop) : Gates f 1 := by
  have z : Cost (.own Prop) (fun p => (p, p)) 0 := by (suffices q0 : 0 + 0 ≤ 0 from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          have q1 := @Cost.pair _ _ _ _ _ _ _ _ (fun s => s) (fun s => s) (@Cost.own Prop instBusProp) (@Cost.own Prop instBusProp)
                                                          exact Cost.le q1 q0)); (set_option backward.isDefEq.respectTransparency false in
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
                                                                                  have q14 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q13
                                                                                  have q16 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                  have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                  have q20 := fun (q1 : Nat.lt 0 (0 + 0)) => have q15 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :);
                                                                                    have q18 := (Oom.fuse_pos _ _ _ _ _ _ q17 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                                                                                    (Int.negSucc 0) rfl) q15 :); (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot
                                                                                                                    (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q2) q11 q14 q18 :)
                                                                                  exact Nat.le_of_not_gt q20)
  exact z.map (Gates.binProp (fun x _ => f x))

end

lemma Cost.decide_wire (p : σ → Prop) [∀ s, Decidable (p s)] (h : Cost D p k) :
    Cost D (fun s => decide (p s)) k := by
  have g : Cost D (fun s => send (p s) ()) k := h
  refine g.congr ?_
  intro s; change @decide _ (Classical.propDecidable _) = _; congr

lemma Gates.true_eq : Gates (fun b : Bool => b = true) 0 := by
  classical
  change Cost _ (fun b => @decide (b = true) (Classical.propDecidable _)) _
  exact (Cost.own Bool).congr (by simp)

lemma Gates.andBool :
    Gates (fun p : Bool × Bool => (p.1 && p.2)) 1 :=
  Gates.binary (fun x y => (x && y))

lemma Gates.orBool :
    Gates (fun p : Bool × Bool => (p.1 || p.2)) 1 :=
  Gates.binary (fun x y => (x || y))

lemma Gates.xorBool :
    Gates (fun p : Bool × Bool => xor p.1 p.2) 1 :=
  Gates.binary (fun x y => xor x y)

lemma Gates.beqBool :
    Gates (fun p : Bool × Bool => (p.1 == p.2)) 1 :=
  Gates.binary (fun x y => (x == y))

lemma Gates.bneBool :
    Gates (fun p : Bool × Bool => (p.1 != p.2)) 1 :=
  Gates.binary (fun x y => (x != y))

lemma Gates.andProp :
    Gates (fun p : Prop × Prop => (p.1 ∧ p.2)) 1 :=
  Gates.binProp (fun x y => (x ∧ y))

lemma Gates.orProp :
    Gates (fun p : Prop × Prop => (p.1 ∨ p.2)) 1 :=
  Gates.binProp (fun x y => (x ∨ y))

lemma Gates.iffProp :
    Gates (fun p : Prop × Prop => (p.1 ↔ p.2)) 1 :=
  Gates.binProp (fun x y => (x ↔ y))

lemma Gates.impProp :
    Gates (fun p : Prop × Prop => (p.1 → p.2)) 1 :=
  Gates.binProp (fun x y => (x → y))

lemma Gates.notBool : Gates (fun x : Bool => !x) 1 :=
  Gates.unary _

lemma Gates.notProp : Gates (fun p : Prop => ¬p) 1 :=
  Gates.unProp _


section Pins
variable [Bus α]

lemma Cost.zero_send {x : σ → α}
    (h : ∀ i, Cost D (fun s => send (x s) i) 0) :
    Cost D x 0 :=
  Makes.free (by rintro _ ⟨i, rfl⟩; exact Cost.zero_bool.mp (h i))

lemma Cost.pins [Finite (Pin α)] {x : σ → α}
    (h : ∀ i, Cost D (fun s => send (x s) i) k) :
    Cost D x (width α * k) := by
  cases nonempty_fintype (Pin α)
  rw [← cost_send]
  exact (Cost.pi h).le (by simp [width, Nat.card_eq_fintype_card])

lemma Cost.shift {x : σ → α} [Finite (Pin α)] {n : σ → σ}
    (h : Cost D x k) (hn : n ∈ D.moves) :
    Cost D (fun s => x (n s)) (k + width α) := by
  apply h.bind
  rw [← mul_one (width α)]
  apply pins
  intro i
  exact ((Cost.last D x).send_wire.eval i).shiftBit hn

end Pins

/-- Bound for a sequence of states. -/
lemma Cost.loop {n : ℕ} [Bus α] (x : σ → Fin (n + 1) → α) {ks : Fin n → ℕ}
    (h : Cost D (fun s => x s 0) k)
    (g : ∀ i, Cost (D.add (fun s => x s i.castSucc)) (fun s => x s i.succ) (ks i)) :
    Cost D x (k + ∑ i, ks i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    apply h.makes.restrict
    rintro _ ⟨⟨i, j⟩, rfl⟩
    obtain rfl : i = 0 := by omega
    exact ⟨j, rfl⟩
  | succ n ih =>
    let y s (i : Fin (n + 1)) := x s i.castSucc
    have hy := ih y (ks := fun i => ks i.castSucc) h (fun i => g _)
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    apply hy.bind
    have hl : Cost (D.add y) (fun s => x s (Fin.last _)) (ks (Fin.last n)) := by
      apply (g (Fin.last n)).makes.weaken
      rintro z (hz | ⟨j, rfl⟩)
      · exact .inl hz
      · exact .inr ⟨⟨Fin.last n, j⟩, rfl⟩
    refine (hl.makes.pass (U := signals y) Set.subset_union_right).restrict ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => exact .inr ⟨j, rfl⟩
    | cast i => exact .inl ⟨⟨i, j⟩, rfl⟩

/-- Sequential loop returning all states, including initial. -/
def run (n : ℕ) (init : α) (step : Fin n → α → α) : Fin (n + 1) → α :=
  Fin.induction init step

lemma run_zero (n) (init : α) (step : Fin n → α → α) :
    run n init step 0 = init := by simp [run]

lemma run_succ {n} (init : α) (step : Fin n → α → α) (i : Fin n) :
    run n init step i.succ = step i (run n init step i.castSucc) := by simp [run]

lemma Cost.run_wire [Bus α] {n} (init : σ → α)
    (step : σ → Fin n → α → α) {ks : Fin n → ℕ}
    (h : Cost D init k)
    (g : ∀ i : Fin n, Cost
      (D.add (fun s => run n (init s) (step s) i.castSucc))
      (fun s => step s i (run n (init s) (step s) i.castSucc)) (ks i)) :
    Cost D (fun s => run n (init s) (step s)) (k + ∑ i, ks i) :=
  loop _ (h.congr (fun _ => (run_zero ..).symm))
    (fun i => (g i).congr (fun _ => (run_succ ..).symm))

section Quant

lemma Gates.allFin [Finite ι] :
    Gates (fun x : ι → Prop => ∀ i, x i) (Nat.card ι) := by
  classical
  cases nonempty_fintype ι
  have H (s : Finset ι) : Gates (fun x : ι → Prop => ∀ i ∈ s, x i) s.card := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.card_empty]
      (suffices q0 : 0 ≤ 0 from (by
          set_option backward.isDefEq.respectTransparency false in
          have q1 := @Cost.const (ι → Prop) Prop instBusProp (Deck.own (ι → Prop)) True
          exact Cost.le q1 q0)); (set_option backward.isDefEq.respectTransparency false in
                                  exact Nat.le_refl 0)
    | @insert i s hi ih =>
      simp only [Finset.forall_mem_insert, Finset.card_insert_of_notMem hi]
      let z : Cost (.own (ι → Prop)) (fun x => ∀ i ∈ s, x i) s.card := ih
      (suffices q0 : 0 + Finset.card s + 1 ≤ Finset.card s + 1 from (by
          set_option backward.isDefEq.respectTransparency false in
          have q1 := @Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (ι → Prop) instBusForall) i
          exact Cost.le (Cost.map (Cost.pair q1 z) andProp) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := Finset.card s + 1
                                                                   let q3 := 0 + Finset.card s
                                                                   have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                   let q5 := Oom.V (Finset.card s)
                                                                   have q6 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q7 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   let q8 := Oom.V q3
                                                                   have q9 := Oom.fuse_left _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   let q10 := Oom.V (q3 + 1)
                                                                   have q11 := Oom.fuse_cancel _ _ _ _ _ _ q9 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                   have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                   have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                   have q15 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                   have q18 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                   have q20 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                                                                   have q21 := Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl true _ Oom.miss_zero q20
                                                                   have q22 := Oom.fuse_cancel _ _ _ _ _ _ q4 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q23 := Oom.fuse_left _ _ _ _ _ _ q22 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                   have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                   have q26 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                   have q28 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 0)))
                                                                   have q29 := Oom.fuse_pos _ _ _ _ _ _ q27 rfl rfl rfl true _ Oom.miss_zero q28
                                                                   have q30 := Oom.fuse_neg _ _ _ _ _ _ q25 rfl rfl rfl false false q29
                                                                   have q31 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) (Oom.V 0) (Oom.dot
                                                                     (Int.ofNat 1) q5 Oom.dotZ))))) _ (Oom.Laws.V_add_up _ _ _ (@Eq.refl ℕ q3)) q30
                                                                   have q32 := Oom.fuse_pos _ _ _ _ _ _ q17 rfl rfl rfl true _ q21 (Oom.FM.Forward.toHolds _ _ q31)
                                                                   have q33 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q32
                                                                   let q35 := Oom.V q2
                                                                   have q38 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                   have q39 := Oom.fuse_left _ _ _ _ _ _ q38 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                   have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.negSucc 0) (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                   have q44 := fun (q42 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q35 (Oom.dot (Int.negSucc 0) (Oom.V 1) (Oom.dot
                                                                     (Int.negSucc 0) q5 Oom.dotZ))))) => Oom.Laws.V_add_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q35 _ _ _ (@Oom.Order.step _ _ q5 _ _ _ rfl) rfl) q42)
                                                                   have q45 := Oom.fuse_cancel _ _ _ _ _ _ q4 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                   have q46 := Oom.fuse_left _ _ _ _ _ _ q45 (Oom.V 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                   have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q35 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                   have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                   have q49 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                   have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                   have q51 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                                                                   have q52 := Oom.fuse_pos _ _ _ _ _ _ q50 rfl rfl rfl true _ Oom.miss_zero q51
                                                                   have q53 := Oom.fuse_neg _ _ _ _ _ _ q48 rfl rfl rfl false false q52
                                                                   have q54 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q44 q53)
                                                                   have q55 := Oom.fuse_cancel _ _ _ _ _ _ q13 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                   have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                   have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                   have q58 := Oom.fuse_pos _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q54
                                                                   have q59 := Oom.fuse_neg _ _ _ _ _ _ q41 rfl rfl rfl false false q58
                                                                   have q61 := Oom.fuse_cancel _ _ _ _ _ _ q55 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                   have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 0) rfl
                                                                   have q65 := fun (q1 : Nat.lt q2 (q3 + 1)) => have q37 := (fun (q34 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot
                                                                     (Int.negSucc 0) q35 Oom.dotZ)))) => Oom.Laws.V_lt _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q35 q10 _ _ rfl) q34) :); have q60 := (Oom.FM.Forward.toHolds _ _
                                                                     (Oom.FM.Forward.lift1 _ _ q37 q59) :); have q63 := (Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                                                                     (Int.negSucc 0) rfl) q60 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q8 (Oom.dot
                                                                                                     (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up q3 _ _ rfl) q33 q63 :)
                                                                   exact Nat.le_of_not_gt q65)
  simpa [Nat.card_eq_fintype_card] using H Finset.univ


lemma Gates.existsFin [Finite ι] :
    Gates (fun x : ι → Prop => ∃ i, x i) (4 * (1 + Nat.card ι)) := by
  have h : Gates (fun x : ι → Prop => ¬∀ i, ¬x i) (4 * (1 + Nat.card ι)) := by (suffices q0 : (tally fun (i : ι) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card ι + OfNat.ofNat (nat_lit 1) ≤ OfNat.ofNat
                                                                                  (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card ι) from (by
                                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                                   rename_i qi1
                                                                                   have q3 := fun (q1 : ι) => have q2 := (@Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (ι → Prop) instBusForall) q1 :); (Cost.map q2 notProp :)
                                                                                   have q4 := Cost.map (@Cost.lam _ _ _ qi1 _ _ _ _ q3) (@allFin _ qi1)
                                                                                   exact Cost.le (Cost.map q4 notProp) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                                                                                              rename_i qi1
                                                                                                                              let q2 := 1 + Nat.card ι
                                                                                                                              let q3 := (tally fun (i : ι) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card ι
                                                                                                                              let q4 := q3 + 1
                                                                                                                              let q6 := Oom.L (Nat.card ι)
                                                                                                                              let q7 := Oom.dot (Int.ofNat 1) q6 Oom.dotZ
                                                                                                                              let q8 := Oom.dot (Int.ofNat 0) Oom.dotU q7
                                                                                                                              let q10 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)
                                                                                                                              have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                                                                              have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                                              have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                                                              have q19 := fun (q5 : Oom.Miss true q8 → False) (q9 : Oom.Miss false q10 → False) => have q17 := (fun
                                                                                                                                (q12 : Oom.Holds true q8) => have q16 := (Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl false _ (Oom.miss_neg true
                                                                                                                                (Int.negSucc 0) rfl) q12 :); (q9 q16 :) :); (Oom.pivot _ _ (fun (q11 : Oom.Miss true q8) => q5 q11) q17 :)
                                                                                                                              let q21 := Oom.L q4
                                                                                                                              let q22 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q21 q7)
                                                                                                                              have q27 := Oom.fuse_right _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                              have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                              have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                                                                                              have q33 := fun (q20 : Oom.Miss false q22 → False) (q23 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot
                                                                                                                                (Int.ofNat 1) q21 Oom.dotZ)) → False) (q24 : Oom.Miss true q8) => have q31 := (fun
                                                                                                                                (q26 : Oom.Holds false q22) => have q30 := (Oom.fuse_pos _ _ _ _ _ _ q29 (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q24 q26 :); (q23 q30 :) :);
                                                                                                                                (Oom.pivot _ _ (fun (q25 : Oom.Miss false q22) => q20 q25) q31 :)
                                                                                                                              have q34 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                                                                                                                              have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                                                                              have q36 := Oom.fuse_right _ _ _ _ _ _ q35 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                              let q37 := Oom.L q3
                                                                                                                              have q38 := Oom.fuse_left _ _ _ _ _ _ q36 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                              have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 q21 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                                              have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
                                                                                                                              have q41 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                                                                                                                              let q43 := peak fun (i : ι) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)
                                                                                                                              let q44 := Oom.L (Nat.card ι * q43)
                                                                                                                              let q45 := Oom.L q43
                                                                                                                              have q48 := fun (q42 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q44 (Oom.dot
                                                                                                                                (Int.ofNat 1) q45 q7)))) (q46 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                                                                (Int.negSucc 0) q44 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q43 _ rfl) (@Oom.Order.restore _ _ _ _
                                                                                                                                (@Oom.Order.ins _ q44 _ _ _ (@Oom.Order.step _ _ q6 q45 _ q7 rfl) rfl) q42) q46
                                                                                                                              have q49 := Oom.fuse_cancel _ _ _ _ _ _ q35 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                              have q50 := Oom.fuse_left _ _ _ _ _ _ q49 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                              have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q44 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                                              have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ
                                                                                                                                (Int.ofNat 0))
                                                                                                                              have q54 := Oom.Laws.L_leRow _ _ (peak_le (fun (q53 : ι) => Nat.le_refl (0 + 1)))
                                                                                                                              have q55 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 1)))
                                                                                                                              have q56 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                              have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.L (0 + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                                                              have q59 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                              have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                                                              have q61 := Oom.fuse_pos _ _ _ _ _ _ q60 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _
                                                                                                                                (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                                                                                                              have q62 := Oom.fuse_neg _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) false false q61
                                                                                                                              have q63 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                              have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q65 := Oom.fuse_pos _ _ _ _ _ _ q64 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                                                                                (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                                                                                              have q66 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                                                                                                (Oom.L (0 + 1)) Oom.dotZ))) _ q65
                                                                                                                              have q67 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                                                                                                                (0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ _ (And.right q55) q62 q66
                                                                                                                              have q68 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                              have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                                                              have q70 := Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q67)
                                                                                                                              have q71 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.L (0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                              have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ
                                                                                                                                (Int.ofNat 0))
                                                                                                                              have q74 := Oom.fuse_neg _ _ _ _ _ _ q73 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) false false q70
                                                                                                                              have q75 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q45
                                                                                                                                (Oom.dot (Int.ofNat 1) (Oom.L (0 + 1)) Oom.dotZ)))) _ q54 q74
                                                                                                                              have q76 := Oom.fuse_cancel _ _ _ _ _ _ q13 q45 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                              have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ
                                                                                                                                (Int.ofNat 0))
                                                                                                                              have q78 := Oom.fuse_pos _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q75)
                                                                                                                              have q79 := Oom.fuse_neg _ _ _ _ _ _ q52 rfl rfl rfl false false q78
                                                                                                                              have q80 := Oom.fuse_cancel _ _ _ _ _ _ q36 q44 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                                                              have q82 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                                                              have q83 := Oom.fuse_pos _ _ _ _ _ _ q82 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _
                                                                                                                                (@Oom.Laws.L_base _))
                                                                                                                              have q84 := Oom.fuse_neg _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) false false q83
                                                                                                                              have q85 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q48 q79 q84)
                                                                                                                              have q86 := Oom.fuse_cancel _ _ _ _ _ _ q14 q44 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                              have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                                                              have q88 := Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) true _ Oom.miss_zero q85
                                                                                                                              have q89 := Oom.fuse_left _ _ _ _ _ _ q36 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                              let q90 := @Oom.L (@Finset.sum ι ℕ _ (@Finset.univ ι (Fintype.ofFinite ι)) (fun i => 0 + 1))
                                                                                                                              have q91 := Oom.fuse_cancel _ _ _ _ _ _ q89 q90 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ
                                                                                                                                (Int.ofNat 0))
                                                                                                                              have q93 := Oom.fuse_neg _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) false false q88
                                                                                                                              have q94 := @Oom.sum_bound ι (Fintype.ofFinite ι) (fun i => 0 + 1)
                                                                                                                              have q95 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q90
                                                                                                                                (Oom.dot (Int.ofNat 1) q44 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q94) q93
                                                                                                                              have q96 := Oom.fuse_cancel _ _ _ _ _ _ q14 q90 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                              have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                                                              have q98 := Oom.fuse_pos _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q95)
                                                                                                                              have q99 := Oom.fuse_left _ _ _ _ _ _ q36 q90 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                              let q100 := Oom.L (tally fun (i : ι) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1))
                                                                                                                              have q101 := Oom.fuse_cancel _ _ _ _ _ _ q99 q100 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ
                                                                                                                                (Int.ofNat 0))
                                                                                                                              have q103 := Oom.fuse_neg _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) false false q98
                                                                                                                              have q104 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q100
                                                                                                                                (Oom.dot (Int.ofNat 1) q90 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q103
                                                                                                                              have q105 := Oom.fuse_cancel _ _ _ _ _ _ q14 q100 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                              have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                                                              have q107 := Oom.fuse_pos _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q104)
                                                                                                                              have q108 := Oom.fuse_left _ _ _ _ _ _ q36 q100 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                              have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ
                                                                                                                                (Int.ofNat 0))
                                                                                                                              have q111 := Oom.fuse_neg _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) false false q107
                                                                                                                              have q112 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q37
                                                                                                                                (Oom.dot (Int.ofNat 1) q100 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                                                                                (Int.negSucc 0) q37 q7))) _ q41 q111 (@Oom.FM.Forward.trivialImp _)
                                                                                                                              have q113 := Oom.fuse_cancel _ _ _ _ _ _ q14 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                              have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                                                              have q115 := Oom.fuse_pos _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q112)
                                                                                                                              have q116 := Oom.fuse_neg _ _ _ _ _ _ q40 rfl rfl rfl false false q115
                                                                                                                              have q117 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                              have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                                              have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                                                                              have q120 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (Nat.card ι))
                                                                                                                              have q121 := Oom.fuse_pos _ _ _ _ _ _ q119 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) true _ q61 q120
                                                                                                                              have q122 := Oom.fuse_right _ _ _ _ _ _ q56 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                              have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ
                                                                                                                                (Int.negSucc 0))
                                                                                                                              have q125 := Oom.fuse_neg _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) false false q121
                                                                                                                              have q126 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q21
                                                                                                                                (Oom.dot (Int.ofNat 1) q37 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                                                                                (Int.negSucc 0) q21 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q34 q116 q125
                                                                                                                              let q128 := Oom.L (4 * q2)
                                                                                                                              let q132 := Oom.L q2
                                                                                                                              let q133 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q128 (Oom.dot (Int.negSucc 0) q132 (Oom.dot
                                                                                                                                (Int.negSucc 0) (Oom.L 4) Oom.dotZ)))
                                                                                                                              let q136 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q132 Oom.dotZ)
                                                                                                                              have q138 := fun (q131 : Oom.Miss false q133) (q134 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                                                                (Int.negSucc 0) (Oom.L 4) Oom.dotZ))) (q135 : Oom.Miss false q136) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                                                                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q128 _ _ _
                                                                                                                                (@Oom.Order.step _ _ _ q132 _ _ rfl) rfl) q131) q134 q135
                                                                                                                              have q139 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.L 4) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q140 := Oom.fuse_left _ _ _ _ _ _ q139 q132 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 q128 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                              have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2) (@Eq.refl ℤ
                                                                                                                                (Int.ofNat 2))
                                                                                                                              have q143 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                                                                                                              have q144 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 q132 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                              have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                                                              have q147 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                                              have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                                                                              have q149 := Oom.fuse_pos _ _ _ _ _ _ q148 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _
                                                                                                                                (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                                                                                                                              have q150 := Oom.fuse_neg _ _ _ _ _ _ q146 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) false false q149
                                                                                                                              have q151 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q132
                                                                                                                                (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q143 q150
                                                                                                                              have q152 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L 4) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 q132 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                                              have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                                                                                                              have q155 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 4) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                                              have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) rfl
                                                                                                                              have q157 := Oom.fuse_pos _ _ _ _ _ _ q156 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _
                                                                                                                                (@Oom.Laws.L_num_lo _ 4 rfl 2 (@Eq.refl Bool true)))
                                                                                                                              have q158 := Oom.fuse_pos _ _ _ _ _ _ q154 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) true _ q157 (Oom.FM.Forward.toHolds _ _ q151)
                                                                                                                              have q159 := Oom.fuse_neg _ _ _ _ _ _ q142 rfl rfl rfl false false q158
                                                                                                                              have q160 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
                                                                                                                              have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 (Oom.L 4) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                                              have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 0) rfl
                                                                                                                              have q163 := Oom.fuse_pos _ _ _ _ _ _ q162 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                                                                                (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 4 rfl 2 (@Eq.refl Bool true)))
                                                                                                                              let q164 := Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) q128 Oom.dotZ)
                                                                                                                              have q165 := Oom.FM.Forward.constImp (Oom.Miss false q164) _ q163
                                                                                                                              have q166 := Oom.fuse_cancel _ _ _ _ _ _ q13 q132 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                                              have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                                                              have q168 := Oom.fuse_pos _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _
                                                                                                                                (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q151)
                                                                                                                              have q169 := Oom.FM.Forward.constImp (Oom.Miss false q164) _ q168
                                                                                                                              have q170 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q138 q159 q165 q169)
                                                                                                                              have q171 := Oom.fuse_cancel _ _ _ _ _ _ q13 q128 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                                              have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 0) rfl
                                                                                                                              have q173 := Oom.fuse_pos _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) true _ Oom.miss_zero q170
                                                                                                                              have q174 := Oom.fuse_left _ _ _ _ _ _ q35 q128 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q175 := Oom.fuse_cancel _ _ _ _ _ _ q174 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                              have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 0) (Int.negSucc 1) (Int.ofNat 2) (@Eq.refl ℤ
                                                                                                                                (Int.ofNat 2))
                                                                                                                              have q177 := Oom.fuse_neg _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) true true q173
                                                                                                                              have q187 := fun (q179 : Oom.Miss false (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1)
                                                                                                                                (Oom.L 4) Oom.dotZ)) → False) (q180 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                                                                                                (Oom.L 4) Oom.dotZ)) → Oom.Miss false q10 → False) (q181 : Oom.Miss false q10) => have q183 := (fun
                                                                                                                                (q182 : Oom.Miss false (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ))) =>
                                                                                                                                q179 q182 :); have q186 := (fun (q184 : Oom.Holds false (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1)
                                                                                                                                (Oom.L 4) Oom.dotZ))) => q180 (@Oom.fuse_pos _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) _ _ Oom.miss_zero q184) q181 :); (Oom.pivot _ _ q183 q186 :)
                                                                                                                              have q188 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 4) 2 (@Eq.refl Bool true)
                                                                                                                              let q190 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q132 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))
                                                                                                                              have q197 := Oom.fuse_right _ _ _ _ _ _ q13 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q132 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                                              have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                                                                              have q201 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                              have q202 := Oom.fuse_left _ _ _ _ _ _ q201 (Oom.L 4) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q132 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                                                                              have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ
                                                                                                                                (Int.ofNat 2))
                                                                                                                              have q208 := fun (q189 : Oom.Miss false q190 → False) (q191 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                                                                                                                (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ)) → Oom.Miss false q136 → Oom.Miss true (Oom.dot
                                                                                                                                (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q132 (Oom.dot (Int.negSucc 0) (Oom.L 4) q7))) → False)
                                                                                                                                (q192 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ)))
                                                                                                                                (q193 : Oom.Miss false q10) => have q196 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 2) (Oom.dot
                                                                                                                                (Int.negSucc 0) (Oom.L 4) Oom.dotZ) rfl q192 :); have q206 := (fun (q195 : Oom.Holds false q190) =>
                                                                                                                                have q200 := (Oom.fuse_pos _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) false _ q193 q195 :);
                                                                                                                                have q205 := (Oom.fuse_pos _ _ _ _ _ _ q204 rfl rfl rfl true _ q192 q195 :); (q191 q196 q200 q205 :) :);
                                                                                                                                (Oom.pivot _ _ (fun (q194 : Oom.Miss false q190) => q189 q194) q206 :)
                                                                                                                              have q209 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                                                                                                              have q218 := Oom.fuse_left _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                                                                              have q219 := Oom.fuse_right _ _ _ _ _ _ q218 (Oom.L 4) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q220 := Oom.fuse_right _ _ _ _ _ _ q219 q132 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 q128 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                                                                              have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                                                                                                              have q225 := fun (q210 : Oom.Miss false q133 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                                                                                (Int.negSucc 0) (Oom.L 4) Oom.dotZ)) → Oom.Miss false q136 → False) (q211 : Oom.Miss true (Oom.dot
                                                                                                                                (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q128 q7)) → False) (q212 : Oom.Miss false (Oom.dot
                                                                                                                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))) (q213 : Oom.Miss false q136)
                                                                                                                                (q214 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q132 (Oom.dot (Int.negSucc 0)
                                                                                                                                (Oom.L 4) q7)))) => have q216 := (fun (q215 : Oom.Miss false q133) => q210 q215 q212 q213 :); have q224 := (fun
                                                                                                                                (q217 : Oom.Holds false q133) => have q223 := (Oom.fuse_pos _ _ _ _ _ _ q222 rfl rfl rfl true _ q214 q217 :);
                                                                                                                                (q211 q223 :) :); (Oom.pivot _ _ q216 q224 :)
                                                                                                                              have q231 := Oom.fuse_left _ _ _ _ _ _ q27 q128 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                                                                              have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                                                                              have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ
                                                                                                                                (Int.ofNat 2))
                                                                                                                              have q237 := fun (q226 : Oom.Miss false q22 → False) (q227 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
                                                                                                                                (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.negSucc 0) q128 Oom.dotZ))) → False) (q228 : Oom.Miss true (Oom.dot
                                                                                                                                (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q128 q7))) => have q235 := (fun (q230 : Oom.Holds false q22) =>
                                                                                                                                have q234 := (Oom.fuse_pos _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                                                                                (@Eq.refl Bool true) true _ q228 q230 :); (q227 q234 :) :);
                                                                                                                                (Oom.pivot _ _ (fun (q229 : Oom.Miss false q22) => q226 q229) q235 :)
                                                                                                                              have q240 := fun (q1 : Nat.lt (4 * q2) q4) => have q130 := (fun (q127 : Oom.Miss true (Oom.dot
                                                                                                                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.negSucc 0) q128 Oom.dotZ)))) => And.left
                                                                                                                                (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q128 q21 _ _ rfl) q127) :);
                                                                                                                                have q178 := (Oom.combine _ _ _ q33 q126 (Oom.FM.Forward.lift1 _ _ q130 q177) :);
                                                                                                                                have q238 := (Oom.combine _ _ _ q225 q138 (Oom.combine _ _ _ q237 q126 q130) :);
                                                                                                                                have q239 := (Oom.combine _ _ _ q187 q188 (Oom.combine _ _ _ q208 q209 q238) :);
                                                                                                                                (Oom.combine _ _ _ q19 q178 q239 :)
                                                                                                                              exact Nat.le_of_not_gt q240)
  exact h.congr (by simp)

end Quant

section Eq

lemma Gates.eq_pin [Bus α] [Finite (Pin α)] :
    Gates (fun p : α × α => p.1 = p.2) (2 * width α) := by
  have be : Gates (fun p : Bool × Bool => p.1 = p.2) 1 := by
    classical
    exact Gates.binary (fun x y => @decide (x = y) (Classical.propDecidable _))
  have h : Gates (fun p : α × α => ∀ i, send p.1 i = send p.2 i) (2 * width α) := by
    (suffices q0 : (tally fun (i : Pin α) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)) + Nat.card (Pin α) ≤ OfNat.ofNat (nat_lit 2) * width α from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        have q2 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own (α × α) instBusProd)
        have q3 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own (α × α) instBusProd)
        have q5 := fun (q1 : Pin α) => have q4 := (Cost.pair (Cost.eval (Cost.send_wire q2) q1) (Cost.eval (Cost.send_wire q3) q1) :); (Cost.map q4 be :)
        have q6 := Cost.map (@Cost.lam _ _ _ qi2 _ _ _ _ q5) (@allFin _ qi2)
        exact Cost.le q6 q0)); unfold width; (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 qi2
                                              let q2 := 2 * Nat.card (Pin α)
                                              let q3 := tally fun (i : Pin α) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)
                                              let q4 := q3 + Nat.card (Pin α)
                                              let q6 := Oom.L (Nat.card (Pin α))
                                              let q7 := Oom.dot (Int.ofNat 1) q6 Oom.dotZ
                                              let q8 := Oom.dot (Int.ofNat 0) Oom.dotU q7
                                              let q10 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)
                                              have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                              have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q19 := fun (q5 : Oom.Miss false q8 → False) (q9 : Oom.Miss false q10 → False) => have q17 := (fun (q12 : Oom.Holds false q8) => have q16 := (Oom.fuse_pos _ _ _ _ _ _ q15 rfl rfl rfl false _
                                                (Oom.miss_neg false (Int.negSucc 0) rfl) q12 :); (q9 q16 :) :); (Oom.pivot _ _ (fun (q11 : Oom.Miss false q8) => q5 q11) q17 :)
                                              let q21 := Oom.L q3
                                              let q22 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 q7)
                                              let q24 := Oom.dot (Int.ofNat 1) q21 Oom.dotZ
                                              have q28 := Oom.fuse_right _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q34 := fun (q20 : Oom.Miss false q22 → False) (q23 : Oom.Miss false q8 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q24) → False) (q25 : Oom.Miss false q8) => have q32 := (fun
                                                (q27 : Oom.Holds false q22) => have q31 := (Oom.fuse_pos _ _ _ _ _ _ q30 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q25 q27 :); (q23 q25 q31 :) :);
                                                (Oom.pivot _ _ (fun (q26 : Oom.Miss false q22) => q20 q26) q32 :)
                                              have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                              have q36 := Oom.fuse_right _ _ _ _ _ _ q35 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              let q37 := @Oom.L (@Finset.sum (Pin α) ℕ _ (@Finset.univ (Pin α) (Fintype.ofFinite (Pin α))) (fun i => 0 + 0 + 1))
                                              have q38 := Oom.fuse_left _ _ _ _ _ _ q36 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 q21 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              let q42 := peak fun (i : Pin α) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 1)
                                              let q43 := Oom.L (Nat.card (Pin α) * q42)
                                              let q44 := Oom.L q42
                                              have q47 := fun (q41 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.ofNat 1) q44 q7)))) (q45 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                                (Oom.dot (Int.negSucc 0) q43 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q42 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q43 _ _ _
                                                (@Oom.Order.step _ _ q6 q44 _ q7 rfl) rfl) q41) q45
                                              have q48 := Oom.fuse_cancel _ _ _ _ _ _ q35 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q49 := Oom.fuse_left _ _ _ _ _ _ q48 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q53 := peak_le (fun (q52 : Pin α) => Nat.le_refl (0 + 0 + 1))
                                              have q54 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 1)))
                                              have q55 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 (Oom.L (0 + 0 + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q58 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q60 := Oom.fuse_pos _ _ _ _ _ _ q59 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                              have q61 := Oom.fuse_neg _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q60
                                              have q62 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                              have q63 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q66 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                              have q68 := Oom.fuse_pos _ _ _ _ _ _ q67 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                              have q69 := Oom.fuse_neg _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q68
                                              have q70 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q71 := Oom.fuse_pos _ _ _ _ _ _ q70 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                              have q72 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q71
                                              have q73 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                (And.right q62) q69 q72
                                              have q74 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q76 := Oom.fuse_pos _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q73)
                                              have q77 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 1)) Oom.dotZ))) _ q76
                                              have q78 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ _
                                                (And.right q54) q61 q77
                                              have q79 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (0 + 0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q81 := Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q78)
                                              have q82 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.L (0 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q44 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q85 := Oom.fuse_neg _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q81
                                              have q86 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q44 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 1)) Oom.dotZ)))) _
                                                (Oom.Laws.L_leRow _ _ q53) q85
                                              have q87 := Oom.fuse_cancel _ _ _ _ _ _ q13 q44 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q89 := Oom.fuse_pos _ _ _ _ _ _ q88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q86)
                                              have q90 := Oom.fuse_neg _ _ _ _ _ _ q51 rfl rfl rfl false false q89
                                              have q91 := Oom.fuse_cancel _ _ _ _ _ _ q36 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q93 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                              have q94 := Oom.fuse_pos _ _ _ _ _ _ q93 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                                              have q95 := Oom.fuse_neg _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q94
                                              have q96 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q47 q90 q95)
                                              have q97 := Oom.fuse_cancel _ _ _ _ _ _ q14 q43 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q99 := Oom.fuse_pos _ _ _ _ _ _ q98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q96
                                              have q100 := Oom.fuse_left _ _ _ _ _ _ q36 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q103 := Oom.fuse_neg _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q99
                                              have q104 := @Oom.sum_bound (Pin α) (Fintype.ofFinite (Pin α)) (fun i => 0 + 0 + 1)
                                              have q105 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q37 (Oom.dot (Int.ofNat 1) q43 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q104) q103
                                              have q106 := Oom.fuse_cancel _ _ _ _ _ _ q14 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q108 := Oom.fuse_pos _ _ _ _ _ _ q107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q105)
                                              have q109 := Oom.fuse_neg _ _ _ _ _ _ q40 rfl rfl rfl false false q108
                                              have q110 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 (Oom.dot (Int.ofNat 1) q37 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q3 _
                                                (@Oom.eq_le q3 _ rfl)) q109
                                              let q112 := Oom.L q4
                                              let q113 := Oom.dot (Int.negSucc 0) q112 q24
                                              let q114 := Oom.dot (Int.ofNat 0) Oom.dotU q113
                                              have q121 := Oom.fuse_right _ _ _ _ _ _ q13 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 q112 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q126 := fun (q111 : Oom.Miss false q114 → Oom.Miss false q8 → False) (q115 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q112 Oom.dotZ)) → False)
                                                (q116 : Oom.Miss false q8) (q117 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q24)) => have q119 := (fun (q118 : Oom.Miss false q114) => q111 q118 q116 :); have q125 := (fun
                                                (q120 : Oom.Holds false q114) => have q124 := (Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q117 q120 :); (q115 q124 :) :);
                                                (Oom.pivot _ _ q119 q125 :)
                                              have q127 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                                              have q137 := fun (q129 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)) → False) (q130 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) → Oom.Miss false q10 → False) (q131 : Oom.Miss false q10) => have q133 := (fun (q132 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                (Int.ofNat 1) (Oom.L 2) Oom.dotZ))) => q129 q132 :); have q136 := (fun (q134 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))) => q130
                                                (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q13 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true)
                                                (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero q134) q131 :); (Oom.pivot _ _ q133 q136 :)
                                              have q138 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                              let q140 := Oom.L q2
                                              let q141 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q140 (Oom.dot (Int.negSucc 0) (Oom.L 2) (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)))
                                              have q149 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q150 := Oom.fuse_right _ _ _ _ _ _ q149 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 q140 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q155 := fun (q139 : Oom.Miss false q141 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) → Oom.Miss false q10 → False) (q142 : Oom.Miss true
                                                (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q140 q7)) → False) (q143 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)))
                                                (q144 : Oom.Miss false q10) => have q146 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 1) (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ) rfl q143 :); have q147 := (fun
                                                (q145 : Oom.Miss false q141) => q139 q145 q146 q144 :); have q154 := (fun (q148 : Oom.Holds false q141) => have q153 := (Oom.fuse_pos _ _ _ _ _ _ q152 rfl rfl rfl true _ q143 q148 :);
                                                (q142 q153 :) :); (Oom.pivot _ _ q147 q154 :)
                                              let q157 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q112 q7)
                                              have q162 := Oom.fuse_left _ _ _ _ _ _ q28 q140 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 q112 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q168 := fun (q156 : Oom.Miss false q157 → False) (q158 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q112 (Oom.dot (Int.negSucc 0) q140 Oom.dotZ))) → False)
                                                (q159 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q140 q7))) => have q166 := (fun (q161 : Oom.Holds false q157) => have q165 := (Oom.fuse_pos _ _ _ _ _ _ q164
                                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q159 q161 :); (q158 q165 :) :); (Oom.pivot _ _ (fun (q160 : Oom.Miss false q157) => q156 q160) q166 :)
                                              have q169 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                                              have q170 := Oom.fuse_left _ _ _ _ _ _ q36 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 q112 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q173 := Oom.fuse_cancel _ _ _ _ _ _ q14 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q175 := Oom.fuse_pos _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q110)
                                              have q176 := Oom.fuse_neg _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q175
                                              have q177 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU q113)) (Oom.Miss false q157) _ q169 q176 (@Oom.FM.Forward.trivialImp _)
                                              have q183 := fun (q1 : Nat.lt q2 q4) => have q128 := (Oom.combine _ _ _ q126 (And.left q127) (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q180 := (fun (q178 : Oom.Miss true (Oom.dot
                                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q112 (Oom.dot (Int.negSucc 0) q140 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                                                (@Oom.Order.step _ _ q140 q112 _ _ rfl) q178) :); have q181 := (Oom.combine _ _ _ q155 (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q2)) (Oom.combine _ _ _ q168 q177 q180) :);
                                                (Oom.combine _ _ _ q19 (Oom.combine _ _ _ q34 q110 q128) (Oom.combine _ _ _ q137 q138 q181) :)
                                              exact Nat.le_of_not_gt q183)
  exact h.congr (fun _ => propext (funext_iff.symm.trans Bus.inj.eq_iff))

end Eq

section Branch
variable [Bus α] {p : σ → Prop} [∀ s, Decidable (p s)] {x y : σ → α}

lemma Gates.itePin [Finite (Pin α)] :
    Gates (fun u : Prop × α × α =>
      @ite _ u.1 (Classical.propDecidable _) u.2.1 u.2.2) (4 * width α) := by
  classical
  rw [mul_comm]
  apply Cost.pins
  intro i
  have h : Gates (fun u : Prop × α × α =>
      decide u.1 && send u.2.1 i || !decide u.1 && send u.2.2 i) 4 := by
    (suffices q0 : 0 + 0 + 1 + (0 + 1 + 0 + 1) + 1 ≤ 4 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        have q1 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Prop × α × α) instBusProd)
        have q2 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Prop × α × α) instBusProd)
        have q3 := Cost.pair (Cost.decide_wire _ q1) (Cost.eval (Cost.send_wire (Cost.fst q2)) i)
        have q4 := Cost.pair (Cost.map (Cost.decide_wire _ q1) notBool) (Cost.eval (Cost.send_wire (Cost.snd q2)) i)
        have q5 := Cost.pair (Cost.map q3 andBool) (Cost.map q4 andBool)
        exact Cost.le (Cost.map q5 orBool) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                  have q3 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (0 + 0 + 1 + (0 + 1 + 0 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.V (0 + 0 + 1 + (0 + 1 + 0 + 1) + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) rfl
                                                  have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                  have q8 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V (0 + 0 + 1 + (0 + 1 + 0 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.negSucc 3) (Int.ofNat 3) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                  have q11 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                  have q13 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 1) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 1)))
                                                  have q14 := Oom.fuse_pos _ _ _ _ _ _ q12 rfl rfl rfl true _ Oom.miss_zero q13
                                                  have q17 := fun (q15 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + 1 + (0 + 1 + 0 + 1))) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 1 + 0 + 1)) (Oom.dot
                                                    (Int.ofNat 1) (Oom.V (0 + 0 + 1)) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q15)
                                                  have q18 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V (0 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q19 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.V (0 + 1 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                  have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V (0 + 0 + 1 + (0 + 1 + 0 + 1))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                  have q24 := fun (q22 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.V 1) (Oom.dot (Int.ofNat 1) (Oom.V
                                                    (0 + 0)) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q22)
                                                  have q25 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q26 := Oom.fuse_left _ _ _ _ _ _ q25 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V (0 + 0 + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                  have q31 := fun (q29 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0)) (Oom.dot (Int.ofNat 2) (Oom.V 0) Oom.dotZ)))) => Oom.Laws.V_add_up _ _ _ rfl
                                                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.add _ _ _ _ _ rfl) rfl) q29)
                                                  have q32 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                  have q33 := Oom.fuse_left _ _ _ _ _ _ q32 (Oom.V 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                                                  have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.V (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                  have q36 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                  have q38 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 0) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 0)))
                                                  have q39 := Oom.fuse_pos _ _ _ _ _ _ q37 rfl rfl rfl true _ Oom.miss_zero q38
                                                  have q40 := Oom.fuse_neg _ _ _ _ _ _ q35 rfl rfl rfl false false q39
                                                  have q41 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q31 q40)
                                                  have q42 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                  have q44 := Oom.fuse_pos _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q41
                                                  have q45 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q48 := Oom.fuse_pos _ _ _ _ _ _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q44 q13
                                                  have q49 := Oom.fuse_neg _ _ _ _ _ _ q28 rfl rfl rfl false false q48
                                                  have q50 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q24 q49)
                                                  have q51 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V (0 + 0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q53 := Oom.fuse_pos _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q50
                                                  have q54 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q55 := Oom.fuse_left _ _ _ _ _ _ q54 (Oom.V (0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 (Oom.V (0 + 1 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                  have q60 := fun (q58 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.V 1) (Oom.dot (Int.ofNat 1)
                                                    (Oom.V 0) Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q58)
                                                  have q61 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 (Oom.V 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                  have q64 := Oom.fuse_pos _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q39 q13
                                                  have q65 := Oom.fuse_left _ _ _ _ _ _ q54 (Oom.V 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 (Oom.V (0 + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                  have q68 := Oom.fuse_neg _ _ _ _ _ _ q67 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q64
                                                  have q69 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q60 q68)
                                                  have q70 := Oom.fuse_cancel _ _ _ _ _ _ q61 (Oom.V (0 + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                  have q72 := Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q39 q69
                                                  have q73 := Oom.fuse_neg _ _ _ _ _ _ q57 rfl rfl rfl false false q72
                                                  have q74 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 1 + 0)) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 1)) (Oom.dot (Int.ofNat 1)
                                                    (Oom.V 0) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q73
                                                  have q75 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.V (0 + 1 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                  have q77 := Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q14 (Oom.FM.Forward.toHolds _ _ q74)
                                                  have q78 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (0 + 1 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 (Oom.V (0 + 1 + 0 + 1)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                  have q81 := Oom.fuse_neg _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q77
                                                  have q82 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 1 + 0 + 1)) (Oom.dot (Int.ofNat 1) (Oom.V (0 + 1 + 0)) (Oom.dot
                                                    (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q81
                                                  have q83 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V (0 + 0 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.V (0 + 1 + 0 + 1)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                  have q86 := Oom.fuse_pos _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q53 (Oom.FM.Forward.toHolds _ _ q82)
                                                  have q87 := Oom.fuse_neg _ _ _ _ _ _ q21 rfl rfl rfl false false q86
                                                  have q88 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q17 q87)
                                                  have q89 := Oom.fuse_pos _ _ _ _ _ _ q10 rfl rfl rfl true _ q14 q88
                                                  have q90 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl false false q89
                                                  have q94 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V 4) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 4) (Int.negSucc 3) (Int.ofNat 0) rfl
                                                  have q96 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 4) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 4)))
                                                  have q97 := Oom.fuse_pos _ _ _ _ _ _ q95 rfl rfl rfl true _ Oom.miss_zero q96
                                                  have q98 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V 4) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 (Oom.V (0 + 0 + 1 + (0 + 1 + 0 + 1) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.negSucc 0) (Int.negSucc 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                                                  have q101 := Oom.fuse_neg _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q97
                                                  have q103 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V (0 + 0 + 1 + (0 + 1 + 0 + 1) + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 4) (Int.negSucc 4) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                  have q107 := fun (q1 : Nat.lt 4 (0 + 0 + 1 + (0 + 1 + 0 + 1) + 1)) => have q93 := (fun (q91 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V
                                                    (0 + 0 + 1 + (0 + 1 + 0 + 1) + 1)) (Oom.dot (Int.negSucc 0) (Oom.V 4) Oom.dotZ)))) => Oom.Laws.V_lt _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q91) :);
                                                    have q102 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q93 q101) :); have q105 := (Oom.fuse_pos _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                    (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q102 :);
                                                    (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (0 + 0 + 1 + (0 + 1 + 0 + 1) + 1)) (Oom.dot (Int.ofNat 1) (Oom.V
                                                       (0 + 0 + 1 + (0 + 1 + 0 + 1))) (Oom.dot (Int.ofNat 1) (Oom.V 1) Oom.dotZ))))) _ (@Oom.Laws.V_add_up _ _ _ rfl) q90 q105 :)
                                                  exact Nat.le_of_not_gt q107)
  exact Cost.congr h (by intro u; split <;> simp_all)

lemma Cost.itePin [Finite (Pin α)]
    (hp : Cost D p k) (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if p s then x s else y s) (k + (l + m) + 4 * width α) :=
  ((hp.pair (hx.pair hy)).map Gates.itePin).congr (by intro s; congr)

-- Even with a promise on inputs we get some outputs when the promise
-- is broken; thus pay as usual for computing both branches then mux.
lemma Cost.extend_send (f : τ → σ) (x : τ → α)
    (h : Cost (D.pull f) x k) :
    ∃ u : σ → Pin α → Bool, Cost D u k ∧ ∀ t, u (f t) = send (x t) := by
  obtain ⟨S, hS, hx⟩ := h.extend
  have hbit i := hx (Set.mem_range_self i)
  choose z hz he using hbit
  refine ⟨fun s i => z i s, hS.restrict ?_, fun t => funext fun i => congrFun (he i) t⟩
  rw [signals_bits]
  rintro _ ⟨i, rfl⟩; exact hz _

lemma Cost.ditePin [Finite (Pin α)]
    (a : (s : σ) → p s → α) (b : (s : σ) → ¬p s → α)
    (hp : Cost D p k)
    (ha : Cost (D.pull Subtype.val) (fun t : {s // p s} => a t.1 t.2) l)
    (hb : Cost (D.pull Subtype.val) (fun t : {s // ¬p s} => b t.1 t.2) m) :
    Cost D (fun s => dite (p s) (a s) (b s)) (k + (l + m) + 4 * width α) := by
  obtain ⟨u, hu, he⟩ := ha.extend_send
  obtain ⟨v, hv, hf⟩ := hb.extend_send
  have h := Cost.itePin hp hu hv
  rw [width_fun, width_bool, mul_one] at h
  rw [← cost_send]
  exact h.congr (by
    intro s
    split <;> rename_i hs
    · exact he ⟨_, hs⟩
    · exact hf ⟨_, hs⟩)

-- For static condition, only pay for one branch.
lemma Cost.static (q : Prop) [Decidable q]
    (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if q then x s else y s) (if q then l else m) := by
  by_cases h : q <;> simp only [h, if_true, if_false] <;> assumption

lemma Cost.staticD (q : Prop) [Decidable q]
    (a : σ → q → α) (b : σ → ¬q → α) (ka : q → ℕ) (kb : ¬q → ℕ)
    (ha : ∀ h, Cost D (fun s => a s h) (ka h))
    (hb : ∀ h, Cost D (fun s => b s h) (kb h)) :
    Cost D (fun s => dite q (a s) (b s)) (dite q ka kb) := by
  by_cases h : q
  · simpa [h] using ha h
  · simpa [h] using hb h

theorem dite_up (q : Prop) [Decidable q] (ka : q → ℕ) (kb : ¬q → ℕ) :
    dite q ka kb ≤ max (peak fun h : PLift q => ka h.down)
      (peak fun h : PLift (¬q) => kb h.down) := by
  by_cases h : q
  · rw [dif_pos h]
    exact (le_peak (fun p : PLift q => ka p.down) ⟨h⟩).trans (le_max_left ..)
  · rw [dif_neg h]
    exact (le_peak (fun p : PLift (¬q) => kb p.down) ⟨h⟩).trans (le_max_right ..)

end Branch

section Read
variable [Bus α] [Bus ι] [Finite (Pin α)] [Finite ι] [Finite (Pin ι)]

-- Dynamic array indexing. Share the expansion of the address, then it's
-- linear in the array width.
set_option maxHeartbeats 4000000 in
lemma Gates.read :
    Gates (fun p : (ι → α) × ι => p.1 p.2)
      (64 * (1 + Nat.card ι) * (width α + width ι)) := by
  classical
  rw [Gates, ← cost_send]
  have h : Gates (fun p : (ι → α) × ι =>
      let q := fun i => i = p.2
      fun j => decide (∃ i, q i ∧ send (p.1 i) j = true))
      (64 * (1 + Nat.card ι) * (width α + width ι)) := by
    (suffices q0 : ((tally fun (i : ι) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width ι) + tally fun (i : Pin α) => (tally fun (i : ι) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat
       (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 4) * (OfNat.ofNat (nat_lit 1) + Nat.card ι)) ≤ OfNat.ofNat (nat_lit 64) * (OfNat.ofNat (nat_lit 1) + Nat.card ι) * (width α + width ι) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4 qi5
        have q3 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own ((ι → α) × ι) instBusProd)
        have q4 := fun (q1 : ι) => have q2 := (@Cost.const ((ι → α) × ι) ι qi2 (Deck.own ((ι → α) × ι)) q1 :); (Cost.map (Cost.pair q2 q3) (@eq_pin _ _ qi5) :)
        have q7 := @Cost.weaken _ _ _ (ι → Prop) _ instBusForall _ (fun s => s) (@Cost.own ((ι → α) × ι) instBusProd) (fun s i => i = s.2)
        have q12 := fun (q5 : Pin α) => have q10 := (fun (q6 : ι) => have q8 := (Cost.eval (Cost.send_wire (Cost.eval (Cost.fst q7) q6)) q5 :); have q9 := (Cost.pair (@Cost.eval _ _ _ ι _ _ _ (@Cost.last _ _ _ _ _) q6)
          (Cost.map q8 true_eq) :); (Cost.map q9 andProp :) :); have q11 := (Cost.map (@Cost.lam _ _ _ qi4 _ _ _ _ q10) (@existsFin _ qi4) :); (Cost.decide_wire _ q11 :)
        have q13 := Cost.bind (@Cost.lam _ _ _ qi4 _ _ _ _ q4) (@Cost.lam _ _ _ qi3 _ _ _ _ q12)
        exact Cost.le q13 q0)); unfold width; (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 qi2 qi3 qi4 _
                                               let q2 := 1 + Nat.card ι
                                               let q3 := 64 * q2 * (Nat.card (Pin α) + Nat.card (Pin ι))
                                               let q4 := 0 + 0 + 2 * Nat.card (Pin ι)
                                               let q5 := tally fun (i : ι) => q4
                                               let q6 := tally fun (i : ι) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 1)
                                               let q7 := q6 + 4 * q2
                                               let q8 := tally fun (i : Pin α) => q7
                                               let q9 := q5 + q8
                                               let q11 := Oom.L (Nat.card ι)
                                               let q12 := Oom.dot (Int.ofNat 1) q11 Oom.dotZ
                                               let q13 := Oom.dot (Int.negSucc 0) Oom.dotU q12
                                               let q15 := Oom.dot (Int.negSucc 0) q11 Oom.dotZ
                                               have q18 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 7)
                                               have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.negSucc 5) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q24 := fun (q10 : Oom.Miss false q13 → False) (q14 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU q15) → False) => have q22 := (fun (q17 : Oom.Holds false q13) =>
                                                 have q21 := (Oom.fuse_pos _ _ _ _ _ _ q20 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q17 :); (q14 q21 :) :); (Oom.pivot _ _ (fun (q16 : Oom.Miss false q13) => q10 q16) q22 :)
                                               let q26 := Oom.L q2
                                               let q27 := Oom.dot (Int.ofNat 1) q26 Oom.dotZ
                                               let q28 := Oom.dot (Int.ofNat 0) Oom.dotU q27
                                               let q30 := Oom.dot (Int.negSucc 0) q26 Oom.dotZ
                                               let q31 := Oom.dot (Int.negSucc 5) Oom.dotU q30
                                               let q32 := Oom.dot (Int.negSucc 0) q26 q12
                                               let q33 := Oom.dot (Int.negSucc 3) Oom.dotU q32
                                               let q34 := Oom.dot (Int.negSucc 1) q26 q12
                                               let q35 := Oom.dot (Int.negSucc 9) Oom.dotU q34
                                               have q39 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 6)
                                               have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q43 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                               have q44 := Oom.fuse_left _ _ _ _ _ _ q43 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) rfl
                                               have q49 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                                               have q50 := Oom.fuse_left _ _ _ _ _ _ q49 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q26 (Int.negSucc 1) (Int.ofNat 1) rfl
                                               have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 9) rfl
                                               have q57 := fun (q25 : Oom.Miss false q28 → False) (q29 : Oom.Miss false q13 → Oom.Miss true q31 → Oom.Miss true q33 → Oom.Miss true q35 → False) (q36 : Oom.Miss false q13) =>
                                                 have q47 := (Oom.weaken true false (Int.negSucc 3) (Int.negSucc 0) q12 rfl q36 :); have q53 := (Oom.weaken true false (Int.negSucc 9) (Int.negSucc 0) q12 rfl q36 :); have q55 := (fun
                                                 (q38 : Oom.Holds false q28) => have q42 := (Oom.fuse_pos _ _ _ _ _ _ q41 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q38 :);
                                                 have q48 := (Oom.fuse_pos _ _ _ _ _ _ q46 rfl rfl rfl true _ q47 q38 :); have q54 := (Oom.fuse_pos _ _ _ _ _ _ q52 rfl rfl rfl true _ q53 q38 :); (q29 q36 q42 q48 q54 :) :);
                                                 (Oom.pivot _ _ (fun (q37 : Oom.Miss false q28) => q25 q37) q55 :)
                                               have q58 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                               have q59 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                               have q60 := Oom.fuse_left _ _ _ _ _ _ q59 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q63 := Oom.fuse_neg _ _ _ _ _ _ q62 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                                 (@Oom.fuse_cancel _ _ _ _ _ _ q43 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 rfl)))
                                               have q64 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q58 q63
                                               let q66 := Oom.L (Nat.card (Pin α))
                                               let q67 := Oom.dot (Int.ofNat 1) q66 Oom.dotZ
                                               let q68 := Oom.dot (Int.ofNat 0) Oom.dotU q67
                                               let q69 := Oom.dot (Int.negSucc 6) Oom.dotU q30
                                               let q70 := Oom.dot (Int.negSucc 4) Oom.dotU q32
                                               let q72 := Oom.dot (Int.negSucc 0) q66 Oom.dotZ
                                               let q73 := Oom.dot (Int.negSucc 0) Oom.dotU q72
                                               let q74 := Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.negSucc 0) q66 q30)
                                               let q75 := Oom.dot (Int.negSucc 0) q66 q32
                                               have q85 := Oom.fuse_cancel _ _ _ _ _ _ q43 q66 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q88 := Oom.fuse_left _ _ _ _ _ _ q43 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 q66 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
                                               have q92 := Oom.fuse_left _ _ _ _ _ _ q44 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 q66 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) rfl
                                               have q96 := Oom.fuse_left _ _ _ _ _ _ q44 q26 (Int.negSucc 1) (Int.negSucc 1) rfl
                                               have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 q66 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 9) rfl
                                               have q101 := fun (q65 : Oom.Miss false q68 → Oom.Miss false q13 → Oom.Miss false q69 → Oom.Miss true q70 → False)
                                                 (q71 : Oom.Miss false q69 → Oom.Miss false q73 → Oom.Miss true q74 → Oom.Miss true q33 → Oom.Miss true (Oom.dot (Int.negSucc 4) Oom.dotU q75) → Oom.Miss true (Oom.dot (Int.negSucc 9) Oom.dotU
                                                 (Oom.dot (Int.negSucc 0) q66 q34)) → False) (q76 : Oom.Miss false q13) (q77 : Oom.Miss true q31) (q78 : Oom.Miss true q33) (q79 : Oom.Miss true q35) => have q81 := (Oom.weaken false true
                                                 (Int.negSucc 6) (Int.negSucc 5) q30 rfl q77 :); have q82 := (Oom.weaken true true (Int.negSucc 4) (Int.negSucc 3) q32 rfl q78 :); have q83 := (fun (q80 : Oom.Miss false q68) =>
                                                 q65 q80 q76 q81 q82 :); have q100 := (fun (q84 : Oom.Holds false q68) => have q87 := (Oom.fuse_pos _ _ _ _ _ _ q86 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q84 :);
                                                 have q91 := (Oom.fuse_pos _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q77 q84 :);
                                                 have q95 := (Oom.fuse_pos _ _ _ _ _ _ q94 rfl rfl rfl true _ q82 q84 :); have q99 := (Oom.fuse_pos _ _ _ _ _ _ q98 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) true _ q79 q84 :); (q71 q81 q87 q91 q78 q95 q99 :) :); (Oom.pivot _ _ q83 q100 :)
                                               let q103 := Oom.L (Nat.card (Pin ι))
                                               let q104 := Oom.dot (Int.ofNat 1) q103 Oom.dotZ
                                               let q105 := Oom.dot (Int.ofNat 0) Oom.dotU q104
                                               let q107 := Oom.dot (Int.negSucc 0) q103 Oom.dotZ
                                               let q108 := Oom.dot (Int.negSucc 0) Oom.dotU q107
                                               have q116 := Oom.fuse_cancel _ _ _ _ _ _ q43 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q120 := fun (q102 : Oom.Miss false q105 → Oom.Miss false q68 → Oom.Miss false q13 → False)
                                                 (q106 : Oom.Miss false q69 → Oom.Miss false q108 → Oom.Miss false q68 → Oom.Miss true q70 → False) (q109 : Oom.Miss false q68) (q110 : Oom.Miss false q13) (q111 : Oom.Miss false q69)
                                                 (q112 : Oom.Miss true q70) => have q114 := (fun (q113 : Oom.Miss false q105) => q102 q113 q109 q110 :); have q119 := (fun (q115 : Oom.Holds false q105) =>
                                                 have q118 := (Oom.fuse_pos _ _ _ _ _ _ q117 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q115 :); (q106 q111 q118 q109 q112 :) :); (Oom.pivot _ _ q114 q119 :)
                                               let q123 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) q12)
                                               have q132 := fun (q121 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ)) → False)
                                                 (q122 : Oom.Miss false q105 → Oom.Miss false q68 → Oom.Miss false q123 → False) (q124 : Oom.Miss false q105) (q125 : Oom.Miss false q68) (q126 : Oom.Miss false q13) => have q128 := (fun
                                                 (q127 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) => q121 q127 :); have q131 := (fun (q129 : Oom.Holds false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) => q122 q124 q125 (@Oom.fuse_pos _ _ _ q123 _ q13 (@Oom.fuse_both _ _ _ _ _ q12
                                                 (@Oom.fuse_cancel _ _ _ q12 _ q12 q44 _ _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q126 q129) :); (Oom.pivot _ _ q128 q131 :)
                                               have q133 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                               have q134 := Oom.fuse_left _ _ _ _ _ _ q59 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q135 := Oom.fuse_cancel _ _ _ _ _ _ q134 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q137 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                               have q139 := Oom.fuse_pos _ _ _ _ _ _ q138 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                               have q140 := Oom.fuse_neg _ _ _ _ _ _ q136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q139
                                               have q141 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q142 := Oom.fuse_pos _ _ _ _ _ _ q141 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                               have q143 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q142
                                               have q144 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                 (And.right q133) q140 q143
                                               let q146 := Oom.L (2 * Nat.card (Pin ι))
                                               let q147 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q146 Oom.dotZ)
                                               let q149 := Oom.dot (Int.ofNat 1) q146 Oom.dotZ
                                               let q150 := Oom.dot (Int.ofNat 0) Oom.dotU q149
                                               have q157 := Oom.fuse_cancel _ _ _ _ _ _ q43 q146 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q161 := fun (q145 : Oom.Miss false q147 → Oom.Miss false q105 → False) (q148 : Oom.Miss false q150 → Oom.Miss false q68 → Oom.Miss false q123 → False) (q151 : Oom.Miss false q105)
                                                 (q152 : Oom.Miss false q68) (q153 : Oom.Miss false q123) => have q155 := (fun (q154 : Oom.Miss false q147) => q145 q154 q151 :); have q160 := (fun (q156 : Oom.Holds false q147) =>
                                                 have q159 := (Oom.fuse_pos _ _ _ _ _ _ q158 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q156 :);
                                                 (q148 q159 q152 q153 :) :); (Oom.pivot _ _ q155 q160 :)
                                               have q162 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * Nat.card (Pin ι)))
                                               let q164 := Oom.L q4
                                               let q165 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q164 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))
                                               have q173 := Oom.fuse_right _ _ _ _ _ _ q44 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q164 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q178 := fun (q163 : Oom.Miss false q165 → Oom.Miss false q150 → False) (q166 : Oom.Miss false q68 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.ofNat 1) q164 q12)) → False) (q167 : Oom.Miss false q150) (q168 : Oom.Miss false q68) (q169 : Oom.Miss false q123) => have q171 := (fun (q170 : Oom.Miss false q165) => q163 q170 q167 :);
                                                 have q177 := (fun (q172 : Oom.Holds false q165) => have q176 := (Oom.fuse_pos _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q169 q172 :);
                                                 (q166 q168 q176 :) :); (Oom.pivot _ _ q171 q177 :)
                                               have q179 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                                               let q181 := peak fun (i : ι) => q4
                                               let q182 := Oom.L q181
                                               let q183 := Oom.dot (Int.ofNat 1) q164 Oom.dotZ
                                               let q184 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q182 q183)
                                               let q186 := Oom.dot (Int.ofNat 1) q182 q12
                                               have q191 := Oom.fuse_right _ _ _ _ _ _ q44 q164 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 q182 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q197 := fun (q180 : Oom.Miss false q184 → False) (q185 : Oom.Miss false q68 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q186) → False) (q187 : Oom.Miss false q68)
                                                 (q188 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q164 q12))) => have q195 := (fun (q190 : Oom.Holds false q184) => have q194 := (Oom.fuse_pos _ _ _ _ _ _ q193
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q188 q190 :); (q185 q187 q194 :) :); (Oom.pivot _ _ (fun (q189 : Oom.Miss false q184) => q180 q189) q195 :)
                                               have q199 := Oom.Laws.L_leRow _ _ (peak_le (fun (q198 : ι) => Nat.le_refl q4))
                                               let q201 := Oom.L (Nat.card ι * q181)
                                               let q202 := Oom.dot (Int.ofNat 1) q201 Oom.dotZ
                                               let q203 := Oom.dot (Int.ofNat 0) Oom.dotU q202
                                               let q205 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q201 Oom.dotZ)
                                               have q211 := Oom.fuse_left _ _ _ _ _ _ q44 q182 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 q201 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q215 := Oom.fuse_cancel _ _ _ _ _ _ q43 q201 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q219 := fun (q200 : Oom.Miss false q68 → Oom.Miss false q203 → False) (q204 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q201 q186)) → Oom.Miss false q205 → False) (q206 : Oom.Miss false q68) (q207 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q186)) => have q209 := (fun
                                                 (q208 : Oom.Miss false q203) => q200 q206 q208 :); have q218 := (fun (q210 : Oom.Holds false q203) => have q214 := (Oom.fuse_pos _ _ _ _ _ _ q213 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) false _ q207 q210 :); have q217 := (Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                                                 (Int.negSucc 0) rfl) q210 :); (q204 q214 q217 :) :); (Oom.pivot _ _ q209 q218 :)
                                               let q221 := @Oom.L (@Finset.sum ι ℕ _ (@Finset.univ ι (Fintype.ofFinite ι)) (fun i => q4))
                                               let q222 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q221 q202)
                                               let q224 := Oom.dot (Int.ofNat 1) q221 Oom.dotZ
                                               have q229 := Oom.fuse_right _ _ _ _ _ _ q43 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q221 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q235 := fun (q220 : Oom.Miss false q222 → False) (q223 : Oom.Miss false q68 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q224) → False) (q225 : Oom.Miss false q68)
                                                 (q226 : Oom.Miss false q203) => have q233 := (fun (q228 : Oom.Holds false q222) => have q232 := (Oom.fuse_pos _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) false _ q226 q228 :); (q223 q225 q232 :) :); (Oom.pivot _ _ (fun (q227 : Oom.Miss false q222) => q220 q227) q233 :)
                                               let q237 := Oom.L q5
                                               let q238 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q237 q224)
                                               let q240 := Oom.dot (Int.ofNat 1) q237 Oom.dotZ
                                               let q241 := Oom.dot (Int.ofNat 0) Oom.dotU q240
                                               have q246 := Oom.fuse_right _ _ _ _ _ _ q43 q221 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 q237 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q252 := fun (q236 : Oom.Miss false q238 → False) (q239 : Oom.Miss false q68 → Oom.Miss false q241 → False) (q242 : Oom.Miss false q68) (q243 : Oom.Miss false (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU q224)) => have q250 := (fun (q245 : Oom.Holds false q238) => have q249 := (Oom.fuse_pos _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) false _ q243 q245 :); (q239 q242 q249 :) :); (Oom.pivot _ _ (fun (q244 : Oom.Miss false q238) => q236 q244) q250 :)
                                               let q254 := peak fun (i : Pin α) => q7
                                               let q255 := Oom.L (Nat.card (Pin α) * q254)
                                               let q256 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q255 Oom.dotZ)
                                               let q258 := Oom.dot (Int.ofNat 1) q255 Oom.dotZ
                                               let q259 := Oom.dot (Int.ofNat 0) Oom.dotU q258
                                               have q265 := Oom.fuse_cancel _ _ _ _ _ _ q43 q255 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q269 := fun (q253 : Oom.Miss false q256 → Oom.Miss false q68 → False) (q257 : Oom.Miss false q259 → Oom.Miss false q241 → False) (q260 : Oom.Miss false q68) (q261 : Oom.Miss false q241) =>
                                                 have q263 := (fun (q262 : Oom.Miss false q256) => q253 q262 q260 :); have q268 := (fun (q264 : Oom.Holds false q256) => have q267 := (Oom.fuse_pos _ _ _ _ _ _ q266 (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q264 :); (q257 q267 q261 :) :); (Oom.pivot _ _ q263 q268 :)
                                               have q270 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Pin α) * q254))
                                               let q272 := Oom.L q8
                                               let q273 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q272 q258)
                                               let q275 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q272 Oom.dotZ)
                                               have q280 := Oom.fuse_right _ _ _ _ _ _ q43 q255 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 q272 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q286 := fun (q271 : Oom.Miss false q273 → False) (q274 : Oom.Miss false q275 → Oom.Miss false q241 → False) (q276 : Oom.Miss false q259) (q277 : Oom.Miss false q241) => have q284 := (fun
                                                 (q279 : Oom.Holds false q273) => have q283 := (Oom.fuse_pos _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q276 q279 :); (q274 q283 q277 :) :);
                                                 (Oom.pivot _ _ (fun (q278 : Oom.Miss false q273) => q271 q278) q284 :)
                                               have q287 := Oom.fuse_right _ _ _ _ _ _ q59 q255 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q288 := Oom.fuse_left _ _ _ _ _ _ q287 (@Oom.L (@Finset.sum (Pin α) ℕ _ (@Finset.univ (Pin α) (Fintype.ofFinite (Pin α))) (fun i => q7))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 q272 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q291 := Oom.fuse_cancel _ _ _ _ _ _ q43 q255 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 (@Oom.L (@Finset.sum (Pin α) ℕ _ (@Finset.univ (Pin α) (Fintype.ofFinite (Pin α))) (fun i => q7))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q294 := @Oom.sum_bound (Pin α) (Fintype.ofFinite (Pin α)) (fun i => q7)
                                               have q295 := Oom.FM.Forward.toHolds _ (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Pin α) ℕ _ (@Finset.univ (Pin α) (Fintype.ofFinite (Pin α))) (fun i =>
                                                 q7))) q258)) (Oom.Laws.L_leRow _ _ q294)
                                               have q296 := Oom.fuse_pos _ _ _ _ _ _ q293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q295
                                               have q297 := Oom.fuse_neg _ _ _ _ _ _ q290 rfl rfl rfl false false q296
                                               have q298 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) q272 (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Pin α) ℕ _ (@Finset.univ (Pin α)
                                                 (Fintype.ofFinite (Pin α))) (fun i => q7))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q8 _ (@Oom.eq_le q8 _ rfl)) q297
                                               let q300 := Oom.L q9
                                               let q301 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q300 q240)
                                               have q308 := Oom.fuse_right _ _ _ _ _ _ q43 q237 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q309 := Oom.fuse_cancel _ _ _ _ _ _ q308 q300 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q310 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q313 := fun (q299 : Oom.Miss false q301 → Oom.Miss false q275 → False) (q302 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q300 Oom.dotZ)) → False)
                                                 (q303 : Oom.Miss false q275) (q304 : Oom.Miss false q241) => have q306 := (fun (q305 : Oom.Miss false q301) => q299 q305 q303 :); have q312 := (fun (q307 : Oom.Holds false q301) =>
                                                 have q311 := (Oom.fuse_pos _ _ _ _ _ _ q310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q304 q307 :); (q302 q311 :) :); (Oom.pivot _ _ q306 q312 :)
                                               have q314 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
                                               have q318 := @Oom.sum_bound ι (Fintype.ofFinite ι) (fun i => q4)
                                               have q323 := fun (q320 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q201 q186))) (q321 : Oom.Miss false q205) => And.left (@Oom.Laws.L_mulRow_up _ q181 _ rfl)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q201 _ q186 _ (@Oom.Order.step _ _ q11 q182 _ q12 rfl) rfl) q320) q321
                                               let q327 := Oom.L (64 * q2)
                                               let q328 := Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) q327 q30)
                                               let q330 := Oom.dot (Int.negSucc 0) q327 Oom.dotZ
                                               let q331 := Oom.dot (Int.negSucc 0) Oom.dotU q330
                                               let q332 := Oom.dot (Int.negSucc 0) q327 q12
                                               have q339 := Oom.fuse_right _ _ _ _ _ _ q43 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q327 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.negSucc 0) (Int.negSucc 5) (Int.negSucc 6) rfl
                                               have q343 := Oom.fuse_right _ _ _ _ _ _ q44 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q344 := Oom.fuse_cancel _ _ _ _ _ _ q343 q327 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q345 := Oom.fuse_both _ _ _ _ _ _ q344 Oom.dotU (Int.ofNat 1) (Int.negSucc 5) (Int.negSucc 4) rfl
                                               have q349 := fun (q326 : Oom.Miss false q328 → False) (q329 : Oom.Miss false q331 → Oom.Miss false q108 → Oom.Miss false q68 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q332) → False)
                                                 (q333 : Oom.Miss false q69) (q334 : Oom.Miss false q108) (q335 : Oom.Miss false q68) (q336 : Oom.Miss true q70) => have q347 := (fun (q338 : Oom.Holds false q328) =>
                                                 have q342 := (Oom.fuse_pos _ _ _ _ _ _ q341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q333 q338 :); have q346 := (Oom.fuse_pos _ _ _ _ _ _ q345
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q336 q338 :); (q329 q342 q334 q335 q346 :) :); (Oom.pivot _ _ (fun (q337 : Oom.Miss false q328) => q326 q337) q347 :)
                                               have q350 := Oom.fuse_cancel _ _ _ _ _ _ q59 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q351 := Oom.fuse_left _ _ _ _ _ _ q350 (Oom.L 64) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 q327 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 0) (Int.negSucc 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
                                               have q354 := Oom.fuse_neg _ _ _ _ _ _ q353 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q43 _ _ _ (@Eq.refl ℤ
                                                 (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _
                                                 (@Oom.Laws.L_num_lo _ 64 rfl 6 (@Eq.refl Bool true))))
                                               have q355 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L 64) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.negSucc 0) (Int.negSucc 5) (Int.negSucc 0) rfl
                                               have q357 := Oom.fuse_pos _ _ _ _ _ _ q356 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 64 rfl 6 (@Eq.refl Bool true)))
                                               have q358 := Oom.FM.Forward.constImp (Oom.Miss false q328) _ q357
                                               have q359 := Oom.fuse_cancel _ _ _ _ _ _ q43 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q361 := Oom.fuse_pos _ _ _ _ _ _ q360 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q64)
                                               have q362 := Oom.FM.Forward.constImp (Oom.Miss false q328) _ q361
                                               have q363 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q327 (Oom.dot (Int.negSucc 0) (Oom.L 64) q30)))) (Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 64) Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q30)) _ (@Oom.Laws.L_mulRow_lo _ q2 _ rfl) q354 q358 q362
                                               let q365 := Oom.L (Nat.card (Pin α) + Nat.card (Pin ι))
                                               let q366 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q365 q107)
                                               let q368 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q365 Oom.dotZ)
                                               let q369 := Oom.dot (Int.ofNat 1) q103 q12
                                               let q370 := Oom.dot (Int.negSucc 0) q365 (Oom.dot (Int.negSucc 0) q327 q369)
                                               have q377 := Oom.fuse_right _ _ _ _ _ _ q43 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q378 := Oom.fuse_cancel _ _ _ _ _ _ q377 q365 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q381 := Oom.fuse_cancel _ _ _ _ _ _ q44 q103 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q382 := Oom.fuse_left _ _ _ _ _ _ q381 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q383 := Oom.fuse_cancel _ _ _ _ _ _ q382 q365 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q384 := Oom.fuse_both _ _ _ _ _ _ q383 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q388 := fun (q364 : Oom.Miss false q366 → False) (q367 : Oom.Miss false q331 → Oom.Miss false q368 → Oom.Miss false q68 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q370) → False)
                                                 (q371 : Oom.Miss false q331) (q372 : Oom.Miss false q108) (q373 : Oom.Miss false q68) (q374 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q332)) => have q386 := (fun
                                                 (q376 : Oom.Holds false q366) => have q380 := (Oom.fuse_pos _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q372 q376 :);
                                                 have q385 := (Oom.fuse_pos _ _ _ _ _ _ q384 rfl rfl rfl true _ q374 q376 :); (q367 q371 q380 q373 q385 :) :); (Oom.pivot _ _ (fun (q375 : Oom.Miss false q366) => q364 q375) q386 :)
                                               have q389 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (Nat.card (Pin α) + Nat.card (Pin ι)))
                                               let q391 := Oom.L q3
                                               let q392 := Oom.dot (Int.negSucc 0) q365 q330
                                               let q393 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q391 q392)
                                               let q395 := Oom.dot (Int.negSucc 0) q391 q369
                                               have q403 := Oom.fuse_left _ _ _ _ _ _ q44 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q404 := Oom.fuse_right _ _ _ _ _ _ q403 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q405 := Oom.fuse_right _ _ _ _ _ _ q404 q365 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q406 := Oom.fuse_cancel _ _ _ _ _ _ q405 q391 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                               have q410 := fun (q390 : Oom.Miss false q393 → Oom.Miss false q331 → Oom.Miss false q368 → False) (q394 : Oom.Miss false q68 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q395) → False)
                                                 (q396 : Oom.Miss false q331) (q397 : Oom.Miss false q368) (q398 : Oom.Miss false q68) (q399 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q370)) => have q401 := (fun
                                                 (q400 : Oom.Miss false q393) => q390 q400 q396 q397 :); have q409 := (fun (q402 : Oom.Holds false q393) => have q408 := (Oom.fuse_pos _ _ _ _ _ _ q407 rfl rfl rfl true _ q399 q402 :);
                                                 (q394 q398 q408 :) :); (Oom.pivot _ _ q401 q409 :)
                                               have q415 := fun (q411 : Oom.Miss false q393) (q412 : Oom.Miss false q331) (q413 : Oom.Miss false q368) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q391 _ q392 _ (@Oom.Order.step _ _ q327 q365 _ q330 rfl) rfl) q411) q412 q413
                                               let q417 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q237 q369)
                                               let q419 := Oom.dot (Int.negSucc 0) q391 Oom.dotZ
                                               let q420 := Oom.dot (Int.ofNat 1) q237 q419
                                               let q421 := Oom.dot (Int.ofNat 0) Oom.dotU q420
                                               have q426 := Oom.fuse_right _ _ _ _ _ _ q43 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q427 := Oom.fuse_right _ _ _ _ _ _ q426 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q428 := Oom.fuse_left _ _ _ _ _ _ q427 q391 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q429 := Oom.fuse_cancel _ _ _ _ _ _ q428 q237 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q434 := fun (q416 : Oom.Miss false q417 → False) (q418 : Oom.Miss false q68 → Oom.Miss true q421 → False) (q422 : Oom.Miss false q68) (q423 : Oom.Miss true (Oom.dot
                                                 (Int.ofNat 1) Oom.dotU q395)) => have q432 := (fun (q425 : Oom.Holds false q417) => have q431 := (Oom.fuse_pos _ _ _ _ _ _ q430 rfl rfl rfl true _ q423 q425 :); (q418 q422 q431 :) :);
                                                 (Oom.pivot _ _ (fun (q424 : Oom.Miss false q417) => q416 q424) q432 :)
                                               have q435 := Oom.fuse_right _ _ _ _ _ _ q59 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q436 := Oom.fuse_right _ _ _ _ _ _ q435 q103 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q437 := Oom.fuse_left _ _ _ _ _ _ q436 q221 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 q237 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q440 := Oom.fuse_cancel _ _ _ _ _ _ q43 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q441 := Oom.fuse_cancel _ _ _ _ _ _ q440 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q442 := Oom.fuse_cancel _ _ _ _ _ _ q441 q221 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q444 := Oom.fuse_cancel _ _ _ _ _ _ q59 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q445 := Oom.fuse_right _ _ _ _ _ _ q444 q103 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q446 := Oom.fuse_left _ _ _ _ _ _ q445 q182 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q447 := Oom.fuse_cancel _ _ _ _ _ _ q446 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q449 := Oom.fuse_right _ _ _ _ _ _ q59 q103 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q450 := Oom.fuse_left _ _ _ _ _ _ q449 q164 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q451 := Oom.fuse_cancel _ _ _ _ _ _ q450 q182 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q452 := Oom.fuse_both _ _ _ _ _ _ q451 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q453 := Oom.fuse_cancel _ _ _ _ _ _ q59 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q454 := Oom.fuse_left _ _ _ _ _ _ q453 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q455 := Oom.fuse_cancel _ _ _ _ _ _ q454 q146 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q456 := Oom.fuse_both _ _ _ _ _ _ q455 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q457 := Oom.fuse_neg _ _ _ _ _ _ q456 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q43 _ _ _ (@Eq.refl ℤ
                                                 (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1
                                                 (@Eq.refl Bool true))))
                                               have q458 := Oom.fuse_cancel _ _ _ _ _ _ q449 q146 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                                               have q460 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q461 := Oom.fuse_pos _ _ _ _ _ _ q460 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                                               have q462 := Oom.fuse_neg _ _ _ _ _ _ q459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q461
                                               have q463 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q146 (Oom.dot (Int.ofNat 1) (Oom.L 2) q104)))) (Oom.Miss false q147) _
                                                 (And.left q162) q457 q462
                                               have q464 := Oom.fuse_cancel _ _ _ _ _ _ q116 q146 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q465 := Oom.fuse_both _ _ _ _ _ _ q464 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q466 := Oom.fuse_pos _ _ _ _ _ _ q465 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q463)
                                               have q467 := Oom.fuse_left _ _ _ _ _ _ q449 q146 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q468 := Oom.fuse_cancel _ _ _ _ _ _ q467 q164 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q470 := Oom.fuse_neg _ _ _ _ _ _ q469 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q466
                                               have q471 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q472 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q473 := Oom.fuse_pos _ _ _ _ _ _ q472 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q144)
                                               have q474 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q164 q104))) _ q473
                                               have q475 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q164 q149))) _ _ (And.right q179) q470 q474
                                               have q476 := Oom.fuse_cancel _ _ _ _ _ _ q116 q164 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q478 := Oom.fuse_pos _ _ _ _ _ _ q477 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q475)
                                               have q479 := Oom.fuse_neg _ _ _ _ _ _ q452 rfl rfl rfl false false q478
                                               have q480 := Oom.FM.Forward.lift1 (Oom.Miss false q184) _ q199 q479
                                               have q481 := Oom.fuse_cancel _ _ _ _ _ _ q116 q182 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q483 := Oom.fuse_pos _ _ _ _ _ _ q482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q480)
                                               have q484 := Oom.fuse_neg _ _ _ _ _ _ q448 rfl rfl rfl false false q483
                                               have q485 := Oom.fuse_left _ _ _ _ _ _ q43 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q488 := Oom.fuse_both _ _ _ _ _ _ q440 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q489 := Oom.fuse_pos _ _ _ _ _ _ q488 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                                               have q490 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (Nat.card (Pin ι)))
                                               have q491 := Oom.fuse_pos _ _ _ _ _ _ q487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q489 q490
                                               have q492 := Oom.fuse_cancel _ _ _ _ _ _ q436 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                               have q494 := Oom.fuse_neg _ _ _ _ _ _ q493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q491
                                               have q495 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q323 q484 q494)
                                               have q496 := Oom.fuse_cancel _ _ _ _ _ _ q441 q201 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q497 := Oom.fuse_both _ _ _ _ _ _ q496 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q498 := Oom.fuse_pos _ _ _ _ _ _ q497 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q495
                                               have q499 := Oom.fuse_left _ _ _ _ _ _ q436 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q500 := Oom.fuse_cancel _ _ _ _ _ _ q499 q221 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q502 := Oom.fuse_neg _ _ _ _ _ _ q501 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q498
                                               have q503 := Oom.FM.Forward.lift1 (Oom.Miss false q222) _ (Oom.Laws.L_leRow _ _ q318) q502
                                               have q504 := Oom.fuse_pos _ _ _ _ _ _ q443 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q503)
                                               have q505 := Oom.fuse_neg _ _ _ _ _ _ q439 rfl rfl rfl false false q504
                                               have q506 := Oom.FM.Forward.lift1 (Oom.Miss false q238) _ (@Oom.Laws.L_leRow q5 _ (@Oom.eq_le q5 _ rfl)) q505
                                               have q516 := fun (q507 : Oom.Miss false q256 → Oom.Miss false q68 → False) (q508 : Oom.Miss false q259 → Oom.Miss true q421 → False) (q509 : Oom.Miss false q68) (q510 : Oom.Miss true q421) =>
                                                 have q512 := (fun (q511 : Oom.Miss false q256) => q507 q511 q509 :); have q515 := (fun (q513 : Oom.Holds false q256) => have q514 := (Oom.fuse_pos _ _ _ _ _ _ q266 rfl rfl rfl false _
                                                 (Oom.miss_neg false (Int.negSucc 0) rfl) q513 :); (q508 q514 q510 :) :); (Oom.pivot _ _ q512 q515 :)
                                               have q526 := fun (q517 : Oom.Miss false q273 → False) (q518 : Oom.Miss false q275 → Oom.Miss true q421 → False) (q519 : Oom.Miss false q259) (q520 : Oom.Miss true q421) => have q524 := (fun
                                                 (q522 : Oom.Holds false q273) => have q523 := (Oom.fuse_pos _ _ _ _ _ _ q282 rfl rfl rfl false _ q519 q522 :); (q518 q523 q520 :) :);
                                                 (Oom.pivot _ _ (fun (q521 : Oom.Miss false q273) => q517 q521) q524 :)
                                               let q529 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q300 q419)
                                               have q535 := Oom.fuse_left _ _ _ _ _ _ q43 q391 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q536 := Oom.fuse_right _ _ _ _ _ _ q535 q237 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q537 := Oom.fuse_cancel _ _ _ _ _ _ q536 q300 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q538 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q541 := fun (q527 : Oom.Miss false q301 → Oom.Miss false q275 → False) (q528 : Oom.Miss true q529 → False) (q530 : Oom.Miss false q275) (q531 : Oom.Miss true q421) => have q533 := (fun
                                                 (q532 : Oom.Miss false q301) => q527 q532 q530 :); have q540 := (fun (q534 : Oom.Holds false q301) => have q539 := (Oom.fuse_pos _ _ _ _ _ _ q538 rfl rfl rfl true _ q531 q534 :);
                                                 (q528 q539 :) :); (Oom.pivot _ _ q533 q540 :)
                                               let q551 := Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) q103 q75)
                                               have q562 := Oom.fuse_right _ _ _ _ _ _ q426 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q563 := Oom.fuse_right _ _ _ _ _ _ q562 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q564 := Oom.fuse_cancel _ _ _ _ _ _ q563 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 4) rfl
                                               have q567 := Oom.fuse_both _ _ _ _ _ _ q426 q26 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
                                               have q568 := Oom.fuse_right _ _ _ _ _ _ q567 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.negSucc 5) (Int.negSucc 3) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                               have q572 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                               have q573 := Oom.fuse_both _ _ _ _ _ _ q572 q11 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q574 := Oom.fuse_both _ _ _ _ _ _ q573 q26 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q575 := Oom.fuse_cancel _ _ _ _ _ _ q574 q66 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q576 := Oom.fuse_cancel _ _ _ _ _ _ q575 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q577 := Oom.fuse_both _ _ _ _ _ _ q576 Oom.dotU (Int.negSucc 3) (Int.negSucc 3) (Int.negSucc 3) rfl
                                               have q580 := Oom.fuse_cancel _ _ _ _ _ _ q562 q66 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q581 := Oom.fuse_cancel _ _ _ _ _ _ q580 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q582 := Oom.fuse_both _ _ _ _ _ _ q581 Oom.dotU (Int.negSucc 1) (Int.negSucc 3) (Int.negSucc 5) rfl
                                               have q585 := fun (q550 : Oom.Miss false q69 → Oom.Miss false q73 → Oom.Miss true q551 → Oom.Miss true q74 → Oom.Miss true q33 → False)
                                                 (q552 : Oom.Miss false q69 → Oom.Miss false q108 → Oom.Miss true q33 → Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.negSucc 0) q103 q30)) → Oom.Miss true (Oom.dot
                                                 (Int.negSucc 3) Oom.dotU (Oom.dot (Int.negSucc 0) q103 (Oom.dot (Int.ofNat 1) q66 q32))) → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) q103 q67)) → False)
                                                 (q553 : Oom.Miss false q69) (q554 : Oom.Miss false q73) (q555 : Oom.Miss true q74) (q556 : Oom.Miss true q33) (q557 : Oom.Miss true (Oom.dot (Int.negSucc 4) Oom.dotU q75))
                                                 (q558 : Oom.Miss true (Oom.dot (Int.negSucc 9) Oom.dotU (Oom.dot (Int.negSucc 0) q66 q34))) => have q560 := (fun (q559 : Oom.Miss true q551) => q550 q553 q554 q559 q555 q556 :);
                                                 have q579 := (Oom.weaken true true (Int.negSucc 5) (Int.negSucc 3) q32 rfl q556 :); have q584 := (fun (q561 : Oom.Holds true q551) =>
                                                 have q566 := (Oom.fuse_pos _ _ _ _ _ _ q565 rfl rfl rfl false _ q557 q561 :); have q571 := (Oom.fuse_pos _ _ _ _ _ _ q570 rfl rfl rfl true _ q558 q561 :);
                                                 have q578 := (Oom.fuse_pos _ _ _ _ _ _ q577 rfl rfl rfl true _ q556 q561 :); have q583 := (Oom.fuse_pos _ _ _ _ _ _ q582 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) true _ q579 q561 :); (q552 q553 q566 q556 q571 q578 q583 :) :); (Oom.pivot _ _ q560 q584 :)
                                               let q588 := Oom.dot (Int.ofNat 2) Oom.dotU q332
                                               have q597 := Oom.fuse_left _ _ _ _ _ _ q343 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q598 := Oom.fuse_left _ _ _ _ _ _ q597 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q599 := Oom.fuse_cancel _ _ _ _ _ _ q598 q327 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q600 := Oom.fuse_both _ _ _ _ _ _ q599 Oom.dotU (Int.ofNat 2) (Int.negSucc 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                               have q602 := Oom.fuse_left _ _ _ _ _ _ q339 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q603 := Oom.fuse_cancel _ _ _ _ _ _ q602 q327 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q604 := Oom.fuse_both _ _ _ _ _ _ q603 Oom.dotU (Int.ofNat 0) (Int.negSucc 5) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                               have q606 := Oom.fuse_both _ _ _ _ _ _ q344 Oom.dotU (Int.ofNat 2) (Int.negSucc 5) (Int.negSucc 3) rfl
                                               have q608 := Oom.fuse_cancel _ _ _ _ _ _ q572 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q609 := Oom.fuse_cancel _ _ _ _ _ _ q608 q327 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.ofNat 4) (Int.negSucc 5) (Int.negSucc 0) rfl
                                               have q614 := fun (q586 : Oom.Miss false q328 → False) (q587 : Oom.Miss false q331 → Oom.Miss false q73 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q327 (Oom.dot
                                                 (Int.ofNat 1) q103 (Oom.dot (Int.negSucc 0) q66 q12)))) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q327 q72)) → Oom.Miss true q588 → Oom.Miss true (Oom.dot
                                                 (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q327 q27)) → False) (q589 : Oom.Miss false q69) (q590 : Oom.Miss false q73) (q591 : Oom.Miss true q551) (q592 : Oom.Miss true q74)
                                                 (q593 : Oom.Miss true q33) => have q612 := (fun (q595 : Oom.Holds false q328) => have q596 := (Oom.fuse_pos _ _ _ _ _ _ q341 rfl rfl rfl false _ q589 q595 :);
                                                 have q601 := (Oom.fuse_pos _ _ _ _ _ _ q600 rfl rfl rfl true _ q591 q595 :); have q605 := (Oom.fuse_pos _ _ _ _ _ _ q604 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) true _ q592 q595 :); have q607 := (Oom.fuse_pos _ _ _ _ _ _ q606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q593 q595 :);
                                                 have q611 := (Oom.fuse_pos _ _ _ _ _ _ q610 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q595 :);
                                                 (q587 q596 q590 q601 q605 q607 q611 :) :); (Oom.pivot _ _ (fun (q594 : Oom.Miss false q328) => q586 q594) q612 :)
                                               let q616 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q365 q72)
                                               let q618 := Oom.dot (Int.ofNat 1) q66 q12
                                               let q619 := Oom.dot (Int.ofNat 1) q66 q27
                                               have q628 := Oom.fuse_right _ _ _ _ _ _ q43 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q629 := Oom.fuse_cancel _ _ _ _ _ _ q628 q365 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q630 := Oom.fuse_both _ _ _ _ _ _ q629 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q632 := Oom.fuse_right _ _ _ _ _ _ q44 q66 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q633 := Oom.fuse_left _ _ _ _ _ _ q632 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q634 := Oom.fuse_left _ _ _ _ _ _ q633 q327 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q635 := Oom.fuse_cancel _ _ _ _ _ _ q634 q365 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q636 := Oom.fuse_both _ _ _ _ _ _ q635 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                               have q638 := Oom.fuse_left _ _ _ _ _ _ q628 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q639 := Oom.fuse_cancel _ _ _ _ _ _ q638 q365 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q640 := Oom.fuse_both _ _ _ _ _ _ q639 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q642 := Oom.fuse_cancel _ _ _ _ _ _ q44 q66 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q643 := Oom.fuse_left _ _ _ _ _ _ q642 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q644 := Oom.fuse_cancel _ _ _ _ _ _ q643 q365 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q645 := Oom.fuse_both _ _ _ _ _ _ q644 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                               have q647 := Oom.fuse_left _ _ _ _ _ _ q43 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q648 := Oom.fuse_cancel _ _ _ _ _ _ q647 q66 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q649 := Oom.fuse_left _ _ _ _ _ _ q648 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q650 := Oom.fuse_cancel _ _ _ _ _ _ q649 q365 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q651 := Oom.fuse_both _ _ _ _ _ _ q650 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
                                               have q655 := fun (q615 : Oom.Miss false q616 → False) (q617 : Oom.Miss false q331 → Oom.Miss false q368 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q370) → Oom.Miss true (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU q392) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q365 (Oom.dot (Int.negSucc 0) q327 q618))) → Oom.Miss true (Oom.dot
                                                 (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q365 (Oom.dot (Int.negSucc 0) q327 q619))) → False) (q620 : Oom.Miss false q331) (q621 : Oom.Miss false q73) (q622 : Oom.Miss true (Oom.dot
                                                 (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q327 (Oom.dot (Int.ofNat 1) q103 (Oom.dot (Int.negSucc 0) q66 q12))))) (q623 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q327 q72))) (q624 : Oom.Miss true q588) (q625 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q327 q27))) => have q653 := (fun
                                                 (q627 : Oom.Holds false q616) => have q631 := (Oom.fuse_pos _ _ _ _ _ _ q630 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q621 q627 :);
                                                 have q637 := (Oom.fuse_pos _ _ _ _ _ _ q636 rfl rfl rfl true _ q622 q627 :); have q641 := (Oom.fuse_pos _ _ _ _ _ _ q640 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) true _ q623 q627 :); have q646 := (Oom.fuse_pos _ _ _ _ _ _ q645 rfl rfl rfl true _ q624 q627 :);
                                                 have q652 := (Oom.fuse_pos _ _ _ _ _ _ q651 rfl rfl rfl true _ q625 q627 :); (q617 q620 q631 q637 q641 q646 q652 :) :); (Oom.pivot _ _ (fun (q626 : Oom.Miss false q616) => q615 q626) q653 :)
                                               let q658 := Oom.dot (Int.ofNat 0) Oom.dotU q419
                                               let q659 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q391 q618)
                                               let q660 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q391 q619)
                                               have q670 := Oom.fuse_right _ _ _ _ _ _ q43 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q671 := Oom.fuse_right _ _ _ _ _ _ q670 q365 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q672 := Oom.fuse_cancel _ _ _ _ _ _ q671 q391 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q673 := Oom.fuse_both _ _ _ _ _ _ q672 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q675 := Oom.fuse_left _ _ _ _ _ _ q44 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q676 := Oom.fuse_right _ _ _ _ _ _ q675 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q677 := Oom.fuse_right _ _ _ _ _ _ q676 q365 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q678 := Oom.fuse_cancel _ _ _ _ _ _ q677 q391 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q679 := Oom.fuse_both _ _ _ _ _ _ q678 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                               have q681 := Oom.fuse_left _ _ _ _ _ _ q647 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q682 := Oom.fuse_right _ _ _ _ _ _ q681 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q683 := Oom.fuse_right _ _ _ _ _ _ q682 q365 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q684 := Oom.fuse_cancel _ _ _ _ _ _ q683 q391 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
                                               have q689 := fun (q656 : Oom.Miss false q393 → Oom.Miss false q331 → Oom.Miss false q368 → False) (q657 : Oom.Miss true (Oom.dot
                                                 (Int.ofNat 2) Oom.dotU q395) → Oom.Miss true q658 → Oom.Miss true q659 → Oom.Miss true q660 → False) (q661 : Oom.Miss false q331) (q662 : Oom.Miss false q368) (q663 : Oom.Miss true (Oom.dot
                                                 (Int.ofNat 2) Oom.dotU q370)) (q664 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q392)) (q665 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q365 (Oom.dot
                                                 (Int.negSucc 0) q327 q618)))) (q666 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q365 (Oom.dot (Int.negSucc 0) q327 q619)))) => have q668 := (fun
                                                 (q667 : Oom.Miss false q393) => q656 q667 q661 q662 :); have q688 := (fun (q669 : Oom.Holds false q393) => have q674 := (Oom.fuse_pos _ _ _ _ _ _ q673 rfl rfl rfl true _ q664 q669 :);
                                                 have q680 := (Oom.fuse_pos _ _ _ _ _ _ q679 rfl rfl rfl true _ q665 q669 :); have q686 := (Oom.fuse_pos _ _ _ _ _ _ q685 rfl rfl rfl true _ q666 q669 :); (q657 (@Oom.fuse_pos _ _ _ _ q393 _
                                                 (@Oom.fuse_both _ _ _ q395 _ q370 q406 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q663 q669) q674 q680 q686 :) :);
                                                 (Oom.pivot _ _ q668 q688 :)
                                               let q692 := Oom.dot (Int.ofNat 1) Oom.dotU q420
                                               have q699 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
                                               have q703 := fun (q690 : Oom.Miss false q417 → False) (q691 : Oom.Miss true q692 → Oom.Miss true q658 → Oom.Miss true q659 → Oom.Miss true q660 → False) (q693 : Oom.Miss true (Oom.dot
                                                 (Int.ofNat 2) Oom.dotU q395)) (q694 : Oom.Miss true q658) (q695 : Oom.Miss true q659) (q696 : Oom.Miss true q660) => have q701 := (fun (q698 : Oom.Holds false q417) =>
                                                 have q700 := (Oom.fuse_pos _ _ _ _ _ _ q699 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q693 q698 :); (q691 q700 q694 q695 q696 :) :);
                                                 (Oom.pivot _ _ (fun (q697 : Oom.Miss false q417) => q690 q697) q701 :)
                                               let q705 := Oom.L q6
                                               let q706 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q705 q12)
                                               let q708 := Oom.dot (Int.negSucc 0) q391 q67
                                               let q709 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q705 q708)
                                               have q716 := Oom.fuse_left _ _ _ _ _ _ q426 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q717 := Oom.fuse_left _ _ _ _ _ _ q716 q391 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q718 := Oom.fuse_cancel _ _ _ _ _ _ q717 q705 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q719 := Oom.fuse_both _ _ _ _ _ _ q718 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                               have q723 := fun (q704 : Oom.Miss false q706 → False) (q707 : Oom.Miss true q692 → Oom.Miss true q658 → Oom.Miss true q709 → Oom.Miss true q660 → False) (q710 : Oom.Miss true q692)
                                                 (q711 : Oom.Miss true q658) (q712 : Oom.Miss true q659) (q713 : Oom.Miss true q660) => have q721 := (fun (q715 : Oom.Holds false q706) =>
                                                 have q720 := (Oom.fuse_pos _ _ _ _ _ _ q719 rfl rfl rfl true _ q712 q715 :); (q707 q710 q711 q720 q713 :) :); (Oom.pivot _ _ (fun (q714 : Oom.Miss false q706) => q704 q714) q721 :)
                                               let q725 := peak fun (i : ι) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 1)
                                               let q726 := Oom.L (Nat.card ι * q725)
                                               let q727 := Oom.L q725
                                               have q730 := fun (q724 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q726 (Oom.dot (Int.ofNat 1) q727 q12)))) (q728 : Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q726 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q725 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q726 _ _ _
                                                 (@Oom.Order.step _ _ q11 q727 _ q12 rfl) rfl) q724) q728
                                               have q732 := peak_le (fun (q731 : ι) => Nat.le_refl (0 + (0 + 0) + 1))
                                               have q733 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + (0 + 0) + 1))
                                               have q734 := Oom.fuse_left _ _ _ _ _ _ q59 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q735 := Oom.fuse_cancel _ _ _ _ _ _ q734 (Oom.L (0 + (0 + 0) + 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q736 := Oom.fuse_both _ _ _ _ _ _ q735 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q737 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q738 := Oom.fuse_both _ _ _ _ _ _ q737 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q739 := Oom.fuse_pos _ _ _ _ _ _ q738 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                               have q740 := Oom.fuse_neg _ _ _ _ _ _ q736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q739
                                               have q741 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + (0 + 0)))
                                               have q742 := Oom.fuse_left _ _ _ _ _ _ q59 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q743 := Oom.fuse_cancel _ _ _ _ _ _ q742 (Oom.L (0 + (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q744 := Oom.fuse_both _ _ _ _ _ _ q743 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q745 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                               have q746 := Oom.fuse_pos _ _ _ _ _ _ q745 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q144)
                                               have q747 := Oom.fuse_neg _ _ _ _ _ _ q744 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q746
                                               have q748 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)))) _ _
                                                 (And.right (And.right q741)) q747 (@Oom.FM.Forward.constImp _ _ q142)
                                               have q749 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L (0 + (0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q750 := Oom.fuse_both _ _ _ _ _ _ q749 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q751 := Oom.fuse_pos _ _ _ _ _ _ q750 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q748)
                                               have q752 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + 0) + 1)) Oom.dotZ))) _ q751
                                               have q753 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + 0) + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ _ (And.right
                                                 (And.right q733)) q740 q752
                                               have q754 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L (0 + (0 + 0) + 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q756 := Oom.fuse_pos _ _ _ _ _ _ q755 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q753)
                                               have q757 := Oom.fuse_left _ _ _ _ _ _ q59 (Oom.L (0 + (0 + 0) + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q758 := Oom.fuse_cancel _ _ _ _ _ _ q757 q727 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q759 := Oom.fuse_both _ _ _ _ _ _ q758 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q760 := Oom.fuse_neg _ _ _ _ _ _ q759 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q756
                                               have q761 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q727 (Oom.dot (Int.ofNat 1) (Oom.L (0 + (0 + 0) + 1)) Oom.dotZ)))) _
                                                 (Oom.Laws.L_leRow _ _ q732) q760
                                               have q762 := Oom.fuse_cancel _ _ _ _ _ _ q43 q727 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q763 := Oom.fuse_both _ _ _ _ _ _ q762 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q764 := Oom.fuse_pos _ _ _ _ _ _ q763 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q761)
                                               have q765 := Oom.fuse_left _ _ _ _ _ _ q444 q727 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q766 := Oom.fuse_cancel _ _ _ _ _ _ q765 q726 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q768 := Oom.fuse_neg _ _ _ _ _ _ q767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q764
                                               have q769 := Oom.FM.Forward.lift2 _ _ _ q730 q768 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ q15 (@Oom.fuse_cancel _ _ _ _ q12 q15 q435 q726 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                                 (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q489)
                                               have q770 := Oom.fuse_cancel _ _ _ _ _ _ q440 q726 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q771 := Oom.fuse_both _ _ _ _ _ _ q770 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q772 := Oom.fuse_pos _ _ _ _ _ _ q771 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q769)
                                               have q773 := Oom.fuse_left _ _ _ _ _ _ q435 q726 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q774 := @Oom.L (@Finset.sum ι ℕ _ (@Finset.univ ι (Fintype.ofFinite ι)) (fun i => 0 + (0 + 0) + 1))
                                               have q775 := Oom.fuse_cancel _ _ _ _ _ _ q773 q774 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q776 := Oom.fuse_both _ _ _ _ _ _ q775 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q777 := Oom.fuse_neg _ _ _ _ _ _ q776 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q772
                                               have q778 := @Oom.sum_bound ι (Fintype.ofFinite ι) (fun i => 0 + (0 + 0) + 1)
                                               have q779 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q774 (Oom.dot (Int.ofNat 1) q726 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q778) q777
                                               have q780 := Oom.fuse_cancel _ _ _ _ _ _ q440 q774 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q781 := Oom.fuse_both _ _ _ _ _ _ q780 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q782 := Oom.fuse_pos _ _ _ _ _ _ q781 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q779)
                                               have q783 := Oom.fuse_left _ _ _ _ _ _ q435 q774 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q784 := Oom.fuse_cancel _ _ _ _ _ _ q783 q705 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q785 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q786 := Oom.fuse_neg _ _ _ _ _ _ q785 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q782
                                               have q787 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q705 (Oom.dot (Int.ofNat 1) q774 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q6 _
                                                 (@Oom.eq_le q6 _ rfl)) q786
                                               let q789 := Oom.L (4 * q2)
                                               let q790 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q789 q27)
                                               have q798 := Oom.fuse_right _ _ _ _ _ _ q43 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q799 := Oom.fuse_left _ _ _ _ _ _ q798 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q800 := Oom.fuse_left _ _ _ _ _ _ q799 q391 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q801 := Oom.fuse_cancel _ _ _ _ _ _ q800 q789 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q802 := Oom.fuse_both _ _ _ _ _ _ q801 Oom.dotU (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 4) rfl
                                               have q806 := fun (q788 : Oom.Miss false q790 → False) (q791 : Oom.Miss true q692 → Oom.Miss true q658 → Oom.Miss true q709 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                                 (Int.ofNat 1) q789 q708)) → False) (q792 : Oom.Miss true q692) (q793 : Oom.Miss true q658) (q794 : Oom.Miss true q709) (q795 : Oom.Miss true q660) => have q804 := (fun
                                                 (q797 : Oom.Holds false q790) => have q803 := (Oom.fuse_pos _ _ _ _ _ _ q802 rfl rfl rfl true _ q795 q797 :); (q791 q792 q793 q794 q803 :) :);
                                                 (Oom.pivot _ _ (fun (q796 : Oom.Miss false q790) => q788 q796) q804 :)
                                               have q807 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4 * q2)))
                                               have q808 := Oom.fuse_cancel _ _ _ _ _ _ q59 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q809 := Oom.fuse_left _ _ _ _ _ _ q808 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q810 := Oom.fuse_cancel _ _ _ _ _ _ q809 q789 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q811 := Oom.fuse_both _ _ _ _ _ _ q810 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                               have q812 := Oom.fuse_neg _ _ _ _ _ _ q811 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q43 _ _ _ (@Eq.refl ℤ
                                                 (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 rfl 2
                                                 (@Eq.refl Bool true))))
                                               have q813 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
                                               have q814 := Oom.fuse_cancel _ _ _ _ _ _ q813 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q815 := Oom.fuse_both _ _ _ _ _ _ q814 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q816 := Oom.fuse_pos _ _ _ _ _ _ q815 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q64)
                                               have q817 := Oom.fuse_right _ _ _ _ _ _ q59 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q818 := Oom.fuse_cancel _ _ _ _ _ _ q817 q789 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q819 := Oom.fuse_both _ _ _ _ _ _ q818 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
                                               have q820 := Oom.fuse_neg _ _ _ _ _ _ q819 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q816
                                               have q821 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q789 (Oom.dot (Int.ofNat 1) (Oom.L 4) q27)))) (Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q789 Oom.dotZ))) _ q807 q812 q820
                                               let q823 := Oom.L q7
                                               let q824 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q823 q708)
                                               have q833 := Oom.fuse_right _ _ _ _ _ _ q43 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q834 := Oom.fuse_right _ _ _ _ _ _ q833 q391 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q835 := Oom.fuse_left _ _ _ _ _ _ q834 q705 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q836 := Oom.fuse_cancel _ _ _ _ _ _ q835 q823 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q837 := Oom.fuse_both _ _ _ _ _ _ q836 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
                                               have q839 := Oom.fuse_left _ _ _ _ _ _ q834 q789 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q840 := Oom.fuse_cancel _ _ _ _ _ _ q839 q823 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q841 := Oom.fuse_both _ _ _ _ _ _ q840 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                               have q844 := fun (q822 : Oom.Miss true q692 → Oom.Miss true q824 → Oom.Miss true q658 → False) (q825 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q823 (Oom.dot
                                                 (Int.ofNat 1) q705 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q823 (Oom.dot (Int.ofNat 1) q789 Oom.dotZ))) → False) (q826 : Oom.Miss true q692)
                                                 (q827 : Oom.Miss true q658) (q828 : Oom.Miss true q709) (q829 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q789 q708))) => have q831 := (fun
                                                 (q830 : Oom.Miss true q824) => q822 q826 q830 q827 :); have q843 := (fun (q832 : Oom.Holds true q824) => have q838 := (Oom.fuse_pos _ _ _ _ _ _ q837 rfl rfl rfl false _ q828 q832 :);
                                                 have q842 := (Oom.fuse_pos _ _ _ _ _ _ q841 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q829 q832 :); (q825 q838 q842 :) :); (Oom.pivot _ _ q831 q843 :)
                                               let q846 := Oom.L q254
                                               let q847 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q846 (Oom.dot (Int.ofNat 1) q823 Oom.dotZ))
                                               have q854 := Oom.fuse_left _ _ _ _ _ _ q43 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q855 := Oom.fuse_left _ _ _ _ _ _ q854 q391 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q856 := Oom.fuse_right _ _ _ _ _ _ q855 q823 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q857 := Oom.fuse_cancel _ _ _ _ _ _ q856 q846 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q858 := Oom.fuse_both _ _ _ _ _ _ q857 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                               have q862 := fun (q845 : Oom.Miss false q847 → False) (q848 : Oom.Miss true q692 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q846 q708)) → Oom.Miss true q658 → False)
                                                 (q849 : Oom.Miss true q692) (q850 : Oom.Miss true q824) (q851 : Oom.Miss true q658) => have q860 := (fun (q853 : Oom.Holds false q847) =>
                                                 have q859 := (Oom.fuse_pos _ _ _ _ _ _ q858 rfl rfl rfl true _ q850 q853 :); (q848 q849 q859 q851 :) :); (Oom.pivot _ _ (fun (q852 : Oom.Miss false q847) => q845 q852) q860 :)
                                               have q864 := Oom.Laws.L_leRow _ _ (peak_le (fun (q863 : Pin α) => Nat.le_refl q7))
                                               let q866 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q255 q419)
                                               have q874 := Oom.fuse_right _ _ _ _ _ _ q854 q391 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q875 := Oom.fuse_left _ _ _ _ _ _ q874 q846 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q876 := Oom.fuse_cancel _ _ _ _ _ _ q875 q255 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q877 := Oom.fuse_both _ _ _ _ _ _ q876 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q879 := Oom.fuse_right _ _ _ _ _ _ q43 q391 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q880 := Oom.fuse_cancel _ _ _ _ _ _ q879 q255 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q881 := Oom.fuse_both _ _ _ _ _ _ q880 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q884 := fun (q865 : Oom.Miss true q692 → Oom.Miss true q866 → False) (q867 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q255 (Oom.dot
                                                 (Int.ofNat 1) q846 q67))) → Oom.Miss false q256 → False) (q868 : Oom.Miss true q692) (q869 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q846 q708)))
                                                 (q870 : Oom.Miss true q658) => have q872 := (fun (q871 : Oom.Miss true q866) => q865 q868 q871 :); have q883 := (fun (q873 : Oom.Holds true q866) =>
                                                 have q878 := (Oom.fuse_pos _ _ _ _ _ _ q877 rfl rfl rfl false _ q869 q873 :); have q882 := (Oom.fuse_pos _ _ _ _ _ _ q881 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) false _ q870 q873 :); (q867 q878 q882 :) :); (Oom.pivot _ _ q872 q883 :)
                                               have q891 := Oom.fuse_right _ _ _ _ _ _ q535 q255 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q892 := Oom.fuse_cancel _ _ _ _ _ _ q891 q272 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q893 := Oom.fuse_both _ _ _ _ _ _ q892 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q897 := fun (q885 : Oom.Miss false q273 → False) (q886 : Oom.Miss true q692 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q272 q419)) → False)
                                                 (q887 : Oom.Miss true q692) (q888 : Oom.Miss true q866) => have q895 := (fun (q890 : Oom.Holds false q273) => have q894 := (Oom.fuse_pos _ _ _ _ _ _ q893 (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q888 q890 :); (q886 q887 q894 :) :); (Oom.pivot _ _ (fun (q889 : Oom.Miss false q273) => q885 q889) q895 :)
                                               have q904 := Oom.fuse_left _ _ _ _ _ _ q879 q237 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q905 := Oom.fuse_cancel _ _ _ _ _ _ q904 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                               have q908 := Oom.fuse_left _ _ _ _ _ _ q879 q272 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q909 := Oom.fuse_cancel _ _ _ _ _ _ q908 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q914 := fun (q898 : Oom.Miss true q529 → False) (q899 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q300 q240)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                                 (Oom.dot (Int.negSucc 0) q300 (Oom.dot (Int.ofNat 1) q272 Oom.dotZ))) → False) (q900 : Oom.Miss true q692) (q901 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                 (Int.ofNat 1) q272 q419))) => have q912 := (fun (q903 : Oom.Holds true q529) => have q907 := (Oom.fuse_pos _ _ _ _ _ _ q906 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) false _ q900 q903 :); have q911 := (Oom.fuse_pos _ _ _ _ _ _ q910 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q901 q903 :);
                                                 (q899 q907 q911 :) :); (Oom.pivot _ _ (fun (q902 : Oom.Miss true q529) => q898 q902) q912 :)
                                               have q915 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
                                               have q920 := fun (q917 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q255 (Oom.dot (Int.ofNat 1) q846 q67)))) (q918 : Oom.Miss false q256) => And.left q270
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q255 _ _ _ (@Oom.Order.step _ _ q66 q846 _ q67 rfl) rfl) q917) q918
                                               have q922 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
                                               have q938 := Oom.fuse_left _ _ _ _ _ _ q339 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q939 := Oom.fuse_cancel _ _ _ _ _ _ q938 q327 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q940 := Oom.fuse_both _ _ _ _ _ _ q939 Oom.dotU (Int.ofNat 0) (Int.negSucc 5) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                               have q942 := Oom.fuse_left _ _ _ _ _ _ q343 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q943 := Oom.fuse_left _ _ _ _ _ _ q942 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q944 := Oom.fuse_cancel _ _ _ _ _ _ q943 q327 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q945 := Oom.fuse_both _ _ _ _ _ _ q944 Oom.dotU (Int.ofNat 2) (Int.negSucc 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                               have q947 := Oom.fuse_cancel _ _ _ _ _ _ q43 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q948 := Oom.fuse_left _ _ _ _ _ _ q947 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q949 := Oom.fuse_left _ _ _ _ _ _ q948 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q950 := Oom.fuse_cancel _ _ _ _ _ _ q949 q327 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q951 := Oom.fuse_both _ _ _ _ _ _ q950 Oom.dotU (Int.ofNat 4) (Int.negSucc 5) (Int.negSucc 1) rfl
                                               have q955 := fun (q926 : Oom.Miss false q328 → False) (q927 : Oom.Miss false q331 → Oom.Miss false q108 → Oom.Miss true q588 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q327 q107)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q327 (Oom.dot (Int.negSucc 0) q103 q618))) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU
                                                 (Oom.dot (Int.negSucc 0) q327 (Oom.dot (Int.negSucc 0) q103 q619))) → False) (q928 : Oom.Miss false q69) (q929 : Oom.Miss false q108) (q930 : Oom.Miss true q33) (q931 : Oom.Miss true (Oom.dot
                                                 (Int.negSucc 5) Oom.dotU (Oom.dot (Int.negSucc 0) q103 q30))) (q932 : Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.negSucc 0) q103 (Oom.dot (Int.ofNat 1) q66 q32))))
                                                 (q933 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) q103 q67))) => have q953 := (fun (q935 : Oom.Holds false q328) =>
                                                 have q936 := (Oom.fuse_pos _ _ _ _ _ _ q341 rfl rfl rfl false _ q928 q935 :); have q937 := (Oom.fuse_pos _ _ _ _ _ _ q606 rfl rfl rfl true _ q930 q935 :);
                                                 have q941 := (Oom.fuse_pos _ _ _ _ _ _ q940 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q931 q935 :);
                                                 have q946 := (Oom.fuse_pos _ _ _ _ _ _ q945 rfl rfl rfl true _ q932 q935 :); have q952 := (Oom.fuse_pos _ _ _ _ _ _ q951 rfl rfl rfl true _ q933 q935 :);
                                                 (q927 q936 q929 q937 q941 q946 q952 :) :); (Oom.pivot _ _ (fun (q934 : Oom.Miss false q328) => q926 q934) q953 :)
                                               have q967 := Oom.fuse_left _ _ _ _ _ _ q377 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q968 := Oom.fuse_cancel _ _ _ _ _ _ q967 q365 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q969 := Oom.fuse_both _ _ _ _ _ _ q968 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q971 := Oom.fuse_right _ _ _ _ _ _ q675 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q972 := Oom.fuse_left _ _ _ _ _ _ q971 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q973 := Oom.fuse_cancel _ _ _ _ _ _ q972 q365 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q974 := Oom.fuse_both _ _ _ _ _ _ q973 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                               have q976 := Oom.fuse_right _ _ _ _ _ _ q681 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q977 := Oom.fuse_left _ _ _ _ _ _ q976 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q978 := Oom.fuse_cancel _ _ _ _ _ _ q977 q365 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q979 := Oom.fuse_both _ _ _ _ _ _ q978 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                                               have q984 := fun (q956 : Oom.Miss false q366 → False) (q957 : Oom.Miss false q331 → Oom.Miss false q368 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q370) → Oom.Miss true (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU q392) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q365 (Oom.dot (Int.negSucc 0) q327 q618))) → Oom.Miss true (Oom.dot
                                                 (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q365 (Oom.dot (Int.negSucc 0) q327 q619))) → False) (q958 : Oom.Miss false q331) (q959 : Oom.Miss false q108) (q960 : Oom.Miss true q588)
                                                 (q961 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q327 q107))) (q962 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q327 (Oom.dot
                                                 (Int.negSucc 0) q103 q618)))) (q963 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q327 (Oom.dot (Int.negSucc 0) q103 q619)))) => have q982 := (fun
                                                 (q965 : Oom.Holds false q366) => have q966 := (Oom.fuse_pos _ _ _ _ _ _ q379 rfl rfl rfl false _ q959 q965 :); have q970 := (Oom.fuse_pos _ _ _ _ _ _ q969 (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q961 q965 :); have q975 := (Oom.fuse_pos _ _ _ _ _ _ q974 rfl rfl rfl true _ q962 q965 :);
                                                 have q980 := (Oom.fuse_pos _ _ _ _ _ _ q979 rfl rfl rfl true _ q963 q965 :); (q957 q958 q966 (@Oom.fuse_pos _ _ _ _ q366 q588 (@Oom.fuse_both _ _ _ q370 _ q332 q383 _ _ _ _ (@Eq.refl ℤ
                                                 (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q960 q965) q970 q975 q980 :) :); (Oom.pivot _ _ (fun (q964 : Oom.Miss false q366) => q956 q964) q982 :)
                                               let q989 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 q15)
                                               have q994 := Oom.fuse_right _ _ _ _ _ _ q43 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q995 := Oom.fuse_cancel _ _ _ _ _ _ q994 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q996 := Oom.fuse_both _ _ _ _ _ _ q995 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
                                               have q998 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                                               have q999 := Oom.fuse_cancel _ _ _ _ _ _ q998 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1000 := Oom.fuse_cancel _ _ _ _ _ _ q999 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1001 := Oom.fuse_both _ _ _ _ _ _ q1000 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q1004 := Oom.fuse_both _ _ _ _ _ _ q49 q11 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1005 := Oom.fuse_cancel _ _ _ _ _ _ q1004 q26 (Int.negSucc 1) (Int.ofNat 1) rfl
                                               have q1006 := Oom.fuse_both _ _ _ _ _ _ q1005 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 9) rfl
                                               have q1010 := fun (q988 : Oom.Miss false q989 → False) (q990 : Oom.Miss true q31 → Oom.Miss true q33 → Oom.Miss true q35 → False) (q991 : Oom.Miss true (Oom.dot
                                                 (Int.negSucc 5) Oom.dotU q15)) => have q1003 := (Oom.weaken true true (Int.negSucc 9) (Int.negSucc 5) q15 rfl q991 :); have q1008 := (fun (q993 : Oom.Holds false q989) =>
                                                 have q997 := (Oom.fuse_pos _ _ _ _ _ _ q996 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q991 q993 :);
                                                 have q1002 := (Oom.fuse_pos _ _ _ _ _ _ q1001 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q993 :); have q1007 := (Oom.fuse_pos _ _ _ _ _ _ q1006 (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1003 q993 :); (q990 q997 q1002 q1007 :) :); (Oom.pivot _ _ (fun (q992 : Oom.Miss false q989) => q988 q992) q1008 :)
                                               have q1011 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                               have q1026 := fun (q1012 : Oom.Miss false q68 → Oom.Miss false q69 → Oom.Miss true q70 → False)
                                                 (q1013 : Oom.Miss false q69 → Oom.Miss false q73 → Oom.Miss true q74 → Oom.Miss true q33 → Oom.Miss true (Oom.dot (Int.negSucc 4) Oom.dotU q75) → Oom.Miss true (Oom.dot
                                                 (Int.negSucc 9) Oom.dotU (Oom.dot (Int.negSucc 0) q66 q34)) → False) (q1014 : Oom.Miss true q31) (q1015 : Oom.Miss true q33) (q1016 : Oom.Miss true q35) =>
                                                 have q1018 := (Oom.weaken false true (Int.negSucc 6) (Int.negSucc 5) q30 rfl q1014 :); have q1019 := (Oom.weaken true true (Int.negSucc 4) (Int.negSucc 3) q32 rfl q1015 :); have q1020 := (fun
                                                 (q1017 : Oom.Miss false q68) => q1012 q1017 q1018 q1019 :); have q1025 := (fun (q1021 : Oom.Holds false q68) => have q1022 := (Oom.fuse_pos _ _ _ _ _ _ q86 rfl rfl rfl false _
                                                 (Oom.miss_neg false (Int.negSucc 0) rfl) q1021 :); have q1023 := (Oom.fuse_pos _ _ _ _ _ _ q90 rfl rfl rfl true _ q1014 q1021 :); (q1013 q1018 q1022 q1023 q1015
                                                 (@Oom.fuse_pos _ _ _ _ q68 q70 q94 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1019 q1021) (@Oom.fuse_pos _ _ _ _ q68 q35 q98 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) _ _ q1016 q1021) :) :); (Oom.pivot _ _ q1020 q1025 :)
                                               have q1037 := fun (q1027 : Oom.Miss false q105 → Oom.Miss false q68 → False) (q1028 : Oom.Miss false q69 → Oom.Miss false q108 → Oom.Miss false q68 → Oom.Miss true q70 → False)
                                                 (q1029 : Oom.Miss false q68) (q1030 : Oom.Miss false q69) (q1031 : Oom.Miss true q70) => have q1033 := (fun (q1032 : Oom.Miss false q105) => q1027 q1032 q1029 :); have q1036 := (fun
                                                 (q1034 : Oom.Holds false q105) => have q1035 := (Oom.fuse_pos _ _ _ _ _ _ q117 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1034 :); (q1028 q1030 q1035 q1029 q1031 :) :);
                                                 (Oom.pivot _ _ q1033 q1036 :)
                                               have q1047 := fun (q1038 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ)) → False) (q1039 : Oom.Miss false q105 → Oom.Miss false (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)) → Oom.Miss false q68 → False) (q1040 : Oom.Miss false q105) (q1041 : Oom.Miss false q68) => have q1043 := (fun
                                                 (q1042 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) => q1038 q1042 :); have q1046 := (fun (q1044 : Oom.Holds false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) => q1039 q1040 (@Oom.fuse_pos _ _ _ _ _ _ q472 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
                                                 (Oom.miss_neg false (Int.negSucc 0) rfl) q1044) q1041 :); (Oom.pivot _ _ q1043 q1046 :)
                                               have q1058 := fun (q1048 : Oom.Miss false q147 → Oom.Miss false q105 → False) (q1049 : Oom.Miss false q150 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                                 (0 + 0)) Oom.dotZ)) → Oom.Miss false q68 → False) (q1050 : Oom.Miss false q105) (q1051 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)))
                                                 (q1052 : Oom.Miss false q68) => have q1054 := (fun (q1053 : Oom.Miss false q147) => q1048 q1053 q1050 :); have q1057 := (fun (q1055 : Oom.Holds false q147) =>
                                                 have q1056 := (Oom.fuse_pos _ _ _ _ _ _ q158 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1055 :); (q1049 q1056 q1051 q1052 :) :); (Oom.pivot _ _ q1054 q1057 :)
                                               have q1067 := Oom.fuse_right _ _ _ _ _ _ q43 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1068 := Oom.fuse_cancel _ _ _ _ _ _ q1067 q164 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1069 := Oom.fuse_both _ _ _ _ _ _ q1068 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1072 := fun (q1059 : Oom.Miss false q165 → Oom.Miss false q150 → False) (q1060 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q183) → Oom.Miss false q68 → False)
                                                 (q1061 : Oom.Miss false q150) (q1062 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ))) (q1063 : Oom.Miss false q68) => have q1065 := (fun
                                                 (q1064 : Oom.Miss false q165) => q1059 q1064 q1061 :); have q1071 := (fun (q1066 : Oom.Holds false q165) => have q1070 := (Oom.fuse_pos _ _ _ _ _ _ q1069 (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1062 q1066 :); (q1060 q1070 q1063 :) :); (Oom.pivot _ _ q1065 q1071 :)
                                               have q1079 := Oom.fuse_right _ _ _ _ _ _ q43 q164 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1080 := Oom.fuse_cancel _ _ _ _ _ _ q1079 q182 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1081 := Oom.fuse_both _ _ _ _ _ _ q1080 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q1085 := fun (q1073 : Oom.Miss false q184 → False) (q1074 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q182 Oom.dotZ)) → Oom.Miss false q68 → False)
                                                 (q1075 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q183)) (q1076 : Oom.Miss false q68) => have q1083 := (fun (q1078 : Oom.Holds false q184) =>
                                                 have q1082 := (Oom.fuse_pos _ _ _ _ _ _ q1081 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1075 q1078 :); (q1074 q1082 q1076 :) :);
                                                 (Oom.pivot _ _ (fun (q1077 : Oom.Miss false q184) => q1073 q1077) q1083 :)
                                               have q1093 := Oom.fuse_cancel _ _ _ _ _ _ q43 q201 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1094 := Oom.fuse_both _ _ _ _ _ _ q1093 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1097 := fun (q1086 : Oom.Miss false q205 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q182 Oom.dotZ)) → False)
                                                 (q1087 : Oom.Miss false q68 → Oom.Miss false q203 → False) (q1088 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q182 Oom.dotZ))) (q1089 : Oom.Miss false q68) =>
                                                 have q1091 := (fun (q1090 : Oom.Miss false q205) => q1086 q1090 q1088 :); have q1096 := (fun (q1092 : Oom.Holds false q205) => have q1095 := (Oom.fuse_pos _ _ _ _ _ _ q1094
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1092 :); (q1087 q1089 q1095 :) :); (Oom.pivot _ _ q1091 q1096 :)
                                               have q1098 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card ι * q181))
                                               have q1104 := fun (q1 : Nat.lt q3 q9) => have q315 := (Oom.combine _ _ _ q313 (And.left q314) (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q316 := (Oom.combine _ _ _ q269 (And.left
                                                 (And.right q270)) (Oom.combine _ _ _ q286 q298 q315) :); have q317 := (Oom.combine _ _ _ q252 (@Oom.Laws.L_leRow q5 _ (@Oom.eq_le q5 _ rfl)) q316 :); have q319 := (Oom.combine _ _ _ q235
                                                 (Oom.Laws.L_leRow _ _ q318) q317 :); have q324 := (Oom.combine _ _ _ q197 q199 (Oom.combine _ _ _ q219 q319 q323) :); have q325 := (Oom.combine _ _ _ q161 (And.right (And.right q162))
                                                 (Oom.combine _ _ _ q178 (And.left q179) q324) :); have q544 := (fun (q542 : Oom.Miss true q529) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.step _ _ q391 q300 _ q419 rfl) q542) :); have q545 := (Oom.combine _ _ _ q526 q298 (Oom.combine _ _ _ q541 (And.left q314) q544) :); have q546 := (Oom.combine _ _ _ q516 (And.left
                                                 (And.right q270)) q545 :); have q547 := (Oom.combine _ _ _ q410 q415 (Oom.combine _ _ _ q434 q506 q546) :); have q548 := (Oom.combine _ _ _ q349 q363 (Oom.combine _ _ _ q388
                                                 (And.right q389) q547) :); have q549 := (Oom.combine _ _ _ q120 (Oom.combine _ _ _ q132 q144 q325) q548 :); have q916 := (Oom.combine _ _ _ q897 q298 (Oom.combine _ _ _ q914 q544 q915) :);
                                                 have q921 := (Oom.combine _ _ _ q862 q864 (Oom.combine _ _ _ q884 q916 q920) :); have q923 := (Oom.combine _ _ _ q806 q821 (Oom.combine _ _ _ q844 q921 q922) :);
                                                 have q924 := (Oom.combine _ _ _ q703 q506 (Oom.combine _ _ _ q723 q787 q923) :); have q925 := (Oom.combine _ _ _ q655 (And.left q389) (Oom.combine _ _ _ q689 q415 q924) :);
                                                 have q985 := (Oom.combine _ _ _ q984 (And.right q389) (Oom.combine _ _ _ q689 q415 q924) :); have q986 := (Oom.combine _ _ _ q585 (Oom.combine _ _ _ q614 q363 q925)
                                                 (Oom.combine _ _ _ q955 q363 q985) :); have q987 := (Oom.combine _ _ _ q57 q64 (Oom.combine _ _ _ q101 q549 q986) :); have q1099 := (Oom.combine _ _ _ q1097 (And.right
                                                 (And.right q1098)) q319 :); have q1100 := (Oom.combine _ _ _ q1072 (And.left q179) (Oom.combine _ _ _ q1085 q199 q1099) :); have q1101 := (Oom.combine _ _ _ q1058 (And.right
                                                 (And.right q162)) q1100 :); have q1102 := (Oom.combine _ _ _ q1037 (Oom.combine _ _ _ q1047 q144 q1101) q548 :); have q1103 := (Oom.combine _ _ _ q1010 q1011
                                                 (Oom.combine _ _ _ q1026 q1102 q986) :); (Oom.combine _ _ _ q24 q987 q1103 :)
                                               exact Nat.le_of_not_gt q1104)
  exact Cost.congr h (by simp)

lemma Cost.read {x : σ → ι → α} {i : σ → ι}
    (hx : Cost D x k) (hi : Cost D i l) :
    Cost D (fun s => x s (i s))
      (k + l + 64 * (1 + Nat.card ι) * (width α + width ι)) :=
  (hx.pair hi).map Gates.read

end Read

lemma card_pin [Bus α] : Nat.card (Pin α) = width α := rfl

end OAI.NumberTheory.HeckeWeil.Flats
