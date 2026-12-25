-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Market
public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Scan

/-!
# Splitting ribbons statically and dynamically
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

namespace Ribbon

variable {n m p w : ℕ}

/-- Reset length by padding with false bits (or truncating). -/
def padTo (w : ℕ) (x : Bits n) : Bits w :=
  fun i => if h : i.val < n then x ⟨_, h⟩ else false

/-- First m. -/
def take (h : m ≤ n) (x : Bits n) : Bits m :=
  fun i => x ⟨_, i.isLt.trans_le h⟩

/-- Drop first m (with padding). -/
def drop (m : ℕ) (x : Bits n) : Bits n :=
  fun i => if h : m + i.val < n then x ⟨_, h⟩ else false

lemma drop_wire : Gates (@drop n m) 0 := by
  unfold drop; (suffices q0 : (tally fun (i : Fin n) => if h : m + i.val < n then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat (nat_lit 0) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q6 := @Cost.const (Bits n) Bool instBusBool (Deck.own (Bits n)) false
                   have q8 := fun (q1 : Fin n) => have q4 := (fun (q2 : m + q1.val < n) => @Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (Bits n) instBusForall) (⟨m + q1.val, q2⟩) :); (Cost.staticD _ _ _ _ _ q4 (fun
                     (q5 : ¬m + q1.val < n) => q6) :)
                   have q9 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin n) (Fin.fintype n)) _ _ _ _ q8
                   exact Cost.le q9 q0)); (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Finite.of_fintype (Fin n) (Fin.fintype n)
                                           let q3 := tally fun (i : Fin n) => if h : m + i.val < n then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
                                           have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                           let q5 := @Oom.L (@Finset.sum (Fin n) ℕ _ (@Finset.univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => if h : m + i.val < n then 0 else 0))
                                           have q6 := Oom.fuse_left _ _ _ _ _ _ q4 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                           have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                           have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                           let q9 := peak fun (i : Fin n) => if h : m + i.val < n then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
                                           have q10 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin n) * q9))
                                           have q18 := fun (q11 : Fin n) => have q12 := (@dite_up (m + q11.val < n) (Nat.decLt (m + q11.val) n) (fun h => 0) (fun h => 0) :); have q14 := (fun (q13 : PLift (m + q11.val < n)) =>
                                             Nat.le_refl 0 :); have q16 := (fun (q15 : PLift ¬m + q11.val < n) => Nat.le_refl 0 :); have q17 := (Oom.Push.maxi _ _ _ _ (peak_le q14) (peak_le q16) :); (Nat.le_trans q12 q17 :)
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
                                           let q39 := Oom.L (Nat.card (Fin n) * q9)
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
                                           have q50 := @Oom.sum_bound (Fin n) (Fintype.ofFinite (Fin n)) (fun i => if h : m + i.val < n then 0 else 0)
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

/-- Last p. -/
def tail (e : m + p = n) (x : Bits n) : Bits p :=
  fun i => x ⟨m + i.val, by omega⟩

/-- Prefix-suffix split. -/
def split (e : m + p = n) : Bits n ≃ Bits m × Bits p :=
  Equiv.ofBijective (fun x => (take (by omega) x, tail e x)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by rw [Fintype.card_prod, bits_card, bits_card, bits_card, ← pow_add, e]⟩
    intro x y eq
    funext i
    obtain ⟨a, b⟩ := Prod.mk.inj eq
    by_cases h : i.val < m
    · exact congrFun a ⟨_, h⟩
    have g := congrFun b ⟨i.val - m, by omega⟩
    unfold tail at g
    simpa only [Nat.add_sub_of_le (by omega : m ≤ i.val)] using g)

lemma take_pad (e : m + p = n) (h : m ≤ w) (x : Bits n) :
    take h (padTo w x) = (split e x).1 := by
  funext i
  simp only [take, padTo, dif_pos (by omega : i.val < n)]
  rfl

lemma drop_pad (e : m + p = n) (h : n ≤ w) (x : Bits n) :
    drop m (padTo w x) = padTo w (split e x).2 := by
  change _ = padTo w (tail e x)
  funext i
  by_cases hp : i.val < p
  · simp [drop, padTo, tail, hp, show m + i.val < w by omega, show m + i.val < n by omega]
  · simp [drop, padTo, hp, show ¬m + i.val < n by omega]

variable {I : Type} [Fintype I] {s : ℕ}

/-- Repartition via any injection of the disjoint pieces into slots
of matching cardinality. -/
def slices {d : I → ℕ} (e : ∑ i, d i = n)
    (j : (Σ i, Fin (d i)) ↪ Fin n) :
    Bits n ≃ ∀ i, Bits (d i) :=
  ((Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨j.injective, by simpa [Fintype.card_sigma]⟩)).symm.arrowCongr
    (Equiv.refl Bool)).trans (Equiv.piCurry (fun i (_ : Fin (d i)) => Bool))

/-- Some fixed placement. -/
def slots {d : I → ℕ} (e : ∑ i, d i = n) :
    (Σ i, Fin (d i)) ↪ Fin n :=
  (Fintype.equivOfCardEq (by simpa [Fintype.card_sigma])).toEmbedding

/-- Static partition of ribbon. -/
def static {d : I → ℕ} (e : ∑ i, d i = n) :=
  slices e (slots e)

lemma static_wire {d : I → ℕ} (e : ∑ i, d i = n) : Gates (static e) 0 := by
  change Gates (fun x : Bits n => fun i (k : Fin (d i)) => x (slots e ⟨i, k⟩)) 0
  (suffices q0 : (tally fun (i : I) => tally fun (i : Fin (d i)) => OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat (nat_lit 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q6 := fun (q1 : I) => have q2 := (@Finite.of_fintype (Fin (d q1)) (Fin.fintype (d q1)) :); have q5 := (fun (q3 : Fin (d q1)) => @Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (Bits n) instBusForall) (DFunLike.coe (slots e)
        ⟨q1, q3⟩) :); (@Cost.lam _ _ _ q2 _ _ _ _ q5 :)
      have q7 := @Cost.lam _ _ _ (@Finite.of_fintype I qi1) _ _ _ _ q6
      exact Cost.le q7 q0)); (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1
                              have q2 := @Finite.of_fintype I qi1
                              have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                              let q4 := @Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun (i : I) => tally fun (i : Fin (d i)) => OfNat.ofNat (nat_lit 0)))
                              have q5 := Oom.fuse_left _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                              let q6 := Oom.L (tally fun (i : I) => tally fun (i : Fin (d i)) => OfNat.ofNat (nat_lit 0))
                              have q7 := Oom.fuse_cancel _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              let q9 := Nat.card I * peak fun (i : I) => tally fun (i : Fin (d i)) => OfNat.ofNat (nat_lit 0)
                              have q10 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q9))
                              have q21 := fun (q11 : I) => have q12 := (@Finite.of_fintype (Fin (d q11)) (Fin.fintype (d q11)) :); have q13 := (@Eq.refl ℕ (@Finset.sum (Fin (d q11)) ℕ _ (@Finset.univ (Fin (d q11)) (Fintype.ofFinite (Fin
                                (d q11)))) (fun i => 0)) :); have q14 := (Oom.eq_le (tally fun (i : Fin (d q11)) => OfNat.ofNat (nat_lit 0)) _ q13 :); have q15 := (@Oom.sum_bound (Fin (d q11)) (Fintype.ofFinite (Fin (d q11))) (fun i =>
                                0) :); have q16 := (Nat.le_trans (Nat.le_refl (d q11)) (@le_peak _ q2 (fun i => d i) q11) :); have q17 := (Nat.le_trans (Oom.eq_le _ _ (Nat.card_fin (d q11))) q16 :); have q19 := (peak_le (fun (q18 : Fin
                                (d q11)) => Nat.le_refl 0) :); (Nat.le_trans q14 (Nat.le_trans q15 (Oom.Push.mul _ _ _ _ q17 q19)) :)
                              have q22 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (peak d * 0))
                              have q23 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                              have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q26 := Oom.fuse_pos _ _ _ _ _ _ q25 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                              let q27 := Oom.L (peak d * 0)
                              let q28 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q27 Oom.dotZ)
                              have q29 := Oom.FM.Forward.constImp (Oom.Miss false q28) _ q26
                              have q30 := Oom.FM.Forward.lift2 (Oom.Miss false q28) _ _ (And.right (And.right q22)) (@Oom.FM.Forward.trivialImp _) q29
                              have q31 := Oom.fuse_cancel _ _ _ _ _ _ q23 q27 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                              have q33 := Oom.fuse_pos _ _ _ _ _ _ q32 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q30)
                              have q34 := Oom.fuse_left _ _ _ _ _ _ q3 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
                              let q35 := Oom.L (peak fun (i : I) => tally fun (i : Fin (d i)) => OfNat.ofNat (nat_lit 0))
                              have q36 := Oom.fuse_cancel _ _ _ _ _ _ q34 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q38 := Oom.fuse_neg _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q33
                              have q39 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q35 (Oom.dot (Int.ofNat (nat_lit 1)) q27 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                (peak_le q21)) q38
                              have q40 := Oom.fuse_cancel _ _ _ _ _ _ q23 q35 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q42 := Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q39)
                              let q43 := Oom.L q9
                              let q44 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 Oom.dotZ)
                              have q45 := Oom.FM.Forward.constImp (Oom.Miss false q44) _ q42
                              have q46 := Oom.FM.Forward.lift2 (Oom.Miss false q44) _ _ (And.right q10) (@Oom.FM.Forward.trivialImp _) q45
                              have q47 := Oom.fuse_cancel _ _ _ _ _ _ q23 q43 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                              have q49 := Oom.fuse_pos _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q46)
                              have q50 := Oom.fuse_left _ _ _ _ _ _ q3 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q53 := Oom.fuse_neg _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q49
                              have q54 := @Oom.sum_bound I (Fintype.ofFinite I) (fun (i : I) => tally fun (i : Fin (d i)) => OfNat.ofNat (nat_lit 0))
                              have q55 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q4 (Oom.dot (Int.ofNat 1) q43 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q54) q53
                              have q56 := Oom.fuse_cancel _ _ _ _ _ _ q23 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q58 := Oom.fuse_pos _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q55)
                              have q59 := Oom.fuse_neg _ _ _ _ _ _ q8 rfl rfl rfl false false q58
                              have q61 := Oom.fuse_cancel _ _ _ _ _ _ q23 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q65 := fun (q1 : Nat.lt (OfNat.ofNat (nat_lit 0)) (tally fun (i : I) => tally fun (i : Fin (d i)) => OfNat.ofNat (nat_lit 0))) => have q60 := (Oom.FM.Forward.toHolds _ _ (And.right
                                (Oom.Laws.L_ltRow _ _ q1)) :); have q63 := (Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q60 :);
                                (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q59 q63 :)
                              exact Nat.le_of_not_gt q65)

variable (d : I → Fin (s + 1))

/-- Dynamic offsets for slicing. -/
def starts := Seg.offset (fun i => (false, d i))

lemma room (i) : (starts d i).val + (d i).val ≤ ∑ i, (d i).val := by
  simpa [starts] using Seg.offset_end (fun i => (false, d i)) i

/-- Place at offsets. -/
def positions (e : ∑ i, (d i).val = n) :
    (Σ i, Fin (d i).val) ↪ Fin n where
  toFun p := ⟨(starts d p.1).val + p.2.val,
    (Nat.add_lt_add_left p.2.isLt _).trans_le ((room d p.1).trans e.le)⟩
  inj' := by
    rintro ⟨i, k⟩ ⟨j, l⟩ eq
    obtain ⟨rfl, eq⟩ := Seg.offset_inj (i := i) (j := j) (fun i => (false, d i))
      rfl k.isLt l.isLt (congrArg Fin.val eq)
    rw [Fin.ext eq]

/-- Split at computed offsets. -/
def dynamic (e : ∑ i, (d i).val = n) :=
  slices e (positions d e)

/-- Clamp index from above. -/
def clamp (w k : ℕ) : Fin (w + 1) :=
  ⟨min k w, Nat.lt_succ_of_le (min_le_right ..)⟩

/-- Gather at dynamic offsets. Only prefix of desired length meaningful. -/
def gather (x : Bits w) : I → Bits s :=
  let h := starts d
  let b := batch (padTo (w + 1) x)
    (fun p : I × Fin s => clamp w ((h p.1).val + p.2.val))
  fun i k => b (i, k)

lemma gather_pad (e : ∑ i, (d i).val = n) (h : n ≤ w) (x : Bits n) (i) :
    take (d i).is_le (gather d (padTo w x) i) = dynamic d e x i := by
  funext k
  let j := positions d e ⟨i, k⟩
  change padTo (w + 1) (padTo w x) (clamp w j.val) = x j
  have hw := j.isLt.trans_le h
  simp [padTo, clamp, min_eq_left hw.le, hw]

/-- Gate allowance. -/
def gatherFee (x y : ℕ) :=
  x * y ^ 10

set_option maxHeartbeats 4000000 in
lemma gather_wire {x y : ℕ} (ypos : y ≥ 2 ^ shield 500)
    (hw : w ≤ x) (hi : Nat.card I ≤ x) (hs : s ≤ y) (hc : Nat.clog 2 x ≤ y) (yx : x ≥ y) :
    Gates (fun p : (I → Fin (s + 1)) × Bits w => gather p.1 p.2)
      (gatherFee x y) := by
  unfold gather starts padTo
  (suffices q0 : (let h : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × Bits w → I → Fin (Nat.card I * (s + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)) := fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × Bits w) => Seg.offset fun
                    (i : I) => (false, s_1.1 i); (tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 2) ^ shield (OfNat.ofNat (nat_lit 120)) * sortCost (Nat.card I) (width Bool + Nat.clog
     (OfNat.ofNat (nat_lit 2)) (s + OfNat.ofNat (nat_lit 1))) + (((tally fun (i : Fin (w + OfNat.ofNat (nat_lit 1))) => if h : i.val < w then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) + tally fun (i : I × Fin s) => OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × Bits w) => (h s_1 i.1).val) (span fun (s_1 : (I → Fin (s + OfNat.ofNat
     (nat_lit 1))) × Bits w) => i.2.val) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 32) * max (span fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × Bits w) => (h s_1 i.1).val + i.2.val) (span fun (s : (I → Fin (s + OfNat.ofNat
     (nat_lit 1))) × Bits w) => w)) + OfNat.ofNat (nat_lit 2) ^ shield (OfNat.ofNat (nat_lit 80)) * sortCost (Nat.card (Fin (w + OfNat.ofNat (nat_lit 1))) + Nat.card (I × Fin s)) (width (Fin (w + OfNat.ofNat
     (nat_lit 1))) + width Bool) + tally fun (i : I) => tally fun (i : Fin s) => OfNat.ofNat (nat_lit 0))) ≤ gatherFee x y from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q2 := s + 1
      let q3 := Deck.own ((I → Fin q2) × Bits w)
      have q4 := @Cost.const ((I → Fin q2) × Bits w) Bool instBusBool q3 false
      have q5 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own ((I → Fin q2) × Bits w) instBusProd)
      have q7 := fun (q1 : I) => have q6 := (@Cost.eval ((I → Fin q2) × Bits w) 0 q3 I (fun i => Fin q2) _ (fun s => s.1) q5 q1 :); (Cost.pair q4 q6 :)
      have q8 := @Cost.lam _ _ _ (@Finite.of_fintype I qi1) _ _ _ _ q7
      have q9 := Cost.map q8 (@Seg.offset_gates _ I qi1 q2 _ instFinitePinBool)
      let q10 := w + 1
      have q13 := @Cost.weaken _ _ _ (I → Fin (Nat.card I * q2 + 1)) _ instBusForall _ (fun s => s) (@Cost.own ((I → Fin q2) × Bits w) instBusProd) (fun s => Seg.offset fun i => (false, s.1 i))
      let q16 := Deck.add q3 fun s => Seg.offset fun i => (false, s.1 i)
      have q17 := @Cost.const ((I → Fin q2) × Bits w) Bool instBusBool q16 false
      have q19 := fun (q11 : Fin q10) => have q14 := (fun (q12 : q11.val < w) => Cost.eval (Cost.snd q13) (⟨q11.val, q12⟩) :); (Cost.staticD _ _ _ _ _ q14 (fun (q15 : ¬q11.val < w) => q17) :)
      have q20 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin q10) (Fin.fintype q10)) _ _ _ _ q19
      have q21 := @Finite.instProd _ _ (@Finite.of_fintype I qi1) (@Finite.of_fintype (Fin s) (Fin.fintype s))
      have q27 := fun (q26 : I) => @Finite.of_fintype (Fin q2) (Fin.fintype q2)
      have q29 := @Pi.finite _ _ (@Finite.of_fintype (Fin w) (Fin.fintype w)) (fun (q28 : Fin w) => Bool.instFinite)
      have q30 := @Finite.instProd _ _ (@Pi.finite _ _ (@Finite.of_fintype I qi1) q27) q29
      have q32 := @Cost.last ((I → Fin q2) × Bits w) (I → Fin (Nat.card I * q2 + 1)) instBusForall q3 (fun s => Seg.offset fun i => (false, s.1 i))
      have q34 := @Cost.const ((I → Fin q2) × Bits w) ℕ instBusNat q16 w
      have q36 := fun (q22 : I × Fin s) => have q25 := (fun (q23 : (I → Fin q2) × Bits w) => have q24 := (@min_le_right ℕ Nat.instLinearOrder (((fun s => Seg.offset fun i => (false, s.1 i)) q23 q22.1).val + q22.2.val) w :);
        (Nat.lt_succ_of_le q24 :) :); have q31 := (@Cost.const ((I → Fin q2) × Bits w) ℕ instBusNat q16 q22.2.val :); have q33 := (Cost.map (Cost.eval q32 q22.1) (@Gates.fin_val (Nat.card I * q2 + 1)) :);
        have q35 := (@Cost.minNat _ _ _ _ _ _ q30 (@Cost.addNat _ _ _ _ _ _ q30 q33 q31) q34 :); (Cost.fin q25 q35 :)
      have q37 := @Cost.lam ((I → Fin q2) × Bits w) (I × Fin s) q16 q21 (fun i => Fin q10) _ (fun s_1 i => clamp w (((fun s => Seg.offset fun i => (false, s.1 i)) s_1 i.1).val + i.2.val)) (fun (i : I × Fin s) => OfNat.ofNat
        (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s_1 : (I → Fin q2) × Bits w) => ((fun (s : (I → Fin q2) × Bits w) => Seg.offset fun (i : I) => (false, s.1 i)) s_1 i.1).val)
        (span fun (s_1 : (I → Fin q2) × Bits w) => i.2.val) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 32) * max (span fun (s_1 : (I → Fin q2) × Bits w) => ((fun (s : (I → Fin q2) × Bits w) => Seg.offset fun (i : I) =>
        (false, s.1 i)) s_1 i.1).val + i.2.val) (span fun (s : (I → Fin q2) × Bits w) => w)) q36
      have q38 := @Gates.batch_wire _ _ _ _ (@instFinitePinFin q10) (@Finite.of_fintype (Fin q10) (Fin.fintype q10)) q21 _ instFinitePinBool
      have q41 := @Cost.last ((I → Fin q2) × Bits w) (I × Fin s → Bool) instBusForall q16 (fun s_1 => batch (fun i => if h : i.val < w then s_1.2 ⟨i.val, h⟩ else false) fun p => clamp w (((fun s => Seg.offset fun i =>
        (false, s.1 i)) s_1 p.1).val + p.2.val))
      have q43 := fun (q39 : I) => @Cost.lam _ _ _ (@Finite.of_fintype (Fin s) (Fin.fintype s)) _ _ _ _ (fun (q40 : Fin s) => Cost.eval q41 (q39, q40))
      have q44 := @Cost.lam _ _ _ (@Finite.of_fintype I qi1) _ _ _ _ q43
      have q45 := Cost.bind q9 (Cost.bind (Cost.map (Cost.pair q20 q37) q38) q44)
      exact Cost.le q45 q0))
  -- Dummy instances make the local hints one-way.
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := gatherFee x y
   have q3 := @Finite.of_fintype I qi1
   let q4 := Nat.clog 2 (s + 1)
   let q5 := width Bool + q4
   let q6 := sortCost (Nat.card I) q5
   let q7 := 2 ^ shield 120 * q6
   let q8 := (tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + q7
   let q9 := w + 1
   have q10 := @Finite.of_fintype (Fin q9) (Fin.fintype q9)
   let q11 := tally fun (i : Fin q9) => if h : i.val < w then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
   have q12 := @Finite.instProd _ _ q3 (@Finite.of_fintype (Fin s) (Fin.fintype s))
   let q13 := Nat.card I * (s + 1) + 1
   let q14 := span fun (s : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => w
   let q15 := tally fun (i : I × Fin s) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) =>
     (Seg.offset (fun (i : I) => (false, s_1.1 i)) i.1).val) (span fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => i.2.val) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 32) * max (span fun (s_1 : (I → Fin
     (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => (Seg.offset (fun (i : I) => (false, s_1.1 i)) i.1).val + i.2.val) q14
   let q16 := q11 + q15
   let q17 := Nat.card (Fin q9)
   let q18 := Nat.card (I × Fin s)
   let q19 := q17 + q18
   let q20 := width (Fin q9)
   let q21 := q20 + width Bool
   let q22 := sortCost q19 q21
   let q23 := 2 ^ shield 80 * q22
   let q24 := q16 + q23
   have q25 := @Finite.of_fintype (Fin s) (Fin.fintype s)
   let q26 := tally fun (i : Fin s) => OfNat.ofNat (nat_lit 0)
   let q27 := q24 + tally fun (i : I) => q26
   let q28 := q8 + q27
   have q29 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q28))
   have q30 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q31 := Oom.fuse_right _ _ _ _ _ _ q30 (Oom.L y) (Int.ofNat 4) (Int.negSucc 3) rfl
   have q32 := Oom.fuse_right _ _ _ _ _ _ q31 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
   let q33 := Oom.L q8
   have q34 := Oom.fuse_left _ _ _ _ _ _ q32 q33 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q35 := Oom.L q28
   have q36 := Oom.fuse_cancel _ _ _ _ _ _ q34 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 1) (Int.ofNat 158) (Int.negSucc 156) rfl
   have q38 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q39 := Oom.fuse_both _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 3) (Int.ofNat 3) (Int.negSucc 0) rfl
   have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.negSucc 156) (Int.ofNat 190) (Int.ofNat 33) rfl
   have q43 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 467)
   have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L y) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 33) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q48 := fun (q46 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L y) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 500)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ ypos (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ _ _ _ rfl) q46)
   have q49 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 500))
   have q50 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 499) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 500)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 500)))
   have q51 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.V (shield 500)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
   have q53 := Oom.fuse_pos _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q50
   have q54 := Oom.fuse_left _ _ _ _ _ _ q30 (Oom.V (shield 500)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 (Oom.L (2 ^ shield 500)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
   have q57 := Oom.fuse_neg _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q53
   have q58 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 500)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 500)) Oom.dotZ)))) _ q49 q57
   have q59 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L (2 ^ shield 500)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
   have q61 := Oom.fuse_pos _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q58)
   have q62 := Oom.fuse_left _ _ _ _ _ _ q30 (Oom.L (2 ^ shield 500)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L y) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
   have q65 := Oom.fuse_neg _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q61
   have q66 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q48 q65)
   have q67 := Oom.fuse_pos _ _ _ _ _ _ q45 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q68 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
   have q69 := Oom.fuse_right _ _ _ _ _ _ q30 (Oom.L y) (Int.ofNat 3) (Int.negSucc 2) rfl
   have q70 := Oom.fuse_right _ _ _ _ _ _ q69 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
   let q71 := Oom.L q7
   have q72 := Oom.fuse_left _ _ _ _ _ _ q70 q71 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 q33 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.ofNat 190) (Int.negSucc 189) rfl
   have q75 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 2) (Int.ofNat 3) rfl
   have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q71 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.negSucc 189) (Int.ofNat 190) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q80 := Oom.L q6
   have q83 := fun (q79 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q71 (Oom.dot (Int.ofNat 1) q80 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 120)) Oom.dotZ))))) (q81 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q71 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q7)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q71 _ _ _ (@Oom.Order.step _ _ _ q80 _ _ rfl) rfl) q79) q81
   have q84 := Oom.fuse_left _ _ _ _ _ _ q70 (Oom.L (2 ^ shield 120)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q85 := Oom.fuse_left _ _ _ _ _ _ q84 q80 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q71 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 190) (Int.negSucc 189) (@Eq.refl ℤ (Int.negSucc 189))
   have q88 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 120))
   have q89 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 120) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 120)) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (shield_eq 120)))
   have q90 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.V (shield 120)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.negSucc 119) (Int.ofNat 120) (Int.ofNat 0) rfl
   have q92 := Oom.fuse_pos _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q89
   have q93 := Oom.fuse_left _ _ _ _ _ _ q30 (Oom.V (shield 120)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 (Oom.L (2 ^ shield 120)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 0) (Int.ofNat 120) (Int.negSucc 119) (@Eq.refl ℤ (Int.negSucc 119))
   have q96 := Oom.fuse_neg _ _ _ _ _ _ q95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q92
   have q97 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 120)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 120)) Oom.dotZ)))) _ q88 q96
   have q98 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L (2 ^ shield 120)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.negSucc 119) (Int.ofNat 120) (Int.ofNat 0) rfl
   have q100 := Oom.fuse_pos _ _ _ _ _ _ q99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q97)
   let q102 := 2 ^ shield 64 * (1 + Nat.card I)
   let q103 := Nat.clog 2 (Nat.card I)
   let q104 := 1 + q103
   let q105 := q104 ^ 2
   let q106 := q102 * q105
   let q107 := q104 + q5
   let q108 := Oom.L (q106 * q107)
   let q109 := Oom.L q107
   let q110 := Oom.L q106
   have q113 := fun (q101 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q108 (Oom.dot (Int.ofNat 1) q109 (Oom.dot (Int.ofNat 1) q110 Oom.dotZ))))) (q111 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q108 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q106 q107 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q108 _ _ _ (@Oom.Order.step _ _ q110 q109 _ _ rfl) rfl) q101) q111
   have q114 := Oom.fuse_left _ _ _ _ _ _ q70 q110 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q115 := Oom.fuse_left _ _ _ _ _ _ q114 q109 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 q108 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 70) (Int.negSucc 69) (@Eq.refl ℤ (Int.negSucc 69))
   have q118 := Oom.fuse_both _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q119 := Oom.fuse_left _ _ _ _ _ _ q118 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q120 := Oom.fuse_left _ _ _ _ _ _ q119 q110 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q109 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.negSucc 69) (Int.ofNat 3) (Int.negSucc 66) rfl
   have q123 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 1) (Int.ofNat 2) rfl
   have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q125 := Oom.fuse_cancel _ _ _ _ _ _ q124 q110 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.negSucc 66) (Int.ofNat 67) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q128 := Oom.L q105
   let q129 := Oom.L q102
   have q132 := fun (q127 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q110 (Oom.dot (Int.ofNat 1) q128 (Oom.dot (Int.ofNat 1) q129 Oom.dotZ))))) (q130 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q110 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q106)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q110 _ _ _ (@Oom.Order.step _ _ q129 q128 _ _ rfl) rfl) q127) q130
   have q133 := Oom.fuse_right _ _ _ _ _ _ q30 (Oom.L y) (Int.ofNat 2) (Int.negSucc 1) rfl
   have q134 := Oom.fuse_right _ _ _ _ _ _ q133 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q135 := Oom.fuse_left _ _ _ _ _ _ q134 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q136 := Oom.fuse_left _ _ _ _ _ _ q135 q128 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 67) (Int.negSucc 66) rfl
   have q139 := Oom.fuse_left _ _ _ _ _ _ q123 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q140 := Oom.fuse_left _ _ _ _ _ _ q139 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 q128 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.negSucc 66) (Int.ofNat 2) (Int.negSucc 64) (@Eq.refl ℤ (Int.negSucc 64))
   let q144 := Oom.L (1 + Nat.card I)
   have q147 := fun (q143 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q129 (Oom.dot (Int.ofNat 1) q144 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 64)) Oom.dotZ))))) (q145 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q129 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q102)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q129 _ _ _ (@Oom.Order.step _ _ _ q144 _ _ rfl) rfl) q143) q145
   have q148 := Oom.fuse_right _ _ _ _ _ _ q30 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q149 := Oom.fuse_left _ _ _ _ _ _ q148 (Oom.L (2 ^ shield 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q150 := Oom.fuse_left _ _ _ _ _ _ q149 q144 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 q129 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0) (Int.ofNat 65) (Int.negSucc 64) rfl
   have q153 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q154 := Oom.fuse_left _ _ _ _ _ _ q153 (Oom.L (2 ^ shield 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q144 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.negSucc 64) (Int.ofNat 1) (Int.negSucc 63) (@Eq.refl ℤ (Int.negSucc 63))
   have q157 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 64))
   have q158 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 64) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 64)) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (shield_eq 64)))
   have q159 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.V (shield 64)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.negSucc 63) (Int.ofNat 64) (Int.ofNat 0) rfl
   have q161 := Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q158
   have q162 := Oom.fuse_left _ _ _ _ _ _ q30 (Oom.V (shield 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 (Oom.L (2 ^ shield 64)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 0) (Int.ofNat 64) (Int.negSucc 63) (@Eq.refl ℤ (Int.negSucc 63))
   have q165 := Oom.fuse_neg _ _ _ _ _ _ q164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q161
   have q166 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 64)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 64)) Oom.dotZ)))) _ q157 q165
   have q167 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L (2 ^ shield 64)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.negSucc 63) (Int.ofNat 64) (Int.ofNat 0) rfl
   have q169 := Oom.fuse_pos _ _ _ _ _ _ q168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q166)
   have q170 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + Nat.card I))
   have q171 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500)
   have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 (Oom.L y) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q174 := Oom.fuse_pos _ _ _ _ _ _ q173 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q177 := fun (q175 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L x) (Oom.dot (Int.negSucc 0) (Oom.L y) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ yx (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ _ _ _ rfl) q175)
   have q178 := Oom.fuse_right _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q179 := Oom.fuse_cancel _ _ _ _ _ _ q178 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q181 := Oom.fuse_pos _ _ _ _ _ _ q180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q174 (Oom.FM.Forward.toHolds _ _ q177)
   have q182 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q185 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   have q186 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q185
   have q187 := Oom.fuse_pos _ _ _ _ _ _ q184 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q181 q186
   have q188 := Oom.fuse_left _ _ _ _ _ _ q148 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q191 := Oom.fuse_neg _ _ _ _ _ _ q190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q187
   let q192 := Oom.L (Nat.card I)
   have q193 := Oom.fuse_left _ _ _ _ _ _ q148 q192 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q196 := Oom.fuse_cancel _ _ _ _ _ _ q153 q192 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q198 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q192 (Oom.dot (Int.ofNat 1) (Oom.L x) Oom.dotZ))) (Oom.Laws.L_leRow _ _ hi)
   have q199 := Oom.fuse_pos _ _ _ _ _ _ q197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q198
   have q200 := Oom.fuse_neg _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q199
   have q201 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q144 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q144
     (Oom.dot (Int.ofNat 1) q192 Oom.dotZ)))) _ (And.left q170) q191 q200
   have q202 := Oom.fuse_pos _ _ _ _ _ _ q156 rfl rfl rfl true _ q169 (Oom.FM.Forward.toHolds _ _ q201)
   have q203 := Oom.fuse_neg _ _ _ _ _ _ q152 rfl rfl rfl false false q202
   have q204 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 566)
   have q205 := Oom.fuse_cancel _ _ _ _ _ _ q204 (Oom.L y) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q206 := Oom.fuse_both _ _ _ _ _ _ q205 Oom.dotU (Int.negSucc 65) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q207 := Oom.fuse_pos _ _ _ _ _ _ q206 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q208 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.negSucc 65) (Int.ofNat 0) (Int.negSucc 65) rfl
   have q209 := Oom.fuse_pos _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q207 (Oom.FM.Forward.toHolds _ _ q177)
   have q210 := Oom.fuse_cancel _ _ _ _ _ _ q148 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.negSucc 0) (Int.ofNat 65) (Int.negSucc 65) rfl
   have q212 := Oom.fuse_neg _ _ _ _ _ _ q211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q209
   have q213 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q147 q203 q212)
   have q214 := Oom.fuse_cancel _ _ _ _ _ _ q153 q129 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.negSucc 64) (Int.ofNat 65) (Int.ofNat 0) rfl
   have q216 := Oom.fuse_pos _ _ _ _ _ _ q215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q213
   have q217 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q105) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
   have q218 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
   have q219 := Oom.fuse_right _ _ _ _ _ _ q218 (Oom.L y) (Int.ofNat 2) (Int.negSucc 0) rfl
   let q220 := Oom.L q104
   have q221 := Oom.fuse_left _ _ _ _ _ _ q219 q220 (Int.ofNat 2) (Int.ofNat 1) rfl
   have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 q128 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q224 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q104))
   have q225 := Oom.fuse_right _ _ _ _ _ _ q30 (Oom.L y) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q226 := Oom.fuse_left _ _ _ _ _ _ q225 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 q220 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q229 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q232 := Oom.fuse_pos _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q174 q186
   have q233 := Oom.fuse_neg _ _ _ _ _ _ q228 rfl rfl rfl false false q232
   have q234 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 0) (Int.ofNat 1) rfl
   let q235 := Oom.L (Nat.clog 2 x)
   have q236 := Oom.fuse_cancel _ _ _ _ _ _ q234 q235 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q238 := Oom.dot (Int.ofNat 1) (Oom.L y) Oom.dotZ
   have q239 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q235 q238)) (Oom.Laws.L_leRow _ _ hc)
   have q240 := Oom.fuse_pos _ _ _ _ _ _ q237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q239
   have q241 := Oom.fuse_left _ _ _ _ _ _ q225 q235 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q242 := Oom.L q103
   have q243 := Oom.fuse_cancel _ _ _ _ _ _ q241 q242 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q245 := Oom.fuse_neg _ _ _ _ _ _ q244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q240
   have q246 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q242 (Oom.dot (Int.ofNat 1) q235 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ hi)) q245
   have q247 := Oom.fuse_cancel _ _ _ _ _ _ q234 q242 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q249 := Oom.fuse_pos _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q246)
   have q250 := Oom.fuse_left _ _ _ _ _ _ q225 q242 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 q220 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q253 := Oom.fuse_neg _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q249
   let q254 := Oom.dot (Int.ofNat 1) q242 Oom.dotZ
   have q255 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q220 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q220 q254))) _ q224 q233 q253
   have q256 := Oom.fuse_cancel _ _ _ _ _ _ q234 q220 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q258 := Oom.fuse_pos _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q255)
   have q259 := Oom.fuse_neg _ _ _ _ _ _ q223 rfl rfl rfl false false q258
   have q260 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1003)
   have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 (Oom.L y) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.negSucc 2) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q263 := Oom.fuse_pos _ _ _ _ _ _ q262 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q264 := Oom.fuse_cancel _ _ _ _ _ _ q133 q128 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
   have q266 := Oom.fuse_neg _ _ _ _ _ _ q265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q263
   have q267 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q128 (Oom.dot (Int.ofNat 2) q220 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q128 Oom.dotZ))) _ q217 q259 q266
   have q268 := Oom.fuse_pos _ _ _ _ _ _ q142 rfl rfl rfl true _ q216 (Oom.FM.Forward.toHolds _ _ q267)
   have q269 := Oom.fuse_neg _ _ _ _ _ _ q138 rfl rfl rfl false false q268
   have q270 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1568)
   have q271 := Oom.fuse_cancel _ _ _ _ _ _ q270 (Oom.L y) (Int.negSucc 2) (Int.ofNat 1) rfl
   have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.negSucc 67) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q273 := Oom.fuse_pos _ _ _ _ _ _ q272 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q274 := Oom.fuse_both _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 2) rfl
   have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.negSucc 67) (Int.ofNat 0) (Int.negSucc 67) rfl
   have q277 := Oom.fuse_pos _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q273 (Oom.FM.Forward.toHolds _ _ q177)
   have q278 := Oom.fuse_cancel _ _ _ _ _ _ q134 q110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.negSucc 0) (Int.ofNat 67) (Int.negSucc 67) (@Eq.refl ℤ (Int.negSucc 67))
   have q280 := Oom.fuse_neg _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q277
   have q281 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q132 q269 q280)
   have q282 := Oom.fuse_pos _ _ _ _ _ _ q126 rfl rfl rfl true _ Oom.miss_zero q281
   have q283 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q107))
   have q284 := Oom.fuse_left _ _ _ _ _ _ q225 q220 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q285 := Oom.fuse_cancel _ _ _ _ _ _ q284 q109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q287 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q288 := Oom.fuse_pos _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q255)
   have q289 := Oom.fuse_neg _ _ _ _ _ _ q286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q288
   have q290 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
   have q291 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 501)
   have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 (Oom.L y) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q294 := Oom.fuse_pos _ _ _ _ _ _ q293 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q295 := Oom.fuse_left _ _ _ _ _ _ q30 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q296 := Oom.fuse_cancel _ _ _ _ _ _ q295 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q298 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q300 := Oom.fuse_pos _ _ _ _ _ _ q299 rfl rfl rfl true _ Oom.miss_zero q186
   have q301 := Oom.fuse_neg _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q300
   have q302 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q301
   have q303 := Oom.fuse_cancel _ _ _ _ _ _ q229 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q305 := Oom.fuse_pos _ _ _ _ _ _ q304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q294 (Oom.FM.Forward.toHolds _ _ q302)
   have q306 := Oom.fuse_left _ _ _ _ _ _ q225 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q307 := Oom.L q5
   have q308 := Oom.fuse_cancel _ _ _ _ _ _ q306 q307 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q310 := Oom.fuse_neg _ _ _ _ _ _ q309 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q305
   let q311 := Nat.clog 2 s
   let q312 := max q311 (Nat.clog 2 1)
   let q313 := q312 + 1
   have q314 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q313))
   have q315 := Oom.fuse_left _ _ _ _ _ _ q225 (Oom.L s) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q316 := Oom.L q311
   have q317 := Oom.fuse_cancel _ _ _ _ _ _ q315 q316 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q319 := Oom.fuse_cancel _ _ _ _ _ _ q234 (Oom.L s) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q321 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L s) q238)) (Oom.Laws.L_leRow _ _ hs)
   have q322 := Oom.fuse_pos _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q321
   have q323 := Oom.fuse_neg _ _ _ _ _ _ q318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q322
   have q324 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q316 (Oom.dot (Int.ofNat 1) (Oom.L s) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.C.self s)) q323
   have q325 := Oom.fuse_cancel _ _ _ _ _ _ q234 q316 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q326 := Oom.fuse_both _ _ _ _ _ _ q325 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q327 := Oom.fuse_pos _ _ _ _ _ _ q326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q324)
   have q328 := Oom.fuse_left _ _ _ _ _ _ q225 q316 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q329 := Oom.L q312
   have q330 := Oom.fuse_cancel _ _ _ _ _ _ q328 q329 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q332 := Oom.fuse_neg _ _ _ _ _ _ q331 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q327
   have q333 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q334 := Oom.fuse_left _ _ _ _ _ _ q30 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q335 := Oom.fuse_cancel _ _ _ _ _ _ q334 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q337 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q339 := Oom.fuse_pos _ _ _ _ _ _ q338 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q340 := Oom.fuse_neg _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q339
   have q341 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q333)) q340
   have q342 := Oom.fuse_cancel _ _ _ _ _ _ q229 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q343 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q344 := Oom.fuse_pos _ _ _ _ _ _ q343 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q294 (Oom.FM.Forward.toHolds _ _ q341)
   have q345 := Oom.fuse_left _ _ _ _ _ _ q225 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q346 := Oom.fuse_cancel _ _ _ _ _ _ q345 q329 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q348 := Oom.fuse_neg _ _ _ _ _ _ q347 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q344
   have q349 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q329 (Oom.dot (Int.ofNat 1) q316 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q329
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q312)) q332 q348
   have q350 := Oom.fuse_cancel _ _ _ _ _ _ q234 q329 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q352 := Oom.fuse_pos _ _ _ _ _ _ q351 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q349)
   have q353 := Oom.fuse_left _ _ _ _ _ _ q225 q329 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q354 := Oom.L q313
   have q355 := Oom.fuse_cancel _ _ _ _ _ _ q353 q354 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q357 := Oom.fuse_neg _ _ _ _ _ _ q356 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q352
   have q358 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q354 (Oom.dot (Int.ofNat 1) q329 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q354
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q314 q357 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q238 _ q226 q354 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q232)
   have q359 := Oom.fuse_cancel _ _ _ _ _ _ q234 q354 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q361 := Oom.fuse_pos _ _ _ _ _ _ q360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q358)
   have q362 := Oom.fuse_left _ _ _ _ _ _ q225 q354 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q363 := Oom.L q4
   have q364 := Oom.fuse_cancel _ _ _ _ _ _ q362 q363 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q366 := Oom.fuse_neg _ _ _ _ _ _ q365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q361
   have q367 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q363 (Oom.dot (Int.ofNat 1) q354 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q4 _ (@Oom.C.add s _)) q366
   have q368 := Oom.fuse_cancel _ _ _ _ _ _ q234 q363 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q370 := Oom.fuse_pos _ _ _ _ _ _ q369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q367)
   have q371 := Oom.fuse_left _ _ _ _ _ _ q225 q363 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q372 := Oom.fuse_cancel _ _ _ _ _ _ q371 q307 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q374 := Oom.fuse_neg _ _ _ _ _ _ q373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q370
   let q375 := Oom.dot (Int.ofNat 1) q363 Oom.dotZ
   have q376 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q307 (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q307 q375))) _ q290 q310 q374
   have q377 := Oom.fuse_cancel _ _ _ _ _ _ q234 q307 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q379 := Oom.fuse_pos _ _ _ _ _ _ q378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q376)
   have q380 := Oom.fuse_left _ _ _ _ _ _ q225 q307 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 q109 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q383 := Oom.fuse_neg _ _ _ _ _ _ q382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q379
   have q384 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q109 (Oom.dot (Int.ofNat 1) q220 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q109
     (Oom.dot (Int.ofNat 1) q307 Oom.dotZ)))) _ q283 q289 q383
   have q385 := Oom.fuse_pos _ _ _ _ _ _ q122 rfl rfl rfl true _ q282 (Oom.FM.Forward.toHolds _ _ q384)
   have q386 := Oom.fuse_neg _ _ _ _ _ _ q117 rfl rfl rfl false false q385
   have q387 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 2071)
   have q388 := Oom.fuse_cancel _ _ _ _ _ _ q387 (Oom.L y) (Int.negSucc 3) (Int.ofNat 1) rfl
   have q389 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.negSucc 70) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q390 := Oom.fuse_pos _ _ _ _ _ _ q389 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q391 := Oom.fuse_both _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 2) (Int.negSucc 0) (Int.negSucc 3) rfl
   have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.negSucc 70) (Int.ofNat 0) (Int.negSucc 70) rfl
   have q394 := Oom.fuse_pos _ _ _ _ _ _ q393 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q390 (Oom.FM.Forward.toHolds _ _ q177)
   have q395 := Oom.fuse_cancel _ _ _ _ _ _ q70 q108 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q396 := Oom.fuse_both _ _ _ _ _ _ q395 Oom.dotU (Int.negSucc 0) (Int.ofNat 70) (Int.negSucc 70) (@Eq.refl ℤ (Int.negSucc 70))
   have q397 := Oom.fuse_neg _ _ _ _ _ _ q396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q394
   have q398 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q113 q386 q397)
   have q399 := Oom.fuse_cancel _ _ _ _ _ _ q76 q108 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q400 := Oom.fuse_both _ _ _ _ _ _ q399 Oom.dotU (Int.negSucc 69) (Int.ofNat 70) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q401 := Oom.fuse_pos _ _ _ _ _ _ q400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q398
   have q402 := Oom.fuse_left _ _ _ _ _ _ q70 q108 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q403 := Oom.fuse_cancel _ _ _ _ _ _ q402 q80 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.ofNat 0) (Int.ofNat 70) (Int.negSucc 69) (@Eq.refl ℤ (Int.negSucc 69))
   have q405 := Oom.fuse_neg _ _ _ _ _ _ q404 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q401
   have q406 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.ofNat 1) q108 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q6 _ (@Oom.eq_le q6 _ rfl)) q405
   have q407 := Oom.fuse_left _ _ _ _ _ _ q76 (Oom.L (2 ^ shield 120)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 q80 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.negSucc 189) (Int.ofNat 70) (Int.negSucc 119) (@Eq.refl ℤ (Int.negSucc 119))
   have q410 := Oom.fuse_pos _ _ _ _ _ _ q409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q100 (Oom.FM.Forward.toHolds _ _ q406)
   have q411 := Oom.fuse_neg _ _ _ _ _ _ q87 rfl rfl rfl false false q410
   have q412 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 2191)
   have q413 := Oom.fuse_cancel _ _ _ _ _ _ q412 (Oom.L y) (Int.negSucc 3) (Int.ofNat 1) rfl
   have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.negSucc 190) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q415 := Oom.fuse_pos _ _ _ _ _ _ q414 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q416 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.negSucc 190) (Int.ofNat 0) (Int.negSucc 190) rfl
   have q417 := Oom.fuse_pos _ _ _ _ _ _ q416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q415 (Oom.FM.Forward.toHolds _ _ q177)
   have q418 := Oom.fuse_cancel _ _ _ _ _ _ q70 q71 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q419 := Oom.fuse_both _ _ _ _ _ _ q418 Oom.dotU (Int.negSucc 0) (Int.ofNat 190) (Int.negSucc 190) (@Eq.refl ℤ (Int.negSucc 190))
   have q420 := Oom.fuse_neg _ _ _ _ _ _ q419 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q417
   have q421 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q83 q411 q420)
   have q422 := Oom.fuse_pos _ _ _ _ _ _ q78 rfl rfl rfl true _ Oom.miss_zero q421
   have q423 := Oom.fuse_neg _ _ _ _ _ _ q74 rfl rfl rfl false false q422
   let q424 := Nat.card I * peak fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
   have q425 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q424))
   have q427 := Oom.Laws.L_leRow _ _ (peak_le (fun (q426 : I) => Nat.le_refl (0 + 0)))
   have q428 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
   have q429 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q430 := Oom.fuse_pos _ _ _ _ _ _ q429 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q431 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q430
   have q432 := Oom.fuse_cancel _ _ _ _ _ _ q334 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q434 := Oom.fuse_neg _ _ _ _ _ _ q433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q339
   have q435 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q428) q434 q431
   have q436 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q438 := Oom.fuse_pos _ _ _ _ _ _ q437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q435)
   have q439 := Oom.fuse_left _ _ _ _ _ _ q30 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q440 := Oom.L (peak fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
   have q441 := Oom.fuse_cancel _ _ _ _ _ _ q439 q440 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q443 := Oom.fuse_neg _ _ _ _ _ _ q442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q438
   have q444 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q440 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0))) Oom.dotZ)))) _ q427 q443
   have q445 := Oom.fuse_cancel _ _ _ _ _ _ q38 q440 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q446 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q447 := Oom.fuse_pos _ _ _ _ _ _ q446 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q444)
   let q448 := Oom.L q424
   let q449 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q448 Oom.dotZ)
   have q450 := Oom.FM.Forward.constImp (Oom.Miss false q449) _ q447
   have q451 := Oom.FM.Forward.lift2 (Oom.Miss false q449) _ _ (And.right q425) (@Oom.FM.Forward.trivialImp _) q450
   have q452 := Oom.fuse_cancel _ _ _ _ _ _ q38 q448 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q454 := Oom.fuse_pos _ _ _ _ _ _ q453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q451)
   have q455 := Oom.fuse_left _ _ _ _ _ _ q30 q448 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q456 := @Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => 0 + 0))
   have q457 := Oom.fuse_cancel _ _ _ _ _ _ q455 q456 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q459 := Oom.fuse_neg _ _ _ _ _ _ q458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q454
   have q460 := @Oom.sum_bound I (Fintype.ofFinite I) (fun i => 0 + 0)
   have q461 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q456 (Oom.dot (Int.ofNat 1) q448 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q460) q459
   have q462 := Oom.fuse_cancel _ _ _ _ _ _ q38 q456 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q464 := Oom.fuse_pos _ _ _ _ _ _ q463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q461)
   have q465 := Oom.fuse_left _ _ _ _ _ _ q30 q456 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q466 := Oom.L (tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
   have q467 := Oom.fuse_cancel _ _ _ _ _ _ q465 q466 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q468 := Oom.fuse_both _ _ _ _ _ _ q467 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q469 := Oom.fuse_neg _ _ _ _ _ _ q468 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q464
   have q470 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q466 (Oom.dot (Int.ofNat (nat_lit 1)) q456 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q469
   have q471 := Oom.fuse_cancel _ _ _ _ _ _ q38 q466 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q472 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q473 := Oom.fuse_pos _ _ _ _ _ _ q472 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q470)
   have q474 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 190) Oom.dotU (Oom.dot (Int.negSucc 0) q33 (Oom.dot (Int.ofNat 1) (Oom.L x) (Oom.dot (Int.ofNat 3) (Oom.L y) Oom.dotZ))))) _ q473
   have q475 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q33 (Oom.dot (Int.ofNat 1) q71 Oom.dotZ)))) _ _ (And.right q68) q423 q474
   have q476 := Oom.fuse_pos _ _ _ _ _ _ q42 rfl rfl rfl true _ q67 (Oom.FM.Forward.toHolds _ _ q475)
   have q477 := Oom.fuse_neg _ _ _ _ _ _ q37 rfl rfl rfl false false q476
   have q478 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 3) (Int.ofNat 4) rfl
   have q479 := Oom.fuse_cancel _ _ _ _ _ _ q478 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
   let q480 := Oom.L q27
   have q481 := Oom.fuse_cancel _ _ _ _ _ _ q479 q480 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.negSucc 156) (Int.ofNat 157) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q483 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q27))
   have q484 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q24))
   have q485 := Oom.fuse_both _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 3) (Int.ofNat 2) (Int.negSucc 1) rfl
   have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
   let q487 := Oom.L q16
   have q488 := Oom.fuse_cancel _ _ _ _ _ _ q486 q487 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q489 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.negSucc 155) (Int.ofNat 11) (Int.negSucc 144) (@Eq.refl ℤ (Int.negSucc 144))
   have q490 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1145)
   have q491 := Oom.fuse_cancel _ _ _ _ _ _ q490 (Oom.L y) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q492 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.negSucc 144) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q493 := Oom.fuse_pos _ _ _ _ _ _ q492 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q494 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q16))
   let q496 := peak fun (i : I × Fin s) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) =>
     (Seg.offset (fun (i : I) => (false, s_1.1 i)) i.1).val) (span fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => i.2.val) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 32) * max (span fun (s_1 : (I → Fin
     (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => (Seg.offset (fun (i : I) => (false, s_1.1 i)) i.1).val + i.2.val) q14
   let q497 := Oom.L (q18 * q496)
   let q498 := Oom.L q496
   let q499 := Oom.L q18
   have q502 := fun (q495 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q497 (Oom.dot (Int.ofNat 1) q498 (Oom.dot (Int.ofNat 1) q499 Oom.dotZ))))) (q500 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q497 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q18 q496 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q497 _ _ _ (@Oom.Order.step _ _ q499 q498 _ _ rfl) rfl) q495) q500
   have q503 := Oom.fuse_left _ _ _ _ _ _ q134 q499 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q504 := Oom.fuse_left _ _ _ _ _ _ q503 q498 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q505 := Oom.fuse_cancel _ _ _ _ _ _ q504 q497 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q506 := Oom.fuse_both _ _ _ _ _ _ q505 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
   have q507 := Oom.fuse_both _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q508 := Oom.fuse_left _ _ _ _ _ _ q507 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q509 := Oom.fuse_left _ _ _ _ _ _ q508 q499 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q510 := Oom.fuse_cancel _ _ _ _ _ _ q509 q498 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q511 := Oom.fuse_both _ _ _ _ _ _ q510 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) rfl
   have q512 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod I (Fin s)))
   have q513 := Oom.fuse_right _ _ _ _ _ _ q225 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
   let q514 := Nat.card (Fin s)
   let q515 := Nat.card I * q514
   let q516 := Oom.L q515
   have q517 := Oom.fuse_left _ _ _ _ _ _ q513 q516 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q518 := Oom.fuse_cancel _ _ _ _ _ _ q517 q499 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q519 := Oom.fuse_both _ _ _ _ _ _ q518 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q521 := Oom.L q514
   have q524 := fun (q520 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q516 (Oom.dot (Int.ofNat 1) q521 (Oom.dot (Int.ofNat 1) q192 Oom.dotZ))))) (q522 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q516 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q515)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q516 _ _ _ (@Oom.Order.step _ _ q192 q521 _ _ rfl) rfl) q520) q522
   have q525 := Oom.fuse_left _ _ _ _ _ _ q513 q192 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q526 := Oom.fuse_left _ _ _ _ _ _ q525 q521 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q527 := Oom.fuse_cancel _ _ _ _ _ _ q526 q516 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q528 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q529 := Oom.fuse_left _ _ _ _ _ _ q234 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q530 := Oom.fuse_left _ _ _ _ _ _ q529 q192 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q531 := Oom.fuse_cancel _ _ _ _ _ _ q530 q521 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q532 := Oom.fuse_both _ _ _ _ _ _ q531 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q533 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin s))
   have q534 := Oom.fuse_cancel _ _ _ _ _ _ q315 q521 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q536 := Oom.fuse_neg _ _ _ _ _ _ q535 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q322
   have q537 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q521 (Oom.dot (Int.ofNat 1) (Oom.L s) Oom.dotZ)))) _ q533 q536
   have q538 := Oom.fuse_pos _ _ _ _ _ _ q532 rfl rfl rfl true _ q199 (Oom.FM.Forward.toHolds _ _ q537)
   have q539 := Oom.fuse_neg _ _ _ _ _ _ q528 rfl rfl rfl false false q538
   have q540 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1001)
   have q541 := Oom.fuse_cancel _ _ _ _ _ _ q540 (Oom.L y) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q542 := Oom.fuse_both _ _ _ _ _ _ q541 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q543 := Oom.fuse_pos _ _ _ _ _ _ q542 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q544 := Oom.fuse_both _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
   have q545 := Oom.fuse_cancel _ _ _ _ _ _ q544 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q546 := Oom.fuse_both _ _ _ _ _ _ q545 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q547 := Oom.fuse_pos _ _ _ _ _ _ q546 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q543 (Oom.FM.Forward.toHolds _ _ q177)
   have q548 := Oom.fuse_cancel _ _ _ _ _ _ q513 q516 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q550 := Oom.fuse_neg _ _ _ _ _ _ q549 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q547
   have q551 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q524 q539 q550)
   have q552 := Oom.fuse_cancel _ _ _ _ _ _ q234 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q553 := Oom.fuse_cancel _ _ _ _ _ _ q552 q516 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q554 := Oom.fuse_both _ _ _ _ _ _ q553 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q555 := Oom.fuse_pos _ _ _ _ _ _ q554 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q551
   have q556 := Oom.fuse_neg _ _ _ _ _ _ q519 rfl rfl rfl false false q555
   have q557 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q499 (Oom.dot (Int.ofNat 1) q516 Oom.dotZ)))) _ q512 q556
   have q558 := Oom.fuse_cancel _ _ _ _ _ _ q552 q499 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q559 := Oom.fuse_both _ _ _ _ _ _ q558 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q560 := Oom.fuse_pos _ _ _ _ _ _ q559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q557)
   have q586 := fun (q561 : I × Fin s) => have q565 := (fun (q562 : (I → Fin (s + 1)) × (Fin w → Bool)) => have q563 := (@Oom.fin_lt q13 (Seg.offset (fun i => (false, q562.1 i)) q561.1) :); (Nat.le_trans (Nat.le_of_lt q563)
     (Nat.le_refl q13) :) :); have q566 := (Oom.Push.add _ _ _ _ (peak_le q565) (Nat.le_refl 1) :); have q567 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) =>
     (Seg.offset (fun (i : I) => (false, s_1.1 i)) q561.1).val) + OfNat.ofNat (nat_lit 1))) :); have q568 := (Oom.eq_le (span fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => (Seg.offset (fun (i : I) =>
     (false, s_1.1 i)) q561.1).val) _ q567 :); have q570 := (Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt s q561.2)) (Nat.le_refl s) :); have q571 := (fun (q569 : (I → Fin (s + 1)) × (Fin w → Bool)) => q570 :); have q572 := (Oom.Push.add _ _ _ _
     (peak_le q571) (Nat.le_refl 1) :); have q573 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => q561.2.val) + OfNat.ofNat (nat_lit 1))) :);
     have q574 := (Oom.eq_le (span fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => q561.2.val) _ q573 :); have q575 := (Oom.Push.maxi _ _ _ _ (Nat.le_trans q568 (Oom.Push.cLog _ _ q566)) (Nat.le_trans q574
     (Oom.Push.cLog _ _ q572)) :); have q576 := (Oom.Push.add _ _ _ _ (Nat.le_refl (0 + 0 + 0)) (Oom.Push.mul _ _ _ _ (Nat.le_refl 16) q575) :); have q580 := (fun (q577 : (I → Fin (s + 1)) × (Fin w → Bool)) => have q578 := (@Oom.fin_lt q13
     (Seg.offset (fun i => (false, q577.1 i)) q561.1) :); have q579 := (Nat.le_trans (Nat.le_of_lt q578) (Nat.le_refl q13) :); (Oom.Push.add _ _ _ _ q579 q570 :) :); have q581 := (Oom.Push.add _ _ _ _ (peak_le q580) (Nat.le_refl 1) :);
     have q582 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => (Seg.offset (fun (i : I) => (false, s_1.1 i)) q561.1).val + q561.2.val) + OfNat.ofNat
     (nat_lit 1))) :); have q583 := (Oom.eq_le (span fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => (Seg.offset (fun (i : I) => (false, s_1.1 i)) q561.1).val + q561.2.val) _ q582 :);
     have q584 := (Oom.Push.maxi _ _ _ _ (Nat.le_trans q583 (Oom.Push.cLog _ _ q581)) (Nat.le_refl q14) :); (Oom.Push.add _ _ _ _ (Oom.Push.add _ _ _ _ q576 (Nat.le_refl 0)) (Oom.Push.mul _ _ _ _ (Nat.le_refl 32) q584) :)
   let q587 := Nat.clog 2 (q13 + 1)
   let q588 := max q587 q4
   let q589 := 16 * q588
   let q590 := 0 + 0 + 0 + q589
   let q591 := q590 + 0
   let q592 := q13 + s
   let q593 := Nat.clog 2 (q592 + 1)
   let q594 := max q593 q14
   let q595 := 32 * q594
   let q596 := q591 + q595
   have q597 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q596))
   have q598 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
   have q599 := Oom.fuse_cancel _ _ _ _ _ _ q598 (Oom.L y) (Int.negSucc 0) (Int.ofNat 1) rfl
   let q600 := Oom.L q591
   have q601 := Oom.fuse_cancel _ _ _ _ _ _ q599 q600 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q602 := Oom.fuse_both _ _ _ _ _ _ q601 Oom.dotU (Int.negSucc 9) (Int.ofNat 8) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
   have q603 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q591))
   have q604 := And.right (And.right (@Oom.Laws.L_add_up _ q589 q590 rfl))
   let q606 := Oom.L q589
   let q607 := Oom.L q588
   have q610 := fun (q605 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q606 (Oom.dot (Int.ofNat 1) q607 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ))))) (q608 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q606 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q589)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q606 _ _ _ (@Oom.Order.step _ _ _ q607 _ _ rfl) rfl) q605) q608
   have q611 := Oom.fuse_left _ _ _ _ _ _ q225 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q612 := Oom.fuse_left _ _ _ _ _ _ q611 q607 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q613 := Oom.fuse_cancel _ _ _ _ _ _ q612 q606 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q614 := Oom.fuse_both _ _ _ _ _ _ q613 Oom.dotU (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
   let q615 := Nat.clog 2 q13
   let q616 := max q615 (Nat.clog 2 1)
   let q617 := q616 + 1
   have q618 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q617))
   let q619 := Nat.clog 2 (Nat.card I * (s + 1))
   let q620 := max q619 (Nat.clog 2 1)
   let q621 := q620 + 1
   have q622 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q621))
   let q623 := Oom.L (q103 + q4)
   have q624 := Oom.fuse_cancel _ _ _ _ _ _ q250 q623 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q625 := Oom.fuse_both _ _ _ _ _ _ q624 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q626 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q627 := Oom.fuse_pos _ _ _ _ _ _ q626 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q246)
   have q628 := Oom.fuse_neg _ _ _ _ _ _ q625 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q627
   have q629 := Oom.fuse_cancel _ _ _ _ _ _ q371 q623 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q630 := Oom.fuse_both _ _ _ _ _ _ q629 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q631 := Oom.fuse_neg _ _ _ _ _ _ q630 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q370
   have q632 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q623 q254))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q623 q375))) _ (And.left
     (@Oom.Laws.L_add_up q103 q4 _ rfl)) q628 q631
   have q633 := Oom.fuse_cancel _ _ _ _ _ _ q234 q623 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q634 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q635 := Oom.fuse_pos _ _ _ _ _ _ q634 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q632)
   have q636 := Oom.fuse_left _ _ _ _ _ _ q225 q623 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q637 := Oom.L q619
   have q638 := Oom.fuse_cancel _ _ _ _ _ _ q636 q637 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q639 := Oom.fuse_both _ _ _ _ _ _ q638 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q640 := Oom.fuse_neg _ _ _ _ _ _ q639 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q635
   have q641 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q637 (Oom.dot (Int.ofNat 1) q623 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q619 _ (@Oom.C.mul _ _)) q640
   have q642 := Oom.fuse_cancel _ _ _ _ _ _ q234 q637 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q643 := Oom.fuse_both _ _ _ _ _ _ q642 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q644 := Oom.fuse_pos _ _ _ _ _ _ q643 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q641)
   have q645 := Oom.fuse_left _ _ _ _ _ _ q225 q637 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q646 := Oom.L q620
   have q647 := Oom.fuse_cancel _ _ _ _ _ _ q645 q646 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q648 := Oom.fuse_both _ _ _ _ _ _ q647 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q649 := Oom.fuse_neg _ _ _ _ _ _ q648 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q644
   have q650 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 503)
   have q651 := Oom.fuse_cancel _ _ _ _ _ _ q650 (Oom.L y) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q652 := Oom.fuse_both _ _ _ _ _ _ q651 Oom.dotU (Int.negSucc 2) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q653 := Oom.fuse_pos _ _ _ _ _ _ q652 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q654 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 2) rfl
   have q655 := Oom.fuse_pos _ _ _ _ _ _ q654 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q653 (Oom.FM.Forward.toHolds _ _ q341)
   have q656 := Oom.fuse_cancel _ _ _ _ _ _ q345 q646 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q657 := Oom.fuse_both _ _ _ _ _ _ q656 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q658 := Oom.fuse_neg _ _ _ _ _ _ q657 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q655
   have q659 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q646 (Oom.dot (Int.ofNat 1) q637 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q646
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q620)) q649 q658
   have q660 := Oom.fuse_cancel _ _ _ _ _ _ q234 q646 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q661 := Oom.fuse_both _ _ _ _ _ _ q660 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q662 := Oom.fuse_pos _ _ _ _ _ _ q661 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q659)
   have q663 := Oom.fuse_left _ _ _ _ _ _ q225 q646 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q664 := Oom.L q621
   have q665 := Oom.fuse_cancel _ _ _ _ _ _ q663 q664 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q666 := Oom.fuse_both _ _ _ _ _ _ q665 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q667 := Oom.fuse_neg _ _ _ _ _ _ q666 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q662
   have q668 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 502)
   have q669 := Oom.fuse_cancel _ _ _ _ _ _ q668 (Oom.L y) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q670 := Oom.fuse_both _ _ _ _ _ _ q669 Oom.dotU (Int.negSucc 1) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q671 := Oom.fuse_pos _ _ _ _ _ _ q670 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q672 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
   have q673 := Oom.fuse_pos _ _ _ _ _ _ q672 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q671 q186
   have q674 := Oom.fuse_cancel _ _ _ _ _ _ q226 q664 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q675 := Oom.fuse_both _ _ _ _ _ _ q674 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q676 := Oom.fuse_neg _ _ _ _ _ _ q675 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q673
   have q677 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q664 (Oom.dot (Int.ofNat 1) q646 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q664
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q622 q667 q676
   have q678 := Oom.fuse_cancel _ _ _ _ _ _ q234 q664 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q679 := Oom.fuse_both _ _ _ _ _ _ q678 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
   have q680 := Oom.fuse_pos _ _ _ _ _ _ q679 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q677)
   have q681 := Oom.fuse_left _ _ _ _ _ _ q225 q664 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q682 := Oom.L q615
   have q683 := Oom.fuse_cancel _ _ _ _ _ _ q681 q682 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q684 := Oom.fuse_both _ _ _ _ _ _ q683 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q685 := Oom.fuse_neg _ _ _ _ _ _ q684 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q680
   have q686 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q682 (Oom.dot (Int.ofNat 1) q664 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q615 _ (@Oom.C.add _ _)) q685
   have q687 := Oom.fuse_cancel _ _ _ _ _ _ q234 q682 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q688 := Oom.fuse_both _ _ _ _ _ _ q687 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
   have q689 := Oom.fuse_pos _ _ _ _ _ _ q688 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q686)
   have q690 := Oom.fuse_left _ _ _ _ _ _ q225 q682 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q691 := Oom.L q616
   have q692 := Oom.fuse_cancel _ _ _ _ _ _ q690 q691 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q693 := Oom.fuse_both _ _ _ _ _ _ q692 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q694 := Oom.fuse_neg _ _ _ _ _ _ q693 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q689
   have q695 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 504)
   have q696 := Oom.fuse_cancel _ _ _ _ _ _ q695 (Oom.L y) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q697 := Oom.fuse_both _ _ _ _ _ _ q696 Oom.dotU (Int.negSucc 3) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q698 := Oom.fuse_pos _ _ _ _ _ _ q697 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q699 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.negSucc 2) (Int.negSucc 0) (Int.negSucc 3) rfl
   have q700 := Oom.fuse_pos _ _ _ _ _ _ q699 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q698 (Oom.FM.Forward.toHolds _ _ q341)
   have q701 := Oom.fuse_cancel _ _ _ _ _ _ q345 q691 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q702 := Oom.fuse_both _ _ _ _ _ _ q701 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q703 := Oom.fuse_neg _ _ _ _ _ _ q702 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q700
   let q704 := Oom.dot (Int.ofNat 1) q682 Oom.dotZ
   have q705 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q691 q704))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q691 (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q616)) q694 q703
   have q706 := Oom.fuse_cancel _ _ _ _ _ _ q234 q691 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q707 := Oom.fuse_both _ _ _ _ _ _ q706 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
   have q708 := Oom.fuse_pos _ _ _ _ _ _ q707 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q705)
   have q709 := Oom.fuse_left _ _ _ _ _ _ q225 q691 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q710 := Oom.L q617
   have q711 := Oom.fuse_cancel _ _ _ _ _ _ q709 q710 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q712 := Oom.fuse_both _ _ _ _ _ _ q711 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q713 := Oom.fuse_neg _ _ _ _ _ _ q712 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q708
   have q714 := Oom.fuse_cancel _ _ _ _ _ _ q226 q710 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q716 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
   have q717 := Oom.fuse_pos _ _ _ _ _ _ q716 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q653 q186
   have q718 := Oom.fuse_neg _ _ _ _ _ _ q715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q717
   have q719 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q710 (Oom.dot (Int.ofNat 1) q691 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q710
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q618 q713 q718
   have q720 := Oom.fuse_cancel _ _ _ _ _ _ q234 q710 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q721 := Oom.fuse_both _ _ _ _ _ _ q720 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
   have q722 := Oom.fuse_pos _ _ _ _ _ _ q721 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q719)
   have q723 := Oom.fuse_left _ _ _ _ _ _ q225 q710 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q724 := Oom.L q587
   have q725 := Oom.fuse_cancel _ _ _ _ _ _ q723 q724 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q726 := Oom.fuse_both _ _ _ _ _ _ q725 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q727 := Oom.fuse_neg _ _ _ _ _ _ q726 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q722
   have q728 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q724 (Oom.dot (Int.ofNat 1) q710 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q587 _ (@Oom.C.add q13 _)) q727
   have q729 := Oom.fuse_cancel _ _ _ _ _ _ q234 q724 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q730 := Oom.fuse_both _ _ _ _ _ _ q729 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
   have q731 := Oom.fuse_pos _ _ _ _ _ _ q730 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q728)
   have q732 := Oom.fuse_left _ _ _ _ _ _ q225 q724 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q733 := Oom.fuse_cancel _ _ _ _ _ _ q732 q607 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q734 := Oom.fuse_both _ _ _ _ _ _ q733 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q735 := Oom.fuse_neg _ _ _ _ _ _ q734 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q731
   have q736 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
   have q737 := Oom.fuse_cancel _ _ _ _ _ _ q736 (Oom.L y) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q738 := Oom.fuse_cancel _ _ _ _ _ _ q737 q363 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q739 := Oom.fuse_both _ _ _ _ _ _ q738 Oom.dotU (Int.negSucc 3) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q740 := Oom.fuse_pos _ _ _ _ _ _ q739 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q367)
   have q741 := Oom.fuse_cancel _ _ _ _ _ _ q371 q607 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q742 := Oom.fuse_both _ _ _ _ _ _ q741 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q743 := Oom.fuse_neg _ _ _ _ _ _ q742 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q740
   have q744 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q607 (Oom.dot (Int.ofNat 1) q724 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q607 q375))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q588)) q735 q743
   have q745 := Oom.fuse_left _ _ _ _ _ _ q234 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q746 := Oom.fuse_cancel _ _ _ _ _ _ q745 q607 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q747 := Oom.fuse_both _ _ _ _ _ _ q746 Oom.dotU (Int.negSucc 7) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q748 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q749 := Oom.fuse_both _ _ _ _ _ _ q748 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
   have q750 := Oom.fuse_pos _ _ _ _ _ _ q749 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 16 rfl 4 (@Eq.refl Bool true)))
   have q751 := Oom.fuse_pos _ _ _ _ _ _ q747 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q750 (Oom.FM.Forward.toHolds _ _ q744)
   have q752 := Oom.fuse_neg _ _ _ _ _ _ q614 rfl rfl rfl false false q751
   have q753 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 509)
   have q754 := Oom.fuse_cancel _ _ _ _ _ _ q753 (Oom.L y) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.negSucc 8) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q756 := Oom.fuse_pos _ _ _ _ _ _ q755 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q757 := Oom.fuse_cancel _ _ _ _ _ _ q225 q606 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q758 := Oom.fuse_both _ _ _ _ _ _ q757 Oom.dotU (Int.negSucc 0) (Int.ofNat 8) (Int.negSucc 8) rfl
   have q759 := Oom.fuse_neg _ _ _ _ _ _ q758 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q756
   have q760 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q610 q752 q759)
   have q761 := Oom.fuse_cancel _ _ _ _ _ _ q234 q606 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q762 := Oom.fuse_both _ _ _ _ _ _ q761 Oom.dotU (Int.negSucc 7) (Int.ofNat 8) (Int.ofNat 0) rfl
   have q763 := Oom.fuse_pos _ _ _ _ _ _ q762 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q760
   have q764 := Oom.fuse_left _ _ _ _ _ _ q225 q606 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q765 := Oom.L q590
   have q766 := Oom.fuse_cancel _ _ _ _ _ _ q764 q765 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
   have q768 := Oom.fuse_neg _ _ _ _ _ _ q767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q763
   have q769 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
   have q770 := Oom.fuse_cancel _ _ _ _ _ _ q334 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q771 := Oom.fuse_both _ _ _ _ _ _ q770 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q772 := Oom.fuse_neg _ _ _ _ _ _ q771 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q339
   have q773 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q774 := Oom.fuse_pos _ _ _ _ _ _ q773 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q435)
   have q775 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q774
   have q776 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q769) q772 q775
   have q777 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q778 := Oom.fuse_both _ _ _ _ _ _ q777 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q779 := Oom.fuse_pos _ _ _ _ _ _ q778 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q776)
   have q780 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 0) q765 q238))) _ q779
   have q781 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q765 (Oom.dot (Int.ofNat 1) q606 Oom.dotZ)))) _ _ q604 q768 q780
   have q782 := Oom.fuse_cancel _ _ _ _ _ _ q234 q765 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q783 := Oom.fuse_both _ _ _ _ _ _ q782 Oom.dotU (Int.negSucc 7) (Int.ofNat 8) (Int.ofNat 0) rfl
   have q784 := Oom.fuse_pos _ _ _ _ _ _ q783 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q781)
   have q785 := Oom.fuse_left _ _ _ _ _ _ q225 q765 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q786 := Oom.fuse_cancel _ _ _ _ _ _ q785 q600 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q787 := Oom.fuse_both _ _ _ _ _ _ q786 Oom.dotU (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
   have q788 := Oom.fuse_neg _ _ _ _ _ _ q787 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q784
   have q789 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q600 (Oom.dot (Int.ofNat 1) q765 Oom.dotZ)))) _ _ (And.left q603) q788 (@Oom.FM.Forward.constImp _ _ q430)
   have q790 := Oom.fuse_pos _ _ _ _ _ _ q602 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q789)
   have q791 := Oom.fuse_left _ _ _ _ _ _ q225 q600 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q792 := Oom.L q596
   have q793 := Oom.fuse_cancel _ _ _ _ _ _ q791 q792 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q794 := Oom.fuse_both _ _ _ _ _ _ q793 Oom.dotU (Int.ofNat 1) (Int.ofNat 11) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q795 := Oom.fuse_neg _ _ _ _ _ _ q794 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q790
   let q797 := Oom.L q595
   let q798 := Oom.L q594
   have q801 := fun (q796 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q797 (Oom.dot (Int.ofNat 1) q798 (Oom.dot (Int.ofNat 1) (Oom.L 32) Oom.dotZ))))) (q799 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q797 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q595)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q797 _ _ _ (@Oom.Order.step _ _ _ q798 _ _ rfl) rfl) q796) q799
   have q802 := Oom.fuse_left _ _ _ _ _ _ q225 (Oom.L 32) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q803 := Oom.fuse_left _ _ _ _ _ _ q802 q798 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q804 := Oom.fuse_cancel _ _ _ _ _ _ q803 q797 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q805 := Oom.fuse_both _ _ _ _ _ _ q804 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   let q806 := Nat.clog 2 q592
   let q807 := max q806 (Nat.clog 2 1)
   let q808 := q807 + 1
   have q809 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q808))
   let q810 := max q615 q311
   let q811 := q810 + 1
   have q812 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q811))
   let q813 := Oom.L q810
   have q814 := Oom.fuse_cancel _ _ _ _ _ _ q328 q813 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q815 := Oom.fuse_both _ _ _ _ _ _ q814 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q816 := Oom.fuse_cancel _ _ _ _ _ _ q737 q316 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q817 := Oom.fuse_both _ _ _ _ _ _ q816 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q818 := Oom.fuse_pos _ _ _ _ _ _ q817 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q324)
   have q819 := Oom.fuse_neg _ _ _ _ _ _ q815 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q818
   have q820 := Oom.fuse_cancel _ _ _ _ _ _ q690 q813 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q821 := Oom.fuse_both _ _ _ _ _ _ q820 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q822 := Oom.fuse_neg _ _ _ _ _ _ q821 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q689
   have q823 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q813 q704))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q813 (Oom.dot
     (Int.ofNat 1) q316 Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q810)) q822 q819
   have q824 := Oom.fuse_cancel _ _ _ _ _ _ q234 q813 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q825 := Oom.fuse_both _ _ _ _ _ _ q824 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
   have q826 := Oom.fuse_pos _ _ _ _ _ _ q825 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q823)
   have q827 := Oom.fuse_left _ _ _ _ _ _ q225 q813 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q828 := Oom.L q811
   have q829 := Oom.fuse_cancel _ _ _ _ _ _ q827 q828 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q830 := Oom.fuse_both _ _ _ _ _ _ q829 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q831 := Oom.fuse_neg _ _ _ _ _ _ q830 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q826
   have q832 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q828 (Oom.dot (Int.ofNat 1) q813 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q828
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q812 q831 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q238 _ q226 q828 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 2)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q717)
   have q833 := Oom.fuse_cancel _ _ _ _ _ _ q234 q828 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q834 := Oom.fuse_both _ _ _ _ _ _ q833 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
   have q835 := Oom.fuse_pos _ _ _ _ _ _ q834 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q832)
   have q836 := Oom.fuse_left _ _ _ _ _ _ q225 q828 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q837 := Oom.L q806
   have q838 := Oom.fuse_cancel _ _ _ _ _ _ q836 q837 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q839 := Oom.fuse_both _ _ _ _ _ _ q838 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q840 := Oom.fuse_neg _ _ _ _ _ _ q839 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q835
   have q841 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q837 (Oom.dot (Int.ofNat 1) q828 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q806 _ (@Oom.C.add q13 s)) q840
   have q842 := Oom.fuse_cancel _ _ _ _ _ _ q234 q837 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q843 := Oom.fuse_both _ _ _ _ _ _ q842 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
   have q844 := Oom.fuse_pos _ _ _ _ _ _ q843 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q841)
   have q845 := Oom.fuse_left _ _ _ _ _ _ q225 q837 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q846 := Oom.L q807
   have q847 := Oom.fuse_cancel _ _ _ _ _ _ q845 q846 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q848 := Oom.fuse_both _ _ _ _ _ _ q847 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q849 := Oom.fuse_neg _ _ _ _ _ _ q848 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q844
   have q850 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 505)
   have q851 := Oom.fuse_cancel _ _ _ _ _ _ q850 (Oom.L y) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q852 := Oom.fuse_both _ _ _ _ _ _ q851 Oom.dotU (Int.negSucc 4) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q853 := Oom.fuse_pos _ _ _ _ _ _ q852 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q854 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.negSucc 3) (Int.negSucc 0) (Int.negSucc 4) rfl
   have q855 := Oom.fuse_pos _ _ _ _ _ _ q854 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q853 (Oom.FM.Forward.toHolds _ _ q341)
   have q856 := Oom.fuse_cancel _ _ _ _ _ _ q345 q846 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q858 := Oom.fuse_neg _ _ _ _ _ _ q857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q855
   have q859 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q846 (Oom.dot (Int.ofNat 1) q837 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q846
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q807)) q849 q858
   have q860 := Oom.fuse_cancel _ _ _ _ _ _ q234 q846 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q861 := Oom.fuse_both _ _ _ _ _ _ q860 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
   have q862 := Oom.fuse_pos _ _ _ _ _ _ q861 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q859)
   have q863 := Oom.fuse_left _ _ _ _ _ _ q225 q846 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q864 := Oom.L q808
   have q865 := Oom.fuse_cancel _ _ _ _ _ _ q863 q864 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q866 := Oom.fuse_both _ _ _ _ _ _ q865 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q867 := Oom.fuse_neg _ _ _ _ _ _ q866 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q862
   have q868 := Oom.fuse_cancel _ _ _ _ _ _ q226 q864 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q869 := Oom.fuse_both _ _ _ _ _ _ q868 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q870 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) rfl
   have q871 := Oom.fuse_pos _ _ _ _ _ _ q870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q698 q186
   have q872 := Oom.fuse_neg _ _ _ _ _ _ q869 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q871
   have q873 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q864 (Oom.dot (Int.ofNat 1) q846 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q864
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q809 q867 q872
   have q874 := Oom.fuse_cancel _ _ _ _ _ _ q234 q864 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q875 := Oom.fuse_both _ _ _ _ _ _ q874 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
   have q876 := Oom.fuse_pos _ _ _ _ _ _ q875 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q873)
   have q877 := Oom.fuse_left _ _ _ _ _ _ q225 q864 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q878 := Oom.L q593
   have q879 := Oom.fuse_cancel _ _ _ _ _ _ q877 q878 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q880 := Oom.fuse_both _ _ _ _ _ _ q879 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q881 := Oom.fuse_neg _ _ _ _ _ _ q880 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q876
   have q882 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q878 (Oom.dot (Int.ofNat 1) q864 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q593 _ (@Oom.C.add q592 _)) q881
   have q883 := Oom.fuse_cancel _ _ _ _ _ _ q234 q878 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q884 := Oom.fuse_both _ _ _ _ _ _ q883 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
   have q885 := Oom.fuse_pos _ _ _ _ _ _ q884 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q882)
   have q886 := Oom.fuse_left _ _ _ _ _ _ q225 q878 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q887 := Oom.fuse_cancel _ _ _ _ _ _ q886 q798 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q888 := Oom.fuse_both _ _ _ _ _ _ q887 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q889 := Oom.fuse_neg _ _ _ _ _ _ q888 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q885
   have q890 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
   have q891 := Oom.fuse_cancel _ _ _ _ _ _ q890 (Oom.L y) (Int.negSucc 0) (Int.ofNat 1) rfl
   let q892 := Oom.L q14
   have q893 := Oom.fuse_cancel _ _ _ _ _ _ q891 q892 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q894 := Oom.fuse_both _ _ _ _ _ _ q893 Oom.dotU (Int.negSucc 4) (Int.ofNat 1) (Int.negSucc 0) rfl
   let q895 := Nat.clog (OfNat.ofNat (nat_lit 2)) (peak fun (s : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => w)
   let q896 := max q895 (Nat.clog 2 1)
   let q897 := q896 + 1
   have q898 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q897))
   have q900 := fun (q899 : (I → Fin (s + 1)) × (Fin w → Bool)) => Nat.le_refl w
   have q901 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q900))
   let q902 := Oom.L (Nat.clog 2 w)
   have q903 := Oom.fuse_cancel _ _ _ _ _ _ q241 q902 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q904 := Oom.fuse_both _ _ _ _ _ _ q903 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q905 := Oom.fuse_neg _ _ _ _ _ _ q904 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q240
   have q906 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q902 (Oom.dot (Int.ofNat 1) q235 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ hw)) q905
   have q907 := Oom.fuse_cancel _ _ _ _ _ _ q234 q902 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q908 := Oom.fuse_both _ _ _ _ _ _ q907 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q909 := Oom.fuse_pos _ _ _ _ _ _ q908 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q906)
   have q910 := Oom.fuse_left _ _ _ _ _ _ q225 q902 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q911 := Oom.L q895
   have q912 := Oom.fuse_cancel _ _ _ _ _ _ q910 q911 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q913 := Oom.fuse_both _ _ _ _ _ _ q912 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q914 := Oom.fuse_neg _ _ _ _ _ _ q913 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q909
   have q915 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q911 (Oom.dot (Int.ofNat 1) q902 Oom.dotZ)))) _ q901 q914
   have q916 := Oom.fuse_cancel _ _ _ _ _ _ q234 q911 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q917 := Oom.fuse_both _ _ _ _ _ _ q916 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q918 := Oom.fuse_pos _ _ _ _ _ _ q917 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q915)
   have q919 := Oom.fuse_left _ _ _ _ _ _ q225 q911 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q920 := Oom.L q896
   have q921 := Oom.fuse_cancel _ _ _ _ _ _ q919 q920 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q922 := Oom.fuse_both _ _ _ _ _ _ q921 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q923 := Oom.fuse_neg _ _ _ _ _ _ q922 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q918
   have q924 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q920 (Oom.dot (Int.ofNat 1) q911 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q920
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q896)) q923 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q238 _ q345 q920 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q344)
   have q925 := Oom.fuse_cancel _ _ _ _ _ _ q234 q920 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q926 := Oom.fuse_both _ _ _ _ _ _ q925 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q927 := Oom.fuse_pos _ _ _ _ _ _ q926 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q924)
   have q928 := Oom.fuse_left _ _ _ _ _ _ q225 q920 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q929 := Oom.L q897
   have q930 := Oom.fuse_cancel _ _ _ _ _ _ q928 q929 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q931 := Oom.fuse_both _ _ _ _ _ _ q930 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q932 := Oom.fuse_neg _ _ _ _ _ _ q931 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q927
   have q933 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q929 (Oom.dot (Int.ofNat 1) q920 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q929
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q898 q932 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q238 _ q226 q929 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q232)
   have q934 := Oom.fuse_cancel _ _ _ _ _ _ q234 q929 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q935 := Oom.fuse_both _ _ _ _ _ _ q934 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q936 := Oom.fuse_pos _ _ _ _ _ _ q935 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q933)
   have q937 := Oom.fuse_left _ _ _ _ _ _ q225 q929 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q938 := Oom.L (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => w) + OfNat.ofNat (nat_lit 1)))
   have q939 := Oom.fuse_cancel _ _ _ _ _ _ q937 q938 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q940 := Oom.fuse_both _ _ _ _ _ _ q939 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q941 := Oom.fuse_neg _ _ _ _ _ _ q940 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q936
   have q942 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q938 (Oom.dot (Int.ofNat 1) q929 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q941
   have q943 := Oom.fuse_cancel _ _ _ _ _ _ q234 q938 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q944 := Oom.fuse_both _ _ _ _ _ _ q943 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q945 := Oom.fuse_pos _ _ _ _ _ _ q944 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q942)
   have q946 := Oom.fuse_left _ _ _ _ _ _ q225 q938 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q947 := Oom.fuse_cancel _ _ _ _ _ _ q946 q892 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q948 := Oom.fuse_both _ _ _ _ _ _ q947 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q949 := Oom.fuse_neg _ _ _ _ _ _ q948 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q945
   have q950 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q892 (Oom.dot (Int.ofNat 1) q938 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q14 _ (@Oom.eq_le q14 _ rfl)) q949
   have q951 := Oom.fuse_pos _ _ _ _ _ _ q894 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q950)
   have q952 := Oom.fuse_left _ _ _ _ _ _ q225 q892 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q953 := Oom.fuse_cancel _ _ _ _ _ _ q952 q798 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q954 := Oom.fuse_both _ _ _ _ _ _ q953 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q955 := Oom.fuse_neg _ _ _ _ _ _ q954 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q951
   have q956 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q798 (Oom.dot (Int.ofNat 1) q878 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q798
     (Oom.dot (Int.ofNat 1) q892 Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q594)) q889 q955
   have q957 := Oom.fuse_left _ _ _ _ _ _ q234 (Oom.L 32) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q958 := Oom.fuse_cancel _ _ _ _ _ _ q957 q798 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q959 := Oom.fuse_both _ _ _ _ _ _ q958 Oom.dotU (Int.negSucc 9) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q960 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L 32) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q961 := Oom.fuse_both _ _ _ _ _ _ q960 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
   have q962 := Oom.fuse_pos _ _ _ _ _ _ q961 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 32 rfl 5 (@Eq.refl Bool true)))
   have q963 := Oom.fuse_pos _ _ _ _ _ _ q959 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q962 (Oom.FM.Forward.toHolds _ _ q956)
   have q964 := Oom.fuse_neg _ _ _ _ _ _ q805 rfl rfl rfl false false q963
   have q965 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 511)
   have q966 := Oom.fuse_cancel _ _ _ _ _ _ q965 (Oom.L y) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q967 := Oom.fuse_both _ _ _ _ _ _ q966 Oom.dotU (Int.negSucc 10) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q968 := Oom.fuse_pos _ _ _ _ _ _ q967 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q969 := Oom.fuse_cancel _ _ _ _ _ _ q225 q797 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q970 := Oom.fuse_both _ _ _ _ _ _ q969 Oom.dotU (Int.negSucc 0) (Int.ofNat 10) (Int.negSucc 10) rfl
   have q971 := Oom.fuse_neg _ _ _ _ _ _ q970 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q968
   have q972 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q801 q964 q971)
   have q973 := Oom.fuse_cancel _ _ _ _ _ _ q234 q797 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q974 := Oom.fuse_both _ _ _ _ _ _ q973 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
   have q975 := Oom.fuse_pos _ _ _ _ _ _ q974 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q972
   have q976 := Oom.fuse_left _ _ _ _ _ _ q225 q797 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q977 := Oom.fuse_cancel _ _ _ _ _ _ q976 q792 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q978 := Oom.fuse_both _ _ _ _ _ _ q977 Oom.dotU (Int.ofNat 1) (Int.ofNat 11) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q979 := Oom.fuse_neg _ _ _ _ _ _ q978 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q975
   have q980 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q792 (Oom.dot (Int.ofNat 1) q600 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q792
     (Oom.dot (Int.ofNat 1) q797 Oom.dotZ)))) _ q597 q795 q979
   have q981 := Oom.fuse_cancel _ _ _ _ _ _ q234 q792 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q982 := Oom.fuse_both _ _ _ _ _ _ q981 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) rfl
   have q983 := Oom.fuse_pos _ _ _ _ _ _ q982 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q980)
   have q984 := Oom.fuse_left _ _ _ _ _ _ q225 q792 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q985 := Oom.fuse_cancel _ _ _ _ _ _ q984 q498 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q986 := Oom.fuse_both _ _ _ _ _ _ q985 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
   have q987 := Oom.fuse_neg _ _ _ _ _ _ q986 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q983
   have q988 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q498 (Oom.dot (Int.ofNat 1) q792 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q586)) q987
   have q989 := Oom.fuse_pos _ _ _ _ _ _ q511 rfl rfl rfl true _ q560 (Oom.FM.Forward.toHolds _ _ q988)
   have q990 := Oom.fuse_neg _ _ _ _ _ _ q506 rfl rfl rfl false false q989
   have q991 := Oom.fuse_both _ _ _ _ _ _ q736 (Oom.L y) (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q992 := Oom.fuse_cancel _ _ _ _ _ _ q991 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q993 := Oom.fuse_both _ _ _ _ _ _ q992 Oom.dotU (Int.negSucc 11) (Int.ofNat 0) (Int.negSucc 3) rfl
   have q994 := Oom.fuse_pos _ _ _ _ _ _ q993 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q698 (Oom.FM.Forward.toHolds _ _ q177)
   have q995 := Oom.fuse_cancel _ _ _ _ _ _ q134 q497 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q996 := Oom.fuse_both _ _ _ _ _ _ q995 Oom.dotU (Int.negSucc 0) (Int.ofNat 11) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
   have q997 := Oom.fuse_neg _ _ _ _ _ _ q996 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q994
   have q998 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q502 q990 q997)
   have q999 := Oom.fuse_cancel _ _ _ _ _ _ q124 q497 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1000 := Oom.fuse_both _ _ _ _ _ _ q999 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1001 := Oom.fuse_pos _ _ _ _ _ _ q1000 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q998
   have q1002 := Oom.fuse_left _ _ _ _ _ _ q134 q497 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1003 := @Oom.L (@Finset.sum (I × Fin s) ℕ _ (@Finset.univ (I × Fin s) (Fintype.ofFinite (I × Fin s))) (fun (i : I × Fin s) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 16) * max (span fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => (Seg.offset (fun (i : I) => (false, s_1.1 i)) i.1).val) (span fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) =>
     i.2.val) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 32) * max (span fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => (Seg.offset (fun (i : I) => (false, s_1.1 i)) i.1).val + i.2.val) q14))
   have q1004 := Oom.fuse_cancel _ _ _ _ _ _ q1002 q1003 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1005 := Oom.fuse_both _ _ _ _ _ _ q1004 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
   have q1006 := Oom.fuse_neg _ _ _ _ _ _ q1005 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1001
   have q1007 := @Oom.sum_bound (I × Fin s) (Fintype.ofFinite (I × Fin s)) (fun (i : I × Fin s) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s_1 : (I → Fin
     (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => (Seg.offset (fun (i : I) => (false, s_1.1 i)) i.1).val) (span fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => i.2.val) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 32) * max (span fun (s_1 : (I → Fin (s + OfNat.ofNat (nat_lit 1))) × (Fin w → Bool)) => (Seg.offset (fun (i : I) => (false, s_1.1 i)) i.1).val + i.2.val) q14)
   have q1008 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1003 (Oom.dot (Int.ofNat 1) q497 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1007) q1006
   have q1009 := Oom.fuse_cancel _ _ _ _ _ _ q124 q1003 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1010 := Oom.fuse_both _ _ _ _ _ _ q1009 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1011 := Oom.fuse_pos _ _ _ _ _ _ q1010 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1008)
   have q1012 := Oom.fuse_left _ _ _ _ _ _ q134 q1003 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1013 := Oom.L q15
   have q1014 := Oom.fuse_cancel _ _ _ _ _ _ q1012 q1013 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1015 := Oom.fuse_both _ _ _ _ _ _ q1014 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
   have q1016 := Oom.fuse_neg _ _ _ _ _ _ q1015 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1011
   have q1017 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1013 (Oom.dot (Int.ofNat 1) q1003 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q15 _ (@Oom.eq_le q15 _ rfl)) q1016
   have q1018 := Oom.fuse_cancel _ _ _ _ _ _ q124 q1013 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1019 := Oom.fuse_both _ _ _ _ _ _ q1018 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1020 := Oom.fuse_pos _ _ _ _ _ _ q1019 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1017)
   have q1021 := Oom.fuse_left _ _ _ _ _ _ q134 q1013 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1022 := Oom.fuse_cancel _ _ _ _ _ _ q1021 q487 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1023 := Oom.fuse_both _ _ _ _ _ _ q1022 Oom.dotU (Int.ofNat 0) (Int.ofNat 11) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
   have q1024 := Oom.fuse_neg _ _ _ _ _ _ q1023 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1020
   let q1025 := peak fun (i : Fin q9) => if h : i.val < w then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
   let q1026 := q17 * q1025
   have q1027 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1026))
   have q1035 := fun (q1028 : Fin q9) => have q1029 := (@dite_up (q1028.val < w) (Nat.decLt q1028.val w) (fun h => 0) (fun h => 0) :); have q1031 := (fun (q1030 : PLift (q1028.val < w)) => Nat.le_refl 0 :); have q1033 := (fun
     (q1032 : PLift ¬q1028.val < w) => Nat.le_refl 0 :); have q1034 := (Oom.Push.maxi _ _ _ _ (peak_le q1031) (peak_le q1033) :); (Nat.le_trans q1029 q1034 :)
   have q1036 := Oom.fuse_cancel _ _ _ _ _ _ q334 (Oom.L (max 0 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1037 := Oom.fuse_both _ _ _ _ _ _ q1036 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1038 := Oom.fuse_neg _ _ _ _ _ _ q1037 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q339
   have q1039 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max 0 0))) q1038 q1038
   have q1040 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1041 := Oom.fuse_both _ _ _ _ _ _ q1040 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1042 := Oom.fuse_pos _ _ _ _ _ _ q1041 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1039)
   have q1043 := Oom.fuse_left _ _ _ _ _ _ q30 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1044 := Oom.L q1025
   have q1045 := Oom.fuse_cancel _ _ _ _ _ _ q1043 q1044 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1046 := Oom.fuse_both _ _ _ _ _ _ q1045 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1047 := Oom.fuse_neg _ _ _ _ _ _ q1046 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1042
   have q1048 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1044 (Oom.dot (Int.ofNat 1) (Oom.L (max 0 0)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q1035)) q1047
   have q1049 := Oom.fuse_cancel _ _ _ _ _ _ q38 q1044 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1050 := Oom.fuse_both _ _ _ _ _ _ q1049 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1051 := Oom.fuse_pos _ _ _ _ _ _ q1050 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1048)
   let q1052 := Oom.L q1026
   let q1053 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1052 Oom.dotZ)
   have q1054 := Oom.FM.Forward.constImp (Oom.Miss false q1053) _ q1051
   have q1055 := Oom.FM.Forward.lift2 (Oom.Miss false q1053) _ _ (And.right q1027) (@Oom.FM.Forward.trivialImp _) q1054
   have q1056 := Oom.fuse_cancel _ _ _ _ _ _ q38 q1052 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1057 := Oom.fuse_both _ _ _ _ _ _ q1056 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1058 := Oom.fuse_pos _ _ _ _ _ _ q1057 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1055)
   have q1059 := Oom.fuse_left _ _ _ _ _ _ q30 q1052 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1060 := @Oom.L (@Finset.sum (Fin q9) ℕ _ (@Finset.univ (Fin q9) (Fintype.ofFinite (Fin q9))) (fun i => if h : i.val < w then 0 else 0))
   have q1061 := Oom.fuse_cancel _ _ _ _ _ _ q1059 q1060 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1062 := Oom.fuse_both _ _ _ _ _ _ q1061 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1063 := Oom.fuse_neg _ _ _ _ _ _ q1062 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1058
   have q1064 := @Oom.sum_bound (Fin q9) (Fintype.ofFinite (Fin q9)) (fun i => if h : i.val < w then 0 else 0)
   have q1065 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1060 (Oom.dot (Int.ofNat 1) q1052 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1064) q1063
   have q1066 := Oom.fuse_cancel _ _ _ _ _ _ q38 q1060 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1067 := Oom.fuse_both _ _ _ _ _ _ q1066 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1068 := Oom.fuse_pos _ _ _ _ _ _ q1067 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1065)
   have q1069 := Oom.fuse_left _ _ _ _ _ _ q30 q1060 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1070 := Oom.L q11
   have q1071 := Oom.fuse_cancel _ _ _ _ _ _ q1069 q1070 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1072 := Oom.fuse_both _ _ _ _ _ _ q1071 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1073 := Oom.fuse_neg _ _ _ _ _ _ q1072 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1068
   have q1074 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1070 (Oom.dot (Int.ofNat 1) q1060 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q11 _ (@Oom.eq_le q11 _ rfl)) q1073
   have q1075 := Oom.fuse_cancel _ _ _ _ _ _ q38 q1070 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1076 := Oom.fuse_both _ _ _ _ _ _ q1075 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1077 := Oom.fuse_pos _ _ _ _ _ _ q1076 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1074)
   have q1078 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q487 (Oom.dot (Int.ofNat 1) (Oom.L x) (Oom.dot (Int.ofNat 2) (Oom.L y) Oom.dotZ))))) _ q1077
   have q1079 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q487 (Oom.dot (Int.ofNat 1) q1013 Oom.dotZ)))) _ _ (And.right q494) q1024 q1078
   have q1080 := Oom.fuse_pos _ _ _ _ _ _ q489 rfl rfl rfl true _ q493 (Oom.FM.Forward.toHolds _ _ q1079)
   have q1081 := Oom.fuse_left _ _ _ _ _ _ q32 q487 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1082 := Oom.L q24
   have q1083 := Oom.fuse_cancel _ _ _ _ _ _ q1081 q1082 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1084 := Oom.fuse_both _ _ _ _ _ _ q1083 Oom.dotU (Int.ofNat 1) (Int.ofNat 157) (Int.negSucc 155) (@Eq.refl ℤ (Int.negSucc 155))
   have q1085 := Oom.fuse_neg _ _ _ _ _ _ q1084 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1080
   let q1087 := Oom.L q23
   let q1088 := Oom.L q22
   have q1091 := fun (q1086 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1087 (Oom.dot (Int.ofNat 1) q1088 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ))))) (q1089 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1087 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q23)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1087 _ _ _
     (@Oom.Order.step _ _ _ q1088 _ _ rfl) rfl) q1086) q1089
   have q1092 := Oom.fuse_left _ _ _ _ _ _ q32 (Oom.L (2 ^ shield 80)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1093 := Oom.fuse_left _ _ _ _ _ _ q1092 q1088 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1094 := Oom.fuse_cancel _ _ _ _ _ _ q1093 q1087 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1095 := Oom.fuse_both _ _ _ _ _ _ q1094 Oom.dotU (Int.ofNat 0) (Int.ofNat 156) (Int.negSucc 155) (@Eq.refl ℤ (Int.negSucc 155))
   have q1096 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 80))
   have q1097 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 80) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 80)) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (shield_eq 80)))
   have q1098 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.V (shield 80)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1099 := Oom.fuse_both _ _ _ _ _ _ q1098 Oom.dotU (Int.negSucc 79) (Int.ofNat 80) (Int.ofNat 0) rfl
   have q1100 := Oom.fuse_pos _ _ _ _ _ _ q1099 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1097
   have q1101 := Oom.fuse_left _ _ _ _ _ _ q30 (Oom.V (shield 80)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1102 := Oom.fuse_cancel _ _ _ _ _ _ q1101 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1103 := Oom.fuse_both _ _ _ _ _ _ q1102 Oom.dotU (Int.ofNat 0) (Int.ofNat 80) (Int.negSucc 79) (@Eq.refl ℤ (Int.negSucc 79))
   have q1104 := Oom.fuse_neg _ _ _ _ _ _ q1103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1100
   have q1105 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 80)) Oom.dotZ)))) _ q1096 q1104
   have q1106 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L (2 ^ shield 80)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1107 := Oom.fuse_both _ _ _ _ _ _ q1106 Oom.dotU (Int.negSucc 79) (Int.ofNat 80) (Int.ofNat 0) rfl
   have q1108 := Oom.fuse_pos _ _ _ _ _ _ q1107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1105)
   let q1110 := 1 + q19
   let q1111 := 2 ^ shield 64 * q1110
   let q1112 := Nat.clog 2 q19
   let q1113 := 1 + q1112
   let q1114 := q1113 ^ 2
   let q1115 := q1111 * q1114
   let q1116 := q1113 + q21
   let q1117 := Oom.L (q1115 * q1116)
   let q1118 := Oom.L q1116
   let q1119 := Oom.L q1115
   have q1122 := fun (q1109 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1117 (Oom.dot (Int.ofNat 1) q1118 (Oom.dot (Int.ofNat 1) q1119 Oom.dotZ))))) (q1120 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1117 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q1115 q1116 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1117 _ _ _ (@Oom.Order.step _ _ q1119 q1118 _ _ rfl) rfl) q1109) q1120
   have q1123 := Oom.fuse_left _ _ _ _ _ _ q32 q1119 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1124 := Oom.fuse_left _ _ _ _ _ _ q1123 q1118 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1125 := Oom.fuse_cancel _ _ _ _ _ _ q1124 q1117 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1126 := Oom.fuse_both _ _ _ _ _ _ q1125 Oom.dotU (Int.ofNat 0) (Int.ofNat 76) (Int.negSucc 75) (@Eq.refl ℤ (Int.negSucc 75))
   have q1127 := Oom.fuse_both _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 3) (Int.ofNat 1) (Int.negSucc 2) rfl
   have q1128 := Oom.fuse_left _ _ _ _ _ _ q1127 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1129 := Oom.fuse_left _ _ _ _ _ _ q1128 q1119 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1130 := Oom.fuse_cancel _ _ _ _ _ _ q1129 q1118 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1131 := Oom.fuse_both _ _ _ _ _ _ q1130 Oom.dotU (Int.negSucc 75) (Int.ofNat 4) (Int.negSucc 71) rfl
   let q1133 := Oom.L q1114
   let q1134 := Oom.L q1111
   have q1137 := fun (q1132 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1119 (Oom.dot (Int.ofNat 1) q1133 (Oom.dot (Int.ofNat 1) q1134 Oom.dotZ))))) (q1135 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1119 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1115)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1119 _ _ _ (@Oom.Order.step _ _ q1134 q1133 _ _ rfl) rfl) q1132) q1135
   have q1138 := Oom.fuse_left _ _ _ _ _ _ q70 q1134 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1139 := Oom.fuse_left _ _ _ _ _ _ q1138 q1133 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1140 := Oom.fuse_cancel _ _ _ _ _ _ q1139 q1119 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1141 := Oom.fuse_both _ _ _ _ _ _ q1140 Oom.dotU (Int.ofNat 0) (Int.ofNat 72) (Int.negSucc 71) (@Eq.refl ℤ (Int.negSucc 71))
   have q1142 := Oom.fuse_both _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q1143 := Oom.fuse_left _ _ _ _ _ _ q1142 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1144 := Oom.fuse_left _ _ _ _ _ _ q1143 q1134 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1145 := Oom.fuse_cancel _ _ _ _ _ _ q1144 q1133 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1146 := Oom.fuse_both _ _ _ _ _ _ q1145 Oom.dotU (Int.negSucc 71) (Int.ofNat 6) (Int.negSucc 65) rfl
   let q1148 := Oom.L q1110
   have q1151 := fun (q1147 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1134 (Oom.dot (Int.ofNat 1) q1148 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 64)) Oom.dotZ))))) (q1149 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1134 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1111)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1134 _ _ _
     (@Oom.Order.step _ _ _ q1148 _ _ rfl) rfl) q1147) q1149
   have q1152 := Oom.fuse_left _ _ _ _ _ _ q513 (Oom.L (2 ^ shield 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1153 := Oom.fuse_left _ _ _ _ _ _ q1152 q1148 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1154 := Oom.fuse_cancel _ _ _ _ _ _ q1153 q1134 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1155 := Oom.fuse_both _ _ _ _ _ _ q1154 Oom.dotU (Int.ofNat 0) (Int.ofNat 66) (Int.negSucc 65) (@Eq.refl ℤ (Int.negSucc 65))
   have q1156 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1110))
   have q1157 := Oom.fuse_left _ _ _ _ _ _ q229 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1158 := Oom.fuse_cancel _ _ _ _ _ _ q1157 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1159 := Oom.fuse_both _ _ _ _ _ _ q1158 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1160 := Oom.fuse_pos _ _ _ _ _ _ q1159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q547 q186
   have q1161 := Oom.fuse_left _ _ _ _ _ _ q513 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1162 := Oom.fuse_cancel _ _ _ _ _ _ q1161 q1148 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1163 := Oom.fuse_both _ _ _ _ _ _ q1162 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1164 := Oom.fuse_neg _ _ _ _ _ _ q1163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1160
   have q1165 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q19))
   have q1166 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 499)
   have q1167 := Oom.fuse_cancel _ _ _ _ _ _ q1166 (Oom.L y) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1168 := Oom.fuse_both _ _ _ _ _ _ q1167 Oom.dotU (Int.ofNat 1) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q1169 := Oom.fuse_pos _ _ _ _ _ _ q1168 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q1170 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q9))
   have q1171 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
   have q1172 := Oom.fuse_left _ _ _ _ _ _ q148 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1173 := Oom.L q9
   have q1174 := Oom.fuse_cancel _ _ _ _ _ _ q1172 q1173 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1175 := Oom.fuse_both _ _ _ _ _ _ q1174 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1176 := Oom.fuse_cancel _ _ _ _ _ _ q153 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1177 := Oom.fuse_both _ _ _ _ _ _ q1176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1178 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L w) (Oom.dot (Int.ofNat 1) (Oom.L x) Oom.dotZ))) (Oom.Laws.L_leRow _ _ hw)
   have q1179 := Oom.fuse_pos _ _ _ _ _ _ q1177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1178
   have q1180 := Oom.fuse_neg _ _ _ _ _ _ q1175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1179
   have q1181 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1173 (Oom.dot (Int.ofNat 1) (Oom.L w) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1173 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1171 q1180 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q188 q1173 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q187)
   have q1182 := Oom.fuse_cancel _ _ _ _ _ _ q153 q1173 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1183 := Oom.fuse_both _ _ _ _ _ _ q1182 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1184 := Oom.fuse_pos _ _ _ _ _ _ q1183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1181)
   have q1185 := Oom.fuse_left _ _ _ _ _ _ q148 q1173 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1186 := Oom.L q17
   have q1187 := Oom.fuse_cancel _ _ _ _ _ _ q1185 q1186 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1188 := Oom.fuse_both _ _ _ _ _ _ q1187 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1189 := Oom.fuse_neg _ _ _ _ _ _ q1188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1184
   have q1190 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1186 (Oom.dot (Int.ofNat 1) q1173 Oom.dotZ)))) _ q1170 q1189
   have q1191 := Oom.fuse_cancel _ _ _ _ _ _ q229 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1192 := Oom.fuse_cancel _ _ _ _ _ _ q1191 q1186 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1193 := Oom.fuse_both _ _ _ _ _ _ q1192 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1194 := Oom.fuse_pos _ _ _ _ _ _ q1193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1169 (Oom.FM.Forward.toHolds _ _ q1190)
   have q1195 := Oom.fuse_left _ _ _ _ _ _ q513 q1186 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1196 := Oom.L q19
   have q1197 := Oom.fuse_cancel _ _ _ _ _ _ q1195 q1196 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1198 := Oom.fuse_both _ _ _ _ _ _ q1197 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1199 := Oom.fuse_neg _ _ _ _ _ _ q1198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1194
   have q1200 := Oom.fuse_left _ _ _ _ _ _ q513 q499 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1201 := Oom.fuse_cancel _ _ _ _ _ _ q1200 q1196 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1202 := Oom.fuse_both _ _ _ _ _ _ q1201 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1203 := Oom.fuse_neg _ _ _ _ _ _ q1202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q560
   have q1204 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1196 (Oom.dot (Int.ofNat 1) q1186 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1196
     (Oom.dot (Int.ofNat 1) q499 Oom.dotZ)))) _ q1165 q1199 q1203
   have q1205 := Oom.fuse_cancel _ _ _ _ _ _ q552 q1196 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1206 := Oom.fuse_both _ _ _ _ _ _ q1205 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1207 := Oom.fuse_pos _ _ _ _ _ _ q1206 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1204)
   have q1208 := Oom.fuse_left _ _ _ _ _ _ q513 q1196 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1209 := Oom.fuse_cancel _ _ _ _ _ _ q1208 q1148 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1210 := Oom.fuse_both _ _ _ _ _ _ q1209 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1211 := Oom.fuse_neg _ _ _ _ _ _ q1210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1207
   have q1212 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1148 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1148 (Oom.dot (Int.ofNat 1) q1196 Oom.dotZ)))) _ q1156 q1164 q1211
   have q1213 := Oom.fuse_left _ _ _ _ _ _ q552 (Oom.L (2 ^ shield 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1214 := Oom.fuse_cancel _ _ _ _ _ _ q1213 q1148 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1215 := Oom.fuse_both _ _ _ _ _ _ q1214 Oom.dotU (Int.negSucc 65) (Int.ofNat 2) (Int.negSucc 63) (@Eq.refl ℤ (Int.negSucc 63))
   have q1216 := Oom.fuse_pos _ _ _ _ _ _ q1215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q169 (Oom.FM.Forward.toHolds _ _ q1212)
   have q1217 := Oom.fuse_neg _ _ _ _ _ _ q1155 rfl rfl rfl false false q1216
   have q1218 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1067)
   have q1219 := Oom.fuse_cancel _ _ _ _ _ _ q1218 (Oom.L y) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q1220 := Oom.fuse_both _ _ _ _ _ _ q1219 Oom.dotU (Int.negSucc 66) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q1221 := Oom.fuse_pos _ _ _ _ _ _ q1220 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q1222 := Oom.fuse_both _ _ _ _ _ _ q545 Oom.dotU (Int.negSucc 66) (Int.ofNat 0) (Int.negSucc 66) rfl
   have q1223 := Oom.fuse_pos _ _ _ _ _ _ q1222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1221 (Oom.FM.Forward.toHolds _ _ q177)
   have q1224 := Oom.fuse_cancel _ _ _ _ _ _ q513 q1134 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1225 := Oom.fuse_both _ _ _ _ _ _ q1224 Oom.dotU (Int.negSucc 0) (Int.ofNat 66) (Int.negSucc 66) (@Eq.refl ℤ (Int.negSucc 66))
   have q1226 := Oom.fuse_neg _ _ _ _ _ _ q1225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1223
   have q1227 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1151 q1217 q1226)
   have q1228 := Oom.fuse_cancel _ _ _ _ _ _ q552 q1134 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1229 := Oom.fuse_both _ _ _ _ _ _ q1228 Oom.dotU (Int.negSucc 65) (Int.ofNat 66) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1230 := Oom.fuse_pos _ _ _ _ _ _ q1229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1227
   have q1231 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q1114) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
   have q1232 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1113))
   let q1233 := Nat.clog 2 q18
   let q1234 := max (Nat.clog 2 q17) q1233
   let q1235 := q1234 + 1
   have q1236 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1235))
   let q1237 := max (Nat.clog 2 w) (Nat.clog 2 1)
   let q1238 := q1237 + 1
   have q1239 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1238))
   let q1240 := Oom.L q1237
   have q1241 := Oom.fuse_cancel _ _ _ _ _ _ q910 q1240 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1242 := Oom.fuse_both _ _ _ _ _ _ q1241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1243 := Oom.fuse_neg _ _ _ _ _ _ q1242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q909
   have q1244 := Oom.fuse_cancel _ _ _ _ _ _ q345 q1240 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1245 := Oom.fuse_both _ _ _ _ _ _ q1244 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1246 := Oom.fuse_neg _ _ _ _ _ _ q1245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q344
   have q1247 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1240 (Oom.dot (Int.ofNat 1) q902 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1240
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1237)) q1243 q1246
   have q1248 := Oom.fuse_cancel _ _ _ _ _ _ q234 q1240 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1249 := Oom.fuse_both _ _ _ _ _ _ q1248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1250 := Oom.fuse_pos _ _ _ _ _ _ q1249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1247)
   have q1251 := Oom.fuse_left _ _ _ _ _ _ q225 q1240 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1252 := Oom.L q1238
   have q1253 := Oom.fuse_cancel _ _ _ _ _ _ q1251 q1252 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1254 := Oom.fuse_both _ _ _ _ _ _ q1253 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1255 := Oom.fuse_neg _ _ _ _ _ _ q1254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1250
   have q1256 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1252 (Oom.dot (Int.ofNat 1) q1240 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1252
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1239 q1255 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q238 _ q226 q1252 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q232)
   have q1257 := Oom.fuse_cancel _ _ _ _ _ _ q234 q1252 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1258 := Oom.fuse_both _ _ _ _ _ _ q1257 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1259 := Oom.fuse_pos _ _ _ _ _ _ q1258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1256)
   have q1260 := Oom.fuse_left _ _ _ _ _ _ q225 q1252 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1261 := Oom.L (Nat.clog 2 q9)
   have q1262 := Oom.fuse_cancel _ _ _ _ _ _ q1260 q1261 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1263 := Oom.fuse_both _ _ _ _ _ _ q1262 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1264 := Oom.fuse_neg _ _ _ _ _ _ q1263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1259
   have q1265 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1261 (Oom.dot (Int.ofNat 1) q1252 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add w _)) q1264
   have q1266 := Oom.fuse_cancel _ _ _ _ _ _ q234 q1261 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1267 := Oom.fuse_both _ _ _ _ _ _ q1266 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1268 := Oom.fuse_pos _ _ _ _ _ _ q1267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1265)
   have q1269 := Oom.fuse_left _ _ _ _ _ _ q225 q1261 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1270 := Oom.L (Nat.clog 2 q17)
   have q1271 := Oom.fuse_cancel _ _ _ _ _ _ q1269 q1270 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1272 := Oom.fuse_both _ _ _ _ _ _ q1271 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1273 := Oom.fuse_neg _ _ _ _ _ _ q1272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1268
   let q1274 := Oom.dot (Int.ofNat 1) q1261 Oom.dotZ
   have q1275 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1270 q1274))) _ (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog q17 q9 (Oom.eq_le _ _ (Nat.card_fin q9)))) q1273
   have q1276 := Oom.fuse_cancel _ _ _ _ _ _ q234 q1270 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1277 := Oom.fuse_both _ _ _ _ _ _ q1276 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1278 := Oom.fuse_pos _ _ _ _ _ _ q1277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1275)
   have q1279 := Oom.fuse_left _ _ _ _ _ _ q225 q1270 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1280 := Oom.L q1234
   have q1281 := Oom.fuse_cancel _ _ _ _ _ _ q1279 q1280 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1282 := Oom.fuse_both _ _ _ _ _ _ q1281 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1283 := Oom.fuse_neg _ _ _ _ _ _ q1282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1278
   let q1284 := Nat.clog 2 q514
   let q1285 := q103 + q1284
   have q1286 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1285))
   have q1287 := Oom.fuse_left _ _ _ _ _ _ q225 q521 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1288 := Oom.L q1284
   have q1289 := Oom.fuse_cancel _ _ _ _ _ _ q1287 q1288 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1290 := Oom.fuse_both _ _ _ _ _ _ q1289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1291 := Oom.fuse_cancel _ _ _ _ _ _ q234 q521 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1292 := Oom.fuse_both _ _ _ _ _ _ q1291 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1293 := Oom.fuse_pos _ _ _ _ _ _ q1292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q537)
   have q1294 := Oom.fuse_neg _ _ _ _ _ _ q1290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1293
   have q1295 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1288 (Oom.dot (Int.ofNat 1) q521 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.C.self q514)) q1294
   have q1296 := Oom.fuse_cancel _ _ _ _ _ _ q234 q1288 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1297 := Oom.fuse_both _ _ _ _ _ _ q1296 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1298 := Oom.fuse_pos _ _ _ _ _ _ q1297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1295)
   have q1299 := Oom.fuse_left _ _ _ _ _ _ q225 q1288 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1300 := Oom.L q1285
   have q1301 := Oom.fuse_cancel _ _ _ _ _ _ q1299 q1300 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1302 := Oom.fuse_both _ _ _ _ _ _ q1301 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1303 := Oom.fuse_neg _ _ _ _ _ _ q1302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1298
   have q1304 := Oom.fuse_cancel _ _ _ _ _ _ q250 q1300 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1305 := Oom.fuse_both _ _ _ _ _ _ q1304 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1306 := Oom.fuse_neg _ _ _ _ _ _ q1305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q249
   have q1307 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1300 q254))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1300 (Oom.dot
     (Int.ofNat 1) q1288 Oom.dotZ)))) _ q1286 q1306 q1303
   have q1308 := Oom.fuse_cancel _ _ _ _ _ _ q234 q1300 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1309 := Oom.fuse_both _ _ _ _ _ _ q1308 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1310 := Oom.fuse_pos _ _ _ _ _ _ q1309 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1307)
   have q1311 := Oom.fuse_left _ _ _ _ _ _ q225 q1300 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1312 := Oom.L (Nat.clog 2 q515)
   have q1313 := Oom.fuse_cancel _ _ _ _ _ _ q1311 q1312 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1314 := Oom.fuse_both _ _ _ _ _ _ q1313 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1315 := Oom.fuse_neg _ _ _ _ _ _ q1314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1310
   have q1316 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1312 (Oom.dot (Int.ofNat 1) q1300 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ q514)) q1315
   have q1317 := Oom.fuse_cancel _ _ _ _ _ _ q234 q1312 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1318 := Oom.fuse_both _ _ _ _ _ _ q1317 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1319 := Oom.fuse_pos _ _ _ _ _ _ q1318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1316)
   have q1320 := Oom.fuse_left _ _ _ _ _ _ q225 q1312 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1321 := Oom.L q1233
   have q1322 := Oom.fuse_cancel _ _ _ _ _ _ q1320 q1321 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1323 := Oom.fuse_both _ _ _ _ _ _ q1322 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1324 := Oom.fuse_neg _ _ _ _ _ _ q1323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1319
   have q1325 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1321 (Oom.dot (Int.ofNat 1) q1312 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1233 _ (@Oom.Push.cLog q18 q515 (Oom.eq_le _ _
     (Nat.card_prod I (Fin s))))) q1324
   have q1326 := Oom.fuse_cancel _ _ _ _ _ _ q234 q1321 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1327 := Oom.fuse_both _ _ _ _ _ _ q1326 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1328 := Oom.fuse_pos _ _ _ _ _ _ q1327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1325)
   have q1329 := Oom.fuse_left _ _ _ _ _ _ q225 q1321 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1330 := Oom.fuse_cancel _ _ _ _ _ _ q1329 q1280 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1331 := Oom.fuse_both _ _ _ _ _ _ q1330 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1332 := Oom.fuse_neg _ _ _ _ _ _ q1331 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1328
   have q1333 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1280 (Oom.dot (Int.ofNat 1) q1270 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1280
     (Oom.dot (Int.ofNat 1) q1321 Oom.dotZ)))) _ (@Oom.Laws.L_max_up _ q1233 q1234 rfl) q1283 q1332
   have q1334 := Oom.fuse_cancel _ _ _ _ _ _ q234 q1280 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1335 := Oom.fuse_both _ _ _ _ _ _ q1334 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1336 := Oom.fuse_pos _ _ _ _ _ _ q1335 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1333)
   have q1337 := Oom.fuse_left _ _ _ _ _ _ q225 q1280 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1338 := Oom.L q1235
   have q1339 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q1338 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1340 := Oom.fuse_both _ _ _ _ _ _ q1339 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1341 := Oom.fuse_neg _ _ _ _ _ _ q1340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1336
   have q1342 := Oom.fuse_cancel _ _ _ _ _ _ q226 q1338 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1343 := Oom.fuse_both _ _ _ _ _ _ q1342 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1344 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1345 := Oom.fuse_pos _ _ _ _ _ _ q1344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q294 q186
   have q1346 := Oom.fuse_neg _ _ _ _ _ _ q1343 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1345
   have q1347 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1338 (Oom.dot (Int.ofNat 1) q1280 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1338
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1236 q1341 q1346
   have q1348 := Oom.fuse_cancel _ _ _ _ _ _ q234 q1338 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1349 := Oom.fuse_both _ _ _ _ _ _ q1348 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q1350 := Oom.fuse_pos _ _ _ _ _ _ q1349 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1347)
   have q1351 := Oom.fuse_left _ _ _ _ _ _ q225 q1338 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1352 := Oom.L q1112
   have q1353 := Oom.fuse_cancel _ _ _ _ _ _ q1351 q1352 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1354 := Oom.fuse_both _ _ _ _ _ _ q1353 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1355 := Oom.fuse_neg _ _ _ _ _ _ q1354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1350
   have q1356 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1352 (Oom.dot (Int.ofNat 1) q1338 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1112 _ (@Oom.C.add q17 q18)) q1355
   have q1357 := Oom.fuse_cancel _ _ _ _ _ _ q234 q1352 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1358 := Oom.fuse_both _ _ _ _ _ _ q1357 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q1359 := Oom.fuse_pos _ _ _ _ _ _ q1358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1356)
   have q1360 := Oom.fuse_left _ _ _ _ _ _ q225 q1352 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1361 := Oom.L q1113
   have q1362 := Oom.fuse_cancel _ _ _ _ _ _ q1360 q1361 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1363 := Oom.fuse_both _ _ _ _ _ _ q1362 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1364 := Oom.fuse_neg _ _ _ _ _ _ q1363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1359
   have q1365 := Oom.fuse_cancel _ _ _ _ _ _ q226 q1361 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1366 := Oom.fuse_both _ _ _ _ _ _ q1365 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1367 := Oom.fuse_neg _ _ _ _ _ _ q1366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q673
   have q1368 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1361 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1361 (Oom.dot (Int.ofNat 1) q1352 Oom.dotZ)))) _ q1232 q1367 q1364
   have q1369 := Oom.fuse_cancel _ _ _ _ _ _ q234 q1361 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1370 := Oom.fuse_both _ _ _ _ _ _ q1369 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
   have q1371 := Oom.fuse_pos _ _ _ _ _ _ q1370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1368)
   have q1372 := Oom.fuse_left _ _ _ _ _ _ q219 q1361 (Int.ofNat 2) (Int.ofNat 1) rfl
   have q1373 := Oom.fuse_cancel _ _ _ _ _ _ q1372 q1133 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1374 := Oom.fuse_both _ _ _ _ _ _ q1373 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 5))
   have q1375 := Oom.fuse_neg _ _ _ _ _ _ q1374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1371
   have q1376 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1007)
   have q1377 := Oom.fuse_cancel _ _ _ _ _ _ q1376 (Oom.L y) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q1378 := Oom.fuse_both _ _ _ _ _ _ q1377 Oom.dotU (Int.negSucc 6) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q1379 := Oom.fuse_pos _ _ _ _ _ _ q1378 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q1380 := Oom.fuse_cancel _ _ _ _ _ _ q133 q1133 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1381 := Oom.fuse_both _ _ _ _ _ _ q1380 Oom.dotU (Int.negSucc 0) (Int.ofNat 6) (Int.negSucc 6) rfl
   have q1382 := Oom.fuse_neg _ _ _ _ _ _ q1381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1379
   have q1383 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1133 (Oom.dot (Int.ofNat 2) q1361 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1133 Oom.dotZ))) _ q1231 q1375 q1382
   have q1384 := Oom.fuse_pos _ _ _ _ _ _ q1146 rfl rfl rfl true _ q1230 (Oom.FM.Forward.toHolds _ _ q1383)
   have q1385 := Oom.fuse_neg _ _ _ _ _ _ q1141 rfl rfl rfl false false q1384
   have q1386 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 2073)
   have q1387 := Oom.fuse_cancel _ _ _ _ _ _ q1386 (Oom.L y) (Int.negSucc 3) (Int.ofNat 1) rfl
   have q1388 := Oom.fuse_both _ _ _ _ _ _ q1387 Oom.dotU (Int.negSucc 72) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q1389 := Oom.fuse_pos _ _ _ _ _ _ q1388 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q1390 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.negSucc 72) (Int.ofNat 0) (Int.negSucc 72) rfl
   have q1391 := Oom.fuse_pos _ _ _ _ _ _ q1390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1389 (Oom.FM.Forward.toHolds _ _ q177)
   have q1392 := Oom.fuse_cancel _ _ _ _ _ _ q70 q1119 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1393 := Oom.fuse_both _ _ _ _ _ _ q1392 Oom.dotU (Int.negSucc 0) (Int.ofNat 72) (Int.negSucc 72) (@Eq.refl ℤ (Int.negSucc 72))
   have q1394 := Oom.fuse_neg _ _ _ _ _ _ q1393 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1391
   have q1395 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1137 q1385 q1394)
   have q1396 := Oom.fuse_cancel _ _ _ _ _ _ q76 q1119 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1397 := Oom.fuse_both _ _ _ _ _ _ q1396 Oom.dotU (Int.negSucc 71) (Int.ofNat 72) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1398 := Oom.fuse_pos _ _ _ _ _ _ q1397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1395
   have q1399 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1116))
   have q1400 := Oom.fuse_left _ _ _ _ _ _ q225 q1361 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1401 := Oom.fuse_cancel _ _ _ _ _ _ q1400 q1118 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1402 := Oom.fuse_both _ _ _ _ _ _ q1401 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q1403 := Oom.fuse_neg _ _ _ _ _ _ q1402 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1371
   have q1404 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q21))
   have q1405 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin q9))
   let q1406 := Oom.L q20
   have q1407 := Oom.fuse_cancel _ _ _ _ _ _ q1269 q1406 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1408 := Oom.fuse_both _ _ _ _ _ _ q1407 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1409 := Oom.fuse_neg _ _ _ _ _ _ q1408 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1268
   have q1410 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1406 q1274))) _ q1405 q1409
   have q1411 := Oom.fuse_cancel _ _ _ _ _ _ q234 q1406 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1412 := Oom.fuse_both _ _ _ _ _ _ q1411 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1413 := Oom.fuse_pos _ _ _ _ _ _ q1412 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1410)
   have q1414 := Oom.fuse_left _ _ _ _ _ _ q225 q1406 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1415 := Oom.L q21
   have q1416 := Oom.fuse_cancel _ _ _ _ _ _ q1414 q1415 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1417 := Oom.fuse_both _ _ _ _ _ _ q1416 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1418 := Oom.fuse_neg _ _ _ _ _ _ q1417 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1413
   have q1419 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1415 (Oom.dot (Int.ofNat 1) q1406 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1415
     (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) Oom.dotZ)))) _ q1404 q1418 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q238 _ q306 q1415 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q305)
   have q1420 := Oom.fuse_cancel _ _ _ _ _ _ q234 q1415 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1421 := Oom.fuse_both _ _ _ _ _ _ q1420 Oom.dotU (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q1422 := Oom.fuse_pos _ _ _ _ _ _ q1421 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1419)
   have q1423 := Oom.fuse_left _ _ _ _ _ _ q225 q1415 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1424 := Oom.fuse_cancel _ _ _ _ _ _ q1423 q1118 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1425 := Oom.fuse_both _ _ _ _ _ _ q1424 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q1426 := Oom.fuse_neg _ _ _ _ _ _ q1425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1422
   have q1427 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1118 (Oom.dot (Int.ofNat 1) q1361 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1118
     (Oom.dot (Int.ofNat 1) q1415 Oom.dotZ)))) _ q1399 q1403 q1426
   have q1428 := Oom.fuse_pos _ _ _ _ _ _ q1131 rfl rfl rfl true _ q1398 (Oom.FM.Forward.toHolds _ _ q1427)
   have q1429 := Oom.fuse_neg _ _ _ _ _ _ q1126 rfl rfl rfl false false q1428
   have q1430 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 2577)
   have q1431 := Oom.fuse_cancel _ _ _ _ _ _ q1430 (Oom.L y) (Int.negSucc 4) (Int.ofNat 1) rfl
   have q1432 := Oom.fuse_both _ _ _ _ _ _ q1431 Oom.dotU (Int.negSucc 76) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q1433 := Oom.fuse_pos _ _ _ _ _ _ q1432 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q1434 := Oom.fuse_both _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 3) (Int.negSucc 0) (Int.negSucc 4) rfl
   have q1435 := Oom.fuse_cancel _ _ _ _ _ _ q1434 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1436 := Oom.fuse_both _ _ _ _ _ _ q1435 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) rfl
   have q1437 := Oom.fuse_pos _ _ _ _ _ _ q1436 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1433 (Oom.FM.Forward.toHolds _ _ q177)
   have q1438 := Oom.fuse_cancel _ _ _ _ _ _ q32 q1117 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1439 := Oom.fuse_both _ _ _ _ _ _ q1438 Oom.dotU (Int.negSucc 0) (Int.ofNat 76) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
   have q1440 := Oom.fuse_neg _ _ _ _ _ _ q1439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1437
   have q1441 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1122 q1429 q1440)
   have q1442 := Oom.fuse_cancel _ _ _ _ _ _ q479 q1117 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1443 := Oom.fuse_both _ _ _ _ _ _ q1442 Oom.dotU (Int.negSucc 75) (Int.ofNat 76) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1444 := Oom.fuse_pos _ _ _ _ _ _ q1443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1441
   have q1445 := Oom.fuse_left _ _ _ _ _ _ q32 q1117 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1446 := Oom.fuse_cancel _ _ _ _ _ _ q1445 q1088 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1447 := Oom.fuse_both _ _ _ _ _ _ q1446 Oom.dotU (Int.ofNat 0) (Int.ofNat 76) (Int.negSucc 75) (@Eq.refl ℤ (Int.negSucc 75))
   have q1448 := Oom.fuse_neg _ _ _ _ _ _ q1447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1444
   have q1449 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1088 (Oom.dot (Int.ofNat 1) q1117 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q22 _ (@Oom.eq_le q22 _ rfl)) q1448
   have q1450 := Oom.fuse_left _ _ _ _ _ _ q479 (Oom.L (2 ^ shield 80)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1451 := Oom.fuse_cancel _ _ _ _ _ _ q1450 q1088 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1452 := Oom.fuse_both _ _ _ _ _ _ q1451 Oom.dotU (Int.negSucc 155) (Int.ofNat 76) (Int.negSucc 79) (@Eq.refl ℤ (Int.negSucc 79))
   have q1453 := Oom.fuse_pos _ _ _ _ _ _ q1452 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1108 (Oom.FM.Forward.toHolds _ _ q1449)
   have q1454 := Oom.fuse_neg _ _ _ _ _ _ q1095 rfl rfl rfl false false q1453
   have q1455 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 2657)
   have q1456 := Oom.fuse_cancel _ _ _ _ _ _ q1455 (Oom.L y) (Int.negSucc 4) (Int.ofNat 1) rfl
   have q1457 := Oom.fuse_both _ _ _ _ _ _ q1456 Oom.dotU (Int.negSucc 156) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q1458 := Oom.fuse_pos _ _ _ _ _ _ q1457 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   have q1459 := Oom.fuse_both _ _ _ _ _ _ q1435 Oom.dotU (Int.negSucc 156) (Int.ofNat 0) (Int.negSucc 156) rfl
   have q1460 := Oom.fuse_pos _ _ _ _ _ _ q1459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1458 (Oom.FM.Forward.toHolds _ _ q177)
   have q1461 := Oom.fuse_cancel _ _ _ _ _ _ q32 q1087 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1462 := Oom.fuse_both _ _ _ _ _ _ q1461 Oom.dotU (Int.negSucc 0) (Int.ofNat 156) (Int.negSucc 156) (@Eq.refl ℤ (Int.negSucc 156))
   have q1463 := Oom.fuse_neg _ _ _ _ _ _ q1462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1460
   have q1464 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1091 q1454 q1463)
   have q1465 := Oom.fuse_cancel _ _ _ _ _ _ q479 q1087 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1466 := Oom.fuse_both _ _ _ _ _ _ q1465 Oom.dotU (Int.negSucc 155) (Int.ofNat 156) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1467 := Oom.fuse_pos _ _ _ _ _ _ q1466 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1464
   have q1468 := Oom.fuse_left _ _ _ _ _ _ q32 q1087 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1469 := Oom.fuse_cancel _ _ _ _ _ _ q1468 q1082 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1470 := Oom.fuse_both _ _ _ _ _ _ q1469 Oom.dotU (Int.ofNat 1) (Int.ofNat 157) (Int.negSucc 155) (@Eq.refl ℤ (Int.negSucc 155))
   have q1471 := Oom.fuse_neg _ _ _ _ _ _ q1470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1467
   have q1472 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1082 (Oom.dot (Int.ofNat 1) q487 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1082
     (Oom.dot (Int.ofNat 1) q1087 Oom.dotZ)))) _ q484 q1085 q1471
   have q1473 := Oom.fuse_cancel _ _ _ _ _ _ q479 q1082 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1474 := Oom.fuse_both _ _ _ _ _ _ q1473 Oom.dotU (Int.negSucc 156) (Int.ofNat 157) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1475 := Oom.fuse_pos _ _ _ _ _ _ q1474 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1472)
   have q1476 := Oom.fuse_left _ _ _ _ _ _ q32 q1082 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1477 := Oom.fuse_cancel _ _ _ _ _ _ q1476 q480 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1478 := Oom.fuse_both _ _ _ _ _ _ q1477 Oom.dotU (Int.ofNat 0) (Int.ofNat 157) (Int.negSucc 156) (@Eq.refl ℤ (Int.negSucc 156))
   have q1479 := Oom.fuse_neg _ _ _ _ _ _ q1478 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1475
   let q1480 := Nat.card I * peak fun (i : I) => q26
   have q1481 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1480))
   have q1483 := Oom.Laws.L_leRow _ _ (peak_le (fun (q1482 : I) => Nat.le_refl q26))
   have q1484 := @Eq.refl ℕ (@Finset.sum (Fin s) ℕ _ (@Finset.univ (Fin s) (Fintype.ofFinite (Fin s))) (fun i => 0))
   have q1485 := @Oom.sum_bound (Fin s) (Fintype.ofFinite (Fin s)) (fun i => 0)
   have q1486 := @Eq.refl ℕ (q514 * peak fun (i : Fin s) => OfNat.ofNat (nat_lit 0))
   have q1487 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q1486))
   have q1489 := Oom.Laws.L_leRow _ _ (peak_le (fun (q1488 : Fin s) => Nat.le_refl 0))
   let q1490 := Oom.L (peak fun (i : Fin s) => OfNat.ofNat (nat_lit 0))
   have q1491 := Oom.fuse_cancel _ _ _ _ _ _ q334 q1490 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1492 := Oom.fuse_both _ _ _ _ _ _ q1491 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1493 := Oom.fuse_neg _ _ _ _ _ _ q1492 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q339
   have q1494 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1490 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ q1489 q1493
   have q1495 := Oom.fuse_cancel _ _ _ _ _ _ q38 q1490 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1496 := Oom.fuse_both _ _ _ _ _ _ q1495 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1497 := Oom.fuse_pos _ _ _ _ _ _ q1496 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1494)
   let q1498 := Oom.L (q514 * peak fun (i : Fin s) => OfNat.ofNat (nat_lit 0))
   let q1499 := Oom.dot (Int.negSucc (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1498 Oom.dotZ)
   have q1500 := Oom.FM.Forward.constImp (Oom.Miss false q1499) _ q1497
   have q1501 := Oom.FM.Forward.lift2 (Oom.Miss false q1499) _ _ q1487 (@Oom.FM.Forward.trivialImp _) q1500
   have q1502 := Oom.fuse_cancel _ _ _ _ _ _ q38 q1498 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1503 := Oom.fuse_both _ _ _ _ _ _ q1502 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1504 := Oom.fuse_pos _ _ _ _ _ _ q1503 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1501)
   have q1505 := Oom.fuse_left _ _ _ _ _ _ q30 q1498 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1506 := @Oom.L (@Finset.sum (Fin s) ℕ _ (@Finset.univ (Fin s) (Fintype.ofFinite (Fin s))) (fun i => 0))
   have q1507 := Oom.fuse_cancel _ _ _ _ _ _ q1505 q1506 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1508 := Oom.fuse_both _ _ _ _ _ _ q1507 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1509 := Oom.fuse_neg _ _ _ _ _ _ q1508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1504
   have q1510 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1506 (Oom.dot (Int.ofNat 1) q1498 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1485) q1509
   have q1511 := Oom.fuse_cancel _ _ _ _ _ _ q38 q1506 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1512 := Oom.fuse_both _ _ _ _ _ _ q1511 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1513 := Oom.fuse_pos _ _ _ _ _ _ q1512 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1510)
   have q1514 := Oom.fuse_left _ _ _ _ _ _ q30 q1506 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1515 := Oom.L q26
   have q1516 := Oom.fuse_cancel _ _ _ _ _ _ q1514 q1515 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1517 := Oom.fuse_both _ _ _ _ _ _ q1516 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1518 := Oom.fuse_neg _ _ _ _ _ _ q1517 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1513
   have q1519 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1515 (Oom.dot (Int.ofNat 1) q1506 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le q26 _ q1484)) q1518
   have q1520 := Oom.fuse_cancel _ _ _ _ _ _ q38 q1515 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1521 := Oom.fuse_both _ _ _ _ _ _ q1520 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1522 := Oom.fuse_pos _ _ _ _ _ _ q1521 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1519)
   have q1523 := Oom.fuse_left _ _ _ _ _ _ q30 q1515 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1524 := Oom.L (peak fun (i : I) => q26)
   have q1525 := Oom.fuse_cancel _ _ _ _ _ _ q1523 q1524 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1526 := Oom.fuse_both _ _ _ _ _ _ q1525 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1527 := Oom.fuse_neg _ _ _ _ _ _ q1526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1522
   have q1528 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1524 (Oom.dot (Int.ofNat (nat_lit 1)) q1515 Oom.dotZ)))) _ q1483 q1527
   have q1529 := Oom.fuse_cancel _ _ _ _ _ _ q38 q1524 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1530 := Oom.fuse_both _ _ _ _ _ _ q1529 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1531 := Oom.fuse_pos _ _ _ _ _ _ q1530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1528)
   let q1532 := Oom.L q1480
   let q1533 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1532 Oom.dotZ)
   have q1534 := Oom.FM.Forward.constImp (Oom.Miss false q1533) _ q1531
   have q1535 := Oom.FM.Forward.lift2 (Oom.Miss false q1533) _ _ (And.right q1481) (@Oom.FM.Forward.trivialImp _) q1534
   have q1536 := Oom.fuse_cancel _ _ _ _ _ _ q38 q1532 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1537 := Oom.fuse_both _ _ _ _ _ _ q1536 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1538 := Oom.fuse_pos _ _ _ _ _ _ q1537 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1535)
   have q1539 := Oom.fuse_left _ _ _ _ _ _ q30 q1532 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1540 := @Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => q26))
   have q1541 := Oom.fuse_cancel _ _ _ _ _ _ q1539 q1540 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1542 := Oom.fuse_both _ _ _ _ _ _ q1541 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1543 := Oom.fuse_neg _ _ _ _ _ _ q1542 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1538
   have q1544 := @Oom.sum_bound I (Fintype.ofFinite I) (fun i => q26)
   have q1545 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1540 (Oom.dot (Int.ofNat 1) q1532 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1544) q1543
   have q1546 := Oom.fuse_cancel _ _ _ _ _ _ q38 q1540 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1547 := Oom.fuse_both _ _ _ _ _ _ q1546 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1548 := Oom.fuse_pos _ _ _ _ _ _ q1547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1545)
   have q1549 := Oom.fuse_left _ _ _ _ _ _ q30 q1540 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1550 := Oom.L (tally fun (i : I) => q26)
   have q1551 := Oom.fuse_cancel _ _ _ _ _ _ q1549 q1550 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1552 := Oom.fuse_both _ _ _ _ _ _ q1551 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1553 := Oom.fuse_neg _ _ _ _ _ _ q1552 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1548
   have q1554 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1550 (Oom.dot (Int.ofNat 1) q1540 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1553
   have q1555 := Oom.fuse_cancel _ _ _ _ _ _ q38 q1550 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1556 := Oom.fuse_both _ _ _ _ _ _ q1555 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1557 := Oom.fuse_pos _ _ _ _ _ _ q1556 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1554)
   have q1558 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 157) Oom.dotU (Oom.dot (Int.negSucc 0) q480 (Oom.dot (Int.ofNat 1) (Oom.L x) (Oom.dot (Int.ofNat 4) (Oom.L y) Oom.dotZ))))) _ q1557
   have q1559 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q480 (Oom.dot (Int.ofNat 1) q1082 Oom.dotZ)))) _ _ (And.left q483) q1479 q1558
   have q1560 := Oom.fuse_pos _ _ _ _ _ _ q482 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1559)
   have q1561 := Oom.fuse_left _ _ _ _ _ _ q32 q480 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1562 := Oom.fuse_cancel _ _ _ _ _ _ q1561 q35 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1563 := Oom.fuse_both _ _ _ _ _ _ q1562 Oom.dotU (Int.ofNat 1) (Int.ofNat 158) (Int.negSucc 156) (@Eq.refl ℤ (Int.negSucc 156))
   have q1564 := Oom.fuse_neg _ _ _ _ _ _ q1563 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1560
   have q1565 := Oom.fuse_both _ _ _ _ _ _ q598 (Oom.L y) (Int.ofNat 4) (Int.negSucc 9) (Int.negSucc 2) rfl
   have q1566 := Oom.fuse_cancel _ _ _ _ _ _ q1565 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1567 := Oom.fuse_cancel _ _ _ _ _ _ q1566 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1568 := Oom.fuse_both _ _ _ _ _ _ q1567 Oom.dotU (Int.ofNat 158) (Int.ofNat 0) (Int.ofNat 79) (@Eq.refl ℤ (Int.ofNat 158))
   have q1569 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1421)
   have q1570 := Oom.fuse_cancel _ _ _ _ _ _ q1569 (Oom.L y) (Int.negSucc 2) (Int.ofNat 1) rfl
   have q1571 := Oom.fuse_both _ _ _ _ _ _ q1570 Oom.dotU (Int.ofNat 79) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q1572 := Oom.fuse_pos _ _ _ _ _ _ q1571 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q66
   let q1574 := Oom.L q2
   have q1577 := Oom.fuse_right _ _ _ _ _ _ q30 (Oom.L y) (Int.negSucc 9) (Int.ofNat 10) rfl
   have q1578 := Oom.fuse_right _ _ _ _ _ _ q1577 (Oom.L x) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1579 := Oom.fuse_left _ _ _ _ _ _ q1578 q1574 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1580 := Oom.fuse_cancel _ _ _ _ _ _ q1579 q35 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1581 := Oom.fuse_both _ _ _ _ _ _ q1580 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1582 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L y) (Int.ofNat 10) (Int.negSucc 9) rfl
   have q1583 := Oom.fuse_cancel _ _ _ _ _ _ q1582 (Oom.L x) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1584 := Oom.fuse_cancel _ _ _ _ _ _ q1583 q1574 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1585 := Oom.fuse_both _ _ _ _ _ _ q1584 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q1587 := y ^ 10
   let q1588 := Oom.L (x * q1587)
   have q1590 := fun (q1586 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1574 (Oom.dot (Int.negSucc 0) q1588 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ q2 (@Eq.refl ℕ (x * q1587)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1588 q1574 _ _ rfl) q1586)
   let q1592 := Oom.L q1587
   have q1596 := fun (q1591 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1588 (Oom.dot (Int.negSucc 0) q1592 (Oom.dot (Int.negSucc 0) (Oom.L x) Oom.dotZ))))) (q1593 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L x) Oom.dotZ))) (q1594 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1592 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
     (@Oom.Order.ins _ q1588 _ _ _ (@Oom.Order.step _ _ _ q1592 _ _ rfl) rfl) q1591) q1593 q1594
   have q1597 := Oom.fuse_cancel _ _ _ _ _ _ q1577 (Oom.L x) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1598 := Oom.fuse_left _ _ _ _ _ _ q1597 q1592 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1599 := Oom.fuse_cancel _ _ _ _ _ _ q1598 q1588 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1600 := Oom.fuse_both _ _ _ _ _ _ q1599 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1601 := Oom.fuse_neg _ _ _ _ _ _ q1600 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q1582 q1592 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo y _ q1587 rfl 10 rfl (@Eq.refl Bool true))))
   have q1602 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 5001)
   have q1603 := Oom.fuse_cancel _ _ _ _ _ _ q1602 (Oom.L y) (Int.negSucc 9) (Int.ofNat 1) rfl
   have q1604 := Oom.fuse_both _ _ _ _ _ _ q1603 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
   have q1605 := Oom.fuse_pos _ _ _ _ _ _ q1604 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q66
   have q1606 := Oom.fuse_right _ _ _ _ _ _ q38 (Oom.L y) (Int.negSucc 9) (Int.negSucc 9) rfl
   have q1607 := Oom.fuse_cancel _ _ _ _ _ _ q1606 q1592 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1608 := Oom.fuse_both _ _ _ _ _ _ q1607 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1609 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q1587) _ (@Eq.refl ℕ 10) (@Eq.refl Bool true)
   have q1610 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1592 (Oom.dot (Int.negSucc 9) (Oom.L y) Oom.dotZ))) q1609
   have q1611 := Oom.fuse_pos _ _ _ _ _ _ q1608 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1605 q1610
   let q1612 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1588 (Oom.dot (Int.negSucc 0) (Oom.L x) (Oom.dot (Int.negSucc 9) (Oom.L y) Oom.dotZ)))
   have q1613 := Oom.FM.Forward.constImp (Oom.Miss false q1612) _ q1611
   have q1614 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1615 := Oom.fuse_pos _ _ _ _ _ _ q293 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q66
   have q1616 := Oom.fuse_pos _ _ _ _ _ _ q1614 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1615 (Oom.FM.Forward.toHolds _ _ q177)
   have q1617 := Oom.FM.Forward.constImp (Oom.Miss false q1612) _ q1616
   have q1618 := Oom.FM.Forward.lift3 _ _ _ _ q1596 q1601 q1617 q1613
   have q1619 := Oom.fuse_cancel _ _ _ _ _ _ q1583 q1588 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1620 := Oom.fuse_both _ _ _ _ _ _ q1619 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1621 := Oom.fuse_pos _ _ _ _ _ _ q1620 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1618)
   have q1622 := Oom.fuse_left _ _ _ _ _ _ q1578 q1588 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1623 := Oom.fuse_cancel _ _ _ _ _ _ q1622 q1574 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1624 := Oom.fuse_both _ _ _ _ _ _ q1623 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1625 := Oom.fuse_neg _ _ _ _ _ _ q1624 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1621
   have q1626 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1590 q1625)
   have q1627 := Oom.fuse_pos _ _ _ _ _ _ q1585 rfl rfl rfl true _ Oom.miss_zero q1626
   have q1628 := Oom.fuse_neg _ _ _ _ _ _ q1581 rfl rfl rfl true true q1627
   have q1632 := fun (q1 : Nat.lt q2 q28) => have q1576 := (fun (q1573 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q35 (Oom.dot (Int.negSucc 0) q1574 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1574 q35 _ _ rfl) q1573) :); have q1629 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1576 q1628) :);
     have q1630 := (Oom.fuse_pos _ _ _ _ _ _ q1568 rfl rfl rfl false _ q1572 q1629 :); (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q35 (Oom.dot (Int.ofNat 1) q33 Oom.dotZ))))
                                                                                          (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q35 (Oom.dot (Int.ofNat 1) q480 Oom.dotZ)))) _ q29 q477 q1564 q1630 :)
   exact Nat.le_of_not_gt q1632)

end Ribbon

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
