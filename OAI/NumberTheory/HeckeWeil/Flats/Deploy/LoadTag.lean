-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.HeckeWeil.Flats.Sort
public import OAI.NumberTheory.HeckeWeil.Flats.CheckSpec
public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Code

/-!
# Parsimonious certificate for batched lookup using a permutation tag

`verify_iff`: correct reads iff some valid permutation call verifies;
call then unique. Verification, *excluding* validity, has cost linear
in size of call (`verify`; `test_gates`, `records_zero`).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical
open Finset

namespace LoadTag

variable {α ι κ : Type} {n w : ℕ}

-- Flat list of key/value pairs; certify that the key determines the value.
abbrev Log (ι α : Type) (n : ℕ) := Fin n → ι × α

variable [Bus ι] [Bus α] [Finite (Pin ι)] [Finite (Pin α)]

def Agrees (u : Log ι α n) : Prop :=
  ∀ i j, (u i).1 = (u j).1 → (u i).2 = (u j).2

def key (u : Log ι α n) (i : Fin n) := serial (u i).1

/-- Stable-sort order by key, *and* consistent value across ties. -/
def ordered (a b : (ι × α) × Fin n) : Prop :=
  serial a.1.1 ≤ serial b.1.1 ∧
    (serial a.1.1 = serial b.1.1 → a.1.2 = b.1.2 ∧ a.2 < b.2)

omit [Bus α] [Finite (Pin α)] in
lemma ordered_trans {a b d : (ι × α) × Fin n} (h₁ : ordered a b) (h₂ : ordered b d) :
    ordered a d := by
  refine ⟨h₁.1.trans h₂.1, fun h => ?_⟩
  obtain ⟨e, i⟩ := h₁.2 (h₁.1.antisymm (h₂.1.trans_eq h.symm))
  obtain ⟨f, j⟩ := h₂.2 (h₂.1.antisymm (h.symm.trans_le h₁.1))
  exact ⟨e.trans f, i.trans j⟩

omit [Bus α] [Finite (Pin α)] in
lemma ordered_iff (u : Log ι α n) (σ : Equiv.Perm (Fin n)) :
    (∀ i j, i < j → ordered (u (σ i), σ i) (u (σ j), σ j)) ↔
      Agrees u ∧ σ = Tuple.sort (key u) := by
  rw [Tuple.eq_sort_iff]
  constructor
  · intro h
    refine ⟨?_, monotone_iff_forall_lt.mpr (fun i j he => (h i j he).1),
      fun i j he e => ((h i j he).2 e).2⟩
    intro i j
    obtain ⟨i, rfl⟩ := σ.surjective i
    obtain ⟨j, rfl⟩ := σ.surjective j
    intro e
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact ((h _ _ lt).2 (congrArg serial e)).1
    · rfl
    · exact ((h _ _ gt).2 (congrArg serial e.symm)).1.symm
  · rintro ⟨a, m, t⟩ i j hij
    exact ⟨m hij.le, fun e => ⟨a _ _ (serial_injective e), t i j hij e⟩⟩

variable (hw : width ((ι × α) × Fin n) ≤ w)

def call (u : Log ι α n) (σ : Equiv.Perm (Fin n)) : Call n w :=
  ⟨σ.symm, fun i => enc hw (u i, i), fun i => enc hw (u (σ i), σ i)⟩

lemma valid_call (u : Log ι α n) (σ : Equiv.Perm (Fin n)) : (call hw u σ).Valid :=
  ⟨σ.symm.bijective, by simp [call]⟩

def increasing (x : Fin n → (ι × α) × Fin n) : Prop :=
  ∀ i j, i < j → ordered (x i) (x j)

/-- Verify permutation-call records; destination side in order. -/
def test (u : Log ι α n) (p : Call n w) : Prop :=
  let xs := fun i => (dec hw (p.tgt i)).getD (u i, i)
  p.src = (fun i => enc hw (u i, i)) ∧
    increasing xs

lemma test_call (u : Log ι α n) (σ : Equiv.Perm (Fin n)) :
    test hw u (call hw u σ) ↔ Agrees u ∧ σ = Tuple.sort (key u) := by
  simp [test, call, increasing, ordered_iff]

lemma test_iff (u : Log ι α n) (p : Call n w) :
    test hw u p ∧ p.Valid ↔ Agrees u ∧ p = call hw u (Tuple.sort (key u)) := by
  constructor
  · rintro ⟨h, hp⟩
    let σ := (Equiv.ofBijective _ hp.1).symm
    have e : p = call hw u σ := by
      refine Call.ext rfl h.1 ?_
      funext i
      obtain ⟨j, rfl⟩ := hp.1.2 i
      rw [hp.2, h.1]
      change _ = enc hw (u (σ (σ.symm j)), σ (σ.symm j))
      rw [σ.apply_symm_apply]
    rw [e, test_call] at h
    exact ⟨h.1, e.trans (by rw [h.2])⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(test_call ..).mpr ⟨a, rfl⟩, valid_call ..⟩

set_option maxHeartbeats 4000000 in
lemma increasing_gates :
    Gates (increasing (α := α) (ι := ι) (n := n))
      (2 ^ 24 * n * (1 + width ((ι × α) × Fin n))) := by
  -- Only need to test adjacent pairs.
  refine Gates.congr (f := fun x =>
    ∀ j : Fin n, let i : Fin n := ⟨j.val - 1, by omega⟩; i ≥ j ∨ ordered (x i) (x j)) ?_ ?_
  · (suffices q0 : (tally fun (i : Fin n) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 128) * (OfNat.ofNat
       (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (OfNat.ofNat (nat_lit 2) ^ width ι)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 2) * width (Fin
       (OfNat.ofNat (nat_lit 2) ^ width ι)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width α + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 128) * (OfNat.ofNat
       (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) n)) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin n) ≤ OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat
       (nat_lit 24) * n * (OfNat.ofNat (nat_lit 1) + width ((ι × α) × Fin n)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        have q2 := @Cost.own (Fin n → (ι × α) × Fin n) instBusForall
        have q14 := fun (q1 : Fin n) => have q3 := ((by omega : (q1.val - 1 < n)) :); have q4 := (@Cost.eval _ _ _ _ _ _ (fun s => s) q2 (⟨q1.val - 1, q3⟩) :); have q5 := (Cost.map (Cost.fst (Cost.fst q4)) (@Gates.serial_wire _ _ qi3) :);
          have q6 := (Cost.fst (@Cost.eval _ _ _ _ _ _ (fun s => s) q2 q1) :); have q7 := (Cost.map (Cost.fst q6) (@Gates.serial_wire _ _ qi3) :); have q8 := (Cost.map (Cost.pair q5 q7) (@Gates.fin_le (2 ^ width ι)) :);
          have q9 := (Cost.pair (@Cost.map _ _ _ _ Prop _ _ _ _ _ (@Cost.pair _ _ _ α α _ _ _ _ _ (@Cost.snd _ _ ι α _ _ _ _ (Cost.fst q4)) (@Cost.snd _ _ ι α _ _ _ _ q6)) (@Gates.eq_pin α _ qi4)) (@Cost.map _ _ _ _ Prop _ _ _ _ _
          (@Cost.pair _ _ _ _ _ _ _ _ _ _ (@Cost.snd _ _ _ _ _ _ _ _ q4) (@Cost.snd _ _ _ _ _ _ _ _ (@Cost.eval _ _ _ _ _ _ (fun s => s) q2 q1))) (@Gates.fin_lt n)) :); have q10 := (Cost.pair (@Cost.map _ _ _ _ Prop _ _ _ _ _
          (Cost.pair q5 q7) (@Gates.eq_pin _ _ (@instFinitePinFin _))) (Cost.map q9 Gates.andProp) :); have q11 := (Cost.map (Cost.pair q8 (Cost.map q10 Gates.impProp)) Gates.andProp :); have q12 := (@Cost.const
          (Fin n → (ι × α) × Fin n) Prop instBusProp (Deck.own (Fin n → (ι × α) × Fin n)) (⟨q1.val - 1, q3⟩ ≥ q1) :); have q13 := (@Cost.pair (Fin n → (ι × α) × Fin n) 0 (0 + 0 + (0 + 0) + 128 * (1 + Nat.clog 2
          (2 ^ width ι)) + (0 + 0 + (0 + 0) + 2 * width (Fin (2 ^ width ι)) + (0 + 0 + 2 * width α + (0 + 0 + 128 * (1 + Nat.clog 2 n)) + 1) + 1) + 1) Prop Prop _ _ (Deck.own (Fin n → (ι × α) × Fin n)) (fun s => ⟨q1.val - 1, q3⟩ ≥ q1)
          (fun s => ordered (s ⟨q1.val - 1, q3⟩) (s q1)) q12 q11 :); (Cost.map q13 Gates.orProp :)
        have q15 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin n) (Fin.fintype n)) _ _ _ _ q14
        have q16 := @Gates.allFin _ (@Finite.of_fintype (Fin n) (Fin.fintype n))
        exact Cost.le (Cost.map q15 q16) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2 qi3 qi4
                                                let q2 := width ((ι × α) × Fin n)
                                                let q3 := 2 ^ 24 * n * (1 + q2)
                                                have q4 := @Finite.of_fintype (Fin n) (Fin.fintype n)
                                                let q5 := 2 ^ width ι
                                                let q6 := 1 + Nat.clog 2 q5
                                                let q7 := 128 * q6
                                                let q8 := 0 + 0 + (0 + 0) + q7
                                                let q9 := width (Fin q5)
                                                let q10 := 2 * q9
                                                let q11 := 0 + 0 + (0 + 0) + q10
                                                let q12 := 0 + 0 + 2 * width α
                                                let q13 := 128 * (1 + Nat.clog 2 n)
                                                let q14 := 0 + 0 + q13
                                                let q15 := q12 + q14
                                                let q16 := q15 + 1
                                                let q17 := q11 + q16
                                                let q18 := q17 + 1
                                                let q19 := q8 + q18
                                                let q20 := q19 + 1
                                                let q21 := 0 + q20
                                                let q22 := q21 + 1
                                                let q23 := tally fun (i : Fin n) => q22
                                                let q24 := q23 + Nat.card (Fin n)
                                                let q26 := Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ
                                                let q27 := Oom.dot (Int.negSucc 7) Oom.dotU q26
                                                let q29 := Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ
                                                let q30 := Oom.dot (Int.negSucc 0) Oom.dotU q29
                                                have q33 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 9)
                                                have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 0) rfl
                                                have q39 := fun (q25 : Oom.Miss true q27 → False) (q28 : Oom.Miss false q30 → False) => have q37 := (fun (q32 : Oom.Holds true q27) =>
                                                  have q36 := (Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q32 :); (q28 q36 :) :); (Oom.pivot _ _ (fun (q31 : Oom.Miss true q27) => q25 q31) q37 :)
                                                let q41 := Oom.dot (Int.ofNat 0) Oom.dotU q26
                                                have q46 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q52 := fun (q40 : Oom.Miss false q41 → False) (q42 : Oom.Miss false q30 → Oom.Miss true q27 → False) (q43 : Oom.Miss true q27) => have q50 := (fun (q45 : Oom.Holds false q41) =>
                                                  have q49 := (Oom.fuse_pos _ _ _ _ _ _ q48 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q45 :); (q42 q49 q43 :) :);
                                                  (Oom.pivot _ _ (fun (q44 : Oom.Miss false q41) => q40 q44) q50 :)
                                                let q54 := Oom.L (Nat.card (Fin n))
                                                let q55 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 q26)
                                                let q57 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q54 Oom.dotZ)
                                                have q61 := Oom.fuse_right _ _ _ _ _ _ q46 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q54 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q67 := fun (q53 : Oom.Miss false q55 → False) (q56 : Oom.Miss false q57 → False) (q58 : Oom.Miss false q41) => have q65 := (fun (q60 : Oom.Holds false q55) =>
                                                  have q64 := (Oom.fuse_pos _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q58 q60 :); (q56 q64 :) :);
                                                  (Oom.pivot _ _ (fun (q59 : Oom.Miss false q55) => q53 q59) q65 :)
                                                have q68 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin n))
                                                let q70 := peak fun (i : Fin n) => q22
                                                let q71 := Oom.L (Nat.card (Fin n) * q70)
                                                let q72 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q71 Oom.dotZ)
                                                let q74 := Oom.dot (Int.ofNat 1) q71 Oom.dotZ
                                                have q81 := fun (q69 : Oom.Miss false q72 → Oom.Miss false q57 → False) (q73 : Oom.Miss false q57 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q74) → False) (q75 : Oom.Miss false q57) =>
                                                  have q79 := (fun (q77 : Oom.Holds false q72) => q73 q75 (@Oom.fuse_pos _ _ _ _ q72 _ (@Oom.fuse_both _ _ _ q74 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q46 q71 _ _ rfl) _ _ _ _ rfl)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q77) :); (Oom.pivot _ _ (fun (q76 : Oom.Miss false q72) => q69 q76 q75) q79 :)
                                                have q82 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin n) * q70))
                                                let q84 := Oom.L q23
                                                let q85 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q84 q74)
                                                let q87 := Oom.dot (Int.ofNat 1) q84 Oom.dotZ
                                                have q92 := Oom.fuse_right _ _ _ _ _ _ q46 q71 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 q84 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q98 := fun (q83 : Oom.Miss false q85 → False) (q86 : Oom.Miss false q57 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q87) → False) (q88 : Oom.Miss false q57) (q89 : Oom.Miss false
                                                  (Oom.dot (Int.ofNat 0) Oom.dotU q74)) => have q96 := (fun (q91 : Oom.Holds false q85) => have q95 := (Oom.fuse_pos _ _ _ _ _ _ q94 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q89 q91 :); (q86 q88 q95 :) :); (Oom.pivot _ _ (fun (q90 : Oom.Miss false q85) => q83 q90) q96 :)
                                                have q99 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                have q100 := Oom.fuse_right _ _ _ _ _ _ q99 q71 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q101 := Oom.fuse_left _ _ _ _ _ _ q100 (@Oom.L (@Finset.sum (Fin n) ℕ _ (@univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => q22))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 q84 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q104 := Oom.fuse_cancel _ _ _ _ _ _ q46 q71 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 (@Oom.L (@Finset.sum (Fin n) ℕ _ (@univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => q22))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q107 := @Oom.sum_bound (Fin n) (Fintype.ofFinite (Fin n)) (fun i => q22)
                                                have q108 := Oom.FM.Forward.toHolds _ (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin n) ℕ _ (@univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i =>
                                                  q22))) q74)) (Oom.Laws.L_leRow _ _ q107)
                                                have q109 := Oom.fuse_pos _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q108
                                                have q110 := Oom.fuse_neg _ _ _ _ _ _ q103 rfl rfl rfl false false q109
                                                have q111 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) q84 (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin n) ℕ _ (@univ (Fin n)
                                                  (Fintype.ofFinite (Fin n))) (fun i => q22))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q23 _ (@Oom.eq_le q23 _ rfl)) q110
                                                let q113 := Oom.L q24
                                                let q114 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q113 q87)
                                                have q121 := Oom.fuse_right _ _ _ _ _ _ q46 q84 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 q113 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q126 := fun (q112 : Oom.Miss false q114 → Oom.Miss false q57 → False) (q115 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q113 Oom.dotZ)) → False)
                                                  (q116 : Oom.Miss false q57) (q117 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q87)) => have q119 := (fun (q118 : Oom.Miss false q114) => q112 q118 q116 :); have q125 := (fun
                                                  (q120 : Oom.Holds false q114) => have q124 := (Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q117 q120 :); (q115 q124 :) :);
                                                  (Oom.pivot _ _ q119 q125 :)
                                                have q127 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q24))
                                                have q137 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
                                                have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 0) rfl
                                                have q142 := fun (q130 : Oom.Miss false q30 → Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q27 → False) (q131 : Oom.Miss false
                                                  (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q132 : Oom.Miss false q30) (q133 : Oom.Miss true q27) => have q135 := (fun (q134 : Oom.Miss true
                                                  (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q130 q132 q134 q133 :); have q141 := (fun (q136 : Oom.Holds true (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot
                                                  (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q140 := (Oom.fuse_pos _ _ _ _ _ _ q139 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q136 :); (q131 q140 :) :);
                                                  (Oom.pivot _ _ q135 q141 :)
                                                let q144 := Oom.L (Nat.clog 2 n)
                                                let q145 := Oom.dot (Int.ofNat 1) q144 Oom.dotZ
                                                let q146 := Oom.dot (Int.negSucc 7) Oom.dotU q145
                                                let q148 := Oom.dot (Int.negSucc 0) q144 q26
                                                have q155 := Oom.fuse_left _ _ _ _ _ _ q46 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.negSucc 7) (Int.negSucc 7) rfl
                                                have q160 := fun (q143 : Oom.Miss false q30 → Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q146 → False) (q147 : Oom.Miss false
                                                  (Oom.dot (Int.ofNat 0) Oom.dotU q148) → False) (q149 : Oom.Miss false q30) (q150 : Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
                                                  (q151 : Oom.Miss true q27) => have q153 := (fun (q152 : Oom.Miss true q146) => q143 q149 q150 q152 :); have q159 := (fun (q154 : Oom.Holds true q146) =>
                                                  have q158 := (Oom.fuse_pos _ _ _ _ _ _ q157 rfl rfl rfl false _ q151 q154 :); (q147 q158 :) :); (Oom.pivot _ _ q153 q159 :)
                                                let q162 := Oom.L (width ι)
                                                let q163 := Oom.dot (Int.ofNat 1) q162 Oom.dotZ
                                                let q164 := Oom.dot (Int.negSucc 11) Oom.dotU q163
                                                let q166 := Oom.dot (Int.negSucc 0) q162 Oom.dotZ
                                                let q167 := Oom.dot (Int.negSucc 0) Oom.dotU q166
                                                let q168 := Oom.dot (Int.negSucc 0) q162 q29
                                                let q169 := Oom.dot (Int.negSucc 23) Oom.dotU q168
                                                let q170 := Oom.dot (Int.negSucc 0) q162 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                                let q171 := Oom.dot (Int.negSucc 7) Oom.dotU q170
                                                let q172 := Oom.dot (Int.negSucc 0) q162 q145
                                                let q173 := Oom.dot (Int.negSucc 7) Oom.dotU q172
                                                have q180 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 13)
                                                have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.negSucc 0) (Int.negSucc 11) (Int.negSucc 0) rfl
                                                have q184 := Oom.fuse_left _ _ _ _ _ _ q46 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.negSucc 23) (Int.negSucc 11) (Int.negSucc 35) rfl
                                                have q189 := Oom.fuse_left _ _ _ _ _ _ q46 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.negSucc 7) (Int.negSucc 11) (Int.negSucc 19) rfl
                                                have q194 := Oom.fuse_left _ _ _ _ _ _ q46 q144 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.negSucc 7) (Int.negSucc 11) (Int.negSucc 19) rfl
                                                have q200 := fun (q161 : Oom.Miss false q30 → Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q164 → Oom.Miss true q146 → False)
                                                  (q165 : Oom.Miss false q30 → Oom.Miss false q167 → Oom.Miss true q169 → Oom.Miss true q171 → Oom.Miss true q173 → False) (q174 : Oom.Miss false q30) (q175 : Oom.Miss true (Oom.dot
                                                  (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q176 : Oom.Miss true q146) => have q178 := (fun (q177 : Oom.Miss true q164) => q161 q174 q175 q177 q176 :);
                                                  have q187 := (Oom.weaken true false (Int.negSucc 35) (Int.negSucc 0) q29 rfl q174 :); have q192 := (Oom.weaken true true (Int.negSucc 19) (Int.negSucc 7) (Oom.dot (Int.ofNat 1)
                                                  (Oom.L 1) Oom.dotZ) rfl q175 :); have q197 := (Oom.weaken true true (Int.negSucc 19) (Int.negSucc 7) q145 rfl q176 :); have q199 := (fun (q179 : Oom.Holds true q164) =>
                                                  have q183 := (Oom.fuse_pos _ _ _ _ _ _ q182 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q179 :); have q188 := (Oom.fuse_pos _ _ _ _ _ _ q186 rfl rfl rfl true _ q187 q179 :);
                                                  have q193 := (Oom.fuse_pos _ _ _ _ _ _ q191 rfl rfl rfl true _ q192 q179 :); have q198 := (Oom.fuse_pos _ _ _ _ _ _ q196 rfl rfl rfl true _ q197 q179 :);
                                                  (q165 q174 q183 q188 q193 q198 :) :); (Oom.pivot _ _ q178 q199 :)
                                                let q202 := Oom.L (width α)
                                                let q203 := Oom.dot (Int.ofNat 1) q202 Oom.dotZ
                                                let q204 := Oom.dot (Int.negSucc 14) Oom.dotU q203
                                                let q206 := Oom.dot (Int.negSucc 0) q202 Oom.dotZ
                                                let q207 := Oom.dot (Int.negSucc 0) Oom.dotU q206
                                                let q208 := Oom.dot (Int.negSucc 0) q202 q29
                                                let q209 := Oom.dot (Int.negSucc 0) q202 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                                let q210 := Oom.dot (Int.negSucc 0) q202 q163
                                                let q211 := Oom.dot (Int.negSucc 0) q202 q145
                                                have q219 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 16)
                                                have q220 := Oom.fuse_cancel _ _ _ _ _ _ q219 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.negSucc 0) (Int.negSucc 14) (Int.negSucc 0) rfl
                                                have q223 := Oom.fuse_left _ _ _ _ _ _ q46 q162 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.negSucc 11) (Int.negSucc 14) (Int.negSucc 26) rfl
                                                have q228 := Oom.fuse_cancel _ _ _ _ _ _ q184 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.negSucc 23) (Int.negSucc 14) (Int.negSucc 38) rfl
                                                have q232 := Oom.fuse_cancel _ _ _ _ _ _ q189 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.negSucc 7) (Int.negSucc 14) (Int.negSucc 22) rfl
                                                have q236 := Oom.fuse_cancel _ _ _ _ _ _ q194 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.negSucc 7) (Int.negSucc 14) (Int.negSucc 22) rfl
                                                have q241 := fun (q201 : Oom.Miss false q30 → Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1)
                                                  (Oom.L 1) Oom.dotZ)) → Oom.Miss true q164 → Oom.Miss true q204 → Oom.Miss true q146 → False) (q205 : Oom.Miss false q30 → Oom.Miss false q207 → Oom.Miss true (Oom.dot
                                                  (Int.negSucc 23) Oom.dotU q208) → Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU q209) → Oom.Miss true (Oom.dot (Int.negSucc 11) Oom.dotU q210) → Oom.Miss true (Oom.dot
                                                  (Int.negSucc 7) Oom.dotU q211) → False) (q212 : Oom.Miss false q30) (q213 : Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
                                                  (q214 : Oom.Miss true q164) (q215 : Oom.Miss true q146) => have q217 := (fun (q216 : Oom.Miss true q204) => q201 q212 q213 q214 q216 q215 :); have q226 := (Oom.weaken true true
                                                  (Int.negSucc 26) (Int.negSucc 11) q163 rfl q214 :); have q230 := (Oom.weaken true false (Int.negSucc 38) (Int.negSucc 0) q29 rfl q212 :); have q234 := (Oom.weaken true true (Int.negSucc 22)
                                                  (Int.negSucc 7) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q213 :); have q238 := (Oom.weaken true true (Int.negSucc 22) (Int.negSucc 7) q145 rfl q215 :); have q240 := (fun
                                                  (q218 : Oom.Holds true q204) => have q222 := (Oom.fuse_pos _ _ _ _ _ _ q221 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q218 :);
                                                  have q227 := (Oom.fuse_pos _ _ _ _ _ _ q225 rfl rfl rfl true _ q226 q218 :); have q231 := (Oom.fuse_pos _ _ _ _ _ _ q229 rfl rfl rfl true _ q230 q218 :);
                                                  have q235 := (Oom.fuse_pos _ _ _ _ _ _ q233 rfl rfl rfl true _ q234 q218 :); have q239 := (Oom.fuse_pos _ _ _ _ _ _ q237 rfl rfl rfl true _ q238 q218 :);
                                                  (q205 q212 q222 q231 q235 q227 q239 :) :); (Oom.pivot _ _ q217 q240 :)
                                                let q244 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q29
                                                have q253 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 17)
                                                have q254 := Oom.fuse_cancel _ _ _ _ _ _ q253 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 7) (Int.negSucc 23) (Int.negSucc 0) rfl
                                                have q257 := Oom.fuse_left _ _ _ _ _ _ q46 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 9) (Int.negSucc 23) (Int.negSucc 14) rfl
                                                have q262 := Oom.fuse_cancel _ _ _ _ _ _ q184 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 0) (Int.negSucc 23) (Int.negSucc 23) rfl
                                                have q265 := Oom.fuse_cancel _ _ _ _ _ _ q189 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 16) (Int.negSucc 23) (Int.negSucc 7) rfl
                                                have q268 := Oom.fuse_cancel _ _ _ _ _ _ q223 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.ofNat 12) (Int.negSucc 23) (Int.negSucc 11) rfl
                                                have q271 := Oom.fuse_cancel _ _ _ _ _ _ q194 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 16) (Int.negSucc 23) (Int.negSucc 7) rfl
                                                have q275 := fun (q242 : Oom.Miss false (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 24)) Oom.dotZ)) → False) (q243 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ)) → Oom.Miss false q30 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q244) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L (2 ^ 24)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                                  (2 ^ 24)) q163)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q203)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                  (Oom.L (2 ^ 24)) q145)) → False) (q245 : Oom.Miss false q30) (q246 : Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q247 : Oom.Miss true q164)
                                                  (q248 : Oom.Miss true q204) (q249 : Oom.Miss true q146) => have q251 := (fun (q250 : Oom.Miss false (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 24)) Oom.dotZ))) =>
                                                  q242 q250 :); have q261 := (Oom.weaken true false (Int.negSucc 23) (Int.negSucc 0) q29 rfl q245 :); have q274 := (fun (q252 : Oom.Holds false (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot
                                                  (Int.ofNat 1) (Oom.L (2 ^ 24)) Oom.dotZ))) => have q256 := (Oom.fuse_pos _ _ _ _ _ _ q255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
                                                  (Int.negSucc 0) rfl) q252 :); have q260 := (Oom.fuse_pos _ _ _ _ _ _ q259 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q248 q252 :);
                                                  have q264 := (Oom.fuse_pos _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q261 q252 :); have q267 := (Oom.fuse_pos _ _ _ _ _ _ q266
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q246 q252 :); have q270 := (Oom.fuse_pos _ _ _ _ _ _ q269 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q247 q252 :); have q273 := (Oom.fuse_pos _ _ _ _ _ _ q272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q249 q252 :);
                                                  (q243 q256 q245 q264 q267 q270 q260 q273 :) :); (Oom.pivot _ _ q251 q274 :)
                                                have q276 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.V 24) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 24) (Int.negSucc 23) (Int.ofNat 0) rfl
                                                have q278 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 24) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 24)))
                                                have q279 := Oom.fuse_pos _ _ _ _ _ _ q277 rfl rfl rfl true _ Oom.miss_zero q278
                                                have q280 := Oom.fuse_left _ _ _ _ _ _ q99 (Oom.V 24) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 (Oom.L (2 ^ 24)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 24) rfl
                                                have q283 := Oom.fuse_neg _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q279
                                                have q284 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 24)) (Oom.dot (Int.negSucc 0) (Oom.V 24) Oom.dotZ)))) _
                                                  (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ 24))) q283
                                                let q286 := Oom.L (2 ^ 24 * n)
                                                let q287 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q286 q244)
                                                let q289 := Oom.dot (Int.negSucc 0) q286 Oom.dotZ
                                                let q290 := Oom.dot (Int.negSucc 0) q286 q26
                                                let q291 := Oom.dot (Int.ofNat 1) (Oom.L 1) q26
                                                let q292 := Oom.dot (Int.negSucc 0) q286 q291
                                                let q293 := Oom.dot (Int.ofNat 1) q162 q26
                                                let q294 := Oom.dot (Int.negSucc 0) q286 q293
                                                let q295 := Oom.dot (Int.ofNat 1) q202 q26
                                                let q296 := Oom.dot (Int.negSucc 0) q286 q295
                                                let q297 := Oom.dot (Int.ofNat 1) q144 q26
                                                let q298 := Oom.dot (Int.negSucc 0) q286 q297
                                                have q310 := Oom.fuse_right _ _ _ _ _ _ q46 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q311 := Oom.fuse_right _ _ _ _ _ _ q310 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q312 := Oom.fuse_cancel _ _ _ _ _ _ q311 q286 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q315 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q316 := Oom.fuse_right _ _ _ _ _ _ q315 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q286 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q320 := Oom.fuse_left _ _ _ _ _ _ q315 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q321 := Oom.fuse_right _ _ _ _ _ _ q320 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q286 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q325 := Oom.fuse_left _ _ _ _ _ _ q315 q162 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q326 := Oom.fuse_right _ _ _ _ _ _ q325 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q286 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                                                have q330 := Oom.fuse_left _ _ _ _ _ _ q315 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q331 := Oom.fuse_right _ _ _ _ _ _ q330 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q332 := Oom.fuse_cancel _ _ _ _ _ _ q331 q286 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
                                                have q335 := Oom.fuse_left _ _ _ _ _ _ q315 q144 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q336 := Oom.fuse_right _ _ _ _ _ _ q335 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 q286 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q341 := fun (q285 : Oom.Miss false q287 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ)) → Oom.Miss false q30 → False)
                                                  (q288 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q289) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q290) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q292) → Oom.Miss true
                                                  (Oom.dot (Int.ofNat 12) Oom.dotU q294) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU q296) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q298) → False) (q299 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ))) (q300 : Oom.Miss false q30) (q301 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q244)) (q302 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q303 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L (2 ^ 24)) q163))) (q304 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q203))) (q305 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q145))) => have q307 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 7) (Oom.dot (Int.negSucc 0) (Oom.L
                                                  (2 ^ 24)) Oom.dotZ) rfl q299 :); have q308 := (fun (q306 : Oom.Miss false q287) => q285 q306 q307 q300 :); have q340 := (fun (q309 : Oom.Holds false q287) =>
                                                  have q314 := (Oom.fuse_pos _ _ _ _ _ _ q313 rfl rfl rfl true _ q301 q309 :); have q319 := (Oom.fuse_pos _ _ _ _ _ _ q318 rfl rfl rfl true _ q299 q309 :);
                                                  have q324 := (Oom.fuse_pos _ _ _ _ _ _ q323 rfl rfl rfl true _ q302 q309 :); have q329 := (Oom.fuse_pos _ _ _ _ _ _ q328 rfl rfl rfl true _ q303 q309 :);
                                                  have q334 := (Oom.fuse_pos _ _ _ _ _ _ q333 rfl rfl rfl true _ q304 q309 :); have q339 := (Oom.fuse_pos _ _ _ _ _ _ q338 rfl rfl rfl true _ q305 q309 :);
                                                  (q288 q314 q319 q324 q329 q334 q339 :) :); (Oom.pivot _ _ q308 q340 :)
                                                have q342 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (2 ^ 24 * n))
                                                let q344 := Oom.L (1 + q2)
                                                let q345 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q344 Oom.dotZ)
                                                let q347 := Oom.dot (Int.negSucc 0) Oom.dotU q289
                                                let q348 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q344 Oom.dotZ)
                                                let q349 := Oom.dot (Int.negSucc 0) q344 q289
                                                have q359 := Oom.fuse_cancel _ _ _ _ _ _ q46 q344 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q362 := Oom.fuse_left _ _ _ _ _ _ q155 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q344 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                                                have q366 := Oom.fuse_left _ _ _ _ _ _ q46 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q367 := Oom.fuse_cancel _ _ _ _ _ _ q366 q344 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q370 := Oom.fuse_left _ _ _ _ _ _ q155 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q371 := Oom.fuse_left _ _ _ _ _ _ q370 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q372 := Oom.fuse_cancel _ _ _ _ _ _ q371 q344 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
                                                have q375 := Oom.fuse_left _ _ _ _ _ _ q155 q162 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q376 := Oom.fuse_left _ _ _ _ _ _ q375 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q377 := Oom.fuse_cancel _ _ _ _ _ _ q376 q344 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) rfl
                                                have q380 := Oom.fuse_left _ _ _ _ _ _ q155 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q381 := Oom.fuse_left _ _ _ _ _ _ q380 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q382 := Oom.fuse_cancel _ _ _ _ _ _ q381 q344 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q383 := Oom.fuse_both _ _ _ _ _ _ q382 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
                                                have q385 := Oom.fuse_left _ _ _ _ _ _ q155 q144 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q386 := Oom.fuse_left _ _ _ _ _ _ q385 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q387 := Oom.fuse_cancel _ _ _ _ _ _ q386 q344 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q388 := Oom.fuse_both _ _ _ _ _ _ q387 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
                                                have q392 := fun (q343 : Oom.Miss false q345 → False) (q346 : Oom.Miss false q347 → Oom.Miss false q348 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q344 q290)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q349) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q344 q292)) → Oom.Miss true
                                                  (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q344 q294)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q344 q296)) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q344 q298)) → False) (q350 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q289)) (q351 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 7) Oom.dotU q290)) (q352 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q292)) (q353 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU q294)) (q354 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 9) Oom.dotU q296)) (q355 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q298)) => have q358 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0) q289 rfl q350 :);
                                                  have q390 := (fun (q357 : Oom.Holds false q345) => have q361 := (Oom.fuse_pos _ _ _ _ _ _ q360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                                                  (Int.negSucc 0) rfl) q357 :); have q365 := (Oom.fuse_pos _ _ _ _ _ _ q364 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q351 q357 :);
                                                  have q369 := (Oom.fuse_pos _ _ _ _ _ _ q368 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q350 q357 :);
                                                  have q374 := (Oom.fuse_pos _ _ _ _ _ _ q373 rfl rfl rfl true _ q352 q357 :); have q379 := (Oom.fuse_pos _ _ _ _ _ _ q378 rfl rfl rfl true _ q353 q357 :);
                                                  have q384 := (Oom.fuse_pos _ _ _ _ _ _ q383 rfl rfl rfl true _ q354 q357 :); have q389 := (Oom.fuse_pos _ _ _ _ _ _ q388 rfl rfl rfl true _ q355 q357 :);
                                                  (q346 q358 q361 q365 q369 q374 q379 q384 q389 :) :); (Oom.pivot _ _ (fun (q356 : Oom.Miss false q345) => q343 q356) q390 :)
                                                have q393 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + q2)))
                                                have q394 := Oom.fuse_left _ _ _ _ _ _ q99 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q395 := Oom.fuse_cancel _ _ _ _ _ _ q394 q344 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q396 := Oom.fuse_both _ _ _ _ _ _ q395 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q397 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q399 := Oom.fuse_pos _ _ _ _ _ _ q398 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                                                have q400 := Oom.fuse_neg _ _ _ _ _ _ q396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q399
                                                have q401 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q344 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q393 q400
                                                let q403 := Oom.L q3
                                                let q404 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q403 q349)
                                                let q406 := Oom.dot (Int.negSucc 0) q403 Oom.dotZ
                                                let q407 := Oom.dot (Int.ofNat 0) Oom.dotU q406
                                                have q419 := Oom.fuse_right _ _ _ _ _ _ q155 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q420 := Oom.fuse_right _ _ _ _ _ _ q419 q344 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q421 := Oom.fuse_cancel _ _ _ _ _ _ q420 q403 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q422 := Oom.fuse_both _ _ _ _ _ _ q421 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q424 := Oom.fuse_right _ _ _ _ _ _ q46 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q425 := Oom.fuse_right _ _ _ _ _ _ q424 q344 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q426 := Oom.fuse_cancel _ _ _ _ _ _ q425 q403 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q427 := Oom.fuse_both _ _ _ _ _ _ q426 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q429 := Oom.fuse_right _ _ _ _ _ _ q370 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q430 := Oom.fuse_right _ _ _ _ _ _ q429 q344 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q431 := Oom.fuse_cancel _ _ _ _ _ _ q430 q403 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q434 := Oom.fuse_right _ _ _ _ _ _ q375 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q435 := Oom.fuse_right _ _ _ _ _ _ q434 q344 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q436 := Oom.fuse_cancel _ _ _ _ _ _ q435 q403 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                                                have q439 := Oom.fuse_right _ _ _ _ _ _ q380 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q440 := Oom.fuse_right _ _ _ _ _ _ q439 q344 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q441 := Oom.fuse_cancel _ _ _ _ _ _ q440 q403 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
                                                have q444 := Oom.fuse_right _ _ _ _ _ _ q385 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q445 := Oom.fuse_right _ _ _ _ _ _ q444 q344 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q446 := Oom.fuse_cancel _ _ _ _ _ _ q445 q403 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q450 := fun (q402 : Oom.Miss false q404 → Oom.Miss false q347 → Oom.Miss false q348 → False) (q405 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q403 q26)) → Oom.Miss true q407 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q403 q291)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) q403 q293)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q403 q295)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q403 q297)) → False) (q408 : Oom.Miss false q347) (q409 : Oom.Miss false q348) (q410 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q344 q290)))
                                                  (q411 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q349)) (q412 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q344 q292))) (q413 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q344 q294))) (q414 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q344 q296))) (q415 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q344 q298))) => have q417 := (fun (q416 : Oom.Miss false q404) => q402 q416 q408 q409 :); have q449 := (fun (q418 : Oom.Holds false q404) =>
                                                  have q423 := (Oom.fuse_pos _ _ _ _ _ _ q422 rfl rfl rfl true _ q410 q418 :); have q428 := (Oom.fuse_pos _ _ _ _ _ _ q427 rfl rfl rfl true _ q411 q418 :);
                                                  have q433 := (Oom.fuse_pos _ _ _ _ _ _ q432 rfl rfl rfl true _ q412 q418 :); have q438 := (Oom.fuse_pos _ _ _ _ _ _ q437 rfl rfl rfl true _ q413 q418 :);
                                                  have q443 := (Oom.fuse_pos _ _ _ _ _ _ q442 rfl rfl rfl true _ q414 q418 :); have q448 := (Oom.fuse_pos _ _ _ _ _ _ q447 rfl rfl rfl true _ q415 q418 :);
                                                  (q405 q423 q428 q433 q438 q443 q448 :) :); (Oom.pivot _ _ q417 q449 :)
                                                have q455 := fun (q451 : Oom.Miss false q404) (q452 : Oom.Miss false q347) (q453 : Oom.Miss false q348) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                  (@Oom.Order.ins _ q403 _ q349 _ (@Oom.Order.step _ _ q286 q344 _ q289 rfl) rfl) q451) q452 q453
                                                let q458 := Oom.dot (Int.ofNat 1) q54 q406
                                                let q459 := Oom.dot (Int.ofNat 7) Oom.dotU q458
                                                let q460 := Oom.dot (Int.ofNat 1) q54 (Oom.dot (Int.negSucc 0) q403 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))
                                                let q461 := Oom.dot (Int.ofNat 1) q54 (Oom.dot (Int.negSucc 0) q403 q163)
                                                let q462 := Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.ofNat 1) q54 (Oom.dot (Int.negSucc 0) q403 q203))
                                                let q463 := Oom.dot (Int.ofNat 1) q54 (Oom.dot (Int.negSucc 0) q403 q145)
                                                have q472 := Oom.fuse_left _ _ _ _ _ _ q61 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q473 := Oom.fuse_cancel _ _ _ _ _ _ q472 q54 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q474 := Oom.fuse_both _ _ _ _ _ _ q473 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q476 := Oom.fuse_left _ _ _ _ _ _ q61 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q477 := Oom.fuse_left _ _ _ _ _ _ q476 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q478 := Oom.fuse_cancel _ _ _ _ _ _ q477 q54 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q479 := Oom.fuse_both _ _ _ _ _ _ q478 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q481 := Oom.fuse_left _ _ _ _ _ _ q61 q162 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q482 := Oom.fuse_left _ _ _ _ _ _ q481 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q483 := Oom.fuse_cancel _ _ _ _ _ _ q482 q54 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q484 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                                                have q486 := Oom.fuse_left _ _ _ _ _ _ q61 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q487 := Oom.fuse_left _ _ _ _ _ _ q486 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q488 := Oom.fuse_cancel _ _ _ _ _ _ q487 q54 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q489 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
                                                have q491 := Oom.fuse_left _ _ _ _ _ _ q61 q144 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q492 := Oom.fuse_left _ _ _ _ _ _ q491 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q493 := Oom.fuse_cancel _ _ _ _ _ _ q492 q54 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q494 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q498 := fun (q456 : Oom.Miss false q55 → False) (q457 : Oom.Miss true q459 → Oom.Miss true q407 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q460) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 12) Oom.dotU q461) → Oom.Miss true q462 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q463) → False) (q464 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q403 q26))) (q465 : Oom.Miss true q407) (q466 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q403 q291))) (q467 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q403 q293))) (q468 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q403 q295))) (q469 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q403 q297))) => have q496 := (fun (q471 : Oom.Holds false q55) => have q475 := (Oom.fuse_pos _ _ _ _ _ _ q474 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q464 q471 :); have q480 := (Oom.fuse_pos _ _ _ _ _ _ q479 rfl rfl rfl true _ q466 q471 :);
                                                  have q485 := (Oom.fuse_pos _ _ _ _ _ _ q484 rfl rfl rfl true _ q467 q471 :); have q490 := (Oom.fuse_pos _ _ _ _ _ _ q489 rfl rfl rfl true _ q468 q471 :);
                                                  have q495 := (Oom.fuse_pos _ _ _ _ _ _ q494 rfl rfl rfl true _ q469 q471 :); (q457 q475 q465 q480 q485 q490 q495 :) :); (Oom.pivot _ _ (fun (q470 : Oom.Miss false q55) => q456 q470) q496 :)
                                                let q501 := Oom.dot (Int.ofNat 7) Oom.dotU q460
                                                let q502 := Oom.dot (Int.ofNat 7) Oom.dotU q461
                                                let q503 := Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 128) q460)
                                                let q504 := Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 128) q463)
                                                have q516 := Oom.fuse_left _ _ _ _ _ _ q189 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q517 := Oom.fuse_left _ _ _ _ _ _ q516 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q518 := Oom.fuse_cancel _ _ _ _ _ _ q517 (Oom.L 128) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q519 := Oom.fuse_both _ _ _ _ _ _ q518 Oom.dotU (Int.ofNat 9) (Int.ofNat 7) (Int.ofNat 16) rfl
                                                have q521 := Oom.fuse_left _ _ _ _ _ _ q194 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q522 := Oom.fuse_left _ _ _ _ _ _ q521 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q523 := Oom.fuse_cancel _ _ _ _ _ _ q522 (Oom.L 128) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.ofNat 9) (Int.ofNat 7) (Int.ofNat 16) rfl
                                                have q526 := Oom.fuse_left _ _ _ _ _ _ q223 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q527 := Oom.fuse_left _ _ _ _ _ _ q526 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q528 := Oom.fuse_cancel _ _ _ _ _ _ q527 (Oom.L 128) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.ofNat 5) (Int.ofNat 7) (Int.ofNat 12) rfl
                                                have q532 := fun (q499 : Oom.Miss false (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ)) → False)
                                                  (q500 : Oom.Miss true q459 → Oom.Miss true q407 → Oom.Miss true q501 → Oom.Miss true q502 → Oom.Miss true q462 → Oom.Miss true q503 → Oom.Miss true q504 → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 128) q461)) → False) (q505 : Oom.Miss true q459) (q506 : Oom.Miss true q407) (q507 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 16) Oom.dotU q460)) (q508 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU q461)) (q509 : Oom.Miss true q462) (q510 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q463)) =>
                                                  have q512 := (fun (q511 : Oom.Miss false (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ))) => q499 q511 :); have q514 := (Oom.weaken true true (Int.ofNat 7)
                                                  (Int.ofNat 16) q460 rfl q507 :); have q515 := (Oom.weaken true true (Int.ofNat 7) (Int.ofNat 12) q461 rfl q508 :); have q531 := (fun (q513 : Oom.Holds false (Oom.dot (Int.ofNat 7) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ))) => have q520 := (Oom.fuse_pos _ _ _ _ _ _ q519 rfl rfl rfl true _ q507 q513 :);
                                                  have q525 := (Oom.fuse_pos _ _ _ _ _ _ q524 rfl rfl rfl true _ q510 q513 :); have q530 := (Oom.fuse_pos _ _ _ _ _ _ q529 rfl rfl rfl true _ q508 q513 :);
                                                  (q500 q505 q506 q514 q515 q509 q520 q525 q530 :) :); (Oom.pivot _ _ q512 q531 :)
                                                have q533 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 128) 7 (@Eq.refl Bool true)
                                                let q535 := Oom.L (Nat.clog 2 q5)
                                                let q536 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q535 q163)
                                                let q538 := Oom.dot (Int.ofNat 1) (Oom.L 128) q458
                                                have q549 := Oom.fuse_right _ _ _ _ _ _ q46 q162 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q550 := Oom.fuse_left _ _ _ _ _ _ q549 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q551 := Oom.fuse_left _ _ _ _ _ _ q550 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q552 := Oom.fuse_left _ _ _ _ _ _ q551 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q553 := Oom.fuse_cancel _ _ _ _ _ _ q552 q535 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q554 := Oom.fuse_both _ _ _ _ _ _ q553 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                                                have q558 := fun (q534 : Oom.Miss false q536 → False)
                                                  (q537 : Oom.Miss true q459 → Oom.Miss true q407 → Oom.Miss true q501 → Oom.Miss true q502 → Oom.Miss true q462 → Oom.Miss true q503 → Oom.Miss true q504 → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q535 q538)) → False) (q539 : Oom.Miss true q459) (q540 : Oom.Miss true q407) (q541 : Oom.Miss true q501) (q542 : Oom.Miss true q502)
                                                  (q543 : Oom.Miss true q462) (q544 : Oom.Miss true q503) (q545 : Oom.Miss true q504) (q546 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 128) q461))) =>
                                                  have q556 := (fun (q548 : Oom.Holds false q536) => have q555 := (Oom.fuse_pos _ _ _ _ _ _ q554 rfl rfl rfl true _ q546 q548 :); (q537 q539 q540 q541 q542 q543 q544 q545 q555 :) :);
                                                  (Oom.pivot _ _ (fun (q547 : Oom.Miss false q536) => q534 q547) q556 :)
                                                let q560 := Oom.L q6
                                                let q561 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q560 q538)
                                                have q574 := Oom.fuse_right _ _ _ _ _ _ q189 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q575 := Oom.fuse_right _ _ _ _ _ _ q574 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q576 := Oom.fuse_right _ _ _ _ _ _ q575 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q577 := Oom.fuse_cancel _ _ _ _ _ _ q576 q560 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q578 := Oom.fuse_both _ _ _ _ _ _ q577 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) rfl
                                                have q581 := Oom.fuse_right _ _ _ _ _ _ q46 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q582 := Oom.fuse_right _ _ _ _ _ _ q581 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q583 := Oom.fuse_right _ _ _ _ _ _ q582 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q584 := Oom.fuse_left _ _ _ _ _ _ q583 q535 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q585 := Oom.fuse_cancel _ _ _ _ _ _ q584 q560 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q586 := Oom.fuse_both _ _ _ _ _ _ q585 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) rfl
                                                have q589 := fun (q559 : Oom.Miss true q459 → Oom.Miss true q407 → Oom.Miss true q501 → Oom.Miss true q502 → Oom.Miss true q462 → Oom.Miss true q503 → Oom.Miss true q504 → Oom.Miss true q561 → False)
                                                  (q562 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q560 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q560 (Oom.dot (Int.ofNat 1) q535 Oom.dotZ))) → False) (q563 : Oom.Miss true q459) (q564 : Oom.Miss true q407) (q565 : Oom.Miss true q501) (q566 : Oom.Miss true q502)
                                                  (q567 : Oom.Miss true q462) (q568 : Oom.Miss true q503) (q569 : Oom.Miss true q504) (q570 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q535 q538))) =>
                                                  have q572 := (fun (q571 : Oom.Miss true q561) => q559 q563 q564 q565 q566 q567 q568 q569 q571 :); have q579 := (Oom.weaken true true (Int.ofNat 5) (Int.ofNat 9) (Oom.dot (Int.ofNat 1)
                                                  (Oom.L 128) q460) rfl q568 :); have q588 := (fun (q573 : Oom.Holds true q561) => have q580 := (Oom.fuse_pos _ _ _ _ _ _ q578 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q579 q573 :); have q587 := (Oom.fuse_pos _ _ _ _ _ _ q586 rfl rfl rfl false _ q570 q573 :); (q562 q580 q587 :) :); (Oom.pivot _ _ q572 q588 :)
                                                let q591 := Oom.L q7
                                                let q592 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q591 q458)
                                                have q605 := Oom.fuse_left _ _ _ _ _ _ q582 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q606 := Oom.fuse_left _ _ _ _ _ _ q605 q560 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q607 := Oom.fuse_cancel _ _ _ _ _ _ q606 q591 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q608 := Oom.fuse_both _ _ _ _ _ _ q607 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                                                have q611 := Oom.fuse_cancel _ _ _ _ _ _ q582 q591 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q612 := Oom.fuse_both _ _ _ _ _ _ q611 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.ofNat 3) rfl
                                                have q615 := fun (q590 : Oom.Miss true q459 → Oom.Miss true q407 → Oom.Miss true q501 → Oom.Miss true q592 → Oom.Miss true q502 → Oom.Miss true q462 → Oom.Miss true q503 → Oom.Miss true q504 → False)
                                                  (q593 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q591 (Oom.dot (Int.ofNat 1) q560 (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ)))) → Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q591 Oom.dotZ)) → False) (q594 : Oom.Miss true q459) (q595 : Oom.Miss true q407) (q596 : Oom.Miss true q501) (q597 : Oom.Miss true q502)
                                                  (q598 : Oom.Miss true q462) (q599 : Oom.Miss true q503) (q600 : Oom.Miss true q504) (q601 : Oom.Miss true q561) => have q603 := (fun (q602 : Oom.Miss true q592) =>
                                                  q590 q594 q595 q596 q602 q597 q598 q599 q600 :); have q610 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 7) q458 rfl q594 :); have q614 := (fun (q604 : Oom.Holds true q592) =>
                                                  have q609 := (Oom.fuse_pos _ _ _ _ _ _ q608 rfl rfl rfl false _ q601 q604 :); have q613 := (Oom.fuse_pos _ _ _ _ _ _ q612 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q610 q604 :); (q593 q609 q613 :) :); (Oom.pivot _ _ q603 q614 :)
                                                let q617 := Oom.L q8
                                                let q618 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q617 (Oom.dot (Int.ofNat 1) q591 Oom.dotZ))
                                                let q620 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q617 q458)
                                                have q631 := Oom.fuse_left _ _ _ _ _ _ q46 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q632 := Oom.fuse_left _ _ _ _ _ _ q631 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q633 := Oom.fuse_right _ _ _ _ _ _ q632 q591 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q634 := Oom.fuse_cancel _ _ _ _ _ _ q633 q617 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q635 := Oom.fuse_both _ _ _ _ _ _ q634 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
                                                have q639 := fun (q616 : Oom.Miss false q618 → False)
                                                  (q619 : Oom.Miss true q459 → Oom.Miss true q407 → Oom.Miss true q501 → Oom.Miss true q620 → Oom.Miss true q502 → Oom.Miss true q462 → Oom.Miss true q503 → Oom.Miss true q504 → False)
                                                  (q621 : Oom.Miss true q459) (q622 : Oom.Miss true q407) (q623 : Oom.Miss true q501) (q624 : Oom.Miss true q592) (q625 : Oom.Miss true q502) (q626 : Oom.Miss true q462)
                                                  (q627 : Oom.Miss true q503) (q628 : Oom.Miss true q504) => have q637 := (fun (q630 : Oom.Holds false q618) => have q636 := (Oom.fuse_pos _ _ _ _ _ _ q635 rfl rfl rfl true _ q624 q630 :);
                                                  (q619 q621 q622 q623 q636 q625 q626 q627 q628 :) :); (Oom.pivot _ _ (fun (q629 : Oom.Miss false q618) => q616 q629) q637 :)
                                                have q640 := And.right (And.right (@Oom.Laws.L_add_up _ q7 q8 rfl))
                                                have q641 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + (0 + 0)))
                                                have q642 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                have q643 := Oom.fuse_left _ _ _ _ _ _ q99 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q644 := Oom.fuse_cancel _ _ _ _ _ _ q643 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q645 := Oom.fuse_both _ _ _ _ _ _ q644 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q646 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q647 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                have q648 := Oom.fuse_pos _ _ _ _ _ _ q647 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                have q649 := Oom.fuse_neg _ _ _ _ _ _ q645 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q648
                                                have q650 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q651 := Oom.fuse_pos _ _ _ _ _ _ q650 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                have q652 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q651
                                                have q653 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                  (And.right q642) q649 q652
                                                have q654 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                have q656 := Oom.fuse_pos _ _ _ _ _ _ q655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q653)
                                                have q657 := Oom.fuse_left _ _ _ _ _ _ q99 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q658 := Oom.fuse_cancel _ _ _ _ _ _ q657 (Oom.L (0 + 0 + (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q660 := Oom.fuse_neg _ _ _ _ _ _ q659 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q656
                                                have q661 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + (0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)))) _ _
                                                  (And.right (And.right q641)) q660 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q654 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q653)))
                                                have q662 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.L (0 + 0 + (0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q663 := Oom.fuse_both _ _ _ _ _ _ q662 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q664 := Oom.fuse_pos _ _ _ _ _ _ q663 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q661)
                                                have q665 := Oom.FM.Forward.constImp (Oom.Miss false q618) _ q664
                                                have q666 := Oom.FM.Forward.lift2 (Oom.Miss false q618) _ _ q640 (@Oom.FM.Forward.trivialImp _) q665
                                                let q668 := Oom.L q11
                                                let q669 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q668 q163)
                                                let q671 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q668 q458)
                                                have q682 := Oom.fuse_cancel _ _ _ _ _ _ q551 q668 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q683 := Oom.fuse_both _ _ _ _ _ _ q682 Oom.dotU (Int.ofNat 6) (Int.ofNat 1) (Int.ofNat 7) rfl
                                                have q687 := fun (q667 : Oom.Miss false q669 → False)
                                                  (q670 : Oom.Miss true q459 → Oom.Miss true q407 → Oom.Miss true q501 → Oom.Miss true q620 → Oom.Miss true q671 → Oom.Miss true q462 → Oom.Miss true q503 → Oom.Miss true q504 → False)
                                                  (q672 : Oom.Miss true q459) (q673 : Oom.Miss true q407) (q674 : Oom.Miss true q501) (q675 : Oom.Miss true q620) (q676 : Oom.Miss true q502) (q677 : Oom.Miss true q462)
                                                  (q678 : Oom.Miss true q503) (q679 : Oom.Miss true q504) => have q685 := (fun (q681 : Oom.Holds false q669) => have q684 := (Oom.fuse_pos _ _ _ _ _ _ q683 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q676 q681 :); (q670 q672 q673 q674 q675 q684 q677 q678 q679 :) :); (Oom.pivot _ _ (fun (q680 : Oom.Miss false q669) => q667 q680) q685 :)
                                                have q688 := And.right (And.right (@Oom.Laws.L_add_up _ q10 q11 rfl))
                                                have q689 := Oom.fuse_right _ _ _ _ _ _ q99 q162 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                let q690 := Oom.L q10
                                                have q691 := Oom.fuse_left _ _ _ _ _ _ q689 q690 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q692 := Oom.fuse_cancel _ _ _ _ _ _ q691 q668 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q693 := Oom.fuse_both _ _ _ _ _ _ q692 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q697 := fun (q694 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q690 (Oom.dot (Int.ofNat 1) (Oom.L q9) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))))
                                                  (q695 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q690 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q10)) (@Oom.Order.restore _ _ _ _
                                                  (@Oom.Order.ins _ q690 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q694) q695
                                                have q698 := Oom.fuse_left _ _ _ _ _ _ q689 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q699 := Oom.fuse_left _ _ _ _ _ _ q698 (Oom.L q9) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q700 := Oom.fuse_cancel _ _ _ _ _ _ q699 q690 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q701 := Oom.fuse_both _ _ _ _ _ _ q700 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q702 := Oom.fuse_cancel _ _ _ _ _ _ q46 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q703 := Oom.fuse_left _ _ _ _ _ _ q702 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q704 := Oom.fuse_cancel _ _ _ _ _ _ q703 (Oom.L q9) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q705 := Oom.fuse_both _ _ _ _ _ _ q704 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q706 := Oom.FM.Forward.toHolds _ q536 (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.C.two _)))
                                                have q707 := Oom.fuse_cancel _ _ _ _ _ _ q702 q535 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q708 := Oom.fuse_both _ _ _ _ _ _ q707 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q709 := Oom.fuse_pos _ _ _ _ _ _ q708 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q706
                                                have q710 := Oom.fuse_left _ _ _ _ _ _ q689 q535 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q711 := Oom.fuse_cancel _ _ _ _ _ _ q710 (Oom.L q9) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q712 := Oom.fuse_both _ _ _ _ _ _ q711 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q713 := Oom.fuse_neg _ _ _ _ _ _ q712 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q709
                                                have q714 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q9) (Oom.dot (Int.ofNat 1) q535 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q9 _
                                                  (@Oom.eq_le q9 _ (@width_fin q5))) q713
                                                have q715 := Oom.fuse_pos _ _ _ _ _ _ q705 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q46 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                                  (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1
                                                  (@Eq.refl Bool true)))) (Oom.FM.Forward.toHolds _ _ q714)
                                                have q716 := Oom.fuse_neg _ _ _ _ _ _ q701 rfl rfl rfl false false q715
                                                have q717 := Oom.fuse_cancel _ _ _ _ _ _ q689 q690 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q718 := Oom.fuse_both _ _ _ _ _ _ q717 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                                                have q719 := Oom.fuse_both _ _ _ _ _ _ q702 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q720 := Oom.fuse_pos _ _ _ _ _ _ q719 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                                                have q721 := Oom.fuse_neg _ _ _ _ _ _ q718 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q720
                                                have q722 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q697 q716 q721)
                                                have q723 := Oom.fuse_cancel _ _ _ _ _ _ q702 q690 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q724 := Oom.fuse_both _ _ _ _ _ _ q723 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                have q725 := Oom.fuse_pos _ _ _ _ _ _ q724 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q722
                                                have q726 := Oom.fuse_neg _ _ _ _ _ _ q693 rfl rfl rfl false false q725
                                                have q727 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q668 (Oom.dot (Int.ofNat 1) q690 Oom.dotZ)))) _ _ q688 q726
                                                  (@Oom.FM.Forward.constImp _ _ q664)
                                                let q729 := Oom.L q12
                                                let q730 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q729 q203)
                                                let q732 := Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q729 q458)
                                                have q743 := Oom.fuse_right _ _ _ _ _ _ q46 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q744 := Oom.fuse_left _ _ _ _ _ _ q743 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q745 := Oom.fuse_left _ _ _ _ _ _ q744 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q746 := Oom.fuse_cancel _ _ _ _ _ _ q745 q729 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q747 := Oom.fuse_both _ _ _ _ _ _ q746 Oom.dotU (Int.ofNat 8) (Int.ofNat 1) (Int.ofNat 9) rfl
                                                have q751 := fun (q728 : Oom.Miss false q730 → False)
                                                  (q731 : Oom.Miss true q459 → Oom.Miss true q407 → Oom.Miss true q501 → Oom.Miss true q620 → Oom.Miss true q671 → Oom.Miss true q732 → Oom.Miss true q503 → Oom.Miss true q504 → False)
                                                  (q733 : Oom.Miss true q459) (q734 : Oom.Miss true q407) (q735 : Oom.Miss true q501) (q736 : Oom.Miss true q620) (q737 : Oom.Miss true q671) (q738 : Oom.Miss true q462)
                                                  (q739 : Oom.Miss true q503) (q740 : Oom.Miss true q504) => have q749 := (fun (q742 : Oom.Holds false q730) => have q748 := (Oom.fuse_pos _ _ _ _ _ _ q747 rfl rfl rfl true _ q738 q742 :);
                                                  (q731 q733 q734 q735 q736 q737 q748 q739 q740 :) :); (Oom.pivot _ _ (fun (q741 : Oom.Miss false q730) => q728 q741) q749 :)
                                                have q752 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q12))
                                                have q753 := Oom.fuse_right _ _ _ _ _ _ q99 q202 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                let q754 := Oom.L (2 * width α)
                                                have q755 := Oom.fuse_left _ _ _ _ _ _ q753 q754 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q756 := Oom.fuse_cancel _ _ _ _ _ _ q755 q729 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q757 := Oom.fuse_both _ _ _ _ _ _ q756 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q758 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * width α))
                                                have q759 := Oom.fuse_cancel _ _ _ _ _ _ q99 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q760 := Oom.fuse_left _ _ _ _ _ _ q759 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q761 := Oom.fuse_cancel _ _ _ _ _ _ q760 q754 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q762 := Oom.fuse_both _ _ _ _ _ _ q761 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q763 := Oom.fuse_neg _ _ _ _ _ _ q762 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q46 _ _ _ (@Eq.refl ℤ
                                                  (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _
                                                  (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true))))
                                                have q764 := Oom.fuse_cancel _ _ _ _ _ _ q753 q754 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q765 := Oom.fuse_both _ _ _ _ _ _ q764 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                                                have q766 := Oom.fuse_cancel _ _ _ _ _ _ q46 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q768 := Oom.fuse_pos _ _ _ _ _ _ q767 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                                                have q769 := Oom.fuse_neg _ _ _ _ _ _ q765 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q768
                                                have q770 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q754 (Oom.dot (Int.ofNat 1) (Oom.L 2) q203)))) (Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q754 Oom.dotZ))) _ (And.left q758) q763 q769
                                                have q771 := Oom.fuse_cancel _ _ _ _ _ _ q766 q754 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q772 := Oom.fuse_both _ _ _ _ _ _ q771 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                have q773 := Oom.fuse_pos _ _ _ _ _ _ q772 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q770)
                                                have q774 := Oom.fuse_neg _ _ _ _ _ _ q757 rfl rfl rfl false false q773
                                                have q775 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q729 (Oom.dot (Int.ofNat 1) q754 Oom.dotZ)))) _ _ (And.right q752) q774
                                                  (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q654 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q653)))
                                                let q777 := Oom.L (1 + Nat.clog 2 n)
                                                let q778 := Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q777 q538)
                                                have q791 := Oom.fuse_right _ _ _ _ _ _ q194 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q792 := Oom.fuse_right _ _ _ _ _ _ q791 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q793 := Oom.fuse_right _ _ _ _ _ _ q792 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q794 := Oom.fuse_cancel _ _ _ _ _ _ q793 q777 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q795 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.ofNat 9) rfl
                                                have q799 := fun (q776 : Oom.Miss true q459 → Oom.Miss true q407 → Oom.Miss true q501 → Oom.Miss true q620 → Oom.Miss true q671 → Oom.Miss true q732 → Oom.Miss true q778 → False)
                                                  (q779 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q777 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q777 q145)) → False) (q780 : Oom.Miss true q459) (q781 : Oom.Miss true q407) (q782 : Oom.Miss true q501) (q783 : Oom.Miss true q620) (q784 : Oom.Miss true q671)
                                                  (q785 : Oom.Miss true q732) (q786 : Oom.Miss true q503) (q787 : Oom.Miss true q504) => have q789 := (fun (q788 : Oom.Miss true q778) => q776 q780 q781 q782 q783 q784 q785 q788 :);
                                                  have q798 := (fun (q790 : Oom.Holds true q778) => have q796 := (Oom.fuse_pos _ _ _ _ _ _ q795 rfl rfl rfl false _ q787 q790 :); (q779 (@Oom.fuse_pos _ _ _ _ q778 q503
                                                  (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q538 _ q576 q777 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 9))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ q786 q790) q796 :) :); (Oom.pivot _ _ q789 q798 :)
                                                let q801 := Oom.dot (Int.ofNat 1) Oom.dotU q458
                                                let q802 := Oom.L q13
                                                let q803 := Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q802 q458)
                                                have q816 := Oom.fuse_left _ _ _ _ _ _ q605 q777 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q817 := Oom.fuse_cancel _ _ _ _ _ _ q816 q802 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q818 := Oom.fuse_both _ _ _ _ _ _ q817 Oom.dotU (Int.ofNat 0) (Int.ofNat 8) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                                have q822 := fun (q800 : Oom.Miss true q801 → Oom.Miss true q407 → Oom.Miss true q501 → Oom.Miss true q620 → Oom.Miss true q671 → Oom.Miss true q732 → Oom.Miss true q803 → False)
                                                  (q804 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q802 (Oom.dot (Int.ofNat 1) q777 (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ)))) → Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q802 Oom.dotZ)) → False) (q805 : Oom.Miss true q459) (q806 : Oom.Miss true q407) (q807 : Oom.Miss true q501) (q808 : Oom.Miss true q620)
                                                  (q809 : Oom.Miss true q671) (q810 : Oom.Miss true q732) (q811 : Oom.Miss true q778) => have q813 := (Oom.weaken true true (Int.ofNat 1) (Int.ofNat 7) q458 rfl q805 :); have q814 := (fun
                                                  (q812 : Oom.Miss true q803) => q800 q813 q806 q807 q808 q809 q810 q812 :); have q821 := (fun (q815 : Oom.Holds true q803) => have q819 := (Oom.fuse_pos _ _ _ _ _ _ q818 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q811 q815 :); (q804 q819 (@Oom.fuse_pos _ _ _ _ q803 q459 (@Oom.fuse_both _ _ _ _ _ q458 (@Oom.fuse_cancel _ _ _ _ q458 q458 q582 q802 _ _
                                                  (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q805 q815) :) :); (Oom.pivot _ _ q814 q821 :)
                                                let q824 := Oom.L q14
                                                let q825 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q824 (Oom.dot (Int.ofNat 1) q802 Oom.dotZ))
                                                have q836 := Oom.fuse_right _ _ _ _ _ _ q632 q802 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q837 := Oom.fuse_cancel _ _ _ _ _ _ q836 q824 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q838 := Oom.fuse_both _ _ _ _ _ _ q837 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                                have q842 := fun (q823 : Oom.Miss false q825 → False)
                                                  (q826 : Oom.Miss true q801 → Oom.Miss true q407 → Oom.Miss true q501 → Oom.Miss true q620 → Oom.Miss true q671 → Oom.Miss true q732 → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot
                                                  (Int.ofNat 1) q824 q458)) → False) (q827 : Oom.Miss true q801) (q828 : Oom.Miss true q407) (q829 : Oom.Miss true q501) (q830 : Oom.Miss true q620) (q831 : Oom.Miss true q671)
                                                  (q832 : Oom.Miss true q732) (q833 : Oom.Miss true q803) => have q840 := (fun (q835 : Oom.Holds false q825) => have q839 := (Oom.fuse_pos _ _ _ _ _ _ q838 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q833 q835 :); (q826 q827 q828 q829 q830 q831 q832 q839 :) :); (Oom.pivot _ _ (fun (q834 : Oom.Miss false q825) => q823 q834) q840 :)
                                                have q843 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q14))
                                                have q844 := Oom.FM.Forward.lift2 (Oom.Miss false q825) _ _ (And.right q843) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _
                                                  (@Oom.fuse_both _ _ _ _ _ _ q654 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                  (Oom.FM.Forward.toHolds _ _ q653)))
                                                let q846 := Oom.L q15
                                                let q847 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q846 q458)
                                                have q859 := Oom.fuse_left _ _ _ _ _ _ q582 q729 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q860 := Oom.fuse_cancel _ _ _ _ _ _ q859 q846 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q861 := Oom.fuse_both _ _ _ _ _ _ q860 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                                have q863 := Oom.fuse_left _ _ _ _ _ _ q582 q824 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q864 := Oom.fuse_cancel _ _ _ _ _ _ q863 q846 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q865 := Oom.fuse_both _ _ _ _ _ _ q864 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                                have q868 := fun (q845 : Oom.Miss true q801 → Oom.Miss true q407 → Oom.Miss true q501 → Oom.Miss true q620 → Oom.Miss true q671 → Oom.Miss true q847 → False) (q848 : Oom.Miss false (Oom.dot
                                                  (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q846 (Oom.dot (Int.ofNat 1) q729 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q846 (Oom.dot
                                                  (Int.ofNat 1) q824 Oom.dotZ))) → False) (q849 : Oom.Miss true q801) (q850 : Oom.Miss true q407) (q851 : Oom.Miss true q501) (q852 : Oom.Miss true q620) (q853 : Oom.Miss true q671)
                                                  (q854 : Oom.Miss true q732) (q855 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q824 q458))) => have q857 := (fun (q856 : Oom.Miss true q847) =>
                                                  q845 q849 q850 q851 q852 q853 q856 :); have q867 := (fun (q858 : Oom.Holds true q847) => have q862 := (Oom.fuse_pos _ _ _ _ _ _ q861 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q854 q858 :); have q866 := (Oom.fuse_pos _ _ _ _ _ _ q865 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q855 q858 :);
                                                  (q848 q862 q866 :) :); (Oom.pivot _ _ q857 q867 :)
                                                let q870 := Oom.dot (Int.ofNat 5) Oom.dotU q460
                                                let q871 := Oom.L q16
                                                let q872 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q871 q458)
                                                have q884 := Oom.fuse_left _ _ _ _ _ _ q582 q846 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q885 := Oom.fuse_cancel _ _ _ _ _ _ q884 q871 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q886 := Oom.fuse_both _ _ _ _ _ _ q885 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q890 := fun (q869 : Oom.Miss true q801 → Oom.Miss true q407 → Oom.Miss true q870 → Oom.Miss true q620 → Oom.Miss true q671 → Oom.Miss true q872 → False) (q873 : Oom.Miss false (Oom.dot
                                                  (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q871 (Oom.dot (Int.ofNat 1) q846 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q871 (Oom.dot
                                                  (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q874 : Oom.Miss true q801) (q875 : Oom.Miss true q407) (q876 : Oom.Miss true q501) (q877 : Oom.Miss true q620) (q878 : Oom.Miss true q671)
                                                  (q879 : Oom.Miss true q847) => have q881 := (Oom.weaken true true (Int.ofNat 5) (Int.ofNat 7) q460 rfl q876 :); have q882 := (fun (q880 : Oom.Miss true q872) =>
                                                  q869 q874 q875 q881 q877 q878 q880 :); have q889 := (fun (q883 : Oom.Holds true q872) => have q887 := (Oom.fuse_pos _ _ _ _ _ _ q886 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q879 q883 :); (q873 q887 (@Oom.fuse_pos _ _ _ _ q872 q501 (@Oom.fuse_both _ _ _ _ _ q460 (@Oom.fuse_cancel _ _ _ _ q458 q460 q575 q871 _ _ (@Eq.refl ℤ
                                                  (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q876 q883) :) :); (Oom.pivot _ _ q882 q889 :)
                                                let q892 := Oom.L q17
                                                let q893 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q892 q458)
                                                have q904 := Oom.fuse_left _ _ _ _ _ _ q582 q668 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q905 := Oom.fuse_cancel _ _ _ _ _ _ q904 q892 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
                                                have q908 := Oom.fuse_left _ _ _ _ _ _ q582 q871 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q909 := Oom.fuse_cancel _ _ _ _ _ _ q908 q892 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
                                                have q913 := fun (q891 : Oom.Miss true q801 → Oom.Miss true q407 → Oom.Miss true q870 → Oom.Miss true q620 → Oom.Miss true q893 → False) (q894 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) q892 (Oom.dot (Int.ofNat 1) q668 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q892 (Oom.dot
                                                  (Int.ofNat 1) q871 Oom.dotZ))) → False) (q895 : Oom.Miss true q801) (q896 : Oom.Miss true q407) (q897 : Oom.Miss true q870) (q898 : Oom.Miss true q620) (q899 : Oom.Miss true q671)
                                                  (q900 : Oom.Miss true q872) => have q902 := (fun (q901 : Oom.Miss true q893) => q891 q895 q896 q897 q898 q901 :); have q912 := (fun (q903 : Oom.Holds true q893) =>
                                                  have q907 := (Oom.fuse_pos _ _ _ _ _ _ q906 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q899 q903 :); have q911 := (Oom.fuse_pos _ _ _ _ _ _ q910
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q900 q903 :); (q894 q907 q911 :) :); (Oom.pivot _ _ q902 q912 :)
                                                let q915 := Oom.dot (Int.ofNat 3) Oom.dotU q460
                                                let q916 := Oom.L q18
                                                let q917 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q916 q458)
                                                have q928 := Oom.fuse_left _ _ _ _ _ _ q582 q892 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q929 := Oom.fuse_cancel _ _ _ _ _ _ q928 q916 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q930 := Oom.fuse_both _ _ _ _ _ _ q929 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                                have q934 := fun (q914 : Oom.Miss true q801 → Oom.Miss true q407 → Oom.Miss true q915 → Oom.Miss true q620 → Oom.Miss true q917 → False) (q918 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) q916 (Oom.dot (Int.ofNat 1) q892 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q916 (Oom.dot (Int.ofNat 1)
                                                  (Oom.L 1) Oom.dotZ))) → False) (q919 : Oom.Miss true q801) (q920 : Oom.Miss true q407) (q921 : Oom.Miss true q870) (q922 : Oom.Miss true q620) (q923 : Oom.Miss true q893) =>
                                                  have q925 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 5) q460 rfl q921 :); have q926 := (fun (q924 : Oom.Miss true q917) => q914 q919 q920 q925 q922 q924 :); have q933 := (fun
                                                  (q927 : Oom.Holds true q917) => have q931 := (Oom.fuse_pos _ _ _ _ _ _ q930 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q923 q927 :); (q918 q931
                                                  (@Oom.fuse_pos _ _ _ _ q917 q870 (@Oom.fuse_both _ _ _ _ _ q460 (@Oom.fuse_cancel _ _ _ _ q458 q460 q575 q916 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5)))
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q921 q927) :) :); (Oom.pivot _ _ q926 q933 :)
                                                let q936 := Oom.L q19
                                                let q937 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q936 q458)
                                                have q947 := Oom.fuse_left _ _ _ _ _ _ q582 q617 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q948 := Oom.fuse_cancel _ _ _ _ _ _ q947 q936 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q949 := Oom.fuse_both _ _ _ _ _ _ q948 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                                                have q951 := Oom.fuse_left _ _ _ _ _ _ q582 q916 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q952 := Oom.fuse_cancel _ _ _ _ _ _ q951 q936 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q953 := Oom.fuse_both _ _ _ _ _ _ q952 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                                                have q956 := fun (q935 : Oom.Miss true q801 → Oom.Miss true q407 → Oom.Miss true q915 → Oom.Miss true q937 → False) (q938 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q936 (Oom.dot (Int.ofNat 1) q617 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q936 (Oom.dot (Int.ofNat 1) q916 Oom.dotZ))) → False)
                                                  (q939 : Oom.Miss true q801) (q940 : Oom.Miss true q407) (q941 : Oom.Miss true q915) (q942 : Oom.Miss true q620) (q943 : Oom.Miss true q917) => have q945 := (fun
                                                  (q944 : Oom.Miss true q937) => q935 q939 q940 q941 q944 :); have q955 := (fun (q946 : Oom.Holds true q937) => have q950 := (Oom.fuse_pos _ _ _ _ _ _ q949 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q942 q946 :); have q954 := (Oom.fuse_pos _ _ _ _ _ _ q953 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q943 q946 :); (q938 q950 q954 :) :); (Oom.pivot _ _ q945 q955 :)
                                                let q958 := Oom.L q20
                                                let q959 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q958 q458)
                                                let q960 := Oom.dot (Int.ofNat 2) Oom.dotU q460
                                                have q970 := Oom.fuse_left _ _ _ _ _ _ q582 q936 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q971 := Oom.fuse_cancel _ _ _ _ _ _ q970 q958 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q972 := Oom.fuse_both _ _ _ _ _ _ q971 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                have q976 := fun (q957 : Oom.Miss true q801 → Oom.Miss true q407 → Oom.Miss true q959 → Oom.Miss true q960 → False) (q961 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q958 (Oom.dot (Int.ofNat 1) q936 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q958 (Oom.dot (Int.ofNat 1)
                                                  (Oom.L 1) Oom.dotZ))) → False) (q962 : Oom.Miss true q801) (q963 : Oom.Miss true q407) (q964 : Oom.Miss true q915) (q965 : Oom.Miss true q937) => have q967 := (Oom.weaken true true
                                                  (Int.ofNat 2) (Int.ofNat 3) q460 rfl q964 :); have q968 := (fun (q966 : Oom.Miss true q959) => q957 q962 q963 q966 q967 :); have q975 := (fun (q969 : Oom.Holds true q959) =>
                                                  have q973 := (Oom.fuse_pos _ _ _ _ _ _ q972 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q965 q969 :); (q961 q973 (@Oom.fuse_pos _ _ _ _ q959 q915
                                                  (@Oom.fuse_both _ _ _ _ _ q460 (@Oom.fuse_cancel _ _ _ _ q458 q460 q575 q958 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ q964 q969) :) :); (Oom.pivot _ _ q968 q975 :)
                                                let q978 := Oom.L q21
                                                let q979 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q978 (Oom.dot (Int.ofNat 1) q958 Oom.dotZ))
                                                have q987 := Oom.fuse_right _ _ _ _ _ _ q632 q958 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q988 := Oom.fuse_cancel _ _ _ _ _ _ q987 q978 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q989 := Oom.fuse_both _ _ _ _ _ _ q988 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                have q993 := fun (q977 : Oom.Miss false q979 → False) (q980 : Oom.Miss true q801 → Oom.Miss true q407 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                                  (Int.ofNat 1) q978 q458)) → Oom.Miss true q960 → False) (q981 : Oom.Miss true q801) (q982 : Oom.Miss true q407) (q983 : Oom.Miss true q959) (q984 : Oom.Miss true q960) => have q991 := (fun
                                                  (q986 : Oom.Holds false q979) => have q990 := (Oom.fuse_pos _ _ _ _ _ _ q989 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q983 q986 :);
                                                  (q980 q981 q982 q990 q984 :) :); (Oom.pivot _ _ (fun (q985 : Oom.Miss false q979) => q977 q985) q991 :)
                                                have q994 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q21))
                                                have q995 := Oom.FM.Forward.lift2 (Oom.Miss false q979) _ _ (And.right q994) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q651)
                                                let q997 := Oom.L q22
                                                let q998 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q997 q458)
                                                have q1007 := Oom.fuse_left _ _ _ _ _ _ q582 q978 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1008 := Oom.fuse_cancel _ _ _ _ _ _ q1007 q997 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1009 := Oom.fuse_both _ _ _ _ _ _ q1008 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                have q1013 := fun (q996 : Oom.Miss true q801 → Oom.Miss true q998 → Oom.Miss true q407 → False) (q999 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q997 (Oom.dot
                                                  (Int.ofNat 1) q978 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q997 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
                                                  (q1000 : Oom.Miss true q801) (q1001 : Oom.Miss true q407) (q1002 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q978 q458))) (q1003 : Oom.Miss true q960) =>
                                                  have q1005 := (fun (q1004 : Oom.Miss true q998) => q996 q1000 q1004 q1001 :); have q1012 := (fun (q1006 : Oom.Holds true q998) => have q1010 := (Oom.fuse_pos _ _ _ _ _ _ q1009
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1002 q1006 :); (q999 q1010 (@Oom.fuse_pos _ _ _ _ q998 q960 (@Oom.fuse_both _ _ _ _ _ q460
                                                  (@Oom.fuse_cancel _ _ _ _ q458 q460 q575 q997 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ q1003 q1006) :) :); (Oom.pivot _ _ q1005 q1012 :)
                                                let q1015 := Oom.L q70
                                                let q1016 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1015 (Oom.dot (Int.ofNat 1) q997 Oom.dotZ))
                                                have q1024 := Oom.fuse_right _ _ _ _ _ _ q632 q997 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1025 := Oom.fuse_cancel _ _ _ _ _ _ q1024 q1015 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1026 := Oom.fuse_both _ _ _ _ _ _ q1025 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1029 := fun (q1014 : Oom.Miss false q1016 → False) (q1017 : Oom.Miss true q801 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                  (Int.ofNat 1) q1015 q458)) → Oom.Miss true q407 → False) (q1018 : Oom.Miss true q801) (q1019 : Oom.Miss true q998) (q1020 : Oom.Miss true q407) => have q1022 := (fun
                                                  (q1021 : Oom.Miss false q1016) => q1014 q1021 :); have q1028 := (fun (q1023 : Oom.Holds false q1016) => have q1027 := (Oom.fuse_pos _ _ _ _ _ _ q1026 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1019 q1023 :); (q1017 q1018 q1027 q1020 :) :); (Oom.pivot _ _ q1022 q1028 :)
                                                have q1031 := Oom.Laws.L_leRow _ _ (peak_le (fun (q1030 : Fin n) => Nat.le_refl q22))
                                                let q1033 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q71 q406)
                                                have q1041 := Oom.fuse_left _ _ _ _ _ _ q581 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1042 := Oom.fuse_left _ _ _ _ _ _ q1041 q1015 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1043 := Oom.fuse_cancel _ _ _ _ _ _ q1042 q71 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1044 := Oom.fuse_both _ _ _ _ _ _ q1043 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1046 := Oom.fuse_cancel _ _ _ _ _ _ q581 q71 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1047 := Oom.fuse_both _ _ _ _ _ _ q1046 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                have q1050 := fun (q1032 : Oom.Miss true q1033 → Oom.Miss true q801 → False) (q1034 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q71 (Oom.dot (Int.ofNat 1) q1015
                                                  (Oom.dot (Int.ofNat 1) q54 Oom.dotZ)))) → Oom.Miss false q72 → False) (q1035 : Oom.Miss true q801) (q1036 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1015 q458)))
                                                  (q1037 : Oom.Miss true q407) => have q1039 := (fun (q1038 : Oom.Miss true q1033) => q1032 q1038 q1035 :); have q1049 := (fun (q1040 : Oom.Holds true q1033) =>
                                                  have q1045 := (Oom.fuse_pos _ _ _ _ _ _ q1044 rfl rfl rfl false _ q1036 q1040 :); have q1048 := (Oom.fuse_pos _ _ _ _ _ _ q1047 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q1037 q1040 :); (q1034 q1045 q1048 :) :); (Oom.pivot _ _ q1039 q1049 :)
                                                have q1057 := Oom.fuse_right _ _ _ _ _ _ q631 q71 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q1057 q84 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1059 := Oom.fuse_both _ _ _ _ _ _ q1058 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1063 := fun (q1051 : Oom.Miss false q85 → False) (q1052 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q84 q406)) → Oom.Miss true q801 → False)
                                                  (q1053 : Oom.Miss true q1033) (q1054 : Oom.Miss true q801) => have q1061 := (fun (q1056 : Oom.Holds false q85) => have q1060 := (Oom.fuse_pos _ _ _ _ _ _ q1059 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1053 q1056 :); (q1052 q1060 q1054 :) :); (Oom.pivot _ _ (fun (q1055 : Oom.Miss false q85) => q1051 q1055) q1061 :)
                                                let q1065 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q113 q406)
                                                have q1071 := Oom.fuse_left _ _ _ _ _ _ q581 q84 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1072 := Oom.fuse_cancel _ _ _ _ _ _ q1071 q113 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1073 := Oom.fuse_both _ _ _ _ _ _ q1072 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1078 := fun (q1064 : Oom.Miss true q1065 → False) (q1066 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q113 q87)) → Oom.Miss false (Oom.dot
                                                  (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q113 (Oom.dot (Int.ofNat 1) q54 Oom.dotZ))) → False) (q1067 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q84 q406)))
                                                  (q1068 : Oom.Miss true q801) => have q1076 := (fun (q1070 : Oom.Holds true q1065) => have q1074 := (Oom.fuse_pos _ _ _ _ _ _ q1073 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q1067 q1070 :); (q1066 q1074 (@Oom.fuse_pos _ _ _ _ q1065 q801 (@Oom.fuse_both _ _ _ _ _ q458 (@Oom.fuse_cancel _ _ _ _ q406 q458 q1041 q113 _ _ (@Eq.refl ℤ
                                                  (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1068 q1070) :) :);
                                                  (Oom.pivot _ _ (fun (q1069 : Oom.Miss true q1065) => q1064 q1069) q1076 :)
                                                have q1082 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q24))
                                                have q1087 := fun (q1084 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q71 (Oom.dot (Int.ofNat 1) q1015 (Oom.dot (Int.ofNat 1) q54 Oom.dotZ)))))
                                                  (q1085 : Oom.Miss false q72) => And.left q82 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q71 _ _ _ (@Oom.Order.step _ _ q54 q1015 _ _ rfl) rfl) q1084) q1085
                                                have q1089 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q22))
                                                have q1091 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q20))
                                                have q1092 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q19))
                                                have q1094 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q18))
                                                have q1095 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q17))
                                                have q1097 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q16))
                                                have q1098 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q15))
                                                have q1103 := fun (q1100 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q802 (Oom.dot (Int.ofNat 1) q777 (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ)))))
                                                  (q1101 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q802 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q13)) (@Oom.Order.restore _ _ _ _
                                                  (@Oom.Order.ins _ q802 _ _ _ (@Oom.Order.step _ _ _ q777 _ _ rfl) rfl) q1100) q1101
                                                have q1105 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + Nat.clog 2 n))
                                                have q1111 := fun (q1108 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q591 (Oom.dot (Int.ofNat 1) q560 (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ)))))
                                                  (q1109 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q591 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q7)) (@Oom.Order.restore _ _ _ _
                                                  (@Oom.Order.ins _ q591 _ _ _ (@Oom.Order.step _ _ _ q560 _ _ rfl) rfl) q1108) q1109
                                                let q1119 := Oom.dot (Int.negSucc 0) Oom.dotU q244
                                                have q1129 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 15)
                                                have q1130 := Oom.fuse_cancel _ _ _ _ _ _ q1129 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1131 := Oom.fuse_both _ _ _ _ _ _ q1130 Oom.dotU (Int.ofNat 9) (Int.negSucc 23) (Int.negSucc 0) rfl
                                                have q1134 := Oom.fuse_left _ _ _ _ _ _ q46 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1135 := Oom.fuse_cancel _ _ _ _ _ _ q1134 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1136 := Oom.fuse_both _ _ _ _ _ _ q1135 Oom.dotU (Int.ofNat 7) (Int.negSucc 23) (Int.negSucc 16) rfl
                                                have q1138 := Oom.fuse_left _ _ _ _ _ _ q184 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1139 := Oom.fuse_cancel _ _ _ _ _ _ q1138 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1140 := Oom.fuse_both _ _ _ _ _ _ q1139 Oom.dotU (Int.ofNat 0) (Int.negSucc 23) (Int.negSucc 23) rfl
                                                have q1142 := Oom.fuse_left _ _ _ _ _ _ q189 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1143 := Oom.fuse_cancel _ _ _ _ _ _ q1142 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1144 := Oom.fuse_both _ _ _ _ _ _ q1143 Oom.dotU (Int.ofNat 16) (Int.negSucc 23) (Int.negSucc 7) rfl
                                                have q1146 := Oom.fuse_left _ _ _ _ _ _ q223 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1147 := Oom.fuse_cancel _ _ _ _ _ _ q1146 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1148 := Oom.fuse_both _ _ _ _ _ _ q1147 Oom.dotU (Int.ofNat 12) (Int.negSucc 23) (Int.negSucc 11) rfl
                                                have q1150 := Oom.fuse_left _ _ _ _ _ _ q194 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1151 := Oom.fuse_cancel _ _ _ _ _ _ q1150 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1152 := Oom.fuse_both _ _ _ _ _ _ q1151 Oom.dotU (Int.ofNat 16) (Int.negSucc 23) (Int.negSucc 7) rfl
                                                have q1155 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.negSucc 0) (Int.negSucc 23) (Int.negSucc 24) rfl
                                                have q1159 := fun (q1117 : Oom.Miss false (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 24)) Oom.dotZ)) → False) (q1118 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ)) → Oom.Miss false q30 → Oom.Miss false q1119 → Oom.Miss false q207 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L (2 ^ 24)) q206)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q208)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q209)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q210)) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q211)) → False) (q1120 : Oom.Miss false q30) (q1121 : Oom.Miss false q207) (q1122 : Oom.Miss true (Oom.dot
                                                  (Int.negSucc 23) Oom.dotU q208)) (q1123 : Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU q209)) (q1124 : Oom.Miss true (Oom.dot (Int.negSucc 11) Oom.dotU q210)) (q1125 : Oom.Miss true
                                                  (Oom.dot (Int.negSucc 7) Oom.dotU q211)) => have q1127 := (fun (q1126 : Oom.Miss false (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 24)) Oom.dotZ))) =>
                                                  q1117 q1126 :); have q1133 := (Oom.weaken true false (Int.negSucc 16) (Int.negSucc 0) q206 rfl q1121 :); have q1154 := (Oom.weaken false false (Int.negSucc 24)
                                                  (Int.negSucc 0) q29 rfl q1120 :); have q1158 := (fun (q1128 : Oom.Holds false (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 24)) Oom.dotZ))) =>
                                                  have q1132 := (Oom.fuse_pos _ _ _ _ _ _ q1131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1128 :);
                                                  have q1137 := (Oom.fuse_pos _ _ _ _ _ _ q1136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1133 q1128 :); have q1141 := (Oom.fuse_pos _ _ _ _ _ _ q1140
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1122 q1128 :); have q1145 := (Oom.fuse_pos _ _ _ _ _ _ q1144 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q1123 q1128 :); have q1149 := (Oom.fuse_pos _ _ _ _ _ _ q1148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1124 q1128 :);
                                                  have q1153 := (Oom.fuse_pos _ _ _ _ _ _ q1152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1125 q1128 :); have q1156 := (Oom.fuse_pos _ _ _ _ _ _ q1155
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1154 q1128 :); (q1118 q1132 q1120 q1156 q1121 q1137 q1141 q1145 q1149 q1153 :) :); (Oom.pivot _ _ q1127 q1158 :)
                                                have q1175 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1177 := Oom.fuse_left _ _ _ _ _ _ q315 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1178 := Oom.fuse_right _ _ _ _ _ _ q1177 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1179 := Oom.fuse_cancel _ _ _ _ _ _ q1178 q286 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1180 := Oom.fuse_both _ _ _ _ _ _ q1179 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q1182 := Oom.fuse_left _ _ _ _ _ _ q310 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1183 := Oom.fuse_right _ _ _ _ _ _ q1182 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1184 := Oom.fuse_cancel _ _ _ _ _ _ q1183 q286 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1185 := Oom.fuse_both _ _ _ _ _ _ q1184 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1187 := Oom.fuse_left _ _ _ _ _ _ q320 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1188 := Oom.fuse_right _ _ _ _ _ _ q1187 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1189 := Oom.fuse_cancel _ _ _ _ _ _ q1188 q286 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1190 := Oom.fuse_both _ _ _ _ _ _ q1189 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1192 := Oom.fuse_left _ _ _ _ _ _ q325 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1193 := Oom.fuse_right _ _ _ _ _ _ q1192 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1194 := Oom.fuse_cancel _ _ _ _ _ _ q1193 q286 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1195 := Oom.fuse_both _ _ _ _ _ _ q1194 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                                                have q1197 := Oom.fuse_left _ _ _ _ _ _ q335 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1198 := Oom.fuse_right _ _ _ _ _ _ q1197 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1199 := Oom.fuse_cancel _ _ _ _ _ _ q1198 q286 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1200 := Oom.fuse_both _ _ _ _ _ _ q1199 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1204 := fun (q1160 : Oom.Miss false q287 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ)) → Oom.Miss false q30 → False)
                                                  (q1161 : Oom.Miss false q347 → Oom.Miss false q207 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.negSucc 0) q202 q26))) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q286 q206)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot
                                                  (Int.negSucc 0) q202 q291))) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.negSucc 0) q202 q293))) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 9) Oom.dotU q290) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.negSucc 0) q202 q297))) → False) (q1162 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ))) (q1163 : Oom.Miss false q30) (q1164 : Oom.Miss false q1119) (q1165 : Oom.Miss false q207) (q1166 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q206))) (q1167 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q208)))
                                                  (q1168 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q209))) (q1169 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                  (Oom.L (2 ^ 24)) q210))) (q1170 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q211))) => have q1172 := (Oom.weaken false true (Int.negSucc 0)
                                                  (Int.ofNat 9) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ) rfl q1162 :); have q1173 := (fun (q1171 : Oom.Miss false q287) => q1160 q1171 q1172 q1163 :); have q1203 := (fun
                                                  (q1174 : Oom.Holds false q287) => have q1176 := (Oom.fuse_pos _ _ _ _ _ _ q1175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1164 q1174 :);
                                                  have q1181 := (Oom.fuse_pos _ _ _ _ _ _ q1180 rfl rfl rfl true _ q1166 q1174 :); have q1186 := (Oom.fuse_pos _ _ _ _ _ _ q1185 rfl rfl rfl true _ q1167 q1174 :);
                                                  have q1191 := (Oom.fuse_pos _ _ _ _ _ _ q1190 rfl rfl rfl true _ q1168 q1174 :); have q1196 := (Oom.fuse_pos _ _ _ _ _ _ q1195 rfl rfl rfl true _ q1169 q1174 :);
                                                  have q1201 := (Oom.fuse_pos _ _ _ _ _ _ q1200 rfl rfl rfl true _ q1170 q1174 :); (q1161 q1176 q1165 q1181 q1186 q1191 q1196 (@Oom.fuse_pos _ _ _ _ q287 _
                                                  (@Oom.fuse_both _ _ _ q290 _ _ q317 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 9))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1162 q1174) q1201 :) :);
                                                  (Oom.pivot _ _ q1173 q1203 :)
                                                let q1206 := Oom.L (width ι + width α)
                                                let q1207 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1206 q206)
                                                let q1209 := Oom.dot (Int.negSucc 0) q1206 Oom.dotZ
                                                have q1221 := Oom.fuse_right _ _ _ _ _ _ q46 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1222 := Oom.fuse_cancel _ _ _ _ _ _ q1221 q1206 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1223 := Oom.fuse_both _ _ _ _ _ _ q1222 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1225 := Oom.fuse_right _ _ _ _ _ _ q155 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1226 := Oom.fuse_left _ _ _ _ _ _ q1225 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1227 := Oom.fuse_cancel _ _ _ _ _ _ q1226 q1206 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1228 := Oom.fuse_both _ _ _ _ _ _ q1227 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q1230 := Oom.fuse_left _ _ _ _ _ _ q1221 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1231 := Oom.fuse_cancel _ _ _ _ _ _ q1230 q1206 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1232 := Oom.fuse_both _ _ _ _ _ _ q1231 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1234 := Oom.fuse_right _ _ _ _ _ _ q370 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1235 := Oom.fuse_left _ _ _ _ _ _ q1234 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1236 := Oom.fuse_cancel _ _ _ _ _ _ q1235 q1206 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1237 := Oom.fuse_both _ _ _ _ _ _ q1236 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1239 := Oom.fuse_right _ _ _ _ _ _ q375 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1240 := Oom.fuse_left _ _ _ _ _ _ q1239 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1241 := Oom.fuse_cancel _ _ _ _ _ _ q1240 q1206 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1242 := Oom.fuse_both _ _ _ _ _ _ q1241 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                                                have q1244 := Oom.fuse_cancel _ _ _ _ _ _ q155 q202 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1245 := Oom.fuse_left _ _ _ _ _ _ q1244 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1246 := Oom.fuse_cancel _ _ _ _ _ _ q1245 q1206 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1247 := Oom.fuse_both _ _ _ _ _ _ q1246 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
                                                have q1249 := Oom.fuse_right _ _ _ _ _ _ q385 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1250 := Oom.fuse_left _ _ _ _ _ _ q1249 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1251 := Oom.fuse_cancel _ _ _ _ _ _ q1250 q1206 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1252 := Oom.fuse_both _ _ _ _ _ _ q1251 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1256 := fun (q1205 : Oom.Miss false q1207 → False) (q1208 : Oom.Miss false q347 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1209) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) q1206 q290)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1206 q289)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1206 q292)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1206 q294)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1206 q296)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1206 q298)) → False) (q1210 : Oom.Miss false q347) (q1211 : Oom.Miss false q207)
                                                  (q1212 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.negSucc 0) q202 q26)))) (q1213 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q286 q206))) (q1214 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.negSucc 0) q202 q291)))) (q1215 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.negSucc 0) q202 q293)))) (q1216 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU q290)) (q1217 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.negSucc 0) q202 q297)))) => have q1219 := (fun (q1218 : Oom.Miss false q1207) => q1205 q1218 :); have q1255 := (fun
                                                  (q1220 : Oom.Holds false q1207) => have q1224 := (Oom.fuse_pos _ _ _ _ _ _ q1223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1211 q1220 :);
                                                  have q1229 := (Oom.fuse_pos _ _ _ _ _ _ q1228 rfl rfl rfl true _ q1212 q1220 :); have q1233 := (Oom.fuse_pos _ _ _ _ _ _ q1232 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q1213 q1220 :); have q1238 := (Oom.fuse_pos _ _ _ _ _ _ q1237 rfl rfl rfl true _ q1214 q1220 :);
                                                  have q1243 := (Oom.fuse_pos _ _ _ _ _ _ q1242 rfl rfl rfl true _ q1215 q1220 :); have q1248 := (Oom.fuse_pos _ _ _ _ _ _ q1247 rfl rfl rfl true _ q1216 q1220 :);
                                                  have q1253 := (Oom.fuse_pos _ _ _ _ _ _ q1252 rfl rfl rfl true _ q1217 q1220 :); (q1208 q1210 q1224 q1229 q1233 q1238 q1243 q1248 q1253 :) :); (Oom.pivot _ _ q1219 q1255 :)
                                                have q1257 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (width ι + width α))
                                                let q1259 := Oom.L (width (ι × α))
                                                let q1260 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1259 q1209)
                                                have q1273 := Oom.fuse_right _ _ _ _ _ _ q46 q1206 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1274 := Oom.fuse_cancel _ _ _ _ _ _ q1273 q1259 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1275 := Oom.fuse_both _ _ _ _ _ _ q1274 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1277 := Oom.fuse_right _ _ _ _ _ _ q362 q1206 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1278 := Oom.fuse_cancel _ _ _ _ _ _ q1277 q1259 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1279 := Oom.fuse_both _ _ _ _ _ _ q1278 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q1281 := Oom.fuse_right _ _ _ _ _ _ q366 q1206 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1282 := Oom.fuse_cancel _ _ _ _ _ _ q1281 q1259 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1283 := Oom.fuse_both _ _ _ _ _ _ q1282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1285 := Oom.fuse_right _ _ _ _ _ _ q371 q1206 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1286 := Oom.fuse_cancel _ _ _ _ _ _ q1285 q1259 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1287 := Oom.fuse_both _ _ _ _ _ _ q1286 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1289 := Oom.fuse_right _ _ _ _ _ _ q376 q1206 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1290 := Oom.fuse_cancel _ _ _ _ _ _ q1289 q1259 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1291 := Oom.fuse_both _ _ _ _ _ _ q1290 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                                                have q1293 := Oom.fuse_right _ _ _ _ _ _ q381 q1206 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1294 := Oom.fuse_cancel _ _ _ _ _ _ q1293 q1259 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1295 := Oom.fuse_both _ _ _ _ _ _ q1294 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
                                                have q1297 := Oom.fuse_right _ _ _ _ _ _ q386 q1206 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1298 := Oom.fuse_cancel _ _ _ _ _ _ q1297 q1259 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1299 := Oom.fuse_both _ _ _ _ _ _ q1298 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1303 := fun (q1258 : Oom.Miss false q1260 → False) (q1261 : Oom.Miss false q347 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1259 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q1259 q290)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1259 q289)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1259 q292)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1259 q294)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q1259 q296)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1259 q298)) → False) (q1262 : Oom.Miss false q347) (q1263 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1209)) (q1264 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) q1206 q290))) (q1265 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1206 q289))) (q1266 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) q1206 q292))) (q1267 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1206 q294))) (q1268 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) q1206 q296))) (q1269 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1206 q298))) => have q1271 := (fun (q1270 : Oom.Miss false q1260) =>
                                                  q1258 q1270 :); have q1302 := (fun (q1272 : Oom.Holds false q1260) => have q1276 := (Oom.fuse_pos _ _ _ _ _ _ q1275 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q1263 q1272 :); have q1280 := (Oom.fuse_pos _ _ _ _ _ _ q1279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1264 q1272 :);
                                                  have q1284 := (Oom.fuse_pos _ _ _ _ _ _ q1283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1265 q1272 :); have q1288 := (Oom.fuse_pos _ _ _ _ _ _ q1287
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1266 q1272 :); have q1292 := (Oom.fuse_pos _ _ _ _ _ _ q1291 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q1267 q1272 :); have q1296 := (Oom.fuse_pos _ _ _ _ _ _ q1295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1268 q1272 :);
                                                  have q1300 := (Oom.fuse_pos _ _ _ _ _ _ q1299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1269 q1272 :);
                                                  (q1261 q1262 q1276 q1280 q1284 q1288 q1292 q1296 q1300 :) :); (Oom.pivot _ _ q1271 q1302 :)
                                                have q1305 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@width_prod _ _ _ _ qi3 qi4))
                                                have q1307 := fun (q1304 : Oom.Miss false q1260) => Oom.Laws.L_leRow _ _ q1305 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1206 q1259 _ q1209 rfl) q1304)
                                                let q1309 := Oom.L (width (ι × α) + width (Fin n))
                                                let q1310 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1309 (Oom.dot (Int.negSucc 0) q1259 Oom.dotZ))
                                                let q1312 := Oom.dot (Int.negSucc 0) q1309 Oom.dotZ
                                                have q1324 := Oom.fuse_right _ _ _ _ _ _ q46 q1259 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1325 := Oom.fuse_cancel _ _ _ _ _ _ q1324 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1326 := Oom.fuse_both _ _ _ _ _ _ q1325 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1328 := Oom.fuse_right _ _ _ _ _ _ q362 q1259 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1329 := Oom.fuse_cancel _ _ _ _ _ _ q1328 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1330 := Oom.fuse_both _ _ _ _ _ _ q1329 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q1332 := Oom.fuse_right _ _ _ _ _ _ q366 q1259 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1333 := Oom.fuse_cancel _ _ _ _ _ _ q1332 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1334 := Oom.fuse_both _ _ _ _ _ _ q1333 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1336 := Oom.fuse_right _ _ _ _ _ _ q371 q1259 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1337 := Oom.fuse_cancel _ _ _ _ _ _ q1336 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1338 := Oom.fuse_both _ _ _ _ _ _ q1337 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1340 := Oom.fuse_right _ _ _ _ _ _ q376 q1259 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1341 := Oom.fuse_cancel _ _ _ _ _ _ q1340 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1342 := Oom.fuse_both _ _ _ _ _ _ q1341 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                                                have q1344 := Oom.fuse_right _ _ _ _ _ _ q381 q1259 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1345 := Oom.fuse_cancel _ _ _ _ _ _ q1344 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1346 := Oom.fuse_both _ _ _ _ _ _ q1345 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
                                                have q1348 := Oom.fuse_right _ _ _ _ _ _ q386 q1259 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1349 := Oom.fuse_cancel _ _ _ _ _ _ q1348 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1350 := Oom.fuse_both _ _ _ _ _ _ q1349 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1354 := fun (q1308 : Oom.Miss false q1310 → False) (q1311 : Oom.Miss false q347 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1312) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) q1309 q290)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1309 q289)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1309 q292)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1309 q294)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1309 q296)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1309 q298)) → False) (q1313 : Oom.Miss false q347) (q1314 : Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1259 Oom.dotZ))) (q1315 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q1259 q290))) (q1316 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1259 q289))) (q1317 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1259 q292))) (q1318 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1259 q294))) (q1319 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q1259 q296))) (q1320 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1259 q298))) => have q1322 := (fun (q1321 : Oom.Miss false q1310) => q1308 q1321 :); have q1353 := (fun
                                                  (q1323 : Oom.Holds false q1310) => have q1327 := (Oom.fuse_pos _ _ _ _ _ _ q1326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1314 q1323 :);
                                                  have q1331 := (Oom.fuse_pos _ _ _ _ _ _ q1330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1315 q1323 :); have q1335 := (Oom.fuse_pos _ _ _ _ _ _ q1334
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1316 q1323 :); have q1339 := (Oom.fuse_pos _ _ _ _ _ _ q1338 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q1317 q1323 :); have q1343 := (Oom.fuse_pos _ _ _ _ _ _ q1342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1318 q1323 :);
                                                  have q1347 := (Oom.fuse_pos _ _ _ _ _ _ q1346 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1319 q1323 :); have q1351 := (Oom.fuse_pos _ _ _ _ _ _ q1350
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1320 q1323 :); (q1311 q1313 q1327 q1331 q1335 q1339 q1343 q1347 q1351 :) :); (Oom.pivot _ _ q1322 q1353 :)
                                                have q1355 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (width (ι × α) + width (Fin n)))
                                                let q1357 := Oom.L q2
                                                let q1358 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1357 q1312)
                                                let q1360 := Oom.dot (Int.negSucc 0) q1357 Oom.dotZ
                                                have q1372 := Oom.fuse_right _ _ _ _ _ _ q46 q1309 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1373 := Oom.fuse_cancel _ _ _ _ _ _ q1372 q1357 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1374 := Oom.fuse_both _ _ _ _ _ _ q1373 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1376 := Oom.fuse_right _ _ _ _ _ _ q362 q1309 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1377 := Oom.fuse_cancel _ _ _ _ _ _ q1376 q1357 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1378 := Oom.fuse_both _ _ _ _ _ _ q1377 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q1380 := Oom.fuse_right _ _ _ _ _ _ q366 q1309 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1381 := Oom.fuse_cancel _ _ _ _ _ _ q1380 q1357 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1382 := Oom.fuse_both _ _ _ _ _ _ q1381 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1384 := Oom.fuse_right _ _ _ _ _ _ q371 q1309 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1385 := Oom.fuse_cancel _ _ _ _ _ _ q1384 q1357 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1386 := Oom.fuse_both _ _ _ _ _ _ q1385 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1388 := Oom.fuse_right _ _ _ _ _ _ q376 q1309 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1389 := Oom.fuse_cancel _ _ _ _ _ _ q1388 q1357 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1390 := Oom.fuse_both _ _ _ _ _ _ q1389 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                                                have q1392 := Oom.fuse_right _ _ _ _ _ _ q381 q1309 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1393 := Oom.fuse_cancel _ _ _ _ _ _ q1392 q1357 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1394 := Oom.fuse_both _ _ _ _ _ _ q1393 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
                                                have q1396 := Oom.fuse_right _ _ _ _ _ _ q386 q1309 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1397 := Oom.fuse_cancel _ _ _ _ _ _ q1396 q1357 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1398 := Oom.fuse_both _ _ _ _ _ _ q1397 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1402 := fun (q1356 : Oom.Miss false q1358 → False) (q1359 : Oom.Miss false q347 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1360) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) q1357 q290)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1357 q289)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1357 q292)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1357 q294)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1357 q296)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1357 q298)) → False) (q1361 : Oom.Miss false q347) (q1362 : Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU q1312)) (q1363 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q1309 q290))) (q1364 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1309 q289))) (q1365 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1309 q292))) (q1366 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1309 q294))) (q1367 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q1309 q296))) (q1368 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1309 q298))) => have q1370 := (fun (q1369 : Oom.Miss false q1358) => q1356 q1369 :); have q1401 := (fun (q1371 : Oom.Holds false q1358) =>
                                                  have q1375 := (Oom.fuse_pos _ _ _ _ _ _ q1374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1362 q1371 :); have q1379 := (Oom.fuse_pos _ _ _ _ _ _ q1378
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1363 q1371 :); have q1383 := (Oom.fuse_pos _ _ _ _ _ _ q1382 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q1364 q1371 :); have q1387 := (Oom.fuse_pos _ _ _ _ _ _ q1386 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1365 q1371 :);
                                                  have q1391 := (Oom.fuse_pos _ _ _ _ _ _ q1390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1366 q1371 :); have q1395 := (Oom.fuse_pos _ _ _ _ _ _ q1394
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1367 q1371 :); have q1399 := (Oom.fuse_pos _ _ _ _ _ _ q1398 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q1368 q1371 :); (q1359 q1361 q1375 q1379 q1383 q1387 q1391 q1395 q1399 :) :); (Oom.pivot _ _ q1370 q1401 :)
                                                have q1404 := @width_prod _ _ _ _ (@instFinitePinProd _ _ _ _ qi3 qi4) (@instFinitePinFin n)
                                                have q1406 := fun (q1403 : Oom.Miss false q1358) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ q1404)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1309 q1357 _ q1312 rfl) q1403)
                                                let q1408 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q344 q1360)
                                                have q1421 := Oom.fuse_right _ _ _ _ _ _ q46 q1357 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1422 := Oom.fuse_cancel _ _ _ _ _ _ q1421 q344 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1423 := Oom.fuse_both _ _ _ _ _ _ q1422 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1425 := Oom.fuse_right _ _ _ _ _ _ q362 q1357 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1426 := Oom.fuse_cancel _ _ _ _ _ _ q1425 q344 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1427 := Oom.fuse_both _ _ _ _ _ _ q1426 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q1429 := Oom.fuse_right _ _ _ _ _ _ q366 q1357 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1430 := Oom.fuse_cancel _ _ _ _ _ _ q1429 q344 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1431 := Oom.fuse_both _ _ _ _ _ _ q1430 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1433 := Oom.fuse_right _ _ _ _ _ _ q371 q1357 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1434 := Oom.fuse_cancel _ _ _ _ _ _ q1433 q344 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1435 := Oom.fuse_both _ _ _ _ _ _ q1434 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1437 := Oom.fuse_right _ _ _ _ _ _ q376 q1357 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1438 := Oom.fuse_cancel _ _ _ _ _ _ q1437 q344 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1439 := Oom.fuse_both _ _ _ _ _ _ q1438 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                                                have q1441 := Oom.fuse_right _ _ _ _ _ _ q381 q1357 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1442 := Oom.fuse_cancel _ _ _ _ _ _ q1441 q344 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1443 := Oom.fuse_both _ _ _ _ _ _ q1442 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
                                                have q1445 := Oom.fuse_right _ _ _ _ _ _ q386 q1357 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1446 := Oom.fuse_cancel _ _ _ _ _ _ q1445 q344 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1447 := Oom.fuse_both _ _ _ _ _ _ q1446 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1451 := fun (q1407 : Oom.Miss false q1408 → False) (q1409 : Oom.Miss false q347 → Oom.Miss false q348 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q344 q290)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q349) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q344 q292)) → Oom.Miss true
                                                  (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q344 q294)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q344 q296)) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q344 q298)) → False) (q1410 : Oom.Miss false q347) (q1411 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1360)) (q1412 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q1357 q290))) (q1413 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1357 q289))) (q1414 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1357 q292))) (q1415 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1357 q294))) (q1416 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q1357 q296))) (q1417 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1357 q298))) => have q1419 := (fun
                                                  (q1418 : Oom.Miss false q1408) => q1407 q1418 :); have q1450 := (fun (q1420 : Oom.Holds false q1408) => have q1424 := (Oom.fuse_pos _ _ _ _ _ _ q1423 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1411 q1420 :); have q1428 := (Oom.fuse_pos _ _ _ _ _ _ q1427 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q1412 q1420 :); have q1432 := (Oom.fuse_pos _ _ _ _ _ _ q1431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1413 q1420 :);
                                                  have q1436 := (Oom.fuse_pos _ _ _ _ _ _ q1435 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1414 q1420 :); have q1440 := (Oom.fuse_pos _ _ _ _ _ _ q1439
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1415 q1420 :); have q1444 := (Oom.fuse_pos _ _ _ _ _ _ q1443 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q1416 q1420 :); have q1448 := (Oom.fuse_pos _ _ _ _ _ _ q1447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1417 q1420 :);
                                                  (q1409 q1410 q1424 q1428 q1432 q1436 q1440 q1444 q1448 :) :); (Oom.pivot _ _ q1419 q1450 :)
                                                have q1452 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + q2)))
                                                let q1458 := Oom.dot (Int.ofNat 1) q202 q166
                                                let q1459 := Oom.dot (Int.negSucc 14) Oom.dotU q1458
                                                have q1469 := Oom.fuse_right _ _ _ _ _ _ q46 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1470 := Oom.fuse_cancel _ _ _ _ _ _ q1469 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1471 := Oom.fuse_both _ _ _ _ _ _ q1470 Oom.dotU (Int.negSucc 0) (Int.negSucc 14) (Int.negSucc 15) rfl
                                                have q1474 := Oom.fuse_right _ _ _ _ _ _ q184 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1475 := Oom.fuse_cancel _ _ _ _ _ _ q1474 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1476 := Oom.fuse_both _ _ _ _ _ _ q1475 Oom.dotU (Int.negSucc 23) (Int.negSucc 14) (Int.negSucc 38) rfl
                                                have q1479 := Oom.fuse_right _ _ _ _ _ _ q189 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1480 := Oom.fuse_cancel _ _ _ _ _ _ q1479 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1481 := Oom.fuse_both _ _ _ _ _ _ q1480 Oom.dotU (Int.negSucc 7) (Int.negSucc 14) (Int.negSucc 22) rfl
                                                have q1484 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 27)
                                                have q1485 := Oom.fuse_cancel _ _ _ _ _ _ q1484 q162 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1486 := Oom.fuse_cancel _ _ _ _ _ _ q1485 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1487 := Oom.fuse_both _ _ _ _ _ _ q1486 Oom.dotU (Int.negSucc 11) (Int.negSucc 14) (Int.negSucc 0) rfl
                                                have q1489 := Oom.fuse_right _ _ _ _ _ _ q194 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1490 := Oom.fuse_cancel _ _ _ _ _ _ q1489 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1491 := Oom.fuse_both _ _ _ _ _ _ q1490 Oom.dotU (Int.negSucc 7) (Int.negSucc 14) (Int.negSucc 22) rfl
                                                have q1495 := fun (q1457 : Oom.Miss false q30 → Oom.Miss false q167 → Oom.Miss true q169 → Oom.Miss true q171 → Oom.Miss true q1459 → Oom.Miss true q173 → False)
                                                  (q1460 : Oom.Miss false q30 → Oom.Miss false q207 → Oom.Miss true (Oom.dot (Int.negSucc 23) Oom.dotU q208) → Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU q209) → Oom.Miss true (Oom.dot
                                                  (Int.negSucc 11) Oom.dotU q210) → Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU q211) → False) (q1461 : Oom.Miss false q30) (q1462 : Oom.Miss false q167) (q1463 : Oom.Miss true q169)
                                                  (q1464 : Oom.Miss true q171) (q1465 : Oom.Miss true q173) => have q1467 := (fun (q1466 : Oom.Miss true q1459) => q1457 q1461 q1462 q1463 q1464 q1466 q1465 :);
                                                  have q1472 := (Oom.weaken true false (Int.negSucc 15) (Int.negSucc 0) q166 rfl q1462 :); have q1477 := (Oom.weaken true true (Int.negSucc 38) (Int.negSucc 23) q168 rfl q1463 :);
                                                  have q1482 := (Oom.weaken true true (Int.negSucc 22) (Int.negSucc 7) q170 rfl q1464 :); have q1492 := (Oom.weaken true true (Int.negSucc 22) (Int.negSucc 7) q172 rfl q1465 :);
                                                  have q1494 := (fun (q1468 : Oom.Holds true q1459) => have q1473 := (Oom.fuse_pos _ _ _ _ _ _ q1471 rfl rfl rfl false _ q1472 q1468 :);
                                                  have q1478 := (Oom.fuse_pos _ _ _ _ _ _ q1476 rfl rfl rfl true _ q1477 q1468 :); have q1483 := (Oom.fuse_pos _ _ _ _ _ _ q1481 rfl rfl rfl true _ q1482 q1468 :);
                                                  have q1488 := (Oom.fuse_pos _ _ _ _ _ _ q1487 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1468 :);
                                                  have q1493 := (Oom.fuse_pos _ _ _ _ _ _ q1491 rfl rfl rfl true _ q1492 q1468 :); (q1460 q1461 q1473 q1478 q1483 q1488 q1493 :) :); (Oom.pivot _ _ q1467 q1494 :)
                                                have q1507 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 12)
                                                have q1508 := Oom.fuse_cancel _ _ _ _ _ _ q1507 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1509 := Oom.fuse_both _ _ _ _ _ _ q1508 Oom.dotU (Int.ofNat 12) (Int.negSucc 23) (Int.negSucc 0) rfl
                                                have q1512 := Oom.fuse_left _ _ _ _ _ _ q46 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1513 := Oom.fuse_cancel _ _ _ _ _ _ q1512 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1514 := Oom.fuse_both _ _ _ _ _ _ q1513 Oom.dotU (Int.ofNat 7) (Int.negSucc 23) (Int.negSucc 16) rfl
                                                have q1516 := Oom.fuse_left _ _ _ _ _ _ q184 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1517 := Oom.fuse_cancel _ _ _ _ _ _ q1516 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1518 := Oom.fuse_both _ _ _ _ _ _ q1517 Oom.dotU (Int.ofNat 0) (Int.negSucc 23) (Int.negSucc 23) rfl
                                                have q1520 := Oom.fuse_left _ _ _ _ _ _ q189 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1521 := Oom.fuse_cancel _ _ _ _ _ _ q1520 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1522 := Oom.fuse_both _ _ _ _ _ _ q1521 Oom.dotU (Int.ofNat 16) (Int.negSucc 23) (Int.negSucc 7) rfl
                                                have q1524 := Oom.fuse_left _ _ _ _ _ _ q1512 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1525 := Oom.fuse_cancel _ _ _ _ _ _ q1524 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1526 := Oom.fuse_both _ _ _ _ _ _ q1525 Oom.dotU (Int.ofNat 9) (Int.negSucc 23) (Int.negSucc 14) rfl
                                                have q1528 := Oom.fuse_left _ _ _ _ _ _ q194 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1529 := Oom.fuse_cancel _ _ _ _ _ _ q1528 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1530 := Oom.fuse_both _ _ _ _ _ _ q1529 Oom.dotU (Int.ofNat 16) (Int.negSucc 23) (Int.negSucc 7) rfl
                                                have q1536 := fun (q1496 : Oom.Miss false (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 24)) Oom.dotZ)) → False) (q1497 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ)) → Oom.Miss false q30 → Oom.Miss false q1119 → Oom.Miss false q167 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L (2 ^ 24)) q166)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q168)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q170)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q1458)) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q172)) → False) (q1498 : Oom.Miss false q30) (q1499 : Oom.Miss false q167) (q1500 : Oom.Miss true q169)
                                                  (q1501 : Oom.Miss true q171) (q1502 : Oom.Miss true q1459) (q1503 : Oom.Miss true q173) => have q1505 := (fun (q1504 : Oom.Miss false (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot
                                                  (Int.ofNat 1) (Oom.L (2 ^ 24)) Oom.dotZ))) => q1496 q1504 :); have q1511 := (Oom.weaken true false (Int.negSucc 16) (Int.negSucc 0) q166 rfl q1499 :); have q1532 := (Oom.weaken false false
                                                  (Int.negSucc 24) (Int.negSucc 0) q29 rfl q1498 :); have q1535 := (fun (q1506 : Oom.Holds false (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 24)) Oom.dotZ))) =>
                                                  have q1510 := (Oom.fuse_pos _ _ _ _ _ _ q1509 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1506 :);
                                                  have q1515 := (Oom.fuse_pos _ _ _ _ _ _ q1514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1511 q1506 :); have q1519 := (Oom.fuse_pos _ _ _ _ _ _ q1518
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1500 q1506 :); have q1523 := (Oom.fuse_pos _ _ _ _ _ _ q1522 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q1501 q1506 :); have q1527 := (Oom.fuse_pos _ _ _ _ _ _ q1526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1502 q1506 :);
                                                  have q1531 := (Oom.fuse_pos _ _ _ _ _ _ q1530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1503 q1506 :);
                                                  have q1533 := (Oom.fuse_pos _ _ _ _ _ _ q1155 rfl rfl rfl false _ q1532 q1506 :); (q1497 q1510 q1498 q1533 q1499 q1515 q1519 q1523 q1527 q1531 :) :); (Oom.pivot _ _ q1505 q1535 :)
                                                let q1539 := Oom.dot (Int.negSucc 0) q162 q26
                                                have q1554 := Oom.fuse_left _ _ _ _ _ _ q315 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1555 := Oom.fuse_right _ _ _ _ _ _ q1554 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1556 := Oom.fuse_cancel _ _ _ _ _ _ q1555 q286 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1557 := Oom.fuse_both _ _ _ _ _ _ q1556 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q1559 := Oom.fuse_left _ _ _ _ _ _ q310 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1560 := Oom.fuse_right _ _ _ _ _ _ q1559 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1561 := Oom.fuse_cancel _ _ _ _ _ _ q1560 q286 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1562 := Oom.fuse_both _ _ _ _ _ _ q1561 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1564 := Oom.fuse_left _ _ _ _ _ _ q320 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1565 := Oom.fuse_right _ _ _ _ _ _ q1564 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1566 := Oom.fuse_cancel _ _ _ _ _ _ q1565 q286 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1567 := Oom.fuse_both _ _ _ _ _ _ q1566 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1569 := Oom.fuse_left _ _ _ _ _ _ q1554 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1570 := Oom.fuse_right _ _ _ _ _ _ q1569 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1571 := Oom.fuse_cancel _ _ _ _ _ _ q1570 q286 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1572 := Oom.fuse_both _ _ _ _ _ _ q1571 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
                                                have q1574 := Oom.fuse_left _ _ _ _ _ _ q335 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1575 := Oom.fuse_right _ _ _ _ _ _ q1574 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1576 := Oom.fuse_cancel _ _ _ _ _ _ q1575 q286 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1577 := Oom.fuse_both _ _ _ _ _ _ q1576 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1581 := fun (q1537 : Oom.Miss false q287 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ)) → Oom.Miss false q30 → False)
                                                  (q1538 : Oom.Miss false q347 → Oom.Miss false q167 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q286 q1539)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) q286 q166)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.negSucc 0) q162 q291))) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 12) Oom.dotU q290) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.ofNat 1) q202 q1539))) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.negSucc 0) q162 q297))) → False) (q1540 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                                  (2 ^ 24)) Oom.dotZ))) (q1541 : Oom.Miss false q30) (q1542 : Oom.Miss false q1119) (q1543 : Oom.Miss false q167) (q1544 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L (2 ^ 24)) q166))) (q1545 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q168))) (q1546 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q170))) (q1547 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q1458)))
                                                  (q1548 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q172))) => have q1550 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 12) (Oom.dot
                                                  (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ) rfl q1540 :); have q1551 := (fun (q1549 : Oom.Miss false q287) => q1537 q1549 q1550 q1541 :); have q1580 := (fun (q1552 : Oom.Holds false q287) =>
                                                  have q1553 := (Oom.fuse_pos _ _ _ _ _ _ q1175 rfl rfl rfl false _ q1542 q1552 :); have q1558 := (Oom.fuse_pos _ _ _ _ _ _ q1557 rfl rfl rfl true _ q1544 q1552 :);
                                                  have q1563 := (Oom.fuse_pos _ _ _ _ _ _ q1562 rfl rfl rfl true _ q1545 q1552 :); have q1568 := (Oom.fuse_pos _ _ _ _ _ _ q1567 rfl rfl rfl true _ q1546 q1552 :);
                                                  have q1573 := (Oom.fuse_pos _ _ _ _ _ _ q1572 rfl rfl rfl true _ q1547 q1552 :); have q1578 := (Oom.fuse_pos _ _ _ _ _ _ q1577 rfl rfl rfl true _ q1548 q1552 :);
                                                  (q1538 q1553 q1543 q1558 q1563 q1568 (@Oom.fuse_pos _ _ _ _ q287 _ (@Oom.fuse_both _ _ _ q290 _ _ q317 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 12))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ q1540 q1552) q1573 q1578 :) :); (Oom.pivot _ _ q1551 q1580 :)
                                                let q1583 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1206 q166)
                                                have q1596 := Oom.fuse_right _ _ _ _ _ _ q155 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1597 := Oom.fuse_left _ _ _ _ _ _ q1596 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1598 := Oom.fuse_cancel _ _ _ _ _ _ q1597 q1206 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1599 := Oom.fuse_both _ _ _ _ _ _ q1598 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q1601 := Oom.fuse_left _ _ _ _ _ _ q1469 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1602 := Oom.fuse_cancel _ _ _ _ _ _ q1601 q1206 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1603 := Oom.fuse_both _ _ _ _ _ _ q1602 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1605 := Oom.fuse_right _ _ _ _ _ _ q370 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1606 := Oom.fuse_left _ _ _ _ _ _ q1605 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1607 := Oom.fuse_cancel _ _ _ _ _ _ q1606 q1206 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1608 := Oom.fuse_both _ _ _ _ _ _ q1607 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1610 := Oom.fuse_cancel _ _ _ _ _ _ q155 q162 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1611 := Oom.fuse_left _ _ _ _ _ _ q1610 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1612 := Oom.fuse_cancel _ _ _ _ _ _ q1611 q1206 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1613 := Oom.fuse_both _ _ _ _ _ _ q1612 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) rfl
                                                have q1615 := Oom.fuse_left _ _ _ _ _ _ q1596 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1616 := Oom.fuse_left _ _ _ _ _ _ q1615 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1617 := Oom.fuse_cancel _ _ _ _ _ _ q1616 q1206 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1618 := Oom.fuse_both _ _ _ _ _ _ q1617 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
                                                have q1620 := Oom.fuse_right _ _ _ _ _ _ q385 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1621 := Oom.fuse_left _ _ _ _ _ _ q1620 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1622 := Oom.fuse_cancel _ _ _ _ _ _ q1621 q1206 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1623 := Oom.fuse_both _ _ _ _ _ _ q1622 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1627 := fun (q1582 : Oom.Miss false q1583 → False) (q1584 : Oom.Miss false q347 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1209) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) q1206 q290)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1206 q289)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1206 q292)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1206 q294)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1206 q296)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1206 q298)) → False) (q1585 : Oom.Miss false q347) (q1586 : Oom.Miss false q167)
                                                  (q1587 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q286 q1539))) (q1588 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q286 q166)))
                                                  (q1589 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.negSucc 0) q162 q291)))) (q1590 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU q290))
                                                  (q1591 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.ofNat 1) q202 q1539)))) (q1592 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q286 (Oom.dot (Int.negSucc 0) q162 q297)))) => have q1594 := (fun (q1593 : Oom.Miss false q1583) => q1582 q1593 :); have q1626 := (fun (q1595 : Oom.Holds false q1583) =>
                                                  have q1600 := (Oom.fuse_pos _ _ _ _ _ _ q1599 rfl rfl rfl true _ q1587 q1595 :); have q1604 := (Oom.fuse_pos _ _ _ _ _ _ q1603 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q1588 q1595 :); have q1609 := (Oom.fuse_pos _ _ _ _ _ _ q1608 rfl rfl rfl true _ q1589 q1595 :);
                                                  have q1614 := (Oom.fuse_pos _ _ _ _ _ _ q1613 rfl rfl rfl true _ q1590 q1595 :); have q1619 := (Oom.fuse_pos _ _ _ _ _ _ q1618 rfl rfl rfl true _ q1591 q1595 :);
                                                  have q1624 := (Oom.fuse_pos _ _ _ _ _ _ q1623 rfl rfl rfl true _ q1592 q1595 :); (q1584 q1585 (@Oom.fuse_pos _ _ _ _ q1583 q167 (@Oom.fuse_both _ _ _ q1209 _ q166
                                                  (@Oom.fuse_cancel _ _ _ _ q166 q166 q1469 q1206 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ q1586 q1595) q1600 q1604 q1609 q1614 q1619 q1624 :) :); (Oom.pivot _ _ q1594 q1626 :)
                                                have q1632 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                                have q1642 := fun (q1634 : Oom.Miss false q30 → Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q1635 : Oom.Miss false (Oom.dot
                                                  (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q1636 : Oom.Miss false q30) => have q1638 := (fun (q1637 : Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU
                                                  (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q1634 q1636 q1637 :); have q1641 := (fun (q1639 : Oom.Holds true (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1)
                                                  (Oom.L 1) Oom.dotZ))) => q1635 (@Oom.fuse_pos _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1639) :);
                                                  (Oom.pivot _ _ q1638 q1641 :)
                                                let q1645 := Oom.dot (Int.negSucc 0) q144 Oom.dotZ
                                                let q1646 := Oom.dot (Int.negSucc 0) Oom.dotU q1645
                                                let q1647 := Oom.dot (Int.negSucc 0) q144 q29
                                                let q1648 := Oom.dot (Int.negSucc 23) Oom.dotU q1647
                                                let q1649 := Oom.dot (Int.negSucc 0) q144 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                                let q1650 := Oom.dot (Int.negSucc 7) Oom.dotU q1649
                                                have q1656 := Oom.fuse_cancel _ _ _ _ _ _ q33 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1657 := Oom.fuse_both _ _ _ _ _ _ q1656 Oom.dotU (Int.negSucc 0) (Int.negSucc 7) (Int.negSucc 0) rfl
                                                have q1659 := Oom.fuse_cancel _ _ _ _ _ _ q184 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1660 := Oom.fuse_both _ _ _ _ _ _ q1659 Oom.dotU (Int.negSucc 23) (Int.negSucc 7) (Int.negSucc 31) rfl
                                                have q1663 := Oom.fuse_cancel _ _ _ _ _ _ q189 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1664 := Oom.fuse_both _ _ _ _ _ _ q1663 Oom.dotU (Int.negSucc 7) (Int.negSucc 7) (Int.negSucc 15) rfl
                                                have q1668 := fun (q1643 : Oom.Miss false q30 → Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q146 → False)
                                                  (q1644 : Oom.Miss false q30 → Oom.Miss false q1646 → Oom.Miss true q1648 → Oom.Miss true q1650 → False) (q1651 : Oom.Miss false q30) (q1652 : Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU
                                                  (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q1654 := (fun (q1653 : Oom.Miss true q146) => q1643 q1651 q1652 q1653 :); have q1661 := (Oom.weaken true false (Int.negSucc 31)
                                                  (Int.negSucc 0) q29 rfl q1651 :); have q1665 := (Oom.weaken true true (Int.negSucc 15) (Int.negSucc 7) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q1652 :); have q1667 := (fun
                                                  (q1655 : Oom.Holds true q146) => have q1658 := (Oom.fuse_pos _ _ _ _ _ _ q1657 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1655 :);
                                                  have q1662 := (Oom.fuse_pos _ _ _ _ _ _ q1660 rfl rfl rfl true _ q1661 q1655 :); have q1666 := (Oom.fuse_pos _ _ _ _ _ _ q1664 rfl rfl rfl true _ q1665 q1655 :);
                                                  (q1644 q1651 q1658 q1662 q1666 :) :); (Oom.pivot _ _ q1654 q1667 :)
                                                let q1670 := Oom.dot (Int.ofNat 1) q162 q1645
                                                let q1671 := Oom.dot (Int.negSucc 11) Oom.dotU q1670
                                                have q1680 := Oom.fuse_right _ _ _ _ _ _ q46 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1681 := Oom.fuse_cancel _ _ _ _ _ _ q1680 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1682 := Oom.fuse_both _ _ _ _ _ _ q1681 Oom.dotU (Int.negSucc 0) (Int.negSucc 11) (Int.negSucc 12) rfl
                                                have q1685 := Oom.fuse_right _ _ _ _ _ _ q184 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1686 := Oom.fuse_cancel _ _ _ _ _ _ q1685 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1687 := Oom.fuse_both _ _ _ _ _ _ q1686 Oom.dotU (Int.negSucc 23) (Int.negSucc 11) (Int.negSucc 35) rfl
                                                have q1690 := Oom.fuse_right _ _ _ _ _ _ q189 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1691 := Oom.fuse_cancel _ _ _ _ _ _ q1690 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1692 := Oom.fuse_both _ _ _ _ _ _ q1691 Oom.dotU (Int.negSucc 7) (Int.negSucc 11) (Int.negSucc 19) rfl
                                                have q1695 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
                                                have q1696 := Oom.fuse_cancel _ _ _ _ _ _ q1695 q144 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1697 := Oom.fuse_cancel _ _ _ _ _ _ q1696 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1698 := Oom.fuse_both _ _ _ _ _ _ q1697 Oom.dotU (Int.negSucc 7) (Int.negSucc 11) (Int.negSucc 0) rfl
                                                have q1701 := fun (q1669 : Oom.Miss false q30 → Oom.Miss false q1646 → Oom.Miss true q1648 → Oom.Miss true q1650 → Oom.Miss true q1671 → False)
                                                  (q1672 : Oom.Miss false q30 → Oom.Miss false q167 → Oom.Miss true q169 → Oom.Miss true q171 → Oom.Miss true q173 → False) (q1673 : Oom.Miss false q30) (q1674 : Oom.Miss false q1646)
                                                  (q1675 : Oom.Miss true q1648) (q1676 : Oom.Miss true q1650) => have q1678 := (fun (q1677 : Oom.Miss true q1671) => q1669 q1673 q1674 q1675 q1676 q1677 :);
                                                  have q1683 := (Oom.weaken true false (Int.negSucc 12) (Int.negSucc 0) q1645 rfl q1674 :); have q1688 := (Oom.weaken true true (Int.negSucc 35) (Int.negSucc 23) q1647 rfl q1675 :);
                                                  have q1693 := (Oom.weaken true true (Int.negSucc 19) (Int.negSucc 7) q1649 rfl q1676 :); have q1700 := (fun (q1679 : Oom.Holds true q1671) =>
                                                  have q1684 := (Oom.fuse_pos _ _ _ _ _ _ q1682 rfl rfl rfl false _ q1683 q1679 :); have q1689 := (Oom.fuse_pos _ _ _ _ _ _ q1687 rfl rfl rfl true _ q1688 q1679 :);
                                                  have q1694 := (Oom.fuse_pos _ _ _ _ _ _ q1692 rfl rfl rfl true _ q1693 q1679 :); have q1699 := (Oom.fuse_pos _ _ _ _ _ _ q1698 rfl rfl rfl true _ (Oom.miss_neg true
                                                  (Int.negSucc 0) rfl) q1679 :); (q1672 q1673 q1684 q1689 q1694 q1699 :) :); (Oom.pivot _ _ q1678 q1700 :)
                                                let q1703 := Oom.dot (Int.ofNat 1) q202 q1645
                                                let q1704 := Oom.dot (Int.negSucc 14) Oom.dotU q1703
                                                have q1714 := Oom.fuse_left _ _ _ _ _ _ q1680 q162 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1715 := Oom.fuse_cancel _ _ _ _ _ _ q1714 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1716 := Oom.fuse_both _ _ _ _ _ _ q1715 Oom.dotU (Int.negSucc 11) (Int.negSucc 14) (Int.negSucc 26) rfl
                                                have q1719 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 23)
                                                have q1720 := Oom.fuse_cancel _ _ _ _ _ _ q1719 q144 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1721 := Oom.fuse_cancel _ _ _ _ _ _ q1720 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1722 := Oom.fuse_both _ _ _ _ _ _ q1721 Oom.dotU (Int.negSucc 7) (Int.negSucc 14) (Int.negSucc 0) rfl
                                                have q1724 := Oom.fuse_cancel _ _ _ _ _ _ q1680 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1725 := Oom.fuse_both _ _ _ _ _ _ q1724 Oom.dotU (Int.negSucc 0) (Int.negSucc 14) (Int.negSucc 15) rfl
                                                have q1728 := Oom.fuse_cancel _ _ _ _ _ _ q1685 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1729 := Oom.fuse_both _ _ _ _ _ _ q1728 Oom.dotU (Int.negSucc 23) (Int.negSucc 14) (Int.negSucc 38) rfl
                                                have q1732 := Oom.fuse_cancel _ _ _ _ _ _ q1690 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1733 := Oom.fuse_both _ _ _ _ _ _ q1732 Oom.dotU (Int.negSucc 7) (Int.negSucc 14) (Int.negSucc 22) rfl
                                                have q1737 := fun (q1702 : Oom.Miss false q30 → Oom.Miss false q1646 → Oom.Miss true q1648 → Oom.Miss true q1650 → Oom.Miss true q1671 → Oom.Miss true q1704 → False)
                                                  (q1705 : Oom.Miss false q30 → Oom.Miss false q207 → Oom.Miss true (Oom.dot (Int.negSucc 23) Oom.dotU q208) → Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU q209) → Oom.Miss true (Oom.dot
                                                  (Int.negSucc 11) Oom.dotU q210) → Oom.Miss true (Oom.dot (Int.negSucc 7) Oom.dotU q211) → False) (q1706 : Oom.Miss false q30) (q1707 : Oom.Miss false q1646) (q1708 : Oom.Miss true q1648)
                                                  (q1709 : Oom.Miss true q1650) (q1710 : Oom.Miss true q1671) => have q1712 := (fun (q1711 : Oom.Miss true q1704) => q1702 q1706 q1707 q1708 q1709 q1710 q1711 :);
                                                  have q1717 := (Oom.weaken true true (Int.negSucc 26) (Int.negSucc 11) q1670 rfl q1710 :); have q1726 := (Oom.weaken true false (Int.negSucc 15) (Int.negSucc 0) q1645 rfl q1707 :);
                                                  have q1730 := (Oom.weaken true true (Int.negSucc 38) (Int.negSucc 23) q1647 rfl q1708 :); have q1734 := (Oom.weaken true true (Int.negSucc 22) (Int.negSucc 7) q1649 rfl q1709 :);
                                                  have q1736 := (fun (q1713 : Oom.Holds true q1704) => have q1718 := (Oom.fuse_pos _ _ _ _ _ _ q1716 rfl rfl rfl true _ q1717 q1713 :);
                                                  have q1723 := (Oom.fuse_pos _ _ _ _ _ _ q1722 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1713 :);
                                                  have q1727 := (Oom.fuse_pos _ _ _ _ _ _ q1725 rfl rfl rfl false _ q1726 q1713 :); have q1731 := (Oom.fuse_pos _ _ _ _ _ _ q1729 rfl rfl rfl true _ q1730 q1713 :);
                                                  have q1735 := (Oom.fuse_pos _ _ _ _ _ _ q1733 rfl rfl rfl true _ q1734 q1713 :); (q1705 q1706 q1727 q1731 q1735 q1718 q1723 :) :); (Oom.pivot _ _ q1712 q1736 :)
                                                have q1750 := Oom.fuse_left _ _ _ _ _ _ q46 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1751 := Oom.fuse_cancel _ _ _ _ _ _ q1750 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1752 := Oom.fuse_both _ _ _ _ _ _ q1751 Oom.dotU (Int.ofNat 7) (Int.negSucc 23) (Int.negSucc 16) rfl
                                                have q1754 := Oom.fuse_left _ _ _ _ _ _ q184 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1755 := Oom.fuse_cancel _ _ _ _ _ _ q1754 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1756 := Oom.fuse_both _ _ _ _ _ _ q1755 Oom.dotU (Int.ofNat 0) (Int.negSucc 23) (Int.negSucc 23) rfl
                                                have q1758 := Oom.fuse_left _ _ _ _ _ _ q189 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1759 := Oom.fuse_cancel _ _ _ _ _ _ q1758 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1760 := Oom.fuse_both _ _ _ _ _ _ q1759 Oom.dotU (Int.ofNat 16) (Int.negSucc 23) (Int.negSucc 7) rfl
                                                have q1762 := Oom.fuse_left _ _ _ _ _ _ q1750 q162 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1763 := Oom.fuse_cancel _ _ _ _ _ _ q1762 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1764 := Oom.fuse_both _ _ _ _ _ _ q1763 Oom.dotU (Int.ofNat 12) (Int.negSucc 23) (Int.negSucc 11) rfl
                                                have q1766 := Oom.fuse_left _ _ _ _ _ _ q1750 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1767 := Oom.fuse_cancel _ _ _ _ _ _ q1766 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1768 := Oom.fuse_both _ _ _ _ _ _ q1767 Oom.dotU (Int.ofNat 9) (Int.negSucc 23) (Int.negSucc 14) rfl
                                                have q1770 := Oom.fuse_cancel _ _ _ _ _ _ q137 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1771 := Oom.fuse_both _ _ _ _ _ _ q1770 Oom.dotU (Int.ofNat 16) (Int.negSucc 23) (Int.negSucc 0) rfl
                                                have q1777 := fun (q1738 : Oom.Miss false (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 24)) Oom.dotZ)) → False) (q1739 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ)) → Oom.Miss false q30 → Oom.Miss false q1119 → Oom.Miss false q1646 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L (2 ^ 24)) q1645)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q1647)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q1649)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q1670)) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q1703)) → False) (q1740 : Oom.Miss false q30) (q1741 : Oom.Miss false q1646) (q1742 : Oom.Miss true q1648)
                                                  (q1743 : Oom.Miss true q1650) (q1744 : Oom.Miss true q1671) (q1745 : Oom.Miss true q1704) => have q1747 := (fun (q1746 : Oom.Miss false (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot
                                                  (Int.ofNat 1) (Oom.L (2 ^ 24)) Oom.dotZ))) => q1738 q1746 :); have q1749 := (Oom.weaken true false (Int.negSucc 16) (Int.negSucc 0) q1645 rfl q1741 :); have q1773 := (Oom.weaken false false
                                                  (Int.negSucc 24) (Int.negSucc 0) q29 rfl q1740 :); have q1776 := (fun (q1748 : Oom.Holds false (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 24)) Oom.dotZ))) =>
                                                  have q1753 := (Oom.fuse_pos _ _ _ _ _ _ q1752 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1749 q1748 :); have q1757 := (Oom.fuse_pos _ _ _ _ _ _ q1756
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1742 q1748 :); have q1761 := (Oom.fuse_pos _ _ _ _ _ _ q1760 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q1743 q1748 :); have q1765 := (Oom.fuse_pos _ _ _ _ _ _ q1764 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1744 q1748 :);
                                                  have q1769 := (Oom.fuse_pos _ _ _ _ _ _ q1768 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1745 q1748 :); have q1772 := (Oom.fuse_pos _ _ _ _ _ _ q1771
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1748 :);
                                                  have q1774 := (Oom.fuse_pos _ _ _ _ _ _ q1155 rfl rfl rfl false _ q1773 q1748 :); (q1739 q1772 q1740 q1774 q1741 q1753 q1757 q1761 q1765 q1769 :) :); (Oom.pivot _ _ q1747 q1776 :)
                                                have q1794 := Oom.fuse_left _ _ _ _ _ _ q315 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1795 := Oom.fuse_right _ _ _ _ _ _ q1794 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1796 := Oom.fuse_cancel _ _ _ _ _ _ q1795 q286 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1797 := Oom.fuse_both _ _ _ _ _ _ q1796 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q1799 := Oom.fuse_left _ _ _ _ _ _ q310 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1800 := Oom.fuse_right _ _ _ _ _ _ q1799 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1801 := Oom.fuse_cancel _ _ _ _ _ _ q1800 q286 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1802 := Oom.fuse_both _ _ _ _ _ _ q1801 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1804 := Oom.fuse_left _ _ _ _ _ _ q320 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1805 := Oom.fuse_right _ _ _ _ _ _ q1804 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1806 := Oom.fuse_cancel _ _ _ _ _ _ q1805 q286 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1807 := Oom.fuse_both _ _ _ _ _ _ q1806 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1809 := Oom.fuse_left _ _ _ _ _ _ q1794 q162 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1810 := Oom.fuse_right _ _ _ _ _ _ q1809 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1811 := Oom.fuse_cancel _ _ _ _ _ _ q1810 q286 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1812 := Oom.fuse_both _ _ _ _ _ _ q1811 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                                                have q1814 := Oom.fuse_left _ _ _ _ _ _ q1794 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1815 := Oom.fuse_right _ _ _ _ _ _ q1814 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1816 := Oom.fuse_cancel _ _ _ _ _ _ q1815 q286 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1817 := Oom.fuse_both _ _ _ _ _ _ q1816 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
                                                have q1821 := fun (q1778 : Oom.Miss false q287 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ)) → Oom.Miss false q30 → False)
                                                  (q1779 : Oom.Miss false q347 → Oom.Miss false q1646 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q286 q148)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) q286 q1645)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.negSucc 0) q144 q291))) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.ofNat 1) q162 q148))) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot
                                                  (Int.ofNat 1) q202 q148))) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q290) → False) (q1780 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                                  (2 ^ 24)) Oom.dotZ))) (q1781 : Oom.Miss false q30) (q1782 : Oom.Miss false q1119) (q1783 : Oom.Miss false q1646) (q1784 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L (2 ^ 24)) q1645))) (q1785 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q1647))) (q1786 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q1649))) (q1787 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q1670)))
                                                  (q1788 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q1703))) => have q1790 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 16) (Oom.dot
                                                  (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ) rfl q1780 :); have q1791 := (fun (q1789 : Oom.Miss false q287) => q1778 q1789 q1790 q1781 :); have q1820 := (fun (q1792 : Oom.Holds false q287) =>
                                                  have q1793 := (Oom.fuse_pos _ _ _ _ _ _ q1175 rfl rfl rfl false _ q1782 q1792 :); have q1798 := (Oom.fuse_pos _ _ _ _ _ _ q1797 rfl rfl rfl true _ q1784 q1792 :);
                                                  have q1803 := (Oom.fuse_pos _ _ _ _ _ _ q1802 rfl rfl rfl true _ q1785 q1792 :); have q1808 := (Oom.fuse_pos _ _ _ _ _ _ q1807 rfl rfl rfl true _ q1786 q1792 :);
                                                  have q1813 := (Oom.fuse_pos _ _ _ _ _ _ q1812 rfl rfl rfl true _ q1787 q1792 :); have q1818 := (Oom.fuse_pos _ _ _ _ _ _ q1817 rfl rfl rfl true _ q1788 q1792 :);
                                                  (q1779 q1793 q1783 q1798 q1803 q1808 q1813 q1818 (@Oom.fuse_pos _ _ _ _ q287 _ (@Oom.fuse_both _ _ _ q290 _ _ q317 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 16))) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1780 q1792) :) :); (Oom.pivot _ _ q1791 q1820 :)
                                                let q1823 := Oom.L (width (Fin n))
                                                let q1824 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1823 q1645)
                                                have q1837 := Oom.fuse_right _ _ _ _ _ _ q155 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1838 := Oom.fuse_left _ _ _ _ _ _ q1837 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1839 := Oom.fuse_cancel _ _ _ _ _ _ q1838 q1823 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1840 := Oom.fuse_both _ _ _ _ _ _ q1839 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q1842 := Oom.fuse_left _ _ _ _ _ _ q1680 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1843 := Oom.fuse_cancel _ _ _ _ _ _ q1842 q1823 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1844 := Oom.fuse_both _ _ _ _ _ _ q1843 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1846 := Oom.fuse_right _ _ _ _ _ _ q370 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1847 := Oom.fuse_left _ _ _ _ _ _ q1846 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1848 := Oom.fuse_cancel _ _ _ _ _ _ q1847 q1823 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1849 := Oom.fuse_both _ _ _ _ _ _ q1848 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1851 := Oom.fuse_left _ _ _ _ _ _ q1837 q162 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1852 := Oom.fuse_left _ _ _ _ _ _ q1851 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1853 := Oom.fuse_cancel _ _ _ _ _ _ q1852 q1823 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1854 := Oom.fuse_both _ _ _ _ _ _ q1853 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                                                have q1856 := Oom.fuse_left _ _ _ _ _ _ q1837 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1857 := Oom.fuse_left _ _ _ _ _ _ q1856 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1858 := Oom.fuse_cancel _ _ _ _ _ _ q1857 q1823 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1859 := Oom.fuse_both _ _ _ _ _ _ q1858 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
                                                have q1861 := Oom.fuse_cancel _ _ _ _ _ _ q155 q144 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1862 := Oom.fuse_left _ _ _ _ _ _ q1861 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1863 := Oom.fuse_cancel _ _ _ _ _ _ q1862 q1823 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1864 := Oom.fuse_both _ _ _ _ _ _ q1863 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
                                                have q1868 := fun (q1822 : Oom.Miss false q1824 → False) (q1825 : Oom.Miss false q347 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1823 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q1823 q290)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1823 q289)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1823 q292)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1823 q294)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q1823 q296)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1823 q298)) → False) (q1826 : Oom.Miss false q347) (q1827 : Oom.Miss false q1646) (q1828 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q286 q148))) (q1829 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q286 q1645))) (q1830 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q286 (Oom.dot (Int.negSucc 0) q144 q291)))) (q1831 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.ofNat 1) q162 q148))))
                                                  (q1832 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.ofNat 1) q202 q148)))) (q1833 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q290)) =>
                                                  have q1835 := (fun (q1834 : Oom.Miss false q1824) => q1822 q1834 :); have q1867 := (fun (q1836 : Oom.Holds false q1824) =>
                                                  have q1841 := (Oom.fuse_pos _ _ _ _ _ _ q1840 rfl rfl rfl true _ q1828 q1836 :); have q1845 := (Oom.fuse_pos _ _ _ _ _ _ q1844 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q1829 q1836 :); have q1850 := (Oom.fuse_pos _ _ _ _ _ _ q1849 rfl rfl rfl true _ q1830 q1836 :);
                                                  have q1855 := (Oom.fuse_pos _ _ _ _ _ _ q1854 rfl rfl rfl true _ q1831 q1836 :); have q1860 := (Oom.fuse_pos _ _ _ _ _ _ q1859 rfl rfl rfl true _ q1832 q1836 :);
                                                  have q1865 := (Oom.fuse_pos _ _ _ _ _ _ q1864 rfl rfl rfl true _ q1833 q1836 :); (q1825 q1826 (@Oom.fuse_pos _ _ _ _ q1824 q1646 (@Oom.fuse_both _ _ _ _ _ q1645
                                                  (@Oom.fuse_cancel _ _ _ _ q1645 q1645 q1680 q1823 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ q1827 q1836) q1841 q1845 q1850 q1855 q1860 q1865 :) :); (Oom.pivot _ _ q1835 q1867 :)
                                                have q1871 := fun (q1869 : Oom.Miss false q1824) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@width_fin n))) (@Oom.Order.restore _ _ _ _
                                                  (@Oom.Order.step _ _ q144 q1823 _ q1645 rfl) q1869)
                                                let q1873 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1309 (Oom.dot (Int.negSucc 0) q1823 Oom.dotZ))
                                                have q1886 := Oom.fuse_right _ _ _ _ _ _ q46 q1823 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1887 := Oom.fuse_cancel _ _ _ _ _ _ q1886 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1888 := Oom.fuse_both _ _ _ _ _ _ q1887 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1890 := Oom.fuse_right _ _ _ _ _ _ q362 q1823 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1891 := Oom.fuse_cancel _ _ _ _ _ _ q1890 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1892 := Oom.fuse_both _ _ _ _ _ _ q1891 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q1894 := Oom.fuse_right _ _ _ _ _ _ q366 q1823 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1895 := Oom.fuse_cancel _ _ _ _ _ _ q1894 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1896 := Oom.fuse_both _ _ _ _ _ _ q1895 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1898 := Oom.fuse_right _ _ _ _ _ _ q371 q1823 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1899 := Oom.fuse_cancel _ _ _ _ _ _ q1898 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1900 := Oom.fuse_both _ _ _ _ _ _ q1899 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1902 := Oom.fuse_right _ _ _ _ _ _ q376 q1823 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1903 := Oom.fuse_cancel _ _ _ _ _ _ q1902 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1904 := Oom.fuse_both _ _ _ _ _ _ q1903 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                                                have q1906 := Oom.fuse_right _ _ _ _ _ _ q381 q1823 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1907 := Oom.fuse_cancel _ _ _ _ _ _ q1906 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1908 := Oom.fuse_both _ _ _ _ _ _ q1907 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
                                                have q1910 := Oom.fuse_right _ _ _ _ _ _ q386 q1823 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1911 := Oom.fuse_cancel _ _ _ _ _ _ q1910 q1309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1912 := Oom.fuse_both _ _ _ _ _ _ q1911 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                have q1916 := fun (q1872 : Oom.Miss false q1873 → False) (q1874 : Oom.Miss false q347 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1312) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) q1309 q290)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1309 q289)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1309 q292)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1309 q294)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1309 q296)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1309 q298)) → False) (q1875 : Oom.Miss false q347) (q1876 : Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1823 Oom.dotZ))) (q1877 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q1823 q290))) (q1878 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1823 q289))) (q1879 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1823 q292))) (q1880 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1823 q294))) (q1881 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q1823 q296))) (q1882 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1823 q298))) => have q1884 := (fun (q1883 : Oom.Miss false q1873) => q1872 q1883 :); have q1915 := (fun
                                                  (q1885 : Oom.Holds false q1873) => have q1889 := (Oom.fuse_pos _ _ _ _ _ _ q1888 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1876 q1885 :);
                                                  have q1893 := (Oom.fuse_pos _ _ _ _ _ _ q1892 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1877 q1885 :); have q1897 := (Oom.fuse_pos _ _ _ _ _ _ q1896
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1878 q1885 :); have q1901 := (Oom.fuse_pos _ _ _ _ _ _ q1900 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q1879 q1885 :); have q1905 := (Oom.fuse_pos _ _ _ _ _ _ q1904 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1880 q1885 :);
                                                  have q1909 := (Oom.fuse_pos _ _ _ _ _ _ q1908 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1881 q1885 :); have q1913 := (Oom.fuse_pos _ _ _ _ _ _ q1912
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1882 q1885 :); (q1874 q1875 q1889 q1893 q1897 q1901 q1905 q1909 q1913 :) :); (Oom.pivot _ _ q1884 q1915 :)
                                                have q1922 := fun (q1 : Nat.lt q3 q24) => have q128 := (Oom.combine _ _ _ q126 (And.left q127) (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q129 := (Oom.combine _ _ _ q81 (And.left
                                                  (And.right q82)) (Oom.combine _ _ _ q98 q111 q128) :); have q1081 := (fun (q1079 : Oom.Miss true q1065) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                                                  (@Oom.Order.step _ _ q403 q113 _ q406 rfl) q1079) :); have q1083 := (Oom.combine _ _ _ q1063 q111 (Oom.combine _ _ _ q1078 q1081 q1082) :); have q1088 := (Oom.combine _ _ _ q1029 q1031
                                                  (Oom.combine _ _ _ q1050 q1083 q1087) :); have q1090 := (Oom.combine _ _ _ q993 q995 (Oom.combine _ _ _ q1013 q1088 q1089) :); have q1093 := (Oom.combine _ _ _ q956
                                                  (Oom.combine _ _ _ q976 q1090 q1091) q1092 :); have q1096 := (Oom.combine _ _ _ q913 (Oom.combine _ _ _ q934 q1093 q1094) q1095 :); have q1099 := (Oom.combine _ _ _ q868
                                                  (Oom.combine _ _ _ q890 q1096 q1097) q1098 :); have q1104 := (Oom.combine _ _ _ q822 (Oom.combine _ _ _ q842 q844 q1099) q1103 :); have q1106 := (Oom.combine _ _ _ q751 q775
                                                  (Oom.combine _ _ _ q799 q1104 (And.left q1105)) :); have q1107 := (Oom.combine _ _ _ q639 q666 (Oom.combine _ _ _ q687 q727 q1106) :); have q1112 := (Oom.combine _ _ _ q589
                                                  (Oom.combine _ _ _ q615 q1107 q1111) (And.left (@Oom.Laws.L_add_up _ _ q6 rfl)) :); have q1113 := (Oom.combine _ _ _ q558 (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.C.two _))) q1112 :);
                                                  have q1114 := (Oom.combine _ _ _ q498 q68 (Oom.combine _ _ _ q532 q533 q1113) :); have q1115 := (Oom.combine _ _ _ q392 q401 (Oom.combine _ _ _ q450 q455 q1114) :);
                                                  have q1116 := (Oom.combine _ _ _ q275 q284 (Oom.combine _ _ _ q341 q342 q1115) :); have q1453 := (Oom.combine _ _ _ q1451 q1452 (Oom.combine _ _ _ q450 q455 q1114) :);
                                                  have q1454 := (Oom.combine _ _ _ q1354 (And.left q1355) (Oom.combine _ _ _ q1402 q1406 q1453) :); have q1455 := (Oom.combine _ _ _ q1256 (And.right q1257)
                                                  (Oom.combine _ _ _ q1303 q1307 q1454) :); have q1456 := (Oom.combine _ _ _ q1159 q284 (Oom.combine _ _ _ q1204 q342 q1455) :); have q1628 := (Oom.combine _ _ _ q1627 (And.left q1257)
                                                  (Oom.combine _ _ _ q1303 q1307 q1454) :); have q1629 := (Oom.combine _ _ _ q1536 q284 (Oom.combine _ _ _ q1581 q342 q1628) :); have q1630 := (Oom.combine _ _ _ q200
                                                  (Oom.combine _ _ _ q241 q1116 q1456) (Oom.combine _ _ _ q1495 q1629 q1456) :); have q1631 := (Oom.combine _ _ _ q160 q1630 (Oom.Laws.L_leRow _ _ (Oom.C.self n)) :);
                                                  have q1633 := (Oom.combine _ _ _ q52 (Oom.combine _ _ _ q67 q68 q129) (Oom.combine _ _ _ q142 q1631 q1632) :); have q1917 := (Oom.combine _ _ _ q1916 (And.right q1355)
                                                  (Oom.combine _ _ _ q1402 q1406 q1453) :); have q1918 := (Oom.combine _ _ _ q1821 q342 (Oom.combine _ _ _ q1868 q1871 q1917) :); have q1919 := (Oom.combine _ _ _ q1737
                                                  (Oom.combine _ _ _ q1777 q284 q1918) q1456 :); have q1920 := (Oom.combine _ _ _ q1701 q1919 (Oom.combine _ _ _ q1495 q1629 q1456) :); have q1921 := (Oom.combine _ _ _ q1642
                                                  (Oom.combine _ _ _ q1668 q1630 q1920) q1632 :); (Oom.combine _ _ _ q39 q1633 q1921 :)
                                                exact Nat.le_of_not_gt q1922)
  · intro x
    dsimp only
    ext
    constructor
    · intro h i j lt
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        let k : Fin n := ⟨j.val - 1, by omega⟩
        have kj : k < j := by simp [k, Fin.lt_def]; omega
        have ik : i ≤ k := by simp [k, Fin.le_def]; omega
        have b := (h j).resolve_left kj.not_ge
        rcases ik.lt_or_eq with e | e
        · exact ordered_trans (ih k kj e) b
        · exact e.symm ▸ b
    · exact fun h _ => or_iff_not_imp_left.mpr (fun e => h _ _ (not_le.mp e))

set_option maxHeartbeats 4000000 in
lemma test_gates [Ready ι] [Ready α] :
    Gates (fun p : Log ι α n × Call n w => test hw p.1 p.2)
      (2 ^ (shield 50) * (1 + n) * (1 + w)) := by
  unfold test
  (suffices q0 : (tally fun (i : Fin n) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 24) * (OfNat.ofNat (nat_lit 1) + w) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width ((ι × α) × Fin n)) + ((OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + tally fun (i : Fin n) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 2) * width (Fin n → Bits w) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 24) * n * (OfNat.ofNat (nat_lit 1) + width ((ι × α) × Fin n))) + OfNat.ofNat
     (nat_lit 1)) ≤ OfNat.ofNat (nat_lit 2) ^ shield (OfNat.ofNat (nat_lit 50)) * (OfNat.ofNat (nat_lit 1) + n) * (OfNat.ofNat (nat_lit 1) + w) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5 qi6
      have q2 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Log ι α n × Call n w) instBusProd)
      have q4 := @instFinitePinProd _ _ _ _ (@instFinitePinProd _ _ _ _ qi3 qi4) (@instFinitePinFin n)
      have q5 := @instReadyProdOfFinitePin _ _ _ _ qi3 qi4 qi5 qi6
      have q6 := @instReadyProdOfFinitePin _ _ _ _ (@instFinitePinProd _ _ _ _ qi3 qi4) (@instFinitePinFin n) q5 (@instReadyFin n)
      have q7 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Log ι α n × Call n w) instBusProd)
      have q10 := fun (q1 : Fin n) => have q3 := (Cost.eval (Cost.map q2 (@Call.bus_proj_tgt n w)) q1 :); have q8 := (@Cost.const (Log ι α n × Call n w) (Fin n) instBusFin (Deck.own (Log ι α n × Call n w)) q1 :); have q9 := (Cost.pair
        (Cost.map q3 (@Gates.dec_bound _ _ _ q4 hw q6)) (Cost.pair (Cost.eval q7 q1) q8) :); (Cost.map q9 (@Gates.getD _ _ q4) :)
      have q11 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin n) (Fin.fintype n)) _ _ _ _ q10
      have q13 := @Cost.weaken _ _ _ (Fin n → (ι × α) × Fin n) _ instBusForall _ (fun s => s) (@Cost.own (Log ι α n × Call n w) instBusProd) (fun s i => Option.getD (dec hw (s.2.tgt i)) (s.1 i, i))
      have q16 := fun (q12 : Fin n) => have q14 := (@Cost.const (Log ι α n × Call n w) (Fin n) instBusFin (Deck.add (Deck.own (Log ι α n × Call n w)) fun s i => Option.getD (dec hw (s.2.tgt i)) (s.1 i, i)) q12 :);
        (Cost.map (Cost.pair (Cost.eval (Cost.fst q13) q12) q14) (@Gates.enc_zero _ _ _ q4 hw) :)
      have q17 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin n) (Fin.fintype n)) _ _ _ _ q16
      have q18 := Cost.map (@Cost.snd _ _ _ _ _ _ _ _ q13) (@Call.bus_proj_src n w)
      have q21 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin w) (Fin.fintype w)) (fun (q20 : Fin w) => instFinitePinBool)
      have q22 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin n) (Fin.fintype n)) (fun (q19 : Fin n) => q21)
      have q23 := Cost.map (Cost.pair q18 q17) (@Gates.eq_pin _ _ q22)
      have q24 := Cost.pair q23 (@Cost.map _ _ _ _ Prop _ _ _ _ _ (@Cost.last _ _ _ _ _) (@increasing_gates α ι n _ _ qi3 qi4))
      exact Cost.le (Cost.bind q11 (Cost.map q24 Gates.andProp)) q0)); 
        (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 qi2 qi3 qi4 _ _
         let q2 := 2 ^ shield 50 * (1 + n)
         let q3 := 1 + w
         let q4 := q2 * q3
         have q5 := @Finite.of_fintype (Fin n) (Fin.fintype n)
         let q6 := 2 ^ 24 * q3
         let q7 := 0 + 0 + q6
         let q8 := q7 + (0 + 0)
         let q9 := width ((ι × α) × Fin n)
         let q10 := 4 * q9
         let q11 := q8 + q10
         let q12 := tally fun (i : Fin n) => q11
         let q13 := tally fun (i : Fin n) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
         let q14 := 0 + 0 + q13
         let q15 := width (Fin n → Fin w → Bool)
         let q16 := q14 + 2 * q15
         let q17 := 2 ^ 24 * n
         let q18 := 1 + q9
         let q19 := q17 * q18
         let q20 := 0 + q19
         let q21 := q16 + q20
         let q22 := q21 + 1
         let q23 := q12 + q22
         let q25 := Oom.L (width ι)
         let q26 := Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot (Int.ofNat 1) q25 Oom.dotZ)
         have q30 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 23)
         have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.negSucc 0) (Int.negSucc 21) (Int.negSucc 0) rfl
         have q36 := fun (q24 : Oom.Miss true q26 → False) (q27 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q25 Oom.dotZ)) → False) => have q34 := (fun (q29 : Oom.Holds true q26) =>
           have q33 := (Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q29 :); (q27 q33 :) :); (Oom.pivot _ _ (fun (q28 : Oom.Miss true q26) => q24 q28) q34 :)
         let q38 := Oom.L (width α)
         let q39 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 Oom.dotZ)
         have q44 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
         have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q50 := fun (q37 : Oom.Miss true q26 → Oom.Miss false q39 → False) (q40 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 Oom.dotZ)) → False) (q41 : Oom.Miss true q26) => have q48 := (fun
           (q43 : Oom.Holds false q39) => have q47 := (Oom.fuse_pos _ _ _ _ _ _ q46 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q43 :); (q40 q47 :) :); (Oom.pivot _ _ (fun (q42 : Oom.Miss false q39) => q37 q41 q42) q48 :)
         let q52 := Oom.L (width ι + width α)
         let q53 := Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot (Int.ofNat 1) q52 Oom.dotZ)
         have q59 := Oom.fuse_left _ _ _ _ _ _ q44 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 q52 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.negSucc 21) (Int.negSucc 21) rfl
         have q65 := fun (q51 : Oom.Miss true q53 → False) (q54 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q52 (Oom.dot (Int.ofNat 1) q25 Oom.dotZ))) → Oom.Miss false q39 → False) (q55 : Oom.Miss true q26)
           (q56 : Oom.Miss false q39) => have q63 := (fun (q58 : Oom.Holds true q53) => have q62 := (Oom.fuse_pos _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q55 q58 :); (q54 q62 q56 :) :);
           (Oom.pivot _ _ (fun (q57 : Oom.Miss true q53) => q51 q57) q63 :)
         let q67 := Oom.L (width (ι × α))
         let q68 := Oom.dot (Int.ofNat 1) q67 Oom.dotZ
         let q69 := Oom.dot (Int.negSucc 21) Oom.dotU q68
         have q74 := Oom.fuse_left _ _ _ _ _ _ q44 q52 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q67 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.negSucc 21) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
         have q80 := fun (q66 : Oom.Miss true q69 → False) (q70 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q67 (Oom.dot (Int.ofNat 1) q52 Oom.dotZ))) → False) (q71 : Oom.Miss true q53) => have q78 := (fun
           (q73 : Oom.Holds true q69) => have q77 := (Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q71 q73 :); (q70 q77 :) :);
           (Oom.pivot _ _ (fun (q72 : Oom.Miss true q69) => q66 q72) q78 :)
         let q82 := Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ
         let q83 := Oom.dot (Int.negSucc 0) Oom.dotU q82
         let q85 := Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ
         let q86 := Oom.dot (Int.negSucc 23) Oom.dotU q85
         let q87 := Oom.dot (Int.negSucc 67) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) q68)
         have q91 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 25)
         have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.negSucc 23) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q96 := Oom.fuse_left _ _ _ _ _ _ q44 q67 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.negSucc 67) (Int.negSucc 0) (Int.negSucc 68) rfl
         have q102 := fun (q81 : Oom.Miss false q83 → Oom.Miss true q69 → False) (q84 : Oom.Miss true q69 → Oom.Miss true q86 → Oom.Miss true q87 → False) (q88 : Oom.Miss true q69) => have q95 := (Oom.weaken true true (Int.negSucc 68)
           (Int.negSucc 21) q68 rfl q88 :); have q100 := (fun (q90 : Oom.Holds false q83) => have q94 := (Oom.fuse_pos _ _ _ _ _ _ q93 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q90 :);
           have q99 := (Oom.fuse_pos _ _ _ _ _ _ q98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q95 q90 :); (q84 q88 q94 q99 :) :); (Oom.pivot _ _ (fun (q89 : Oom.Miss false q83) => q81 q89 q88) q100 :)
         let q104 := Oom.L (Nat.clog 2 n)
         let q105 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q104 Oom.dotZ)
         have q113 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q104 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.negSucc 46) (Int.ofNat 0) (Int.negSucc 46) rfl
         have q119 := fun (q103 : Oom.Miss false q83 → Oom.Miss true q69 → Oom.Miss false q105 → False) (q106 : Oom.Miss false q83 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q104 Oom.dotZ)) → Oom.Miss true
           (Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.negSucc 0) q104 q82)) → False) (q107 : Oom.Miss false q83) (q108 : Oom.Miss true q69) => have q110 := (fun (q109 : Oom.Miss false q105) => q103 q107 q108 q109 :);
           have q112 := (Oom.weaken true false (Int.negSucc 46) (Int.negSucc 0) q82 rfl q107 :); have q118 := (fun (q111 : Oom.Holds false q105) => have q116 := (Oom.fuse_pos _ _ _ _ _ _ q115 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) true _ q112 q111 :); (q106 q107 (@Oom.fuse_pos _ _ _ _ q105 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q44 q104 _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q111) q116 :) :); (Oom.pivot _ _ q110 q118 :)
         let q121 := Oom.L (width (Fin n))
         let q122 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q121 Oom.dotZ)
         have q130 := Oom.fuse_left _ _ _ _ _ _ q44 q104 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q121 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q135 := fun (q120 : Oom.Miss false q83 → Oom.Miss true q69 → Oom.Miss false q122 → False) (q123 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q121 (Oom.dot (Int.ofNat 1) q104 Oom.dotZ))) → False)
           (q124 : Oom.Miss false q83) (q125 : Oom.Miss true q69) (q126 : Oom.Miss false q105) => have q128 := (fun (q127 : Oom.Miss false q122) => q120 q124 q125 q127 :); have q134 := (fun (q129 : Oom.Holds false q122) =>
           have q133 := (Oom.fuse_pos _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q126 q129 :); (q123 q133 :) :); (Oom.pivot _ _ q128 q134 :)
         let q137 := Oom.L (width (ι × α) + width (Fin n))
         let q138 := Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot (Int.ofNat 1) q137 Oom.dotZ)
         let q140 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q137 q68)
         have q147 := Oom.fuse_cancel _ _ _ _ _ _ q96 q137 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.negSucc 21) (Int.negSucc 21) rfl
         have q151 := fun (q136 : Oom.Miss false q83 → Oom.Miss true q138 → False) (q139 : Oom.Miss false q140 → Oom.Miss false q122 → False) (q141 : Oom.Miss false q83) (q142 : Oom.Miss true q69) (q143 : Oom.Miss false q122) =>
           have q145 := (fun (q144 : Oom.Miss true q138) => q136 q141 q144 :); have q150 := (fun (q146 : Oom.Holds true q138) => have q149 := (Oom.fuse_pos _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) false _ q142 q146 :); (q139 q149 q143 :) :); (Oom.pivot _ _ q145 q150 :)
         let q153 := Oom.dot (Int.ofNat 1) (Oom.L w) Oom.dotZ
         let q154 := Oom.dot (Int.negSucc 45) Oom.dotU q153
         let q156 := Oom.dot (Int.negSucc 0) (Oom.L w) Oom.dotZ
         let q157 := Oom.dot (Int.negSucc 0) Oom.dotU q156
         let q158 := Oom.dot (Int.negSucc 0) (Oom.L w) q82
         let q159 := Oom.dot (Int.negSucc 46) Oom.dotU q158
         have q165 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 47)
         have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.negSucc 0) (Int.negSucc 45) (Int.negSucc 0) rfl
         have q169 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.negSucc 46) (Int.negSucc 45) (Int.negSucc 92) rfl
         have q174 := fun (q152 : Oom.Miss false q83 → Oom.Miss true q154 → Oom.Miss true q138 → False) (q155 : Oom.Miss false q83 → Oom.Miss false q157 → Oom.Miss true q159 → False) (q160 : Oom.Miss false q83)
           (q161 : Oom.Miss true q138) => have q163 := (fun (q162 : Oom.Miss true q154) => q152 q160 q162 q161 :); have q171 := (Oom.weaken true false (Int.negSucc 92) (Int.negSucc 0) q82 rfl q160 :); have q173 := (fun
           (q164 : Oom.Holds true q154) => have q168 := (Oom.fuse_pos _ _ _ _ _ _ q167 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q164 :); have q172 := (Oom.fuse_pos _ _ _ _ _ _ q170 rfl rfl rfl true _ q171 q164 :);
           (q155 q160 q168 q172 :) :); (Oom.pivot _ _ q163 q173 :)
         let q176 := Oom.L q9
         let q177 := Oom.dot (Int.ofNat 1) q176 Oom.dotZ
         let q178 := Oom.dot (Int.negSucc 21) Oom.dotU q177
         have q186 := Oom.fuse_left _ _ _ _ _ _ q44 q137 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 q176 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.negSucc 21) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
         have q191 := fun (q175 : Oom.Miss false q83 → Oom.Miss true q178 → Oom.Miss true q154 → False) (q179 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q176 (Oom.dot (Int.ofNat 1) q137 Oom.dotZ))) → False)
           (q180 : Oom.Miss false q83) (q181 : Oom.Miss true q154) (q182 : Oom.Miss true q138) => have q184 := (fun (q183 : Oom.Miss true q178) => q175 q180 q183 q181 :); have q190 := (fun (q185 : Oom.Holds true q178) =>
           have q189 := (Oom.fuse_pos _ _ _ _ _ _ q188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q182 q185 :); (q179 q189 :) :); (Oom.pivot _ _ q184 q190 :)
         let q194 := Oom.dot (Int.ofNat 1) (Oom.L 1) q82
         have q201 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 22)
         have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q205 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q206 := Oom.fuse_both _ _ _ _ _ _ q205 Oom.dotU (Int.negSucc 47) (Int.ofNat 0) (Int.negSucc 47) rfl
         have q210 := fun (q192 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q193 : Oom.Miss false q83 → Oom.Miss true (Oom.dot (Int.negSucc 47) Oom.dotU q194) → Oom.Miss true
           (Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q178 → Oom.Miss true q154 → False) (q195 : Oom.Miss false q83) (q196 : Oom.Miss true q178) (q197 : Oom.Miss true q154) =>
           have q199 := (fun (q198 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q192 q198 :); have q207 := (Oom.weaken true false (Int.negSucc 47) (Int.negSucc 0) q82 rfl q195 :);
           have q209 := (fun (q200 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q204 := (Oom.fuse_pos _ _ _ _ _ _ q203 rfl rfl rfl true _ (Oom.miss_neg true
           (Int.negSucc 0) rfl) q200 :); have q208 := (Oom.fuse_pos _ _ _ _ _ _ q206 rfl rfl rfl true _ q207 q200 :); (q193 q195 q208 q204 q196 q197 :) :); (Oom.pivot _ _ q199 q209 :)
         have q211 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
         let q213 := Oom.L q3
         let q214 := Oom.dot (Int.ofNat 1) q213 Oom.dotZ
         let q215 := Oom.dot (Int.ofNat 0) Oom.dotU q214
         let q217 := Oom.dot (Int.negSucc 0) q213 Oom.dotZ
         let q218 := Oom.dot (Int.negSucc 0) Oom.dotU q217
         let q219 := Oom.dot (Int.negSucc 0) q213 q194
         let q220 := Oom.dot (Int.negSucc 0) q213 q82
         let q221 := Oom.dot (Int.negSucc 0) q213 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
         let q222 := Oom.dot (Int.negSucc 0) q213 q177
         let q223 := Oom.dot (Int.negSucc 0) q213 q153
         have q231 := Oom.fuse_cancel _ _ _ _ _ _ q44 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q234 := Oom.fuse_left _ _ _ _ _ _ q113 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.negSucc 47) (Int.ofNat 0) (Int.negSucc 47) rfl
         have q238 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) rfl
         have q242 := Oom.fuse_left _ _ _ _ _ _ q44 q176 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) rfl
         have q246 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.negSucc 45) (Int.ofNat 0) (Int.negSucc 45) rfl
         have q250 := Oom.fuse_cancel _ _ _ _ _ _ q113 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.negSucc 46) (Int.ofNat 0) (Int.negSucc 46) rfl
         have q256 := fun (q212 : Oom.Miss false q215 → False) (q216 : Oom.Miss false q83 → Oom.Miss false q218 → Oom.Miss true (Oom.dot (Int.negSucc 47) Oom.dotU q219) → Oom.Miss true (Oom.dot
           (Int.negSucc 46) Oom.dotU q220) → Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU q221) → Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU q222) → Oom.Miss true (Oom.dot (Int.negSucc 45) Oom.dotU q223) → False)
           (q224 : Oom.Miss false q83) (q225 : Oom.Miss true (Oom.dot (Int.negSucc 47) Oom.dotU q194)) (q226 : Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q227 : Oom.Miss true q178)
           (q228 : Oom.Miss true q154) => have q252 := (Oom.weaken true false (Int.negSucc 46) (Int.negSucc 0) q82 rfl q224 :); have q254 := (fun (q230 : Oom.Holds false q215) =>
           have q233 := (Oom.fuse_pos _ _ _ _ _ _ q232 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q230 :); have q237 := (Oom.fuse_pos _ _ _ _ _ _ q236 rfl rfl rfl true _ q225 q230 :);
           have q241 := (Oom.fuse_pos _ _ _ _ _ _ q240 rfl rfl rfl true _ q226 q230 :); have q245 := (Oom.fuse_pos _ _ _ _ _ _ q244 rfl rfl rfl true _ q227 q230 :);
           have q249 := (Oom.fuse_pos _ _ _ _ _ _ q248 rfl rfl rfl true _ q228 q230 :); have q253 := (Oom.fuse_pos _ _ _ _ _ _ q251 rfl rfl rfl true _ q252 q230 :); (q216 q224 q233 q237 q253 q241 q245 q249 :) :);
           (Oom.pivot _ _ (fun (q229 : Oom.Miss false q215) => q212 q229) q254 :)
         have q257 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q3))
         have q258 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
         have q259 := Oom.fuse_left _ _ _ _ _ _ q258 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q262 := Oom.fuse_neg _ _ _ _ _ _ q261 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q44 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
           (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true))))
         have q263 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q213 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q257 q262
         let q266 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q221
         have q277 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 24)
         have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 26) (Int.negSucc 49) (Int.negSucc 0) rfl
         have q281 := Oom.fuse_left _ _ _ _ _ _ q234 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 2) (Int.negSucc 49) (Int.negSucc 47) rfl
         have q285 := Oom.fuse_left _ _ _ _ _ _ q113 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q286 := Oom.fuse_cancel _ _ _ _ _ _ q285 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 3) (Int.negSucc 49) (Int.negSucc 46) rfl
         have q289 := Oom.fuse_left _ _ _ _ _ _ q238 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q290 := Oom.fuse_cancel _ _ _ _ _ _ q289 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.ofNat 28) (Int.negSucc 49) (Int.negSucc 21) rfl
         have q293 := Oom.fuse_left _ _ _ _ _ _ q242 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.ofNat 28) (Int.negSucc 49) (Int.negSucc 21) rfl
         have q297 := Oom.fuse_left _ _ _ _ _ _ q246 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.ofNat 4) (Int.negSucc 49) (Int.negSucc 45) rfl
         have q302 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q303 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.negSucc 0) (Int.negSucc 49) (Int.negSucc 50) rfl
         have q307 := fun (q264 : Oom.Miss false (Oom.dot (Int.negSucc 49) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 50)) Oom.dotZ)) → False) (q265 : Oom.Miss true (Oom.dot (Int.ofNat 26) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
           (2 ^ shield 50)) Oom.dotZ)) → Oom.Miss false q83 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q82)) → Oom.Miss false q218 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU
           (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q219)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q220)) → Oom.Miss true (Oom.dot
           (Int.ofNat 28) Oom.dotU q266) → Oom.Miss true (Oom.dot (Int.ofNat 28) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q222)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
           (2 ^ shield 50)) q223)) → False) (q267 : Oom.Miss false q83) (q268 : Oom.Miss false q218) (q269 : Oom.Miss true (Oom.dot (Int.negSucc 47) Oom.dotU q219)) (q270 : Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU q220))
           (q271 : Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU q221)) (q272 : Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU q222)) (q273 : Oom.Miss true (Oom.dot (Int.negSucc 45) Oom.dotU q223)) => have q275 := (fun
           (q274 : Oom.Miss false (Oom.dot (Int.negSucc 49) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 50)) Oom.dotZ))) => q264 q274 :); have q301 := (Oom.weaken false false (Int.negSucc 50) (Int.negSucc 0) q82 rfl q267 :);
           have q306 := (fun (q276 : Oom.Holds false (Oom.dot (Int.negSucc 49) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 50)) Oom.dotZ))) => have q280 := (Oom.fuse_pos _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q276 :); have q284 := (Oom.fuse_pos _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q269 q276 :);
           have q288 := (Oom.fuse_pos _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q270 q276 :); have q292 := (Oom.fuse_pos _ _ _ _ _ _ q291 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) true _ q271 q276 :); have q296 := (Oom.fuse_pos _ _ _ _ _ _ q295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q272 q276 :); have q300 := (Oom.fuse_pos _ _ _ _ _ _ q299
           (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q273 q276 :); have q304 := (Oom.fuse_pos _ _ _ _ _ _ q303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q301 q276 :);
           (q265 q280 q267 q304 q268 q284 q288 q292 q296 q300 :) :); (Oom.pivot _ _ q275 q306 :)
         have q308 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 50))
         have q309 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 49) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 50)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 50)))
         have q310 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V (shield 50)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 50) (Int.negSucc 49) (Int.ofNat 0) rfl
         have q312 := Oom.fuse_pos _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q309
         have q313 := Oom.fuse_left _ _ _ _ _ _ q258 (Oom.V (shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q314 := Oom.fuse_cancel _ _ _ _ _ _ q313 (Oom.L (2 ^ shield 50)) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.ofNat 0) (Int.negSucc 49) (Int.ofNat 50) (@Eq.refl ℤ (Int.ofNat 50))
         have q316 := Oom.fuse_neg _ _ _ _ _ _ q315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q312
         have q317 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 50)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 50)) Oom.dotZ)))) _ q308 q316
         let q319 := Oom.L (1 + n)
         let q320 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q319 q82)
         let q322 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q319 Oom.dotZ)
         let q323 := Oom.dot (Int.negSucc 0) q319 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) Oom.dotZ)
         let q324 := Oom.dot (Int.ofNat 1) (Oom.L 1) q85
         let q325 := Oom.dot (Int.negSucc 0) q213 q324
         let q326 := Oom.dot (Int.ofNat 1) q176 q85
         let q327 := Oom.dot (Int.negSucc 0) q213 q326
         let q328 := Oom.dot (Int.ofNat 1) (Oom.L w) q85
         let q329 := Oom.dot (Int.negSucc 0) q213 q328
         have q341 := Oom.fuse_right _ _ _ _ _ _ q44 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q342 := Oom.fuse_cancel _ _ _ _ _ _ q341 q319 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q343 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q345 := Oom.fuse_left _ _ _ _ _ _ q341 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q346 := Oom.fuse_cancel _ _ _ _ _ _ q345 q319 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
         have q349 := Oom.fuse_left _ _ _ _ _ _ q341 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q350 := Oom.fuse_left _ _ _ _ _ _ q349 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q351 := Oom.fuse_left _ _ _ _ _ _ q350 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 q319 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
         have q355 := Oom.fuse_left _ _ _ _ _ _ q341 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q356 := Oom.fuse_left _ _ _ _ _ _ q355 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q319 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
         have q360 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q361 := Oom.fuse_left _ _ _ _ _ _ q360 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q362 := Oom.fuse_left _ _ _ _ _ _ q361 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q363 := Oom.fuse_left _ _ _ _ _ _ q362 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q364 := Oom.fuse_cancel _ _ _ _ _ _ q363 q319 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.ofNat 28) (Int.ofNat 0) (Int.ofNat 28) rfl
         have q367 := Oom.fuse_left _ _ _ _ _ _ q360 q176 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q368 := Oom.fuse_left _ _ _ _ _ _ q367 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q369 := Oom.fuse_left _ _ _ _ _ _ q368 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q370 := Oom.fuse_cancel _ _ _ _ _ _ q369 q319 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.ofNat 28) (Int.ofNat 0) (Int.ofNat 28) rfl
         have q373 := Oom.fuse_left _ _ _ _ _ _ q360 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q374 := Oom.fuse_left _ _ _ _ _ _ q373 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q375 := Oom.fuse_left _ _ _ _ _ _ q374 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q376 := Oom.fuse_cancel _ _ _ _ _ _ q375 q319 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
         have q379 := Oom.fuse_left _ _ _ _ _ _ q360 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q319 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 26) (Int.ofNat 0) (Int.ofNat 26) (@Eq.refl ℤ (Int.ofNat 26))
         have q387 := fun (q318 : Oom.Miss false q320 → False) (q321 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) Oom.dotZ)) → Oom.Miss false q322 → Oom.Miss false (Oom.dot
           (Int.negSucc 0) Oom.dotU q323) → Oom.Miss false q218 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q319 q266)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q319 (Oom.dot
           (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q217))) → Oom.Miss true (Oom.dot (Int.ofNat 28) Oom.dotU (Oom.dot (Int.negSucc 0) q319 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q325))) → Oom.Miss true (Oom.dot
           (Int.ofNat 28) Oom.dotU (Oom.dot (Int.negSucc 0) q319 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q327))) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q319 (Oom.dot (Int.negSucc 0) (Oom.L
           (2 ^ shield 50)) q329))) → Oom.Miss true (Oom.dot (Int.ofNat 26) Oom.dotU (Oom.dot (Int.negSucc 0) q319 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q85))) → False) (q330 : Oom.Miss true (Oom.dot (Int.ofNat 26) Oom.dotU
           (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) Oom.dotZ))) (q331 : Oom.Miss false q83) (q332 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q82)))
           (q333 : Oom.Miss false q218) (q334 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q219))) (q335 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
           (2 ^ shield 50)) q220))) (q336 : Oom.Miss true (Oom.dot (Int.ofNat 28) Oom.dotU q266)) (q337 : Oom.Miss true (Oom.dot (Int.ofNat 28) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q222))) (q338 : Oom.Miss true (Oom.dot
           (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q223))) => have q383 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 26) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) Oom.dotZ) rfl q330 :);
           have q385 := (fun (q340 : Oom.Holds false q320) => have q344 := (Oom.fuse_pos _ _ _ _ _ _ q343 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q331 q340 :); have q348 := (Oom.fuse_pos _ _ _ _ _ _ q347
           (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q332 q340 :); have q354 := (Oom.fuse_pos _ _ _ _ _ _ q353 rfl rfl rfl true _ q334 q340 :);
           have q359 := (Oom.fuse_pos _ _ _ _ _ _ q358 rfl rfl rfl true _ q335 q340 :); have q366 := (Oom.fuse_pos _ _ _ _ _ _ q365 rfl rfl rfl true _ q336 q340 :);
           have q372 := (Oom.fuse_pos _ _ _ _ _ _ q371 rfl rfl rfl true _ q337 q340 :); have q378 := (Oom.fuse_pos _ _ _ _ _ _ q377 rfl rfl rfl true _ q338 q340 :); have q382 := (Oom.fuse_pos _ _ _ _ _ _ q381 (@Eq.refl Bool true)
           (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q330 q340 :); (q321 q383 q344 q348 q333 q354 q359 q366 q372 q378 q382 :) :); (Oom.pivot _ _ (fun (q339 : Oom.Miss false q320) => q318 q339) q385 :)
         have q388 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + n)))
         let q390 := Oom.L q2
         let q391 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q390 q323)
         let q393 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q390 Oom.dotZ)
         let q394 := Oom.dot (Int.negSucc 0) q390 q217
         have q408 := Oom.fuse_right _ _ _ _ _ _ q44 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q409 := Oom.fuse_right _ _ _ _ _ _ q408 q319 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q410 := Oom.fuse_cancel _ _ _ _ _ _ q409 q390 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q413 := Oom.fuse_right _ _ _ _ _ _ q289 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q414 := Oom.fuse_right _ _ _ _ _ _ q413 q319 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 q390 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
         have q418 := Oom.fuse_left _ _ _ _ _ _ q44 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q419 := Oom.fuse_right _ _ _ _ _ _ q418 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q420 := Oom.fuse_right _ _ _ _ _ _ q419 q319 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q421 := Oom.fuse_cancel _ _ _ _ _ _ q420 q390 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q422 := Oom.fuse_both _ _ _ _ _ _ q421 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
         have q424 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q425 := Oom.fuse_left _ _ _ _ _ _ q424 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q426 := Oom.fuse_left _ _ _ _ _ _ q425 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q427 := Oom.fuse_right _ _ _ _ _ _ q426 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q428 := Oom.fuse_right _ _ _ _ _ _ q427 q319 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q429 := Oom.fuse_cancel _ _ _ _ _ _ q428 q390 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.ofNat 28) (Int.ofNat 0) (Int.ofNat 28) rfl
         have q432 := Oom.fuse_left _ _ _ _ _ _ q424 q176 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q433 := Oom.fuse_left _ _ _ _ _ _ q432 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q434 := Oom.fuse_right _ _ _ _ _ _ q433 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q435 := Oom.fuse_right _ _ _ _ _ _ q434 q319 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q436 := Oom.fuse_cancel _ _ _ _ _ _ q435 q390 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.ofNat 28) (Int.ofNat 0) (Int.ofNat 28) rfl
         have q439 := Oom.fuse_left _ _ _ _ _ _ q424 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q440 := Oom.fuse_left _ _ _ _ _ _ q439 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q441 := Oom.fuse_right _ _ _ _ _ _ q440 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q442 := Oom.fuse_right _ _ _ _ _ _ q441 q319 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q443 := Oom.fuse_cancel _ _ _ _ _ _ q442 q390 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
         have q446 := Oom.fuse_right _ _ _ _ _ _ q424 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q447 := Oom.fuse_right _ _ _ _ _ _ q446 q319 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q448 := Oom.fuse_cancel _ _ _ _ _ _ q447 q390 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.ofNat 26) (Int.ofNat 0) (Int.ofNat 26) (@Eq.refl ℤ (Int.ofNat 26))
         have q452 := fun (q389 : Oom.Miss false q391 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) Oom.dotZ)) → Oom.Miss false q322 → False)
           (q392 : Oom.Miss false q393 → Oom.Miss false q218 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q390 q221)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q394) → Oom.Miss true (Oom.dot
           (Int.ofNat 28) Oom.dotU (Oom.dot (Int.negSucc 0) q390 q325)) → Oom.Miss true (Oom.dot (Int.ofNat 28) Oom.dotU (Oom.dot (Int.negSucc 0) q390 q327)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
           (Int.negSucc 0) q390 q329)) → Oom.Miss true (Oom.dot (Int.ofNat 26) Oom.dotU (Oom.dot (Int.negSucc 0) q390 q85)) → False) (q395 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
           (2 ^ shield 50)) Oom.dotZ))) (q396 : Oom.Miss false q322) (q397 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q323)) (q398 : Oom.Miss false q218) (q399 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
           (Int.negSucc 0) q319 q266))) (q400 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q319 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q217)))) (q401 : Oom.Miss true (Oom.dot (Int.ofNat 28) Oom.dotU
           (Oom.dot (Int.negSucc 0) q319 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q325)))) (q402 : Oom.Miss true (Oom.dot (Int.ofNat 28) Oom.dotU (Oom.dot (Int.negSucc 0) q319 (Oom.dot (Int.negSucc 0) (Oom.L
           (2 ^ shield 50)) q327)))) (q403 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q319 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q329)))) (q404 : Oom.Miss true (Oom.dot (Int.ofNat 26) Oom.dotU
           (Oom.dot (Int.negSucc 0) q319 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) q85)))) => have q406 := (fun (q405 : Oom.Miss false q391) => q389 q405 q395 q396 :); have q451 := (fun (q407 : Oom.Holds false q391) =>
           have q412 := (Oom.fuse_pos _ _ _ _ _ _ q411 rfl rfl rfl false _ q397 q407 :); have q417 := (Oom.fuse_pos _ _ _ _ _ _ q416 rfl rfl rfl true _ q399 q407 :);
           have q423 := (Oom.fuse_pos _ _ _ _ _ _ q422 rfl rfl rfl true _ q400 q407 :); have q431 := (Oom.fuse_pos _ _ _ _ _ _ q430 rfl rfl rfl true _ q401 q407 :);
           have q438 := (Oom.fuse_pos _ _ _ _ _ _ q437 rfl rfl rfl true _ q402 q407 :); have q445 := (Oom.fuse_pos _ _ _ _ _ _ q444 rfl rfl rfl true _ q403 q407 :);
           have q450 := (Oom.fuse_pos _ _ _ _ _ _ q449 rfl rfl rfl true _ q404 q407 :); (q392 q412 q398 q417 q423 q431 q438 q445 q450 :) :); (Oom.pivot _ _ q406 q451 :)
         have q457 := fun (q453 : Oom.Miss false q391) (q454 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 50)) Oom.dotZ))) (q455 : Oom.Miss false q322) => Oom.Laws.L_mulRow_lo _ _ _ rfl
           (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q390 _ q323 _ (@Oom.Order.step _ _ _ q319 _ _ rfl) rfl) q453) q454 q455
         let q459 := Oom.L q4
         let q460 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q459 q394)
         let q462 := Oom.dot (Int.negSucc 0) q459 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
         let q463 := Oom.dot (Int.ofNat 2) Oom.dotU q462
         let q464 := Oom.dot (Int.negSucc 0) q459 Oom.dotZ
         let q465 := Oom.dot (Int.ofNat 3) Oom.dotU q464
         let q466 := Oom.dot (Int.ofNat 28) Oom.dotU (Oom.dot (Int.negSucc 0) q459 q324)
         let q467 := Oom.dot (Int.negSucc 0) q459 q326
         let q468 := Oom.dot (Int.ofNat 28) Oom.dotU q467
         have q480 := Oom.fuse_right _ _ _ _ _ _ q238 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q481 := Oom.fuse_right _ _ _ _ _ _ q480 q390 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q482 := Oom.fuse_cancel _ _ _ _ _ _ q481 q459 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q483 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
         have q485 := Oom.fuse_right _ _ _ _ _ _ q44 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q486 := Oom.fuse_right _ _ _ _ _ _ q485 q390 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q487 := Oom.fuse_cancel _ _ _ _ _ _ q486 q459 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
         have q490 := Oom.fuse_right _ _ _ _ _ _ q425 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q491 := Oom.fuse_right _ _ _ _ _ _ q490 q390 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q492 := Oom.fuse_cancel _ _ _ _ _ _ q491 q459 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.ofNat 28) (Int.ofNat 0) (Int.ofNat 28) (@Eq.refl ℤ (Int.ofNat 28))
         have q495 := Oom.fuse_right _ _ _ _ _ _ q432 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q496 := Oom.fuse_right _ _ _ _ _ _ q495 q390 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 q459 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.ofNat 28) (Int.ofNat 0) (Int.ofNat 28) (@Eq.refl ℤ (Int.ofNat 28))
         have q500 := Oom.fuse_right _ _ _ _ _ _ q439 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q501 := Oom.fuse_right _ _ _ _ _ _ q500 q390 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q502 := Oom.fuse_cancel _ _ _ _ _ _ q501 q459 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q503 := Oom.fuse_both _ _ _ _ _ _ q502 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
         have q505 := Oom.fuse_cancel _ _ _ _ _ _ q424 q213 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q506 := Oom.fuse_right _ _ _ _ _ _ q505 q390 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q507 := Oom.fuse_cancel _ _ _ _ _ _ q506 q459 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.ofNat 26) (Int.ofNat 0) (Int.ofNat 26) (@Eq.refl ℤ (Int.ofNat 26))
         have q511 := fun (q458 : Oom.Miss false q460 → Oom.Miss false q393 → Oom.Miss false q218 → False) (q461 : Oom.Miss true q463 → Oom.Miss true q465 → Oom.Miss true q466 → Oom.Miss true q468 → Oom.Miss true (Oom.dot
           (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q459 q328)) → Oom.Miss true (Oom.dot (Int.ofNat 26) Oom.dotU (Oom.dot (Int.negSucc 0) q459 (Oom.dot (Int.ofNat 1) q213 q85))) → False) (q469 : Oom.Miss false q393)
           (q470 : Oom.Miss false q218) (q471 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q390 q221))) (q472 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q394)) (q473 : Oom.Miss true (Oom.dot
           (Int.ofNat 28) Oom.dotU (Oom.dot (Int.negSucc 0) q390 q325))) (q474 : Oom.Miss true (Oom.dot (Int.ofNat 28) Oom.dotU (Oom.dot (Int.negSucc 0) q390 q327))) (q475 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
           (Int.negSucc 0) q390 q329))) (q476 : Oom.Miss true (Oom.dot (Int.ofNat 26) Oom.dotU (Oom.dot (Int.negSucc 0) q390 q85))) => have q478 := (fun (q477 : Oom.Miss false q460) => q458 q477 q469 q470 :); have q510 := (fun
           (q479 : Oom.Holds false q460) => have q484 := (Oom.fuse_pos _ _ _ _ _ _ q483 rfl rfl rfl true _ q471 q479 :); have q489 := (Oom.fuse_pos _ _ _ _ _ _ q488 rfl rfl rfl true _ q472 q479 :);
           have q494 := (Oom.fuse_pos _ _ _ _ _ _ q493 rfl rfl rfl true _ q473 q479 :); have q499 := (Oom.fuse_pos _ _ _ _ _ _ q498 rfl rfl rfl true _ q474 q479 :);
           have q504 := (Oom.fuse_pos _ _ _ _ _ _ q503 rfl rfl rfl true _ q475 q479 :); have q509 := (Oom.fuse_pos _ _ _ _ _ _ q508 rfl rfl rfl true _ q476 q479 :); (q461 q484 q489 q494 q499 q504 q509 :) :); (Oom.pivot _ _ q478 q510 :)
         let q513 := Oom.L (Nat.card (Fin n))
         let q514 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q513 q85)
         let q516 := Oom.dot (Int.ofNat 1) q513 (Oom.dot (Int.negSucc 0) q459 q153)
         let q517 := Oom.dot (Int.ofNat 4) Oom.dotU q516
         let q518 := Oom.dot (Int.negSucc 0) q459 q177
         let q519 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q513 q518)
         have q528 := Oom.fuse_right _ _ _ _ _ _ q44 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q529 := Oom.fuse_left _ _ _ _ _ _ q528 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q530 := Oom.fuse_left _ _ _ _ _ _ q529 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q531 := Oom.fuse_cancel _ _ _ _ _ _ q530 q513 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q532 := Oom.fuse_both _ _ _ _ _ _ q531 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
         have q534 := Oom.fuse_left _ _ _ _ _ _ q528 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q535 := Oom.fuse_left _ _ _ _ _ _ q534 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q536 := Oom.fuse_cancel _ _ _ _ _ _ q535 q513 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q537 := Oom.fuse_both _ _ _ _ _ _ q536 Oom.dotU (Int.ofNat 26) (Int.ofNat 0) (Int.ofNat 26) (@Eq.refl ℤ (Int.ofNat 26))
         have q539 := Oom.fuse_left _ _ _ _ _ _ q528 q176 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q540 := Oom.fuse_left _ _ _ _ _ _ q539 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q541 := Oom.fuse_cancel _ _ _ _ _ _ q540 q513 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q542 := Oom.fuse_both _ _ _ _ _ _ q541 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
         have q547 := fun (q512 : Oom.Miss false q514 → False) (q515 : Oom.Miss true q463 → Oom.Miss true q465 → Oom.Miss true q466 → Oom.Miss true q468 → Oom.Miss true q517 → Oom.Miss true (Oom.dot (Int.ofNat 26) Oom.dotU (Oom.dot
           (Int.ofNat 1) q513 (Oom.dot (Int.negSucc 0) q459 q214))) → Oom.Miss true q519 → False) (q520 : Oom.Miss true q463) (q521 : Oom.Miss true q465) (q522 : Oom.Miss true q466) (q523 : Oom.Miss true q468) (q524 : Oom.Miss true (Oom.dot
           (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q459 q328))) (q525 : Oom.Miss true (Oom.dot (Int.ofNat 26) Oom.dotU (Oom.dot (Int.negSucc 0) q459 (Oom.dot (Int.ofNat 1) q213 q85)))) => have q543 := (Oom.weaken true true
           (Int.ofNat 4) (Int.ofNat 28) q467 rfl q523 :); have q545 := (fun (q527 : Oom.Holds false q514) => have q533 := (Oom.fuse_pos _ _ _ _ _ _ q532 rfl rfl rfl true _ q524 q527 :);
           have q538 := (Oom.fuse_pos _ _ _ _ _ _ q537 rfl rfl rfl true _ q525 q527 :); have q544 := (Oom.fuse_pos _ _ _ _ _ _ q542 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q543 q527 :);
           (q515 q520 q521 q522 q523 q533 q538 q544 :) :); (Oom.pivot _ _ (fun (q526 : Oom.Miss false q514) => q512 q526) q545 :)
         have q548 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin n))
         let q550 := Oom.L q8
         let q551 := Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.negSucc 0) q550 q214)
         let q553 := Oom.dot (Int.ofNat 1) q513 q464
         let q554 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q550 q553)
         have q564 := Oom.fuse_right _ _ _ _ _ _ q44 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q565 := Oom.fuse_left _ _ _ _ _ _ q564 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q566 := Oom.fuse_left _ _ _ _ _ _ q565 q513 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q567 := Oom.fuse_cancel _ _ _ _ _ _ q566 q550 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q568 := Oom.fuse_both _ _ _ _ _ _ q567 Oom.dotU (Int.ofNat 2) (Int.ofNat 24) (Int.ofNat 26) rfl
         have q572 := fun (q549 : Oom.Miss false q551 → False) (q552 : Oom.Miss true q463 → Oom.Miss true q465 → Oom.Miss true q466 → Oom.Miss true q468 → Oom.Miss true q517 → Oom.Miss true q554 → Oom.Miss true q519 → False)
           (q555 : Oom.Miss true q463) (q556 : Oom.Miss true q465) (q557 : Oom.Miss true q466) (q558 : Oom.Miss true q468) (q559 : Oom.Miss true q517) (q560 : Oom.Miss true (Oom.dot (Int.ofNat 26) Oom.dotU (Oom.dot (Int.ofNat 1) q513
           (Oom.dot (Int.negSucc 0) q459 q214)))) (q561 : Oom.Miss true q519) => have q570 := (fun (q563 : Oom.Holds false q551) => have q569 := (Oom.fuse_pos _ _ _ _ _ _ q568 rfl rfl rfl true _ q560 q563 :);
           (q552 q555 q556 q557 q558 q559 q569 q561 :) :); (Oom.pivot _ _ (fun (q562 : Oom.Miss false q551) => q549 q562) q570 :)
         have q573 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
         have q574 := Oom.fuse_right _ _ _ _ _ _ q258 q213 (Int.ofNat 1) (Int.negSucc 0) rfl
         let q575 := Oom.L q7
         have q576 := Oom.fuse_left _ _ _ _ _ _ q574 q575 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q577 := Oom.fuse_cancel _ _ _ _ _ _ q576 q550 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q578 := Oom.fuse_both _ _ _ _ _ _ q577 Oom.dotU (Int.ofNat 0) (Int.ofNat 24) (Int.negSucc 23) (@Eq.refl ℤ (Int.negSucc 23))
         have q579 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
         have q580 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q6))
         have q581 := Oom.fuse_cancel _ _ _ _ _ _ q258 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q582 := Oom.fuse_left _ _ _ _ _ _ q581 (Oom.L (2 ^ 24)) (Int.ofNat 1) (Int.ofNat 1) rfl
         let q583 := Oom.L q6
         have q584 := Oom.fuse_cancel _ _ _ _ _ _ q582 q583 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.ofNat 0) (Int.ofNat 24) (Int.negSucc 23) (@Eq.refl ℤ (Int.negSucc 23))
         have q586 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V 24) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q587 := Oom.fuse_both _ _ _ _ _ _ q586 Oom.dotU (Int.negSucc 23) (Int.ofNat 24) (Int.ofNat 0) rfl
         have q588 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V 24) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (@Eq.refl ℕ 24)))
         have q589 := Oom.fuse_pos _ _ _ _ _ _ q587 rfl rfl rfl true _ Oom.miss_zero q588
         have q590 := Oom.fuse_left _ _ _ _ _ _ q258 (Oom.V 24) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q591 := Oom.fuse_cancel _ _ _ _ _ _ q590 (Oom.L (2 ^ 24)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q592 := Oom.fuse_both _ _ _ _ _ _ q591 Oom.dotU (Int.ofNat 0) (Int.ofNat 24) (Int.negSucc 23) rfl
         have q593 := Oom.fuse_neg _ _ _ _ _ _ q592 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q589
         have q594 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) (Oom.dot (Int.ofNat 1) (Oom.V 24) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ 24))) q593
         have q595 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (2 ^ 24)) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q596 := Oom.fuse_both _ _ _ _ _ _ q595 Oom.dotU (Int.negSucc 23) (Int.ofNat 24) (Int.ofNat 0) rfl
         have q597 := Oom.fuse_pos _ _ _ _ _ _ q596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q594)
         have q598 := Oom.fuse_neg _ _ _ _ _ _ q585 rfl rfl rfl false false q597
         have q599 := Oom.fuse_cancel _ _ _ _ _ _ q574 q583 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q600 := Oom.fuse_both _ _ _ _ _ _ q599 Oom.dotU (Int.negSucc 0) (Int.ofNat 24) (Int.negSucc 24) rfl
         have q601 := Oom.fuse_cancel _ _ _ _ _ _ q91 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q602 := Oom.fuse_both _ _ _ _ _ _ q601 Oom.dotU (Int.negSucc 24) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q603 := Oom.fuse_pos _ _ _ _ _ _ q602 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q263)
         have q604 := Oom.fuse_neg _ _ _ _ _ _ q600 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q603
         have q605 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q583 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 24)) q214)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
           (Int.negSucc 0) q583 Oom.dotZ))) _ q580 q598 q604
         have q606 := Oom.fuse_cancel _ _ _ _ _ _ q231 q583 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.negSucc 23) (Int.ofNat 24) (Int.ofNat 0) rfl
         have q608 := Oom.fuse_pos _ _ _ _ _ _ q607 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q605)
         have q609 := Oom.fuse_left _ _ _ _ _ _ q574 q583 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q610 := Oom.fuse_cancel _ _ _ _ _ _ q609 q575 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q611 := Oom.fuse_both _ _ _ _ _ _ q610 Oom.dotU (Int.ofNat 0) (Int.ofNat 24) (Int.negSucc 23) (@Eq.refl ℤ (Int.negSucc 23))
         have q612 := Oom.fuse_neg _ _ _ _ _ _ q611 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q608
         have q613 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
         have q614 := Oom.fuse_left _ _ _ _ _ _ q258 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q615 := Oom.fuse_cancel _ _ _ _ _ _ q614 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q616 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q617 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q618 := Oom.fuse_both _ _ _ _ _ _ q617 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
         have q619 := Oom.fuse_pos _ _ _ _ _ _ q618 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
         have q620 := Oom.fuse_neg _ _ _ _ _ _ q616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q619
         have q621 := Oom.fuse_both _ _ _ _ _ _ q617 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q622 := Oom.fuse_pos _ _ _ _ _ _ q621 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
         have q623 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q622
         have q624 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q613) q620 q623
         have q625 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q626 := Oom.fuse_both _ _ _ _ _ _ q625 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q627 := Oom.fuse_pos _ _ _ _ _ _ q626 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q624)
         have q628 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.negSucc 0) q575 q214))) _ q627
         have q629 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q575 (Oom.dot (Int.ofNat 1) q583 Oom.dotZ)))) _ _ (And.right q579) q612 q628
         have q630 := Oom.fuse_cancel _ _ _ _ _ _ q231 q575 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q631 := Oom.fuse_both _ _ _ _ _ _ q630 Oom.dotU (Int.negSucc 23) (Int.ofNat 24) (Int.ofNat 0) rfl
         have q632 := Oom.fuse_pos _ _ _ _ _ _ q631 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q629)
         have q633 := Oom.fuse_neg _ _ _ _ _ _ q578 rfl rfl rfl false false q632
         have q634 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q550 (Oom.dot (Int.ofNat 1) q575 Oom.dotZ)))) _ _ (And.left q573) q633 (@Oom.FM.Forward.constImp _ _ q627)
         let q636 := Oom.L q10
         let q637 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q636 q177)
         have q648 := Oom.fuse_right _ _ _ _ _ _ q44 q176 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q649 := Oom.fuse_left _ _ _ _ _ _ q648 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q650 := Oom.fuse_left _ _ _ _ _ _ q649 q513 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q651 := Oom.fuse_cancel _ _ _ _ _ _ q650 q636 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q652 := Oom.fuse_both _ _ _ _ _ _ q651 Oom.dotU (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 4) rfl
         have q656 := fun (q635 : Oom.Miss false q637 → False) (q638 : Oom.Miss true q463 → Oom.Miss true q465 → Oom.Miss true q466 → Oom.Miss true q468 → Oom.Miss true q517 → Oom.Miss true q554 → Oom.Miss true (Oom.dot
           (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q636 q553)) → False) (q639 : Oom.Miss true q463) (q640 : Oom.Miss true q465) (q641 : Oom.Miss true q466) (q642 : Oom.Miss true q468) (q643 : Oom.Miss true q517)
           (q644 : Oom.Miss true q554) (q645 : Oom.Miss true q519) => have q654 := (fun (q647 : Oom.Holds false q637) => have q653 := (Oom.fuse_pos _ _ _ _ _ _ q652 rfl rfl rfl true _ q645 q647 :);
           (q638 q639 q640 q641 q642 q643 q644 q653 :) :); (Oom.pivot _ _ (fun (q646 : Oom.Miss false q637) => q635 q646) q654 :)
         have q657 := @And.left (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q636 (Oom.dot 1 (Oom.L 4) (Oom.dot 1 q176 Oom.dotZ)))) → Oom.Miss false (Oom.dot (-1) Oom.dotU (Oom.dot (-1) q636 Oom.dotZ)) → False) ((Oom.Miss false
           (Oom.dot (-1) Oom.dotU (Oom.dot (-1) q636 Oom.dotZ)) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 (Oom.L 4) Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot (-1) Oom.dotU (Oom.dot (-1) q636 Oom.dotZ)) → Oom.Miss false
           (Oom.dot 0 Oom.dotU (Oom.dot 1 q176 Oom.dotZ)) → False)) (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q10))
         have q658 := Oom.fuse_cancel _ _ _ _ _ _ q258 q176 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q659 := Oom.fuse_left _ _ _ _ _ _ q658 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q660 := Oom.fuse_cancel _ _ _ _ _ _ q659 q636 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q661 := Oom.fuse_both _ _ _ _ _ _ q660 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
         have q662 := Oom.fuse_neg _ _ _ _ _ _ q661 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q44 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
           (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 rfl 2 (@Eq.refl Bool true))))
         have q663 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
         have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q666 := Oom.fuse_pos _ _ _ _ _ _ q665 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
         have q667 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (width ι + width α))
         let q668 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q52 (Oom.dot (Int.negSucc 0) q25 Oom.dotZ))
         have q669 := Oom.fuse_right _ _ _ _ _ _ q44 q25 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q670 := Oom.fuse_cancel _ _ _ _ _ _ q669 q52 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q671 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
         have q672 := Oom.fuse_pos _ _ _ _ _ _ q671 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q666 (Oom.FM.Forward.toHolds _ q668 (And.left q667))
         have q673 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (width (ι × α) + width (Fin n)))
         have q674 := Oom.fuse_right _ _ _ _ _ _ q258 q52 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q675 := Oom.fuse_left _ _ _ _ _ _ q674 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q676 := Oom.fuse_cancel _ _ _ _ _ _ q675 q137 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q677 := Oom.fuse_both _ _ _ _ _ _ q676 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         let q679 := Oom.dot (Int.negSucc 0) q52 Oom.dotZ
         have q680 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@width_prod _ _ _ _ qi3 qi4))
         have q682 := fun (q678 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q67 q679))) => Oom.Laws.L_leRow _ _ q680 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q52 q67 _ q679 rfl) q678)
         have q683 := Oom.fuse_cancel _ _ _ _ _ _ q44 q52 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q684 := Oom.fuse_cancel _ _ _ _ _ _ q683 q67 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q686 := Oom.fuse_pos _ _ _ _ _ _ q685 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q682)
         have q687 := Oom.fuse_neg _ _ _ _ _ _ q677 rfl rfl rfl false false q686
         have q688 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q137 (Oom.dot (Int.negSucc 0) q67 Oom.dotZ)))) _ (And.left q673) q687
         have q689 := Oom.fuse_right _ _ _ _ _ _ q44 q52 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q690 := Oom.fuse_cancel _ _ _ _ _ _ q689 q137 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q691 := Oom.fuse_both _ _ _ _ _ _ q690 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
         have q692 := Oom.fuse_pos _ _ _ _ _ _ q691 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q672 (Oom.FM.Forward.toHolds _ _ q688)
         let q694 := Oom.dot (Int.negSucc 0) q137 Oom.dotZ
         let q695 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q176 q694)
         have q696 := @width_prod _ _ _ _ (@instFinitePinProd _ _ _ _ qi3 qi4) (@instFinitePinFin n)
         have q698 := fun (q693 : Oom.Miss false q695) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ q696)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q137 q176 _ q694 rfl) q693)
         have q699 := Oom.fuse_right _ _ _ _ _ _ q44 q137 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q700 := Oom.fuse_cancel _ _ _ _ _ _ q699 q176 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q701 := Oom.fuse_both _ _ _ _ _ _ q700 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
         have q702 := Oom.fuse_pos _ _ _ _ _ _ q701 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q692 (Oom.FM.Forward.toHolds _ _ q698)
         have q703 := Oom.fuse_right _ _ _ _ _ _ q258 q176 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q704 := Oom.fuse_cancel _ _ _ _ _ _ q703 q636 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q705 := Oom.fuse_both _ _ _ _ _ _ q704 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
         have q706 := Oom.fuse_neg _ _ _ _ _ _ q705 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q702
         have q707 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q636 (Oom.dot (Int.ofNat 1) (Oom.L 4) q177)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
           (Int.negSucc 0) q636 Oom.dotZ))) _ q657 q662 q706
         let q709 := Oom.L q11
         let q710 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q709 q553)
         have q722 := Oom.fuse_right _ _ _ _ _ _ q44 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q723 := Oom.fuse_right _ _ _ _ _ _ q722 q513 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q724 := Oom.fuse_left _ _ _ _ _ _ q723 q550 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q725 := Oom.fuse_cancel _ _ _ _ _ _ q724 q709 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q726 := Oom.fuse_both _ _ _ _ _ _ q725 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
         have q728 := Oom.fuse_left _ _ _ _ _ _ q723 q636 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q729 := Oom.fuse_cancel _ _ _ _ _ _ q728 q709 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q730 := Oom.fuse_both _ _ _ _ _ _ q729 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
         have q733 := fun (q708 : Oom.Miss true q463 → Oom.Miss true q465 → Oom.Miss true q466 → Oom.Miss true q468 → Oom.Miss true q517 → Oom.Miss true q710 → False) (q711 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
           (Int.negSucc 0) q709 (Oom.dot (Int.ofNat 1) q550 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q709 (Oom.dot (Int.ofNat 1) q636 Oom.dotZ))) → False) (q712 : Oom.Miss true q463)
           (q713 : Oom.Miss true q465) (q714 : Oom.Miss true q466) (q715 : Oom.Miss true q468) (q716 : Oom.Miss true q517) (q717 : Oom.Miss true q554) (q718 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
           (Int.ofNat 1) q636 q553))) => have q720 := (fun (q719 : Oom.Miss true q710) => q708 q712 q713 q714 q715 q716 q719 :); have q732 := (fun (q721 : Oom.Holds true q710) =>
           have q727 := (Oom.fuse_pos _ _ _ _ _ _ q726 rfl rfl rfl false _ q717 q721 :); have q731 := (Oom.fuse_pos _ _ _ _ _ _ q730 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q718 q721 :); (q711 q727 q731 :) :);
           (Oom.pivot _ _ q720 q732 :)
         let q735 := peak fun (i : Fin n) => q11
         let q736 := Oom.L q735
         let q737 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q736 (Oom.dot (Int.ofNat 1) q709 Oom.dotZ))
         have q747 := Oom.fuse_left _ _ _ _ _ _ q44 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q748 := Oom.fuse_left _ _ _ _ _ _ q747 q513 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q749 := Oom.fuse_right _ _ _ _ _ _ q748 q709 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q750 := Oom.fuse_cancel _ _ _ _ _ _ q749 q736 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q751 := Oom.fuse_both _ _ _ _ _ _ q750 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
         have q755 := fun (q734 : Oom.Miss false q737 → False) (q738 : Oom.Miss true q463 → Oom.Miss true q465 → Oom.Miss true q466 → Oom.Miss true q468 → Oom.Miss true q517 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
           (Int.ofNat 1) q736 q553)) → False) (q739 : Oom.Miss true q463) (q740 : Oom.Miss true q465) (q741 : Oom.Miss true q466) (q742 : Oom.Miss true q468) (q743 : Oom.Miss true q517) (q744 : Oom.Miss true q710) => have q753 := (fun
           (q746 : Oom.Holds false q737) => have q752 := (Oom.fuse_pos _ _ _ _ _ _ q751 rfl rfl rfl true _ q744 q746 :); (q738 q739 q740 q741 q742 q743 q752 :) :); (Oom.pivot _ _ (fun (q745 : Oom.Miss false q737) => q734 q745) q753 :)
         have q757 := Oom.Laws.L_leRow _ _ (peak_le (fun (q756 : Fin n) => Nat.le_refl q11))
         let q759 := Oom.L (Nat.card (Fin n) * q735)
         let q760 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q759 q464)
         let q762 := Oom.dot (Int.ofNat 1) q513 Oom.dotZ
         have q772 := Oom.fuse_left _ _ _ _ _ _ q722 q513 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q773 := Oom.fuse_left _ _ _ _ _ _ q772 q736 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q774 := Oom.fuse_cancel _ _ _ _ _ _ q773 q759 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q775 := Oom.fuse_both _ _ _ _ _ _ q774 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
         have q778 := Oom.fuse_cancel _ _ _ _ _ _ q722 q759 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q779 := Oom.fuse_both _ _ _ _ _ _ q778 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
         have q782 := fun (q758 : Oom.Miss true q760 → Oom.Miss true q463 → Oom.Miss true q465 → Oom.Miss true q466 → Oom.Miss true q468 → Oom.Miss true q517 → False) (q761 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
           (Int.negSucc 0) q759 (Oom.dot (Int.ofNat 1) q736 q762))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q759 Oom.dotZ)) → False) (q763 : Oom.Miss true q463) (q764 : Oom.Miss true q465)
           (q765 : Oom.Miss true q466) (q766 : Oom.Miss true q468) (q767 : Oom.Miss true q517) (q768 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q736 q553))) => have q770 := (fun (q769 : Oom.Miss true q760) =>
           q758 q769 q763 q764 q765 q766 q767 :); have q777 := (Oom.weaken true true (Int.ofNat 0) (Int.ofNat 3) q464 rfl q764 :); have q781 := (fun (q771 : Oom.Holds true q760) =>
           have q776 := (Oom.fuse_pos _ _ _ _ _ _ q775 rfl rfl rfl false _ q768 q771 :); have q780 := (Oom.fuse_pos _ _ _ _ _ _ q779 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q777 q771 :); (q761 q776 q780 :) :);
           (Oom.pivot _ _ q770 q781 :)
         let q784 := Oom.L q12
         let q785 := Oom.dot (Int.ofNat 1) q759 Oom.dotZ
         let q786 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q784 q785)
         let q788 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q784 q464)
         have q797 := Oom.fuse_right _ _ _ _ _ _ q747 q759 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q798 := Oom.fuse_cancel _ _ _ _ _ _ q797 q784 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q799 := Oom.fuse_both _ _ _ _ _ _ q798 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
         have q803 := fun (q783 : Oom.Miss false q786 → False) (q787 : Oom.Miss true q788 → Oom.Miss true q463 → Oom.Miss true q465 → Oom.Miss true q466 → Oom.Miss true q468 → Oom.Miss true q517 → False) (q789 : Oom.Miss true q760)
           (q790 : Oom.Miss true q463) (q791 : Oom.Miss true q465) (q792 : Oom.Miss true q466) (q793 : Oom.Miss true q468) (q794 : Oom.Miss true q517) => have q801 := (fun (q796 : Oom.Holds false q786) =>
           have q800 := (Oom.fuse_pos _ _ _ _ _ _ q799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q789 q796 :); (q787 q800 q790 q791 q792 q793 q794 :) :);
           (Oom.pivot _ _ (fun (q795 : Oom.Miss false q786) => q783 q795) q801 :)
         have q804 := Oom.fuse_right _ _ _ _ _ _ q258 q759 (Int.ofNat 1) (Int.negSucc 0) rfl
         let q805 := @Oom.L (@Finset.sum (Fin n) ℕ _ (@univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => q11))
         have q806 := Oom.fuse_left _ _ _ _ _ _ q804 q805 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q807 := Oom.fuse_cancel _ _ _ _ _ _ q806 q784 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q808 := Oom.fuse_both _ _ _ _ _ _ q807 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q809 := Oom.fuse_cancel _ _ _ _ _ _ q44 q759 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q810 := Oom.fuse_cancel _ _ _ _ _ _ q809 q805 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q811 := Oom.fuse_both _ _ _ _ _ _ q810 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q812 := @Oom.sum_bound (Fin n) (Fintype.ofFinite (Fin n)) (fun i => q11)
         have q813 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q805 q785)) (Oom.Laws.L_leRow _ _ q812)
         have q814 := Oom.fuse_pos _ _ _ _ _ _ q811 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q813
         have q815 := Oom.fuse_neg _ _ _ _ _ _ q808 rfl rfl rfl false false q814
         have q816 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q784 (Oom.dot (Int.ofNat 1) q805 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q12 _ (@Oom.eq_le q12 _ rfl)) q815
         let q819 := Oom.dot (Int.ofNat 2) Oom.dotU q464
         let q820 := Oom.dot (Int.ofNat 1) (Oom.L 2) q464
         let q821 := Oom.dot (Int.ofNat 2) Oom.dotU q820
         have q832 := Oom.fuse_left _ _ _ _ _ _ q246 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q833 := Oom.fuse_left _ _ _ _ _ _ q832 q513 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q834 := Oom.fuse_cancel _ _ _ _ _ _ q833 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q835 := Oom.fuse_both _ _ _ _ _ _ q834 Oom.dotU (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 4) rfl
         have q839 := fun (q817 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) → False)
           (q818 : Oom.Miss true q788 → Oom.Miss true q463 → Oom.Miss true q819 → Oom.Miss true q466 → Oom.Miss true q468 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2) q516)) → Oom.Miss true q821 → False)
           (q822 : Oom.Miss true q788) (q823 : Oom.Miss true q463) (q824 : Oom.Miss true q465) (q825 : Oom.Miss true q466) (q826 : Oom.Miss true q468) (q827 : Oom.Miss true q517) => have q829 := (fun (q828 : Oom.Miss false (Oom.dot
           (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) => q817 q828 :); have q831 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 3) q464 rfl q824 :); have q838 := (fun (q830 : Oom.Holds false (Oom.dot
           (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) => have q836 := (Oom.fuse_pos _ _ _ _ _ _ q835 rfl rfl rfl true _ q827 q830 :); (q818 q822 q823 q831 q825 q826 q836 (@Oom.fuse_pos _ _ _ q821 _ q465
           (@Oom.fuse_both _ _ _ q820 _ q464 (@Oom.fuse_cancel _ _ _ q464 _ q464 q747 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q824 q830) :) :);
           (Oom.pivot _ _ q829 q838 :)
         have q840 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
         let q842 := Oom.L (width (Fin w → Bool))
         let q843 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q842 q153)
         have q854 := Oom.fuse_right _ _ _ _ _ _ q44 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q855 := Oom.fuse_left _ _ _ _ _ _ q854 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q856 := Oom.fuse_left _ _ _ _ _ _ q855 q513 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q857 := Oom.fuse_left _ _ _ _ _ _ q856 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
         have q858 := Oom.fuse_cancel _ _ _ _ _ _ q857 q842 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q859 := Oom.fuse_both _ _ _ _ _ _ q858 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
         have q863 := fun (q841 : Oom.Miss false q843 → False) (q844 : Oom.Miss true q788 → Oom.Miss true q463 → Oom.Miss true q819 → Oom.Miss true q466 → Oom.Miss true q468 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
           (Int.ofNat 1) q842 (Oom.dot (Int.ofNat 1) (Oom.L 2) q553))) → Oom.Miss true q821 → False) (q845 : Oom.Miss true q788) (q846 : Oom.Miss true q463) (q847 : Oom.Miss true q819) (q848 : Oom.Miss true q466) (q849 : Oom.Miss true q468)
           (q850 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2) q516))) (q851 : Oom.Miss true q821) => have q861 := (fun (q853 : Oom.Holds false q843) =>
           have q860 := (Oom.fuse_pos _ _ _ _ _ _ q859 rfl rfl rfl true _ q850 q853 :); (q844 q845 q846 q847 q848 q849 q860 q851 :) :); (Oom.pivot _ _ (fun (q852 : Oom.Miss false q843) => q841 q852) q861 :)
         have q865 := @width_pi _ _ _ (@Finite.of_fintype (Fin w) (Fin.fintype w)) (fun (q864 : Fin w) => instFinitePinBool)
         have q866 := Oom.fuse_right _ _ _ _ _ _ q258 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q867 := @Finite.of_fintype (Fin w) (Fin.fintype w)
         let q868 := Oom.L (tally fun (i : Fin w) => width Bool)
         have q869 := Oom.fuse_left _ _ _ _ _ _ q866 q868 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q870 := Oom.fuse_cancel _ _ _ _ _ _ q869 q842 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q871 := Oom.fuse_both _ _ _ _ _ _ q870 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q872 := @Eq.refl ℕ (@Finset.sum (Fin w) ℕ _ (@univ (Fin w) (Fintype.ofFinite (Fin w))) (fun i => width Bool))
         have q873 := Oom.eq_le (tally fun (i : Fin w) => width Bool) _ q872
         let q875 := Oom.L (Nat.card (Fin w) * peak fun (i : Fin w) => width Bool)
         let q876 := Oom.L (peak fun (i : Fin w) => width Bool)
         let q877 := Oom.L (Nat.card (Fin w))
         have q880 := fun (q874 : Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q875 (Oom.dot (Int.ofNat (nat_lit 1)) q876 (Oom.dot (Int.ofNat (nat_lit 1)) q877 Oom.dotZ)))))
           (q878 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q875 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q875 _ _ _
           (@Oom.Order.step _ _ q877 q876 _ _ rfl) rfl) q874) q878
         have q881 := Oom.fuse_left _ _ _ _ _ _ q866 q877 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q882 := Oom.fuse_left _ _ _ _ _ _ q881 q876 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q883 := Oom.fuse_cancel _ _ _ _ _ _ q882 q875 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q884 := Oom.fuse_both _ _ _ _ _ _ q883 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q885 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q886 := Oom.fuse_left _ _ _ _ _ _ q885 q877 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q887 := Oom.fuse_cancel _ _ _ _ _ _ q886 q876 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q888 := Oom.fuse_both _ _ _ _ _ _ q887 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q889 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin w))
         have q890 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q877 q153)) q889
         have q891 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q892 := Oom.fuse_cancel _ _ _ _ _ _ q891 q877 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q893 := Oom.fuse_both _ _ _ _ _ _ q892 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q894 := Oom.fuse_pos _ _ _ _ _ _ q893 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q890
         have q896 := peak_le (fun (q895 : Fin w) => Nat.le_refl (width Bool))
         have q897 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q898 := Oom.fuse_both _ _ _ _ _ _ q897 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q899 := Oom.fuse_left _ _ _ _ _ _ q258 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q900 := Oom.fuse_cancel _ _ _ _ _ _ q899 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q901 := Oom.fuse_both _ _ _ _ _ _ q900 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q902 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q903 := Oom.fuse_both _ _ _ _ _ _ q902 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q904 := Oom.fuse_pos _ _ _ _ _ _ q903 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q211)
         have q905 := Oom.fuse_neg _ _ _ _ _ _ q901 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q904
         have q906 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q905
         have q907 := Oom.fuse_pos _ _ _ _ _ _ q898 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q906)
         have q908 := Oom.fuse_left _ _ _ _ _ _ q258 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q909 := Oom.fuse_cancel _ _ _ _ _ _ q908 q876 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q911 := Oom.fuse_neg _ _ _ _ _ _ q910 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q907
         have q912 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q876 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (width Bool)) Oom.dotZ)))) _
           (Oom.Laws.L_leRow _ _ q896) q911
         have q913 := Oom.fuse_pos _ _ _ _ _ _ q888 rfl rfl rfl true _ q894 (Oom.FM.Forward.toHolds _ _ q912)
         have q914 := Oom.fuse_neg _ _ _ _ _ _ q884 rfl rfl rfl false false q913
         have q915 := Oom.fuse_cancel _ _ _ _ _ _ q866 q875 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q916 := Oom.fuse_both _ _ _ _ _ _ q915 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q917 := Oom.fuse_both _ _ _ _ _ _ q891 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
         have q918 := Oom.fuse_pos _ _ _ _ _ _ q917 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base w))
         have q919 := Oom.fuse_neg _ _ _ _ _ _ q916 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q918
         have q920 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q880 q914 q919)
         have q921 := Oom.fuse_cancel _ _ _ _ _ _ q891 q875 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q922 := Oom.fuse_both _ _ _ _ _ _ q921 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q923 := Oom.fuse_pos _ _ _ _ _ _ q922 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q920
         have q924 := Oom.fuse_left _ _ _ _ _ _ q866 q875 (Int.ofNat 1) (Int.ofNat 1) rfl
         let q925 := @Oom.L (@Finset.sum (Fin w) ℕ _ (@univ (Fin w) (Fintype.ofFinite (Fin w))) (fun i => width Bool))
         have q926 := Oom.fuse_cancel _ _ _ _ _ _ q924 q925 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q927 := Oom.fuse_both _ _ _ _ _ _ q926 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q928 := Oom.fuse_neg _ _ _ _ _ _ q927 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q923
         have q929 := @Oom.sum_bound (Fin w) (Fintype.ofFinite (Fin w)) (fun i => width Bool)
         have q930 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q925 (Oom.dot (Int.ofNat 1) q875 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q929) q928
         have q931 := Oom.fuse_cancel _ _ _ _ _ _ q891 q925 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q932 := Oom.fuse_both _ _ _ _ _ _ q931 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q933 := Oom.fuse_pos _ _ _ _ _ _ q932 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q930)
         have q934 := Oom.fuse_left _ _ _ _ _ _ q866 q925 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q935 := Oom.fuse_cancel _ _ _ _ _ _ q934 q868 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q936 := Oom.fuse_both _ _ _ _ _ _ q935 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q937 := Oom.fuse_neg _ _ _ _ _ _ q936 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q933
         have q938 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q868 (Oom.dot (Int.ofNat 1) q925 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q873) q937
         have q939 := Oom.fuse_cancel _ _ _ _ _ _ q891 q868 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q940 := Oom.fuse_both _ _ _ _ _ _ q939 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q941 := Oom.fuse_pos _ _ _ _ _ _ q940 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q938)
         have q942 := Oom.fuse_neg _ _ _ _ _ _ q871 rfl rfl rfl false false q941
         have q943 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q842 (Oom.dot (Int.ofNat (nat_lit 1)) q868 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
           (Oom.eq_le _ _ q865)) q942
         let q945 := Oom.L (Nat.card (Fin n) * width (Fin w → Bool))
         let q946 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q945 q820)
         have q958 := Oom.fuse_right _ _ _ _ _ _ q772 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q959 := Oom.fuse_left _ _ _ _ _ _ q958 q842 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q960 := Oom.fuse_cancel _ _ _ _ _ _ q959 q945 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q961 := Oom.fuse_both _ _ _ _ _ _ q960 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
         have q963 := Oom.fuse_right _ _ _ _ _ _ q722 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q964 := Oom.fuse_cancel _ _ _ _ _ _ q963 q945 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q965 := Oom.fuse_both _ _ _ _ _ _ q964 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) rfl
         have q968 := fun (q944 : Oom.Miss true q788 → Oom.Miss true q463 → Oom.Miss true q819 → Oom.Miss true q466 → Oom.Miss true q468 → Oom.Miss true q946 → False) (q947 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
           (Int.negSucc 0) q945 (Oom.dot (Int.ofNat 1) q842 q762))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q945 Oom.dotZ)) → False) (q948 : Oom.Miss true q788) (q949 : Oom.Miss true q463)
           (q950 : Oom.Miss true q819) (q951 : Oom.Miss true q466) (q952 : Oom.Miss true q468) (q953 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q842 (Oom.dot (Int.ofNat 1) (Oom.L 2) q553))))
           (q954 : Oom.Miss true q821) => have q956 := (fun (q955 : Oom.Miss true q946) => q944 q948 q949 q950 q951 q952 q955 :); have q967 := (fun (q957 : Oom.Holds true q946) =>
           have q962 := (Oom.fuse_pos _ _ _ _ _ _ q961 rfl rfl rfl false _ q953 q957 :); have q966 := (Oom.fuse_pos _ _ _ _ _ _ q965 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q954 q957 :); (q947 q962 q966 :) :);
           (Oom.pivot _ _ q956 q967 :)
         let q970 := Oom.L q15
         let q971 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q970 (Oom.dot (Int.ofNat 1) q945 Oom.dotZ))
         have q981 := Oom.fuse_left _ _ _ _ _ _ q747 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q982 := Oom.fuse_right _ _ _ _ _ _ q981 q945 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q983 := Oom.fuse_cancel _ _ _ _ _ _ q982 q970 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q984 := Oom.fuse_both _ _ _ _ _ _ q983 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
         have q988 := fun (q969 : Oom.Miss false q971 → False) (q972 : Oom.Miss true q788 → Oom.Miss true q463 → Oom.Miss true q819 → Oom.Miss true q466 → Oom.Miss true q468 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
           (Int.ofNat 1) q970 q820)) → False) (q973 : Oom.Miss true q788) (q974 : Oom.Miss true q463) (q975 : Oom.Miss true q819) (q976 : Oom.Miss true q466) (q977 : Oom.Miss true q468) (q978 : Oom.Miss true q946) => have q986 := (fun
           (q980 : Oom.Holds false q971) => have q985 := (Oom.fuse_pos _ _ _ _ _ _ q984 rfl rfl rfl true _ q978 q980 :); (q972 q973 q974 q975 q976 q977 q985 :) :); (Oom.pivot _ _ (fun (q979 : Oom.Miss false q971) => q969 q979) q986 :)
         have q989 := @instFinitePinForall _ _ _ q867 (fun (q864 : Fin w) => instFinitePinBool)
         have q990 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fun _ _ _ q5 q989))
         let q992 := Oom.L (2 * q15)
         let q993 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q992 q464)
         have q1004 := Oom.fuse_left _ _ _ _ _ _ q722 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1005 := Oom.fuse_left _ _ _ _ _ _ q1004 q970 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1006 := Oom.fuse_cancel _ _ _ _ _ _ q1005 q992 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1007 := Oom.fuse_both _ _ _ _ _ _ q1006 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
         have q1011 := fun (q991 : Oom.Miss true q788 → Oom.Miss true q463 → Oom.Miss true q993 → Oom.Miss true q819 → Oom.Miss true q466 → Oom.Miss true q468 → False) (q994 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
           (Int.negSucc 0) q992 (Oom.dot (Int.ofNat 1) q970 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q992 Oom.dotZ)) → False) (q995 : Oom.Miss true q788)
           (q996 : Oom.Miss true q463) (q997 : Oom.Miss true q819) (q998 : Oom.Miss true q466) (q999 : Oom.Miss true q468) (q1000 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q970 q820))) => have q1002 := (fun
           (q1001 : Oom.Miss true q993) => q991 q995 q996 q1001 q997 q998 q999 :); have q1010 := (fun (q1003 : Oom.Holds true q993) => have q1008 := (Oom.fuse_pos _ _ _ _ _ _ q1007 rfl rfl rfl false _ q1000 q1003 :); (q994 q1008
           (@Oom.fuse_pos _ _ _ _ q993 q819 (@Oom.fuse_both _ _ _ _ _ q464 (@Oom.fuse_cancel _ _ _ _ q464 q464 q722 q992 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) _ _ q997 q1003) :) :); (Oom.pivot _ _ q1002 q1010 :)
         let q1013 := Oom.L q16
         let q1014 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1013 (Oom.dot (Int.ofNat 1) q992 Oom.dotZ))
         let q1016 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1013 q464)
         have q1026 := Oom.fuse_right _ _ _ _ _ _ q747 q992 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1027 := Oom.fuse_cancel _ _ _ _ _ _ q1026 q1013 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1028 := Oom.fuse_both _ _ _ _ _ _ q1027 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
         have q1031 := fun (q1012 : Oom.Miss false q1014 → False) (q1015 : Oom.Miss true q788 → Oom.Miss true q463 → Oom.Miss true q1016 → Oom.Miss true q819 → Oom.Miss true q466 → Oom.Miss true q468 → False) (q1017 : Oom.Miss true q788)
           (q1018 : Oom.Miss true q463) (q1019 : Oom.Miss true q993) (q1020 : Oom.Miss true q819) (q1021 : Oom.Miss true q466) (q1022 : Oom.Miss true q468) => have q1024 := (fun (q1023 : Oom.Miss false q1014) => q1012 q1023 :);
           have q1030 := (fun (q1025 : Oom.Holds false q1014) => have q1029 := (Oom.fuse_pos _ _ _ _ _ _ q1028 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1019 q1025 :);
           (q1015 q1017 q1018 q1029 q1020 q1021 q1022 :) :); (Oom.pivot _ _ q1024 q1030 :)
         have q1032 := And.right (And.right (@Oom.Laws.L_add_up q14 _ q16 rfl))
         have q1033 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q14))
         let q1034 := peak fun (i : Fin n) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
         let q1035 := Nat.card (Fin n) * q1034
         have q1036 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1035))
         have q1038 := peak_le (fun (q1037 : Fin n) => Nat.le_refl (0 + 0 + 0))
         have q1039 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
         have q1040 := Oom.fuse_cancel _ _ _ _ _ _ q614 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1041 := Oom.fuse_both _ _ _ _ _ _ q1040 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
         have q1042 := Oom.fuse_neg _ _ _ _ _ _ q1041 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q619
         have q1043 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q627
         have q1044 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1039) q1042 q1043
         have q1045 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1046 := Oom.fuse_both _ _ _ _ _ _ q1045 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q1047 := Oom.fuse_pos _ _ _ _ _ _ q1046 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1044)
         have q1048 := Oom.fuse_left _ _ _ _ _ _ q258 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
         let q1049 := Oom.L q1034
         have q1050 := Oom.fuse_cancel _ _ _ _ _ _ q1048 q1049 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q1051 := Oom.fuse_both _ _ _ _ _ _ q1050 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
         have q1052 := Oom.fuse_neg _ _ _ _ _ _ q1051 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1047
         have q1053 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1049 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 0)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1038) q1052
         have q1054 := Oom.fuse_cancel _ _ _ _ _ _ q44 q1049 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1055 := Oom.fuse_both _ _ _ _ _ _ q1054 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
         have q1056 := Oom.fuse_pos _ _ _ _ _ _ q1055 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1053)
         let q1057 := Oom.L q1035
         let q1058 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1057 Oom.dotZ)
         have q1059 := Oom.FM.Forward.constImp (Oom.Miss false q1058) _ q1056
         have q1060 := Oom.FM.Forward.lift2 (Oom.Miss false q1058) _ _ (And.right q1036) (@Oom.FM.Forward.trivialImp _) q1059
         have q1061 := Oom.fuse_cancel _ _ _ _ _ _ q44 q1057 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1062 := Oom.fuse_both _ _ _ _ _ _ q1061 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
         have q1063 := Oom.fuse_pos _ _ _ _ _ _ q1062 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1060)
         have q1064 := Oom.fuse_left _ _ _ _ _ _ q258 q1057 (Int.ofNat 1) (Int.ofNat 1) rfl
         let q1065 := @Oom.L (@Finset.sum (Fin n) ℕ _ (@univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => 0 + 0 + 0))
         have q1066 := Oom.fuse_cancel _ _ _ _ _ _ q1064 q1065 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1067 := Oom.fuse_both _ _ _ _ _ _ q1066 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
         have q1068 := Oom.fuse_neg _ _ _ _ _ _ q1067 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1063
         have q1069 := @Oom.sum_bound (Fin n) (Fintype.ofFinite (Fin n)) (fun i => 0 + 0 + 0)
         have q1070 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1065 (Oom.dot (Int.ofNat 1) q1057 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1069) q1068
         have q1071 := Oom.fuse_cancel _ _ _ _ _ _ q44 q1065 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1072 := Oom.fuse_both _ _ _ _ _ _ q1071 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
         have q1073 := Oom.fuse_pos _ _ _ _ _ _ q1072 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1070)
         have q1074 := Oom.fuse_left _ _ _ _ _ _ q258 q1065 (Int.ofNat 1) (Int.ofNat 1) rfl
         let q1075 := Oom.L q13
         have q1076 := Oom.fuse_cancel _ _ _ _ _ _ q1074 q1075 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1077 := Oom.fuse_both _ _ _ _ _ _ q1076 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
         have q1078 := Oom.fuse_neg _ _ _ _ _ _ q1077 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1073
         have q1079 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1075 (Oom.dot (Int.ofNat 1) q1065 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q13 _ (@Oom.eq_le q13 _ rfl)) q1078
         have q1080 := Oom.fuse_cancel _ _ _ _ _ _ q44 q1075 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1081 := Oom.fuse_both _ _ _ _ _ _ q1080 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
         have q1082 := Oom.fuse_pos _ _ _ _ _ _ q1081 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1079)
         have q1083 := Oom.fuse_left _ _ _ _ _ _ q258 q1075 (Int.ofNat 1) (Int.ofNat 1) rfl
         let q1084 := Oom.L q14
         have q1085 := Oom.fuse_cancel _ _ _ _ _ _ q1083 q1084 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1086 := Oom.fuse_both _ _ _ _ _ _ q1085 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
         have q1087 := Oom.fuse_neg _ _ _ _ _ _ q1086 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1082
         have q1088 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1084 (Oom.dot (Int.ofNat 1) q1075 Oom.dotZ)))) _ _ (And.right q1033) q1087 (@Oom.FM.Forward.constImp _ _ q627)
         have q1089 := Oom.fuse_cancel _ _ _ _ _ _ q44 q1084 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1090 := Oom.fuse_both _ _ _ _ _ _ q1089 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
         have q1091 := Oom.fuse_pos _ _ _ _ _ _ q1090 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1088)
         have q1092 := Oom.FM.Forward.constImp (Oom.Miss false q1014) _ q1091
         have q1093 := Oom.FM.Forward.lift2 (Oom.Miss false q1014) _ _ q1032 (@Oom.FM.Forward.trivialImp _) q1092
         let q1095 := Oom.L q17
         let q1096 := Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.negSucc 0) q1095 q85)
         have q1107 := Oom.fuse_left _ _ _ _ _ _ q528 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1108 := Oom.fuse_left _ _ _ _ _ _ q1107 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1109 := Oom.fuse_cancel _ _ _ _ _ _ q1108 q1095 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1110 := Oom.fuse_both _ _ _ _ _ _ q1109 Oom.dotU (Int.ofNat 4) (Int.ofNat 24) (Int.ofNat 28) (@Eq.refl ℤ (Int.ofNat 28))
         have q1114 := fun (q1094 : Oom.Miss false q1096 → False) (q1097 : Oom.Miss true q788 → Oom.Miss true q463 → Oom.Miss true q1016 → Oom.Miss true q819 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
           (Int.ofNat 1) q1095 q462)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1095 q518)) → False) (q1098 : Oom.Miss true q788) (q1099 : Oom.Miss true q463) (q1100 : Oom.Miss true q1016)
           (q1101 : Oom.Miss true q819) (q1102 : Oom.Miss true q466) (q1103 : Oom.Miss true q468) => have q1105 := (fun (q1104 : Oom.Miss false q1096) => q1094 q1104 :); have q1113 := (fun (q1106 : Oom.Holds false q1096) =>
           have q1111 := (Oom.fuse_pos _ _ _ _ _ _ q1110 rfl rfl rfl true _ q1102 q1106 :); (q1097 q1098 q1099 q1100 q1101 q1111 (@Oom.fuse_pos _ _ _ _ q1096 q468 (@Oom.fuse_both _ _ _ _ _ q467
           (@Oom.fuse_cancel _ _ _ q518 q85 q467 q540 q1095 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 28))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1103 q1106) :) :);
           (Oom.pivot _ _ q1105 q1113 :)
         have q1115 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q17))
         have q1116 := Oom.fuse_cancel _ _ _ _ _ _ q258 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1117 := Oom.fuse_left _ _ _ _ _ _ q1116 (Oom.L (2 ^ 24)) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1118 := Oom.fuse_cancel _ _ _ _ _ _ q1117 q1095 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1119 := Oom.fuse_both _ _ _ _ _ _ q1118 Oom.dotU (Int.ofNat 0) (Int.ofNat 24) (Int.negSucc 23) (@Eq.refl ℤ (Int.negSucc 23))
         have q1120 := Oom.fuse_neg _ _ _ _ _ _ q1119 rfl rfl rfl false false q597
         have q1121 := Oom.fuse_right _ _ _ _ _ _ q258 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1122 := Oom.fuse_cancel _ _ _ _ _ _ q1121 q1095 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1123 := Oom.fuse_both _ _ _ _ _ _ q1122 Oom.dotU (Int.negSucc 0) (Int.ofNat 24) (Int.negSucc 24) rfl
         have q1124 := Oom.fuse_cancel _ _ _ _ _ _ q277 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1125 := Oom.fuse_both _ _ _ _ _ _ q1124 Oom.dotU (Int.negSucc 24) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1126 := Oom.fuse_pos _ _ _ _ _ _ q1125 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base n))
         have q1127 := Oom.fuse_neg _ _ _ _ _ _ q1123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1126
         have q1128 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1095 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 24)) q85)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
           (Int.negSucc 0) q1095 Oom.dotZ))) _ q1115 q1120 q1127
         let q1130 := Oom.L q18
         let q1131 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1130 (Oom.dot (Int.ofNat 1) q1095 q464))
         have q1142 := Oom.fuse_right _ _ _ _ _ _ q238 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1143 := Oom.fuse_right _ _ _ _ _ _ q1142 q1095 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1144 := Oom.fuse_cancel _ _ _ _ _ _ q1143 q1130 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1145 := Oom.fuse_both _ _ _ _ _ _ q1144 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
         have q1147 := Oom.fuse_right _ _ _ _ _ _ q242 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1148 := Oom.fuse_right _ _ _ _ _ _ q1147 q1095 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1149 := Oom.fuse_cancel _ _ _ _ _ _ q1148 q1130 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1150 := Oom.fuse_both _ _ _ _ _ _ q1149 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
         have q1153 := fun (q1129 : Oom.Miss true q788 → Oom.Miss true q463 → Oom.Miss true q1016 → Oom.Miss true q1131 → Oom.Miss true q819 → False) (q1132 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1130
           (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1130 q177)) → False) (q1133 : Oom.Miss true q788) (q1134 : Oom.Miss true q463) (q1135 : Oom.Miss true q1016)
           (q1136 : Oom.Miss true q819) (q1137 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1095 q462))) (q1138 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1095 q518))) =>
           have q1140 := (fun (q1139 : Oom.Miss true q1131) => q1129 q1133 q1134 q1135 q1139 q1136 :); have q1152 := (fun (q1141 : Oom.Holds true q1131) => have q1146 := (Oom.fuse_pos _ _ _ _ _ _ q1145 rfl rfl rfl false _ q1137 q1141 :);
           have q1151 := (Oom.fuse_pos _ _ _ _ _ _ q1150 rfl rfl rfl false _ q1138 q1141 :); (q1132 q1146 q1151 :) :); (Oom.pivot _ _ q1140 q1152 :)
         let q1155 := Oom.L q19
         let q1156 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1155 q464)
         have q1166 := Oom.fuse_left _ _ _ _ _ _ q722 q1095 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1167 := Oom.fuse_left _ _ _ _ _ _ q1166 q1130 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1168 := Oom.fuse_cancel _ _ _ _ _ _ q1167 q1155 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q1169 := Oom.fuse_both _ _ _ _ _ _ q1168 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
         have q1173 := fun (q1154 : Oom.Miss true q788 → Oom.Miss true q463 → Oom.Miss true q1016 → Oom.Miss true q1156 → False) (q1157 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1155 (Oom.dot
           (Int.ofNat 1) q1130 (Oom.dot (Int.ofNat 1) q1095 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1155 Oom.dotZ)) → False) (q1158 : Oom.Miss true q788) (q1159 : Oom.Miss true q463)
           (q1160 : Oom.Miss true q1016) (q1161 : Oom.Miss true q1131) (q1162 : Oom.Miss true q819) => have q1164 := (fun (q1163 : Oom.Miss true q1156) => q1154 q1158 q1159 q1160 q1163 :); have q1172 := (fun
           (q1165 : Oom.Holds true q1156) => have q1170 := (Oom.fuse_pos _ _ _ _ _ _ q1169 rfl rfl rfl false _ q1161 q1165 :); (q1157 q1170 (@Oom.fuse_pos _ _ _ _ q1156 q819 (@Oom.fuse_both _ _ _ _ _ q464
           (@Oom.fuse_cancel _ _ _ _ q464 q464 q722 q1155 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1162 q1165) :) :);
           (Oom.pivot _ _ q1164 q1172 :)
         let q1175 := Oom.L q20
         let q1176 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1175 (Oom.dot (Int.ofNat 1) q1155 Oom.dotZ))
         have q1185 := Oom.fuse_right _ _ _ _ _ _ q747 q1155 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1186 := Oom.fuse_cancel _ _ _ _ _ _ q1185 q1175 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1187 := Oom.fuse_both _ _ _ _ _ _ q1186 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
         have q1190 := fun (q1174 : Oom.Miss false q1176 → False) (q1177 : Oom.Miss true q788 → Oom.Miss true q463 → Oom.Miss true q1016 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1175 q464)) → False)
           (q1178 : Oom.Miss true q788) (q1179 : Oom.Miss true q463) (q1180 : Oom.Miss true q1016) (q1181 : Oom.Miss true q1156) => have q1183 := (fun (q1182 : Oom.Miss false q1176) => q1174 q1182 :); have q1189 := (fun
           (q1184 : Oom.Holds false q1176) => have q1188 := (Oom.fuse_pos _ _ _ _ _ _ q1187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1181 q1184 :); (q1177 q1178 q1179 q1180 q1188 :) :);
           (Oom.pivot _ _ q1183 q1189 :)
         have q1191 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q20))
         have q1192 := Oom.FM.Forward.lift2 (Oom.Miss false q1176) _ _ (And.right q1191) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q622)
         let q1194 := Oom.L q21
         let q1195 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1194 q464)
         have q1204 := Oom.fuse_left _ _ _ _ _ _ q722 q1013 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1205 := Oom.fuse_cancel _ _ _ _ _ _ q1204 q1194 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1206 := Oom.fuse_both _ _ _ _ _ _ q1205 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
         have q1208 := Oom.fuse_left _ _ _ _ _ _ q722 q1175 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1209 := Oom.fuse_cancel _ _ _ _ _ _ q1208 q1194 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1210 := Oom.fuse_both _ _ _ _ _ _ q1209 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
         have q1213 := fun (q1193 : Oom.Miss true q788 → Oom.Miss true q1195 → Oom.Miss true q463 → False) (q1196 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1194 (Oom.dot
           (Int.ofNat 1) q1013 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1194 (Oom.dot (Int.ofNat 1) q1175 Oom.dotZ))) → False) (q1197 : Oom.Miss true q788) (q1198 : Oom.Miss true q463)
           (q1199 : Oom.Miss true q1016) (q1200 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1175 q464))) => have q1202 := (fun (q1201 : Oom.Miss true q1195) => q1193 q1197 q1201 q1198 :); have q1212 := (fun
           (q1203 : Oom.Holds true q1195) => have q1207 := (Oom.fuse_pos _ _ _ _ _ _ q1206 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1199 q1203 :); have q1211 := (Oom.fuse_pos _ _ _ _ _ _ q1210
           (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1200 q1203 :); (q1196 q1207 q1211 :) :); (Oom.pivot _ _ q1202 q1212 :)
         let q1215 := Oom.L q22
         let q1216 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1215 q464)
         have q1224 := Oom.fuse_left _ _ _ _ _ _ q722 q1194 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1225 := Oom.fuse_cancel _ _ _ _ _ _ q1224 q1215 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1226 := Oom.fuse_both _ _ _ _ _ _ q1225 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
         have q1230 := fun (q1214 : Oom.Miss true q788 → Oom.Miss true q1216 → False) (q1217 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1215 (Oom.dot (Int.ofNat 1) q1194 Oom.dotZ))) → Oom.Miss false (Oom.dot
           (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1215 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q1218 : Oom.Miss true q788) (q1219 : Oom.Miss true q1195) (q1220 : Oom.Miss true q463) => have q1222 := (fun
           (q1221 : Oom.Miss true q1216) => q1214 q1218 q1221 :); have q1229 := (fun (q1223 : Oom.Holds true q1216) => have q1227 := (Oom.fuse_pos _ _ _ _ _ _ q1226 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) false _ q1219 q1223 :); (q1217 q1227 (@Oom.fuse_pos _ _ _ _ q1216 q463 (@Oom.fuse_both _ _ _ _ _ q462 (@Oom.fuse_cancel _ _ _ _ q464 q462 q1142 q1215 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
           (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1220 q1223) :) :); (Oom.pivot _ _ q1222 q1229 :)
         let q1232 := Oom.L q23
         let q1233 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1232 q464)
         have q1239 := Oom.fuse_left _ _ _ _ _ _ q722 q784 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1240 := Oom.fuse_cancel _ _ _ _ _ _ q1239 q1232 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1241 := Oom.fuse_both _ _ _ _ _ _ q1240 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
         have q1243 := Oom.fuse_left _ _ _ _ _ _ q722 q1215 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1244 := Oom.fuse_cancel _ _ _ _ _ _ q1243 q1232 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1245 := Oom.fuse_both _ _ _ _ _ _ q1244 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
         have q1249 := fun (q1231 : Oom.Miss true q1233 → False) (q1234 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1232 (Oom.dot (Int.ofNat 1) q784 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
           (Oom.dot (Int.negSucc 0) q1232 (Oom.dot (Int.ofNat 1) q1215 Oom.dotZ))) → False) (q1235 : Oom.Miss true q788) (q1236 : Oom.Miss true q1216) => have q1247 := (fun (q1238 : Oom.Holds true q1233) =>
           have q1242 := (Oom.fuse_pos _ _ _ _ _ _ q1241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1235 q1238 :); have q1246 := (Oom.fuse_pos _ _ _ _ _ _ q1245 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) false _ q1236 q1238 :); (q1234 q1242 q1246 :) :); (Oom.pivot _ _ (fun (q1237 : Oom.Miss true q1233) => q1231 q1237) q1247 :)
         have q1253 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q23))
         have q1254 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q22))
         have q1256 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q21))
         have q1261 := fun (q1258 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1155 (Oom.dot (Int.ofNat 1) q1130 (Oom.dot (Int.ofNat 1) q1095 Oom.dotZ))))) (q1259 : Oom.Miss false (Oom.dot
           (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1155 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q19)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1155 _ _ _
           (@Oom.Order.step _ _ q1095 q1130 _ _ rfl) rfl) q1258) q1259
         have q1262 := @And.left (Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1130 (Oom.dot 1 (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1130 (Oom.dot 1 q176 Oom.dotZ))) → False) ((Oom.Miss false
           (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1130 (Oom.dot 1 (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 q176 Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1130
           (Oom.dot 1 q176 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 (Oom.L 1) Oom.dotZ)) → False)) (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q18))
         have q1268 := fun (q1265 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q992 (Oom.dot (Int.ofNat 1) q970 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q1266 : Oom.Miss false (Oom.dot
           (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q992 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q15 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q992 _ _ _ (@Oom.Order.step _ _ _ q970 _ _ rfl) rfl) q1265) q1266
         have q1272 := @Eq.refl ℕ (Nat.card (Fin n) * width (Fin w → Bool))
         have q1274 := fun (q1270 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q945 (Oom.dot (Int.ofNat 1) q842 q762)))) (q1271 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
           (Int.negSucc 0) q945 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ q1272) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q945 _ _ _ (@Oom.Order.step _ _ q513 q842 _ q762 rfl) rfl) q1270) q1271
         have q1280 := fun (q1277 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q759 (Oom.dot (Int.ofNat 1) q736 q762)))) (q1278 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
           (Int.negSucc 0) q759 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q735 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q759 _ _ _ (@Oom.Order.step _ _ q513 q736 _ q762 rfl) rfl) q1277) q1278
         have q1282 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
         let q1290 := Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot (Int.ofNat 1) q176 q156)
         have q1298 := Oom.fuse_cancel _ _ _ _ _ _ q201 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1299 := Oom.fuse_cancel _ _ _ _ _ _ q1298 q176 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1300 := Oom.fuse_both _ _ _ _ _ _ q1299 Oom.dotU (Int.ofNat 0) (Int.negSucc 21) (Int.negSucc 0) rfl
         have q1303 := fun (q1289 : Oom.Miss false q83 → Oom.Miss false q157 → Oom.Miss true q159 → Oom.Miss true q1290 → False) (q1291 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q176 q153)) → False)
           (q1292 : Oom.Miss false q83) (q1293 : Oom.Miss false q157) (q1294 : Oom.Miss true q159) => have q1296 := (fun (q1295 : Oom.Miss true q1290) => q1289 q1292 q1293 q1294 q1295 :); have q1302 := (fun (q1297 : Oom.Holds true q1290) =>
           have q1301 := (Oom.fuse_pos _ _ _ _ _ _ q1300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1297 :); (q1291 q1301 :) :); (Oom.pivot _ _ q1296 q1302 :)
         let q1306 := Oom.dot (Int.ofNat 1) (Oom.L 1) q156
         have q1315 := Oom.fuse_left _ _ _ _ _ _ q113 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1316 := Oom.fuse_cancel _ _ _ _ _ _ q1315 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1317 := Oom.fuse_both _ _ _ _ _ _ q1316 Oom.dotU (Int.negSucc 47) (Int.ofNat 0) (Int.negSucc 47) rfl
         have q1319 := Oom.fuse_cancel _ _ _ _ _ _ q885 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1320 := Oom.fuse_both _ _ _ _ _ _ q1319 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) rfl
         have q1324 := fun (q1304 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q1305 : Oom.Miss false q83 → Oom.Miss false q157 → Oom.Miss true (Oom.dot (Int.negSucc 47) Oom.dotU
           (Oom.dot (Int.ofNat 1) (Oom.L 1) q158)) → Oom.Miss true q159 → Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU q1306) → Oom.Miss true q1290 → False) (q1307 : Oom.Miss false q83) (q1308 : Oom.Miss false q157)
           (q1309 : Oom.Miss true q159) (q1310 : Oom.Miss true q1290) => have q1312 := (fun (q1311 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q1304 q1311 :);
           have q1314 := (Oom.weaken true true (Int.negSucc 47) (Int.negSucc 46) q158 rfl q1309 :); have q1321 := (Oom.weaken true false (Int.negSucc 21) (Int.negSucc 0) q156 rfl q1308 :); have q1323 := (fun (q1313 : Oom.Holds false
           (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q1318 := (Oom.fuse_pos _ _ _ _ _ _ q1317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1314 q1313 :);
           have q1322 := (Oom.fuse_pos _ _ _ _ _ _ q1320 rfl rfl rfl true _ q1321 q1313 :); (q1305 q1307 q1308 q1318 q1309 q1322 q1310 :) :); (Oom.pivot _ _ q1312 q1323 :)
         let q1326 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q213 q156)
         have q1337 := Oom.fuse_right _ _ _ _ _ _ q44 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1338 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1339 := Oom.fuse_both _ _ _ _ _ _ q1338 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q1341 := Oom.fuse_right _ _ _ _ _ _ q113 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1342 := Oom.fuse_left _ _ _ _ _ _ q1341 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1343 := Oom.fuse_cancel _ _ _ _ _ _ q1342 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1344 := Oom.fuse_both _ _ _ _ _ _ q1343 Oom.dotU (Int.negSucc 47) (Int.ofNat 0) (Int.negSucc 47) (@Eq.refl ℤ (Int.negSucc 47))
         have q1346 := Oom.fuse_left _ _ _ _ _ _ q1337 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1347 := Oom.fuse_cancel _ _ _ _ _ _ q1346 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1348 := Oom.fuse_both _ _ _ _ _ _ q1347 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) rfl
         have q1350 := Oom.fuse_left _ _ _ _ _ _ q1337 q176 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1351 := Oom.fuse_cancel _ _ _ _ _ _ q1350 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1352 := Oom.fuse_both _ _ _ _ _ _ q1351 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
         have q1354 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 46)
         have q1355 := Oom.fuse_cancel _ _ _ _ _ _ q1354 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1356 := Oom.fuse_cancel _ _ _ _ _ _ q1355 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1357 := Oom.fuse_both _ _ _ _ _ _ q1356 Oom.dotU (Int.negSucc 45) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q1361 := fun (q1325 : Oom.Miss false q1326 → False) (q1327 : Oom.Miss false q83 → Oom.Miss false q218 → Oom.Miss true (Oom.dot (Int.negSucc 47) Oom.dotU q219) → Oom.Miss true (Oom.dot
           (Int.negSucc 46) Oom.dotU q220) → Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU q221) → Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU q222) → Oom.Miss true (Oom.dot (Int.negSucc 45) Oom.dotU q223) → False)
           (q1328 : Oom.Miss false q83) (q1329 : Oom.Miss false q157) (q1330 : Oom.Miss true (Oom.dot (Int.negSucc 47) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) q158))) (q1331 : Oom.Miss true q159) (q1332 : Oom.Miss true (Oom.dot
           (Int.negSucc 21) Oom.dotU q1306)) (q1333 : Oom.Miss true q1290) => have q1335 := (fun (q1334 : Oom.Miss false q1326) => q1325 q1334 :); have q1360 := (fun (q1336 : Oom.Holds false q1326) =>
           have q1340 := (Oom.fuse_pos _ _ _ _ _ _ q1339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1329 q1336 :); have q1345 := (Oom.fuse_pos _ _ _ _ _ _ q1344 rfl rfl rfl true _ q1330 q1336 :);
           have q1349 := (Oom.fuse_pos _ _ _ _ _ _ q1348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1332 q1336 :); have q1353 := (Oom.fuse_pos _ _ _ _ _ _ q1352 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) true _ q1333 q1336 :); have q1358 := (Oom.fuse_pos _ _ _ _ _ _ q1357 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1336 :); (q1327 q1328 q1340 q1345 (@Oom.fuse_pos _ _ _ _ q1326 q159
           (@Oom.fuse_both _ _ _ q220 _ q158 (@Oom.fuse_cancel _ _ _ q82 q156 q158 q1341 q213 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) _ _ q1331 q1336) q1349 q1353 q1358 :) :); (Oom.pivot _ _ q1335 q1360 :)
         have q1362 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q3))
         have q1365 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width (ι × α) + width (Fin n)))
         have q1367 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin n))
         let q1369 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q121 (Oom.dot (Int.negSucc 0) q104 Oom.dotZ))
         have q1377 := Oom.fuse_right _ _ _ _ _ _ q44 q104 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1378 := Oom.fuse_cancel _ _ _ _ _ _ q1377 q121 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1379 := Oom.fuse_both _ _ _ _ _ _ q1378 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
         have q1381 := Oom.fuse_right _ _ _ _ _ _ q113 q104 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1382 := Oom.fuse_cancel _ _ _ _ _ _ q1381 q121 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1383 := Oom.fuse_both _ _ _ _ _ _ q1382 Oom.dotU (Int.negSucc 46) (Int.ofNat 0) (Int.negSucc 46) (@Eq.refl ℤ (Int.negSucc 46))
         have q1386 := fun (q1368 : Oom.Miss false q1369 → False) (q1370 : Oom.Miss false q83 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q121 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU
           (Oom.dot (Int.negSucc 0) q121 q82)) → False) (q1371 : Oom.Miss false q83) (q1372 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q104 Oom.dotZ))) (q1373 : Oom.Miss true (Oom.dot
           (Int.negSucc 46) Oom.dotU (Oom.dot (Int.negSucc 0) q104 q82))) => have q1375 := (fun (q1374 : Oom.Miss false q1369) => q1368 q1374 :); have q1385 := (fun (q1376 : Oom.Holds false q1369) =>
           have q1380 := (Oom.fuse_pos _ _ _ _ _ _ q1379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1372 q1376 :); have q1384 := (Oom.fuse_pos _ _ _ _ _ _ q1383 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) true _ q1373 q1376 :); (q1370 q1371 q1380 q1384 :) :); (Oom.pivot _ _ q1375 q1385 :)
         have q1389 := fun (q1387 : Oom.Miss false q1369) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@width_fin n))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q104 q121 _ _ rfl) q1387)
         let q1391 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q137 (Oom.dot (Int.negSucc 0) q121 Oom.dotZ))
         have q1399 := Oom.fuse_right _ _ _ _ _ _ q44 q121 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1400 := Oom.fuse_cancel _ _ _ _ _ _ q1399 q137 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1401 := Oom.fuse_both _ _ _ _ _ _ q1400 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q1403 := Oom.fuse_right _ _ _ _ _ _ q113 q121 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1404 := Oom.fuse_cancel _ _ _ _ _ _ q1403 q137 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1405 := Oom.fuse_both _ _ _ _ _ _ q1404 Oom.dotU (Int.negSucc 46) (Int.ofNat 0) (Int.negSucc 46) (@Eq.refl ℤ (Int.negSucc 46))
         have q1408 := fun (q1390 : Oom.Miss false q1391 → False) (q1392 : Oom.Miss false q83 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q694) → Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot
           (Int.negSucc 0) q137 q82)) → False) (q1393 : Oom.Miss false q83) (q1394 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q121 Oom.dotZ))) (q1395 : Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU
           (Oom.dot (Int.negSucc 0) q121 q82))) => have q1397 := (fun (q1396 : Oom.Miss false q1391) => q1390 q1396 :); have q1407 := (fun (q1398 : Oom.Holds false q1391) => have q1402 := (Oom.fuse_pos _ _ _ _ _ _ q1401 (@Eq.refl Bool true)
           (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1394 q1398 :); have q1406 := (Oom.fuse_pos _ _ _ _ _ _ q1405 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1395 q1398 :); (q1392 q1393 q1402 q1406 :) :);
           (Oom.pivot _ _ q1397 q1407 :)
         let q1410 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L w) q694)
         have q1418 := Oom.fuse_right _ _ _ _ _ _ q113 q137 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1419 := Oom.fuse_cancel _ _ _ _ _ _ q1418 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1420 := Oom.fuse_both _ _ _ _ _ _ q1419 Oom.dotU (Int.negSucc 46) (Int.ofNat 0) (Int.negSucc 46) (@Eq.refl ℤ (Int.negSucc 46))
         have q1422 := Oom.fuse_cancel _ _ _ _ _ _ q699 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1423 := Oom.fuse_both _ _ _ _ _ _ q1422 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q1426 := fun (q1409 : Oom.Miss false q1410 → False) (q1411 : Oom.Miss false q83 → Oom.Miss false q157 → Oom.Miss true q159 → False) (q1412 : Oom.Miss false q83) (q1413 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q694))
           (q1414 : Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.negSucc 0) q137 q82))) => have q1416 := (fun (q1415 : Oom.Miss false q1410) => q1409 q1415 :); have q1425 := (fun (q1417 : Oom.Holds false q1410) =>
           have q1421 := (Oom.fuse_pos _ _ _ _ _ _ q1420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1414 q1417 :); have q1424 := (Oom.fuse_pos _ _ _ _ _ _ q1423 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) false _ q1413 q1417 :); (q1411 q1412 q1424 q1421 :) :); (Oom.pivot _ _ q1416 q1425 :)
         have q1432 := Oom.fuse_left _ _ _ _ _ _ q699 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1433 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q176 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1434 := Oom.fuse_both _ _ _ _ _ _ q1433 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
         have q1438 := fun (q1427 : Oom.Miss false q695 → False) (q1428 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q176 q153)) → False) (q1429 : Oom.Miss false q1410) => have q1436 := (fun
           (q1431 : Oom.Holds false q695) => have q1435 := (Oom.fuse_pos _ _ _ _ _ _ q1434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1429 q1431 :); (q1428 q1435 :) :);
           (Oom.pivot _ _ (fun (q1430 : Oom.Miss false q695) => q1427 q1430) q1436 :)
         have q1439 := Oom.combine _ _ _ q1438 q698 (Oom.Laws.L_leRow _ _ hw)
         let q1443 := Oom.dot (Int.negSucc 21) Oom.dotU q85
         have q1450 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1451 := Oom.fuse_both _ _ _ _ _ _ q1450 Oom.dotU (Int.negSucc 0) (Int.negSucc 21) (Int.negSucc 0) rfl
         have q1455 := fun (q1442 : Oom.Miss true q1443 → False) (q1444 : Oom.Miss false q83 → Oom.Miss true q69 → Oom.Miss true q86 → Oom.Miss true q87 → False) (q1445 : Oom.Miss true q69) (q1446 : Oom.Miss true q86)
           (q1447 : Oom.Miss true q87) => have q1453 := (fun (q1449 : Oom.Holds true q1443) => have q1452 := (Oom.fuse_pos _ _ _ _ _ _ q1451 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1449 :);
           (q1444 q1452 q1445 q1446 q1447 :) :); (Oom.pivot _ _ (fun (q1448 : Oom.Miss true q1443) => q1442 q1448) q1453 :)
         let q1457 := Oom.dot (Int.negSucc 21) Oom.dotU q328
         let q1459 := Oom.dot (Int.negSucc 46) Oom.dotU q156
         let q1460 := Oom.dot (Int.negSucc 0) (Oom.L w) q85
         let q1461 := Oom.dot (Int.negSucc 21) Oom.dotU q1460
         have q1466 := Oom.fuse_both _ _ _ _ _ _ q663 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1467 := Oom.fuse_cancel _ _ _ _ _ _ q1466 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1468 := Oom.fuse_both _ _ _ _ _ _ q1467 Oom.dotU (Int.negSucc 21) (Int.negSucc 21) (Int.negSucc 21) rfl
         have q1470 := Oom.fuse_cancel _ _ _ _ _ _ q528 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1471 := Oom.fuse_both _ _ _ _ _ _ q1470 Oom.dotU (Int.negSucc 46) (Int.negSucc 21) (Int.negSucc 68) rfl
         have q1475 := fun (q1456 : Oom.Miss true q1443 → Oom.Miss true q1457 → False) (q1458 : Oom.Miss true q1459 → Oom.Miss true q1461 → Oom.Miss true q1443 → False) (q1462 : Oom.Miss true q1443) => have q1464 := (fun
           (q1463 : Oom.Miss true q1457) => q1456 q1462 q1463 :); have q1472 := (Oom.weaken true true (Int.negSucc 68) (Int.negSucc 21) q85 rfl q1462 :); have q1474 := (fun (q1465 : Oom.Holds true q1457) =>
           have q1469 := (Oom.fuse_pos _ _ _ _ _ _ q1468 rfl rfl rfl true _ q1462 q1465 :); have q1473 := (Oom.fuse_pos _ _ _ _ _ _ q1471 rfl rfl rfl true _ q1472 q1465 :); (q1458 q1473 q1469 q1462 :) :); (Oom.pivot _ _ q1464 q1474 :)
         let q1477 := Oom.dot (Int.negSucc 21) Oom.dotU q326
         let q1478 := Oom.dot (Int.negSucc 45) Oom.dotU q328
         have q1488 := fun (q1476 : Oom.Miss true q1443 → Oom.Miss true q1477 → Oom.Miss true q1478 → False) (q1479 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q176 q153)) → False) (q1480 : Oom.Miss true q1443)
           (q1481 : Oom.Miss true q1457) => have q1483 := (Oom.weaken true true (Int.negSucc 45) (Int.negSucc 21) q328 rfl q1481 :); have q1484 := (fun (q1482 : Oom.Miss true q1477) => q1476 q1480 q1482 q1483 :); have q1487 := (fun
           (q1485 : Oom.Holds true q1477) => q1479 (@Oom.fuse_pos _ _ _ _ q1477 q1457 (@Oom.fuse_both _ _ _ _ q326 q328 (@Oom.fuse_cancel _ _ _ q153 q85 q328 q529 q176 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 21)))
           (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1481 q1485) :); (Oom.pivot _ _ q1484 q1487 :)
         have q1497 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 48)
         have q1498 := Oom.fuse_cancel _ _ _ _ _ _ q1497 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1499 := Oom.fuse_both _ _ _ _ _ _ q1498 Oom.dotU (Int.negSucc 47) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q1504 := fun (q1489 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q1490 : Oom.Miss true (Oom.dot (Int.negSucc 47) Oom.dotU (Oom.dot (Int.ofNat 1)
           (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU q324) → Oom.Miss true q1477 → Oom.Miss true q1478 → Oom.Miss true q86 → False) (q1491 : Oom.Miss true q1443) (q1492 : Oom.Miss true q1477)
           (q1493 : Oom.Miss true q1478) => have q1495 := (fun (q1494 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q1489 q1494 :); have q1501 := (Oom.weaken true true (Int.negSucc 23)
           (Int.negSucc 21) q85 rfl q1491 :); have q1503 := (fun (q1496 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q1500 := (Oom.fuse_pos _ _ _ _ _ _ q1499 rfl rfl rfl true _
           (Oom.miss_neg true (Int.negSucc 0) rfl) q1496 :); (q1490 q1500 (@Oom.fuse_pos _ _ _ _ _ q1443 (@Oom.fuse_both _ _ _ q324 _ q85 (@Oom.fuse_cancel _ _ _ q85 _ q85 q424 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
           (Int.negSucc 21))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1491 q1496) q1492 q1493 q1501 :) :); (Oom.pivot _ _ q1495 q1503 :)
         let q1507 := Oom.dot (Int.negSucc 47) Oom.dotU q221
         let q1508 := Oom.dot (Int.negSucc 46) Oom.dotU q217
         let q1509 := Oom.dot (Int.negSucc 21) Oom.dotU q325
         let q1510 := Oom.dot (Int.negSucc 21) Oom.dotU q327
         have q1518 := Oom.fuse_cancel _ _ _ _ _ _ q165 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1519 := Oom.fuse_both _ _ _ _ _ _ q1518 Oom.dotU (Int.negSucc 46) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q1521 := Oom.fuse_cancel _ _ _ _ _ _ q432 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1522 := Oom.fuse_both _ _ _ _ _ _ q1521 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) rfl
         have q1524 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.negSucc 47) (Int.ofNat 0) (Int.negSucc 47) rfl
         have q1526 := Oom.fuse_cancel _ _ _ _ _ _ q425 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1527 := Oom.fuse_both _ _ _ _ _ _ q1526 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) rfl
         have q1529 := Oom.fuse_cancel _ _ _ _ _ _ q439 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1530 := Oom.fuse_both _ _ _ _ _ _ q1529 Oom.dotU (Int.negSucc 45) (Int.ofNat 0) (Int.negSucc 45) rfl
         have q1534 := fun (q1505 : Oom.Miss false q215 → False) (q1506 : Oom.Miss true q1507 → Oom.Miss true q1508 → Oom.Miss true q1509 → Oom.Miss true q1510 → Oom.Miss true (Oom.dot
           (Int.negSucc 45) Oom.dotU q329) → Oom.Miss true q86 → False) (q1511 : Oom.Miss true (Oom.dot (Int.negSucc 47) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q1512 : Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU q324))
           (q1513 : Oom.Miss true q1477) (q1514 : Oom.Miss true q1478) (q1515 : Oom.Miss true q86) => have q1532 := (fun (q1517 : Oom.Holds false q215) => have q1520 := (Oom.fuse_pos _ _ _ _ _ _ q1519 rfl rfl rfl true _ (Oom.miss_neg true
           (Int.negSucc 0) rfl) q1517 :); have q1523 := (Oom.fuse_pos _ _ _ _ _ _ q1522 rfl rfl rfl true _ q1513 q1517 :); have q1525 := (Oom.fuse_pos _ _ _ _ _ _ q1524 rfl rfl rfl true _ q1511 q1517 :);
           have q1528 := (Oom.fuse_pos _ _ _ _ _ _ q1527 rfl rfl rfl true _ q1512 q1517 :); have q1531 := (Oom.fuse_pos _ _ _ _ _ _ q1530 rfl rfl rfl true _ q1514 q1517 :); (q1506 q1525 q1520 q1528 q1523 q1531 q1515 :) :);
           (Oom.pivot _ _ (fun (q1516 : Oom.Miss false q215) => q1505 q1516) q1532 :)
         let q1537 := Oom.dot (Int.ofNat 1) q513 q223
         let q1538 := Oom.dot (Int.negSucc 45) Oom.dotU q1537
         let q1539 := Oom.dot (Int.negSucc 45) Oom.dotU (Oom.dot (Int.ofNat 1) q513 q222)
         have q1548 := Oom.fuse_left _ _ _ _ _ _ q529 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1549 := Oom.fuse_cancel _ _ _ _ _ _ q1548 q513 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1550 := Oom.fuse_both _ _ _ _ _ _ q1549 Oom.dotU (Int.negSucc 45) (Int.ofNat 0) (Int.negSucc 45) rfl
         have q1553 := Oom.fuse_left _ _ _ _ _ _ q539 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1554 := Oom.fuse_cancel _ _ _ _ _ _ q1553 q513 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1555 := Oom.fuse_both _ _ _ _ _ _ q1554 Oom.dotU (Int.negSucc 45) (Int.ofNat 0) (Int.negSucc 45) rfl
         have q1560 := fun (q1535 : Oom.Miss false q514 → False) (q1536 : Oom.Miss true q1507 → Oom.Miss true q1508 → Oom.Miss true q1509 → Oom.Miss true q1510 → Oom.Miss true q1538 → Oom.Miss true (Oom.dot
           (Int.negSucc 23) Oom.dotU q762) → Oom.Miss true q1539 → False) (q1540 : Oom.Miss true q1507) (q1541 : Oom.Miss true q1508) (q1542 : Oom.Miss true q1509) (q1543 : Oom.Miss true q1510) (q1544 : Oom.Miss true (Oom.dot
           (Int.negSucc 45) Oom.dotU q329)) (q1545 : Oom.Miss true q86) => have q1552 := (Oom.weaken true true (Int.negSucc 45) (Int.negSucc 21) q327 rfl q1543 :); have q1558 := (fun (q1547 : Oom.Holds false q514) =>
           have q1551 := (Oom.fuse_pos _ _ _ _ _ _ q1550 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1544 q1547 :); have q1556 := (Oom.fuse_pos _ _ _ _ _ _ q1555 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) true _ q1552 q1547 :); (q1536 q1540 q1541 q1542 q1543 q1551 (@Oom.fuse_pos _ _ _ _ q514 q86 (@Oom.fuse_both _ _ _ q762 _ q85 (@Oom.fuse_cancel _ _ _ _ q85 q85 q528 q513 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
           (@Eq.refl ℤ (Int.negSucc 23))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1545 q1547) q1556 :) :); (Oom.pivot _ _ (fun (q1546 : Oom.Miss false q514) => q1535 q1546) q1558 :)
         let q1563 := Oom.dot (Int.ofNat 1) q513 q217
         let q1564 := Oom.dot (Int.negSucc 47) Oom.dotU (Oom.dot (Int.ofNat 1) q550 q1563)
         have q1574 := Oom.fuse_left _ _ _ _ _ _ q231 q513 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1575 := Oom.fuse_cancel _ _ _ _ _ _ q1574 q550 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1576 := Oom.fuse_both _ _ _ _ _ _ q1575 Oom.dotU (Int.negSucc 47) (Int.ofNat 24) (Int.negSucc 23) rfl
         have q1580 := fun (q1561 : Oom.Miss false q551 → False) (q1562 : Oom.Miss true q1507 → Oom.Miss true q1508 → Oom.Miss true q1509 → Oom.Miss true q1510 → Oom.Miss true q1538 → Oom.Miss true q1564 → Oom.Miss true q1539 → False)
           (q1565 : Oom.Miss true q1507) (q1566 : Oom.Miss true q1508) (q1567 : Oom.Miss true q1509) (q1568 : Oom.Miss true q1510) (q1569 : Oom.Miss true q1538) (q1570 : Oom.Miss true (Oom.dot (Int.negSucc 23) Oom.dotU q762))
           (q1571 : Oom.Miss true q1539) => have q1578 := (fun (q1573 : Oom.Holds false q551) => have q1577 := (Oom.fuse_pos _ _ _ _ _ _ q1576 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1570 q1573 :);
           (q1562 q1565 q1566 q1567 q1568 q1569 q1577 q1571 :) :); (Oom.pivot _ _ (fun (q1572 : Oom.Miss false q551) => q1561 q1572) q1578 :)
         have q1592 := Oom.fuse_left _ _ _ _ _ _ q648 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1593 := Oom.fuse_left _ _ _ _ _ _ q1592 q513 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1594 := Oom.fuse_cancel _ _ _ _ _ _ q1593 q636 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1595 := Oom.fuse_both _ _ _ _ _ _ q1594 Oom.dotU (Int.negSucc 47) (Int.ofNat 2) (Int.negSucc 45) (@Eq.refl ℤ (Int.negSucc 45))
         have q1599 := fun (q1581 : Oom.Miss false q637 → False) (q1582 : Oom.Miss true q1507 → Oom.Miss true q1508 → Oom.Miss true q1509 → Oom.Miss true q1510 → Oom.Miss true q1538 → Oom.Miss true q1564 → Oom.Miss true (Oom.dot
           (Int.negSucc 47) Oom.dotU (Oom.dot (Int.ofNat 1) q636 q1563)) → False) (q1583 : Oom.Miss true q1507) (q1584 : Oom.Miss true q1508) (q1585 : Oom.Miss true q1509) (q1586 : Oom.Miss true q1510) (q1587 : Oom.Miss true q1538)
           (q1588 : Oom.Miss true q1564) (q1589 : Oom.Miss true q1539) => have q1597 := (fun (q1591 : Oom.Holds false q637) => have q1596 := (Oom.fuse_pos _ _ _ _ _ _ q1595 rfl rfl rfl true _ q1589 q1591 :);
           (q1582 q1583 q1584 q1585 q1586 q1587 q1588 q1596 :) :); (Oom.pivot _ _ (fun (q1590 : Oom.Miss false q637) => q1581 q1590) q1597 :)
         let q1601 := Oom.dot (Int.negSucc 48) Oom.dotU (Oom.dot (Int.ofNat 1) q709 q1563)
         have q1613 := Oom.fuse_right _ _ _ _ _ _ q485 q513 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1614 := Oom.fuse_left _ _ _ _ _ _ q1613 q550 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1615 := Oom.fuse_cancel _ _ _ _ _ _ q1614 q709 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1616 := Oom.fuse_both _ _ _ _ _ _ q1615 Oom.dotU (Int.ofNat 1) (Int.negSucc 48) (Int.negSucc 47) (@Eq.refl ℤ (Int.negSucc 47))
         have q1618 := Oom.fuse_left _ _ _ _ _ _ q1613 q636 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1619 := Oom.fuse_cancel _ _ _ _ _ _ q1618 q709 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1620 := Oom.fuse_both _ _ _ _ _ _ q1619 Oom.dotU (Int.ofNat 1) (Int.negSucc 48) (Int.negSucc 47) (@Eq.refl ℤ (Int.negSucc 47))
         have q1623 := fun (q1600 : Oom.Miss true q1507 → Oom.Miss true q1508 → Oom.Miss true q1509 → Oom.Miss true q1510 → Oom.Miss true q1538 → Oom.Miss true q1601 → False) (q1602 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
           (Int.negSucc 0) q709 (Oom.dot (Int.ofNat 1) q550 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q709 (Oom.dot (Int.ofNat 1) q636 Oom.dotZ))) → False) (q1603 : Oom.Miss true q1507)
           (q1604 : Oom.Miss true q1508) (q1605 : Oom.Miss true q1509) (q1606 : Oom.Miss true q1510) (q1607 : Oom.Miss true q1538) (q1608 : Oom.Miss true q1564) (q1609 : Oom.Miss true (Oom.dot (Int.negSucc 47) Oom.dotU (Oom.dot
           (Int.ofNat 1) q636 q1563))) => have q1611 := (fun (q1610 : Oom.Miss true q1601) => q1600 q1603 q1604 q1605 q1606 q1607 q1610 :); have q1622 := (fun (q1612 : Oom.Holds true q1601) =>
           have q1617 := (Oom.fuse_pos _ _ _ _ _ _ q1616 rfl rfl rfl false _ q1608 q1612 :); have q1621 := (Oom.fuse_pos _ _ _ _ _ _ q1620 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1609 q1612 :);
           (q1602 q1617 q1621 :) :); (Oom.pivot _ _ q1611 q1622 :)
         have q1634 := Oom.fuse_left _ _ _ _ _ _ q418 q513 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1635 := Oom.fuse_right _ _ _ _ _ _ q1634 q709 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1636 := Oom.fuse_cancel _ _ _ _ _ _ q1635 q736 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1637 := Oom.fuse_both _ _ _ _ _ _ q1636 Oom.dotU (Int.negSucc 48) (Int.ofNat 0) (Int.negSucc 48) (@Eq.refl ℤ (Int.negSucc 48))
         have q1641 := fun (q1624 : Oom.Miss false q737 → False) (q1625 : Oom.Miss true q1507 → Oom.Miss true q1508 → Oom.Miss true q1509 → Oom.Miss true q1510 → Oom.Miss true q1538 → Oom.Miss true (Oom.dot (Int.negSucc 48) Oom.dotU
           (Oom.dot (Int.ofNat 1) q736 q1563)) → False) (q1626 : Oom.Miss true q1507) (q1627 : Oom.Miss true q1508) (q1628 : Oom.Miss true q1509) (q1629 : Oom.Miss true q1510) (q1630 : Oom.Miss true q1538) (q1631 : Oom.Miss true q1601) =>
           have q1639 := (fun (q1633 : Oom.Holds false q737) => have q1638 := (Oom.fuse_pos _ _ _ _ _ _ q1637 rfl rfl rfl true _ q1631 q1633 :); (q1625 q1626 q1627 q1628 q1629 q1630 q1638 :) :);
           (Oom.pivot _ _ (fun (q1632 : Oom.Miss false q737) => q1624 q1632) q1639 :)
         let q1643 := Oom.dot (Int.negSucc 48) Oom.dotU (Oom.dot (Int.ofNat 1) q759 q217)
         have q1654 := Oom.fuse_left _ _ _ _ _ _ q485 q513 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1655 := Oom.fuse_left _ _ _ _ _ _ q1654 q736 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1656 := Oom.fuse_cancel _ _ _ _ _ _ q1655 q759 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1657 := Oom.fuse_both _ _ _ _ _ _ q1656 Oom.dotU (Int.ofNat 0) (Int.negSucc 48) (Int.negSucc 48) (@Eq.refl ℤ (Int.negSucc 48))
         have q1660 := Oom.fuse_cancel _ _ _ _ _ _ q485 q759 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1661 := Oom.fuse_both _ _ _ _ _ _ q1660 Oom.dotU (Int.negSucc 0) (Int.negSucc 48) (Int.negSucc 49) rfl
         have q1664 := fun (q1642 : Oom.Miss true q1643 → Oom.Miss true q1507 → Oom.Miss true q1508 → Oom.Miss true q1509 → Oom.Miss true q1510 → Oom.Miss true q1538 → False) (q1644 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
           (Int.negSucc 0) q759 (Oom.dot (Int.ofNat 1) q736 q762))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q759 Oom.dotZ)) → False) (q1645 : Oom.Miss true q1507) (q1646 : Oom.Miss true q1508)
           (q1647 : Oom.Miss true q1509) (q1648 : Oom.Miss true q1510) (q1649 : Oom.Miss true q1538) (q1650 : Oom.Miss true (Oom.dot (Int.negSucc 48) Oom.dotU (Oom.dot (Int.ofNat 1) q736 q1563))) => have q1652 := (fun
           (q1651 : Oom.Miss true q1643) => q1642 q1651 q1645 q1646 q1647 q1648 q1649 :); have q1659 := (Oom.weaken true true (Int.negSucc 49) (Int.negSucc 46) q217 rfl q1646 :); have q1663 := (fun (q1653 : Oom.Holds true q1643) =>
           have q1658 := (Oom.fuse_pos _ _ _ _ _ _ q1657 rfl rfl rfl false _ q1650 q1653 :); have q1662 := (Oom.fuse_pos _ _ _ _ _ _ q1661 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1659 q1653 :);
           (q1644 q1658 q1662 :) :); (Oom.pivot _ _ q1652 q1663 :)
         let q1667 := Oom.dot (Int.negSucc 48) Oom.dotU (Oom.dot (Int.ofNat 1) q784 q217)
         have q1676 := Oom.fuse_right _ _ _ _ _ _ q418 q759 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1677 := Oom.fuse_cancel _ _ _ _ _ _ q1676 q784 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1678 := Oom.fuse_both _ _ _ _ _ _ q1677 Oom.dotU (Int.negSucc 48) (Int.ofNat 0) (Int.negSucc 48) (@Eq.refl ℤ (Int.negSucc 48))
         have q1682 := fun (q1665 : Oom.Miss false q786 → False) (q1666 : Oom.Miss true q1667 → Oom.Miss true q1507 → Oom.Miss true q1508 → Oom.Miss true q1509 → Oom.Miss true q1510 → Oom.Miss true q1538 → False)
           (q1668 : Oom.Miss true q1643) (q1669 : Oom.Miss true q1507) (q1670 : Oom.Miss true q1508) (q1671 : Oom.Miss true q1509) (q1672 : Oom.Miss true q1510) (q1673 : Oom.Miss true q1538) => have q1680 := (fun
           (q1675 : Oom.Holds false q786) => have q1679 := (Oom.fuse_pos _ _ _ _ _ _ q1678 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1668 q1675 :); (q1666 q1679 q1669 q1670 q1671 q1672 q1673 :) :);
           (Oom.pivot _ _ (fun (q1674 : Oom.Miss false q786) => q1665 q1674) q1680 :)
         let q1685 := Oom.dot (Int.negSucc 47) Oom.dotU q217
         let q1686 := Oom.dot (Int.ofNat 1) (Oom.L 2) q217
         let q1687 := Oom.dot (Int.negSucc 47) Oom.dotU q1686
         have q1698 := Oom.fuse_left _ _ _ _ _ _ q297 q513 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1699 := Oom.fuse_cancel _ _ _ _ _ _ q1698 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1700 := Oom.fuse_both _ _ _ _ _ _ q1699 Oom.dotU (Int.negSucc 46) (Int.ofNat 1) (Int.negSucc 45) rfl
         have q1704 := fun (q1683 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) → False)
           (q1684 : Oom.Miss true q1667 → Oom.Miss true q1507 → Oom.Miss true q1685 → Oom.Miss true q1509 → Oom.Miss true q1510 → Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.ofNat 1)
           (Oom.L 2) q1537)) → Oom.Miss true q1687 → False) (q1688 : Oom.Miss true q1667) (q1689 : Oom.Miss true q1507) (q1690 : Oom.Miss true q1508) (q1691 : Oom.Miss true q1509) (q1692 : Oom.Miss true q1510)
           (q1693 : Oom.Miss true q1538) => have q1695 := (fun (q1694 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) => q1683 q1694 :); have q1697 := (Oom.weaken true true (Int.negSucc 47)
           (Int.negSucc 46) q217 rfl q1690 :); have q1703 := (fun (q1696 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) => have q1701 := (Oom.fuse_pos _ _ _ _ _ _ q1700 (@Eq.refl Bool true)
           (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1693 q1696 :); (q1684 q1688 q1689 q1697 q1691 q1692 q1701 (@Oom.fuse_pos _ _ _ q1687 _ q1508 (@Oom.fuse_both _ _ _ q1686 _ q217 (@Oom.fuse_cancel _ _ _ q217 _ q217 q418 _ _ _
           (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 46))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1690 q1696) :) :); (Oom.pivot _ _ q1695 q1703 :)
         have q1716 := Oom.fuse_left _ _ _ _ _ _ q854 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1717 := Oom.fuse_left _ _ _ _ _ _ q1716 q513 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1718 := Oom.fuse_left _ _ _ _ _ _ q1717 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1719 := Oom.fuse_cancel _ _ _ _ _ _ q1718 q842 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1720 := Oom.fuse_both _ _ _ _ _ _ q1719 Oom.dotU (Int.negSucc 46) (Int.ofNat 0) (Int.negSucc 46) rfl
         have q1724 := fun (q1705 : Oom.Miss false q843 → False) (q1706 : Oom.Miss true q1667 → Oom.Miss true q1507 → Oom.Miss true q1685 → Oom.Miss true q1509 → Oom.Miss true q1510 → Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU
           (Oom.dot (Int.ofNat 1) q842 (Oom.dot (Int.ofNat 1) (Oom.L 2) q1563))) → Oom.Miss true q1687 → False) (q1707 : Oom.Miss true q1667) (q1708 : Oom.Miss true q1507) (q1709 : Oom.Miss true q1685) (q1710 : Oom.Miss true q1509)
           (q1711 : Oom.Miss true q1510) (q1712 : Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2) q1537))) (q1713 : Oom.Miss true q1687) => have q1722 := (fun (q1715 : Oom.Holds false q843) =>
           have q1721 := (Oom.fuse_pos _ _ _ _ _ _ q1720 rfl rfl rfl true _ q1712 q1715 :); (q1706 q1707 q1708 q1709 q1710 q1711 q1721 q1713 :) :); (Oom.pivot _ _ (fun (q1714 : Oom.Miss false q843) => q1705 q1714) q1722 :)
         let q1726 := Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.ofNat 1) q945 q1686)
         have q1738 := Oom.fuse_right _ _ _ _ _ _ q1654 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1739 := Oom.fuse_left _ _ _ _ _ _ q1738 q842 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1740 := Oom.fuse_cancel _ _ _ _ _ _ q1739 q945 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q1741 := Oom.fuse_both _ _ _ _ _ _ q1740 Oom.dotU (Int.ofNat 0) (Int.negSucc 46) (Int.negSucc 46) (@Eq.refl ℤ (Int.negSucc 46))
         have q1743 := Oom.fuse_right _ _ _ _ _ _ q485 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1744 := Oom.fuse_cancel _ _ _ _ _ _ q1743 q945 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1745 := Oom.fuse_both _ _ _ _ _ _ q1744 Oom.dotU (Int.negSucc 0) (Int.negSucc 46) (Int.negSucc 47) rfl
         have q1748 := fun (q1725 : Oom.Miss true q1667 → Oom.Miss true q1507 → Oom.Miss true q1685 → Oom.Miss true q1509 → Oom.Miss true q1510 → Oom.Miss true q1726 → False) (q1727 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
           (Int.negSucc 0) q945 (Oom.dot (Int.ofNat 1) q842 q762))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q945 Oom.dotZ)) → False) (q1728 : Oom.Miss true q1667) (q1729 : Oom.Miss true q1507)
           (q1730 : Oom.Miss true q1685) (q1731 : Oom.Miss true q1509) (q1732 : Oom.Miss true q1510) (q1733 : Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.ofNat 1) q842 (Oom.dot (Int.ofNat 1) (Oom.L 2) q1563))))
           (q1734 : Oom.Miss true q1687) => have q1736 := (fun (q1735 : Oom.Miss true q1726) => q1725 q1728 q1729 q1730 q1731 q1732 q1735 :); have q1747 := (fun (q1737 : Oom.Holds true q1726) =>
           have q1742 := (Oom.fuse_pos _ _ _ _ _ _ q1741 rfl rfl rfl false _ q1733 q1737 :); have q1746 := (Oom.fuse_pos _ _ _ _ _ _ q1745 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1734 q1737 :);
           (q1727 q1742 q1746 :) :); (Oom.pivot _ _ q1736 q1747 :)
         have q1759 := Oom.fuse_left _ _ _ _ _ _ q418 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1760 := Oom.fuse_right _ _ _ _ _ _ q1759 q945 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1761 := Oom.fuse_cancel _ _ _ _ _ _ q1760 q970 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1762 := Oom.fuse_both _ _ _ _ _ _ q1761 Oom.dotU (Int.negSucc 46) (Int.ofNat 0) (Int.negSucc 46) (@Eq.refl ℤ (Int.negSucc 46))
         have q1766 := fun (q1749 : Oom.Miss false q971 → False) (q1750 : Oom.Miss true q1667 → Oom.Miss true q1507 → Oom.Miss true q1685 → Oom.Miss true q1509 → Oom.Miss true q1510 → Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU
           (Oom.dot (Int.ofNat 1) q970 q1686)) → False) (q1751 : Oom.Miss true q1667) (q1752 : Oom.Miss true q1507) (q1753 : Oom.Miss true q1685) (q1754 : Oom.Miss true q1509) (q1755 : Oom.Miss true q1510) (q1756 : Oom.Miss true q1726) =>
           have q1764 := (fun (q1758 : Oom.Holds false q971) => have q1763 := (Oom.fuse_pos _ _ _ _ _ _ q1762 rfl rfl rfl true _ q1756 q1758 :); (q1750 q1751 q1752 q1753 q1754 q1755 q1763 :) :);
           (Oom.pivot _ _ (fun (q1757 : Oom.Miss false q971) => q1749 q1757) q1764 :)
         let q1768 := Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.ofNat 1) q992 q217)
         have q1779 := Oom.fuse_left _ _ _ _ _ _ q485 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1780 := Oom.fuse_left _ _ _ _ _ _ q1779 q970 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1781 := Oom.fuse_cancel _ _ _ _ _ _ q1780 q992 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1782 := Oom.fuse_both _ _ _ _ _ _ q1781 Oom.dotU (Int.ofNat 0) (Int.negSucc 46) (Int.negSucc 46) (@Eq.refl ℤ (Int.negSucc 46))
         have q1786 := fun (q1767 : Oom.Miss true q1667 → Oom.Miss true q1507 → Oom.Miss true q1768 → Oom.Miss true q1685 → Oom.Miss true q1509 → Oom.Miss true q1510 → False) (q1769 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
           (Int.negSucc 0) q992 (Oom.dot (Int.ofNat 1) q970 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q992 Oom.dotZ)) → False) (q1770 : Oom.Miss true q1667)
           (q1771 : Oom.Miss true q1507) (q1772 : Oom.Miss true q1685) (q1773 : Oom.Miss true q1509) (q1774 : Oom.Miss true q1510) (q1775 : Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.ofNat 1) q970 q1686))) =>
           have q1777 := (fun (q1776 : Oom.Miss true q1768) => q1767 q1770 q1771 q1776 q1772 q1773 q1774 :); have q1785 := (fun (q1778 : Oom.Holds true q1768) =>
           have q1783 := (Oom.fuse_pos _ _ _ _ _ _ q1782 rfl rfl rfl false _ q1775 q1778 :); (q1769 q1783 (@Oom.fuse_pos _ _ _ _ q1768 q1685 (@Oom.fuse_both _ _ _ _ _ q217 (@Oom.fuse_cancel _ _ _ _ q217 q217 q485 q992 _ _ (@Eq.refl ℤ
           (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 47))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1772 q1778) :) :); (Oom.pivot _ _ q1777 q1785 :)
         let q1789 := Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.ofNat 1) q1013 q217)
         have q1799 := Oom.fuse_right _ _ _ _ _ _ q418 q992 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1800 := Oom.fuse_cancel _ _ _ _ _ _ q1799 q1013 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1801 := Oom.fuse_both _ _ _ _ _ _ q1800 Oom.dotU (Int.negSucc 46) (Int.ofNat 0) (Int.negSucc 46) (@Eq.refl ℤ (Int.negSucc 46))
         have q1804 := fun (q1787 : Oom.Miss false q1014 → False) (q1788 : Oom.Miss true q1667 → Oom.Miss true q1507 → Oom.Miss true q1789 → Oom.Miss true q1685 → Oom.Miss true q1509 → Oom.Miss true q1510 → False)
           (q1790 : Oom.Miss true q1667) (q1791 : Oom.Miss true q1507) (q1792 : Oom.Miss true q1768) (q1793 : Oom.Miss true q1685) (q1794 : Oom.Miss true q1509) (q1795 : Oom.Miss true q1510) => have q1797 := (fun
           (q1796 : Oom.Miss false q1014) => q1787 q1796 :); have q1803 := (fun (q1798 : Oom.Holds false q1014) => have q1802 := (Oom.fuse_pos _ _ _ _ _ _ q1801 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) true _ q1792 q1798 :); (q1788 q1790 q1791 q1802 q1793 q1794 q1795 :) :); (Oom.pivot _ _ q1797 q1803 :)
         have q1816 := Oom.fuse_left _ _ _ _ _ _ q1107 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1817 := Oom.fuse_cancel _ _ _ _ _ _ q1816 q1095 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1818 := Oom.fuse_both _ _ _ _ _ _ q1817 Oom.dotU (Int.negSucc 45) (Int.ofNat 24) (Int.negSucc 21) rfl
         have q1822 := fun (q1805 : Oom.Miss false q1096 → False) (q1806 : Oom.Miss true q1667 → Oom.Miss true q1507 → Oom.Miss true q1789 → Oom.Miss true q1685 → Oom.Miss true (Oom.dot (Int.negSucc 45) Oom.dotU (Oom.dot
           (Int.ofNat 1) q1095 q221)) → Oom.Miss true (Oom.dot (Int.negSucc 45) Oom.dotU (Oom.dot (Int.ofNat 1) q1095 q222)) → False) (q1807 : Oom.Miss true q1667) (q1808 : Oom.Miss true q1507) (q1809 : Oom.Miss true q1789)
           (q1810 : Oom.Miss true q1685) (q1811 : Oom.Miss true q1509) (q1812 : Oom.Miss true q1510) => have q1814 := (fun (q1813 : Oom.Miss false q1096) => q1805 q1813 :); have q1821 := (fun (q1815 : Oom.Holds false q1096) =>
           have q1819 := (Oom.fuse_pos _ _ _ _ _ _ q1818 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1811 q1815 :); (q1806 q1807 q1808 q1809 q1810 q1819 (@Oom.fuse_pos _ _ _ _ q1096 q1510
           (@Oom.fuse_both _ _ _ _ _ q327 (@Oom.fuse_cancel _ _ _ q222 q85 q327 q1553 q1095 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 21))) (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) _ _ q1812 q1815) :) :); (Oom.pivot _ _ q1814 q1821 :)
         let q1824 := Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.ofNat 1) q1130 (Oom.dot (Int.ofNat 1) q1095 q217))
         have q1835 := Oom.fuse_right _ _ _ _ _ _ q480 q1095 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1836 := Oom.fuse_cancel _ _ _ _ _ _ q1835 q1130 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1837 := Oom.fuse_both _ _ _ _ _ _ q1836 Oom.dotU (Int.ofNat 1) (Int.negSucc 46) (Int.negSucc 45) (@Eq.refl ℤ (Int.negSucc 45))
         have q1839 := Oom.fuse_right _ _ _ _ _ _ q242 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1840 := Oom.fuse_right _ _ _ _ _ _ q1839 q1095 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1841 := Oom.fuse_cancel _ _ _ _ _ _ q1840 q1130 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1842 := Oom.fuse_both _ _ _ _ _ _ q1841 Oom.dotU (Int.ofNat 1) (Int.negSucc 46) (Int.negSucc 45) (@Eq.refl ℤ (Int.negSucc 45))
         have q1845 := fun (q1823 : Oom.Miss true q1667 → Oom.Miss true q1507 → Oom.Miss true q1789 → Oom.Miss true q1824 → Oom.Miss true q1685 → False) (q1825 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1130
           (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1130 q177)) → False) (q1826 : Oom.Miss true q1667) (q1827 : Oom.Miss true q1507)
           (q1828 : Oom.Miss true q1789) (q1829 : Oom.Miss true q1685) (q1830 : Oom.Miss true (Oom.dot (Int.negSucc 45) Oom.dotU (Oom.dot (Int.ofNat 1) q1095 q221))) (q1831 : Oom.Miss true (Oom.dot (Int.negSucc 45) Oom.dotU (Oom.dot
           (Int.ofNat 1) q1095 q222))) => have q1833 := (fun (q1832 : Oom.Miss true q1824) => q1823 q1826 q1827 q1828 q1832 q1829 :); have q1844 := (fun (q1834 : Oom.Holds true q1824) => have q1838 := (Oom.fuse_pos _ _ _ _ _ _ q1837
           (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1830 q1834 :); have q1843 := (Oom.fuse_pos _ _ _ _ _ _ q1842 rfl rfl rfl false _ q1831 q1834 :); (q1825 q1838 q1843 :) :); (Oom.pivot _ _ q1833 q1844 :)
         let q1847 := Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.ofNat 1) q1155 q217)
         have q1857 := Oom.fuse_left _ _ _ _ _ _ q485 q1095 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1858 := Oom.fuse_left _ _ _ _ _ _ q1857 q1130 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1859 := Oom.fuse_cancel _ _ _ _ _ _ q1858 q1155 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q1860 := Oom.fuse_both _ _ _ _ _ _ q1859 Oom.dotU (Int.ofNat 0) (Int.negSucc 46) (Int.negSucc 46) (@Eq.refl ℤ (Int.negSucc 46))
         have q1864 := fun (q1846 : Oom.Miss true q1667 → Oom.Miss true q1507 → Oom.Miss true q1789 → Oom.Miss true q1847 → False) (q1848 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1155 (Oom.dot
           (Int.ofNat 1) q1130 (Oom.dot (Int.ofNat 1) q1095 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1155 Oom.dotZ)) → False) (q1849 : Oom.Miss true q1667) (q1850 : Oom.Miss true q1507)
           (q1851 : Oom.Miss true q1789) (q1852 : Oom.Miss true q1824) (q1853 : Oom.Miss true q1685) => have q1855 := (fun (q1854 : Oom.Miss true q1847) => q1846 q1849 q1850 q1851 q1854 :); have q1863 := (fun
           (q1856 : Oom.Holds true q1847) => have q1861 := (Oom.fuse_pos _ _ _ _ _ _ q1860 rfl rfl rfl false _ q1852 q1856 :); (q1848 q1861 (@Oom.fuse_pos _ _ _ _ q1847 q1685 (@Oom.fuse_both _ _ _ _ _ q217
           (@Oom.fuse_cancel _ _ _ _ q217 q217 q485 q1155 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 47))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1853 q1856) :) :);
           (Oom.pivot _ _ q1855 q1863 :)
         have q1874 := Oom.fuse_right _ _ _ _ _ _ q418 q1155 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1875 := Oom.fuse_cancel _ _ _ _ _ _ q1874 q1175 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1876 := Oom.fuse_both _ _ _ _ _ _ q1875 Oom.dotU (Int.negSucc 46) (Int.ofNat 0) (Int.negSucc 46) (@Eq.refl ℤ (Int.negSucc 46))
         have q1879 := fun (q1865 : Oom.Miss false q1176 → False) (q1866 : Oom.Miss true q1667 → Oom.Miss true q1507 → Oom.Miss true q1789 → Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.ofNat 1) q1175 q217)) → False)
           (q1867 : Oom.Miss true q1667) (q1868 : Oom.Miss true q1507) (q1869 : Oom.Miss true q1789) (q1870 : Oom.Miss true q1847) => have q1872 := (fun (q1871 : Oom.Miss false q1176) => q1865 q1871 :); have q1878 := (fun
           (q1873 : Oom.Holds false q1176) => have q1877 := (Oom.fuse_pos _ _ _ _ _ _ q1876 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1870 q1873 :); (q1866 q1867 q1868 q1869 q1877 :) :);
           (Oom.pivot _ _ q1872 q1878 :)
         let q1881 := Oom.dot (Int.negSucc 47) Oom.dotU (Oom.dot (Int.ofNat 1) q1194 q217)
         have q1890 := Oom.fuse_left _ _ _ _ _ _ q485 q1013 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1891 := Oom.fuse_cancel _ _ _ _ _ _ q1890 q1194 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1892 := Oom.fuse_both _ _ _ _ _ _ q1891 Oom.dotU (Int.ofNat 1) (Int.negSucc 47) (Int.negSucc 46) (@Eq.refl ℤ (Int.negSucc 46))
         have q1894 := Oom.fuse_left _ _ _ _ _ _ q485 q1175 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1895 := Oom.fuse_cancel _ _ _ _ _ _ q1894 q1194 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1896 := Oom.fuse_both _ _ _ _ _ _ q1895 Oom.dotU (Int.ofNat 1) (Int.negSucc 47) (Int.negSucc 46) (@Eq.refl ℤ (Int.negSucc 46))
         have q1899 := fun (q1880 : Oom.Miss true q1667 → Oom.Miss true q1881 → Oom.Miss true q1507 → False) (q1882 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1194 (Oom.dot
           (Int.ofNat 1) q1013 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1194 (Oom.dot (Int.ofNat 1) q1175 Oom.dotZ))) → False) (q1883 : Oom.Miss true q1667) (q1884 : Oom.Miss true q1507)
           (q1885 : Oom.Miss true q1789) (q1886 : Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.ofNat 1) q1175 q217))) => have q1888 := (fun (q1887 : Oom.Miss true q1881) => q1880 q1883 q1887 q1884 :); have q1898 := (fun
           (q1889 : Oom.Holds true q1881) => have q1893 := (Oom.fuse_pos _ _ _ _ _ _ q1892 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1885 q1889 :); have q1897 := (Oom.fuse_pos _ _ _ _ _ _ q1896
           (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1886 q1889 :); (q1882 q1893 q1897 :) :); (Oom.pivot _ _ q1888 q1898 :)
         let q1901 := Oom.dot (Int.negSucc 48) Oom.dotU (Oom.dot (Int.ofNat 1) q1215 q217)
         have q1909 := Oom.fuse_left _ _ _ _ _ _ q485 q1194 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1910 := Oom.fuse_cancel _ _ _ _ _ _ q1909 q1215 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1911 := Oom.fuse_both _ _ _ _ _ _ q1910 Oom.dotU (Int.ofNat 1) (Int.negSucc 48) (Int.negSucc 47) (@Eq.refl ℤ (Int.negSucc 47))
         have q1915 := fun (q1900 : Oom.Miss true q1667 → Oom.Miss true q1901 → False) (q1902 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1215 (Oom.dot (Int.ofNat 1) q1194 Oom.dotZ))) → Oom.Miss false (Oom.dot
           (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1215 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q1903 : Oom.Miss true q1667) (q1904 : Oom.Miss true q1881) (q1905 : Oom.Miss true q1507) => have q1907 := (fun
           (q1906 : Oom.Miss true q1901) => q1900 q1903 q1906 :); have q1914 := (fun (q1908 : Oom.Holds true q1901) => have q1912 := (Oom.fuse_pos _ _ _ _ _ _ q1911 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) false _ q1904 q1908 :); (q1902 q1912 (@Oom.fuse_pos _ _ _ _ q1901 q1507 (@Oom.fuse_both _ _ _ _ _ q221 (@Oom.fuse_cancel _ _ _ _ q217 q221 q480 q1215 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
           (Int.negSucc 47))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1905 q1908) :) :); (Oom.pivot _ _ q1907 q1914 :)
         let q1917 := Oom.dot (Int.negSucc 49) Oom.dotU (Oom.dot (Int.ofNat 1) q1232 q217)
         have q1923 := Oom.fuse_left _ _ _ _ _ _ q485 q784 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1924 := Oom.fuse_cancel _ _ _ _ _ _ q1923 q1232 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1925 := Oom.fuse_both _ _ _ _ _ _ q1924 Oom.dotU (Int.ofNat 1) (Int.negSucc 49) (Int.negSucc 48) (@Eq.refl ℤ (Int.negSucc 48))
         have q1927 := Oom.fuse_left _ _ _ _ _ _ q485 q1215 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1928 := Oom.fuse_cancel _ _ _ _ _ _ q1927 q1232 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1929 := Oom.fuse_both _ _ _ _ _ _ q1928 Oom.dotU (Int.ofNat 1) (Int.negSucc 49) (Int.negSucc 48) (@Eq.refl ℤ (Int.negSucc 48))
         have q1933 := fun (q1916 : Oom.Miss true q1917 → False) (q1918 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1232 (Oom.dot (Int.ofNat 1) q784 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
           (Oom.dot (Int.negSucc 0) q1232 (Oom.dot (Int.ofNat 1) q1215 Oom.dotZ))) → False) (q1919 : Oom.Miss true q1667) (q1920 : Oom.Miss true q1901) => have q1931 := (fun (q1922 : Oom.Holds true q1917) =>
           have q1926 := (Oom.fuse_pos _ _ _ _ _ _ q1925 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1919 q1922 :); have q1930 := (Oom.fuse_pos _ _ _ _ _ _ q1929 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) false _ q1920 q1922 :); (q1918 q1926 q1930 :) :); (Oom.pivot _ _ (fun (q1921 : Oom.Miss true q1917) => q1916 q1921) q1931 :)
         have q1934 := Oom.fuse_right _ _ _ _ _ _ q258 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1935 := Oom.fuse_left _ _ _ _ _ _ q1934 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1936 := Oom.fuse_cancel _ _ _ _ _ _ q1935 q1232 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1937 := Oom.fuse_both _ _ _ _ _ _ q1936 Oom.dotU (Int.ofNat 0) (Int.negSucc 49) (Int.ofNat 50) (@Eq.refl ℤ (Int.ofNat 50))
         have q1938 := Oom.fuse_cancel _ _ _ _ _ _ q258 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1939 := Oom.fuse_left _ _ _ _ _ _ q1938 q390 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1940 := Oom.fuse_cancel _ _ _ _ _ _ q1939 q459 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1941 := Oom.fuse_both _ _ _ _ _ _ q1940 Oom.dotU (Int.ofNat 0) (Int.negSucc 49) (Int.ofNat 50) (@Eq.refl ℤ (Int.ofNat 50))
         have q1942 := Oom.fuse_left _ _ _ _ _ _ q258 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1943 := Oom.fuse_left _ _ _ _ _ _ q1942 q319 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1944 := Oom.fuse_cancel _ _ _ _ _ _ q1943 q390 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q1945 := Oom.fuse_both _ _ _ _ _ _ q1944 Oom.dotU (Int.ofNat 0) (Int.negSucc 49) (Int.ofNat 50) rfl
         have q1946 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + n)))
         have q1947 := Oom.fuse_cancel _ _ _ _ _ _ q259 q319 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q1948 := Oom.fuse_both _ _ _ _ _ _ q1947 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q1949 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1950 := Oom.fuse_both _ _ _ _ _ _ q1949 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
         have q1951 := Oom.fuse_pos _ _ _ _ _ _ q1950 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)))
         have q1952 := Oom.fuse_neg _ _ _ _ _ _ q1948 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1951
         have q1953 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q319 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q1946 q1952
         have q1954 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q1955 := Oom.fuse_cancel _ _ _ _ _ _ q1954 q319 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1956 := Oom.fuse_both _ _ _ _ _ _ q1955 Oom.dotU (Int.ofNat 50) (Int.ofNat 0) (Int.ofNat 50) (@Eq.refl ℤ (Int.ofNat 50))
         have q1957 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1958 := Oom.fuse_both _ _ _ _ _ _ q1957 Oom.dotU (Int.ofNat 50) (Int.negSucc 49) (Int.ofNat 0) rfl
         have q1959 := Oom.fuse_pos _ _ _ _ _ _ q1958 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q317)
         have q1960 := Oom.fuse_pos _ _ _ _ _ _ q1956 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1959 (Oom.FM.Forward.toHolds _ _ q1953)
         have q1961 := Oom.fuse_neg _ _ _ _ _ _ q1945 rfl rfl rfl false false q1960
         have q1962 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 51)
         have q1963 := Oom.fuse_cancel _ _ _ _ _ _ q1962 (Oom.L (2 ^ shield 50)) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1964 := Oom.fuse_both _ _ _ _ _ _ q1963 Oom.dotU (Int.negSucc 0) (Int.negSucc 49) (Int.negSucc 0) rfl
         have q1965 := Oom.fuse_pos _ _ _ _ _ _ q1964 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q317)
         let q1966 := Oom.dot (Int.negSucc 49) Oom.dotU (Oom.dot (Int.ofNat 1) q390 Oom.dotZ)
         have q1967 := Oom.FM.Forward.constImp (Oom.Miss false q1966) _ q1965
         have q1968 := Oom.fuse_cancel _ _ _ _ _ _ q44 q319 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1969 := Oom.fuse_both _ _ _ _ _ _ q1968 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q1970 := Oom.fuse_pos _ _ _ _ _ _ q1969 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1953)
         have q1971 := Oom.FM.Forward.constImp (Oom.Miss false q1966) _ q1970
         have q1972 := Oom.FM.Forward.lift3 _ _ _ _ q457 q1961 q1967 q1971
         have q1973 := Oom.fuse_cancel _ _ _ _ _ _ q44 q390 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1974 := Oom.fuse_both _ _ _ _ _ _ q1973 Oom.dotU (Int.ofNat 50) (Int.negSucc 49) (Int.ofNat 0) rfl
         have q1975 := Oom.fuse_pos _ _ _ _ _ _ q1974 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1972)
         have q1976 := Oom.fuse_neg _ _ _ _ _ _ q1941 rfl rfl rfl false false q1975
         have q1977 := Oom.fuse_cancel _ _ _ _ _ _ q1962 q390 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1978 := Oom.fuse_both _ _ _ _ _ _ q1977 Oom.dotU (Int.negSucc 0) (Int.negSucc 49) (Int.negSucc 0) rfl
         have q1979 := Oom.fuse_pos _ _ _ _ _ _ q1978 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1972)
         let q1980 := Oom.dot (Int.negSucc 49) Oom.dotU (Oom.dot (Int.ofNat 1) q459 q217)
         have q1981 := Oom.FM.Forward.constImp (Oom.Miss false q1980) _ q1979
         have q1982 := Oom.FM.Forward.lift3 (Oom.Miss false q460) (Oom.Miss false q393) (Oom.Miss false q218) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q4)) q1976 q1981 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ q218 q215 _ q232
           (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q263)))
         have q1983 := Oom.fuse_cancel _ _ _ _ _ _ q44 q213 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q1984 := Oom.fuse_cancel _ _ _ _ _ _ q1983 q459 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q1985 := Oom.fuse_both _ _ _ _ _ _ q1984 Oom.dotU (Int.ofNat 50) (Int.negSucc 49) (Int.ofNat 0) rfl
         have q1986 := Oom.fuse_pos _ _ _ _ _ _ q1985 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1982)
         have q1987 := Oom.fuse_neg _ _ _ _ _ _ q1937 rfl rfl rfl true true q1986
         let q2001 := Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot (Int.ofNat 1) q176 q1460)
         have q2010 := Oom.fuse_cancel _ _ _ _ _ _ q528 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q2011 := Oom.fuse_cancel _ _ _ _ _ _ q2010 q176 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q2012 := Oom.fuse_both _ _ _ _ _ _ q2011 Oom.dotU (Int.ofNat 0) (Int.negSucc 21) (Int.negSucc 21) rfl
         have q2015 := fun (q2000 : Oom.Miss true q1459 → Oom.Miss true q1461 → Oom.Miss true q2001 → Oom.Miss true q86 → False) (q2002 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q176 q153)) → False)
           (q2003 : Oom.Miss true q1459) (q2004 : Oom.Miss true q1461) (q2005 : Oom.Miss true q1443) => have q2007 := (Oom.weaken true true (Int.negSucc 23) (Int.negSucc 21) q85 rfl q2005 :); have q2008 := (fun
           (q2006 : Oom.Miss true q2001) => q2000 q2003 q2004 q2006 q2007 :); have q2014 := (fun (q2009 : Oom.Holds true q2001) => have q2013 := (Oom.fuse_pos _ _ _ _ _ _ q2012 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) false _ q2005 q2009 :); (q2002 q2013 :) :); (Oom.pivot _ _ q2008 q2014 :)
         have q2025 := Oom.fuse_left _ _ _ _ _ _ q424 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q2026 := Oom.fuse_cancel _ _ _ _ _ _ q2025 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q2027 := Oom.fuse_both _ _ _ _ _ _ q2026 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) rfl
         have q2029 := Oom.fuse_both _ _ _ _ _ _ q1319 Oom.dotU (Int.negSucc 47) (Int.ofNat 0) (Int.negSucc 47) rfl
         have q2033 := fun (q2016 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q2017 : Oom.Miss true (Oom.dot (Int.negSucc 47) Oom.dotU q1306) → Oom.Miss true q1459 → Oom.Miss true
           (Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) q1460)) → Oom.Miss true q2001 → Oom.Miss true q86 → False) (q2018 : Oom.Miss true q1459) (q2019 : Oom.Miss true q1461) (q2020 : Oom.Miss true q2001)
           (q2021 : Oom.Miss true q86) => have q2023 := (fun (q2022 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q2016 q2022 :); have q2030 := (Oom.weaken true true (Int.negSucc 47)
           (Int.negSucc 46) q156 rfl q2018 :); have q2032 := (fun (q2024 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q2028 := (Oom.fuse_pos _ _ _ _ _ _ q2027 (@Eq.refl Bool true)
           (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2019 q2024 :); have q2031 := (Oom.fuse_pos _ _ _ _ _ _ q2029 rfl rfl rfl true _ q2030 q2024 :); (q2017 q2031 q2018 q2028 q2020 q2021 :) :); (Oom.pivot _ _ q2023 q2032 :)
         have q2044 := Oom.fuse_both _ _ _ _ _ _ q1338 Oom.dotU (Int.negSucc 46) (Int.ofNat 0) (Int.negSucc 46) rfl
         have q2046 := Oom.fuse_right _ _ _ _ _ _ q424 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q2047 := Oom.fuse_left _ _ _ _ _ _ q2046 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q2048 := Oom.fuse_cancel _ _ _ _ _ _ q2047 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q2049 := Oom.fuse_both _ _ _ _ _ _ q2048 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
         have q2051 := Oom.fuse_left _ _ _ _ _ _ q2046 q176 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q2052 := Oom.fuse_cancel _ _ _ _ _ _ q2051 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q2053 := Oom.fuse_both _ _ _ _ _ _ q2052 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
         have q2056 := Oom.fuse_cancel _ _ _ _ _ _ q424 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q2057 := Oom.fuse_cancel _ _ _ _ _ _ q2056 q213 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q2058 := Oom.fuse_both _ _ _ _ _ _ q2057 Oom.dotU (Int.negSucc 45) (Int.ofNat 0) (Int.negSucc 45) rfl
         have q2060 := Oom.fuse_both _ _ _ _ _ _ q1347 Oom.dotU (Int.negSucc 47) (Int.ofNat 0) (Int.negSucc 47) rfl
         have q2063 := fun (q2034 : Oom.Miss false q1326 → False) (q2035 : Oom.Miss true q1507 → Oom.Miss true q1508 → Oom.Miss true q1509 → Oom.Miss true q1510 → Oom.Miss true (Oom.dot
           (Int.negSucc 45) Oom.dotU q329) → Oom.Miss true q86 → False) (q2036 : Oom.Miss true (Oom.dot (Int.negSucc 47) Oom.dotU q1306)) (q2037 : Oom.Miss true q1459) (q2038 : Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot
           (Int.ofNat 1) (Oom.L 1) q1460))) (q2039 : Oom.Miss true q2001) (q2040 : Oom.Miss true q86) => have q2042 := (fun (q2041 : Oom.Miss false q1326) => q2034 q2041 :); have q2055 := (Oom.weaken true true (Int.negSucc 45)
           (Int.negSucc 23) q85 rfl q2040 :); have q2062 := (fun (q2043 : Oom.Holds false q1326) => have q2045 := (Oom.fuse_pos _ _ _ _ _ _ q2044 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2037 q2043 :);
           have q2050 := (Oom.fuse_pos _ _ _ _ _ _ q2049 rfl rfl rfl true _ q2038 q2043 :); have q2054 := (Oom.fuse_pos _ _ _ _ _ _ q2053 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2039 q2043 :);
           have q2059 := (Oom.fuse_pos _ _ _ _ _ _ q2058 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2055 q2043 :); have q2061 := (Oom.fuse_pos _ _ _ _ _ _ q2060 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) true _ q2036 q2043 :); (q2035 q2061 q2045 q2050 q2054 q2059 q2040 :) :); (Oom.pivot _ _ q2042 q2062 :)
         have q2075 := Oom.fuse_cancel _ _ _ _ _ _ q44 q104 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q2076 := Oom.fuse_both _ _ _ _ _ _ q2075 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q2081 := fun (q2066 : Oom.Miss false q83 → Oom.Miss true q69 → Oom.Miss true q86 → Oom.Miss true q87 → Oom.Miss false q105 → False) (q2067 : Oom.Miss false q83 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
           (Int.negSucc 0) q104 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.negSucc 0) q104 q82)) → False) (q2068 : Oom.Miss false q83) (q2069 : Oom.Miss true q69) (q2070 : Oom.Miss true q86)
           (q2071 : Oom.Miss true q87) => have q2073 := (fun (q2072 : Oom.Miss false q105) => q2066 q2068 q2069 q2070 q2071 q2072 :); have q2078 := (Oom.weaken true false (Int.negSucc 46) (Int.negSucc 0) q82 rfl q2068 :); have q2080 := (fun
           (q2074 : Oom.Holds false q105) => have q2077 := (Oom.fuse_pos _ _ _ _ _ _ q2076 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2074 :);
           have q2079 := (Oom.fuse_pos _ _ _ _ _ _ q115 rfl rfl rfl true _ q2078 q2074 :); (q2067 q2068 q2077 q2079 :) :); (Oom.pivot _ _ q2073 q2080 :)
         have q2094 := fun (q2082 : Oom.Miss false q122 → Oom.Miss false q83 → Oom.Miss true q69 → Oom.Miss true q86 → Oom.Miss true q87 → False) (q2083 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q121 (Oom.dot
           (Int.ofNat 1) q104 Oom.dotZ))) → False) (q2084 : Oom.Miss false q83) (q2085 : Oom.Miss true q69) (q2086 : Oom.Miss true q86) (q2087 : Oom.Miss true q87) (q2088 : Oom.Miss false q105) => have q2090 := (fun
           (q2089 : Oom.Miss false q122) => q2082 q2089 q2084 q2085 q2086 q2087 :); have q2093 := (fun (q2091 : Oom.Holds false q122) => q2083 (@Oom.fuse_pos _ _ _ _ q122 q105 q132 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) _ _ q2088 q2091) :); (Oom.pivot _ _ q2090 q2093 :)
         let q2097 := Oom.dot (Int.ofNat 1) q137 q85
         have q2106 := Oom.fuse_right _ _ _ _ _ _ q44 q67 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q2107 := Oom.fuse_cancel _ _ _ _ _ _ q2106 q137 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q2108 := Oom.fuse_both _ _ _ _ _ _ q2107 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) rfl
         have q2110 := Oom.fuse_left _ _ _ _ _ _ q2106 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q2111 := Oom.fuse_cancel _ _ _ _ _ _ q2110 q137 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q2112 := Oom.fuse_both _ _ _ _ _ _ q2111 Oom.dotU (Int.negSucc 67) (Int.ofNat 0) (Int.negSucc 67) (@Eq.refl ℤ (Int.negSucc 67))
         have q2115 := fun (q2095 : Oom.Miss false q140 → Oom.Miss false q122 → False) (q2096 : Oom.Miss false q83 → Oom.Miss true q138 → Oom.Miss true q86 → Oom.Miss true (Oom.dot (Int.negSucc 67) Oom.dotU q2097) → False)
           (q2098 : Oom.Miss false q122) (q2099 : Oom.Miss false q83) (q2100 : Oom.Miss true q69) (q2101 : Oom.Miss true q86) (q2102 : Oom.Miss true q87) => have q2104 := (fun (q2103 : Oom.Miss false q140) => q2095 q2103 q2098 :);
           have q2114 := (fun (q2105 : Oom.Holds false q140) => have q2109 := (Oom.fuse_pos _ _ _ _ _ _ q2108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2100 q2105 :);
           have q2113 := (Oom.fuse_pos _ _ _ _ _ _ q2112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2102 q2105 :); (q2096 q2099 q2109 q2101 q2113 :) :); (Oom.pivot _ _ q2104 q2114 :)
         have q2125 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 93)
         have q2126 := Oom.fuse_cancel _ _ _ _ _ _ q2125 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q2127 := Oom.fuse_both _ _ _ _ _ _ q2126 Oom.dotU (Int.negSucc 46) (Int.negSucc 45) (Int.negSucc 0) rfl
         have q2129 := Oom.fuse_left _ _ _ _ _ _ q424 q137 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q2130 := Oom.fuse_cancel _ _ _ _ _ _ q2129 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q2131 := Oom.fuse_both _ _ _ _ _ _ q2130 Oom.dotU (Int.negSucc 21) (Int.negSucc 45) (Int.negSucc 67) rfl
         have q2133 := Oom.fuse_cancel _ _ _ _ _ _ q424 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q2134 := Oom.fuse_both _ _ _ _ _ _ q2133 Oom.dotU (Int.negSucc 21) (Int.negSucc 45) (Int.negSucc 67) rfl
         have q2138 := fun (q2116 : Oom.Miss false q83 → Oom.Miss true q154 → Oom.Miss true q138 → False) (q2117 : Oom.Miss true q1459 → Oom.Miss true q1461 → Oom.Miss true q86 → Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot
           (Int.negSucc 0) (Oom.L w) q2097)) → False) (q2118 : Oom.Miss false q83) (q2119 : Oom.Miss true q138) (q2120 : Oom.Miss true q86) (q2121 : Oom.Miss true (Oom.dot (Int.negSucc 67) Oom.dotU q2097)) => have q2123 := (fun
           (q2122 : Oom.Miss true q154) => q2116 q2118 q2122 q2119 :); have q2135 := (Oom.weaken true true (Int.negSucc 67) (Int.negSucc 23) q85 rfl q2120 :); have q2137 := (fun (q2124 : Oom.Holds true q154) =>
           have q2128 := (Oom.fuse_pos _ _ _ _ _ _ q2127 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2124 :); have q2132 := (Oom.fuse_pos _ _ _ _ _ _ q2131 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) true _ q2121 q2124 :); have q2136 := (Oom.fuse_pos _ _ _ _ _ _ q2134 rfl rfl rfl true _ q2135 q2124 :); (q2117 q2128 q2136 q2120 q2132 :) :); (Oom.pivot _ _ q2123 q2137 :)
         have q2148 := Oom.fuse_left _ _ _ _ _ _ q528 q137 (Int.ofNat 1) (Int.ofNat 1) rfl
         have q2149 := Oom.fuse_right _ _ _ _ _ _ q2148 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q2150 := Oom.fuse_cancel _ _ _ _ _ _ q2149 q176 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
         have q2151 := Oom.fuse_both _ _ _ _ _ _ q2150 Oom.dotU (Int.ofNat 0) (Int.negSucc 21) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
         have q2154 := fun (q2139 : Oom.Miss true q1459 → Oom.Miss true q1461 → Oom.Miss true q2001 → Oom.Miss true q86 → False) (q2140 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q176 (Oom.dot
           (Int.ofNat 1) q137 Oom.dotZ))) → False) (q2141 : Oom.Miss true q1459) (q2142 : Oom.Miss true q1461) (q2143 : Oom.Miss true q86) (q2144 : Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot (Int.negSucc 0)
           (Oom.L w) q2097))) => have q2146 := (fun (q2145 : Oom.Miss true q2001) => q2139 q2141 q2142 q2145 q2143 :); have q2153 := (fun (q2147 : Oom.Holds true q2001) =>
           have q2152 := (Oom.fuse_pos _ _ _ _ _ _ q2151 rfl rfl rfl false _ q2144 q2147 :); (q2140 q2152 :) :); (Oom.pivot _ _ q2146 q2153 :)
         have q2159 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_prod _ _ _ _ qi3 qi4))
         have q2161 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width ι + width α))
         let q2164 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q52 (Oom.dot (Int.negSucc 0) q38 Oom.dotZ))
         let q2166 := Oom.dot (Int.negSucc 0) Oom.dotU q679
         have q2171 := Oom.fuse_right _ _ _ _ _ _ q44 q38 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q2172 := Oom.fuse_cancel _ _ _ _ _ _ q2171 q52 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q2173 := Oom.fuse_both _ _ _ _ _ _ q2172 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q2176 := fun (q2163 : Oom.Miss false q2164 → False) (q2165 : Oom.Miss false q2166 → False) (q2167 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 Oom.dotZ))) => have q2169 := (fun
           (q2168 : Oom.Miss false q2164) => q2163 q2168 :); have q2175 := (fun (q2170 : Oom.Holds false q2164) => have q2174 := (Oom.fuse_pos _ _ _ _ _ _ q2173 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) false _ q2167 q2170 :); (q2165 q2174 :) :); (Oom.pivot _ _ q2169 q2175 :)
         have q2184 := Oom.fuse_left _ _ _ _ _ _ q44 q52 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q2185 := Oom.fuse_cancel _ _ _ _ _ _ q2184 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q2186 := Oom.fuse_both _ _ _ _ _ _ q2185 Oom.dotU (Int.negSucc 46) (Int.negSucc 21) (Int.negSucc 68) rfl
         have q2190 := fun (q2177 : Oom.Miss true q1443 → False) (q2178 : Oom.Miss false q83 → Oom.Miss false q2166 → Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) q679)) → False)
           (q2179 : Oom.Miss false q2166) => have q2183 := (Oom.weaken true false (Int.negSucc 68) (Int.negSucc 0) q679 rfl q2179 :); have q2188 := (fun (q2181 : Oom.Holds true q1443) =>
           have q2182 := (Oom.fuse_pos _ _ _ _ _ _ q1451 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2181 :); have q2187 := (Oom.fuse_pos _ _ _ _ _ _ q2186 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) true _ q2183 q2181 :); (q2178 q2182 q2179 q2187 :) :); (Oom.pivot _ _ (fun (q2180 : Oom.Miss true q1443) => q2177 q2180) q2188 :)
         let q2192 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q137 q679)
         have q2200 := Oom.fuse_left _ _ _ _ _ _ q689 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q2201 := Oom.fuse_cancel _ _ _ _ _ _ q2200 q137 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q2202 := Oom.fuse_both _ _ _ _ _ _ q2201 Oom.dotU (Int.negSucc 46) (Int.ofNat 0) (Int.negSucc 46) (@Eq.refl ℤ (Int.negSucc 46))
         have q2206 := fun (q2191 : Oom.Miss false q2192 → False) (q2193 : Oom.Miss false q83 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q694) → Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot
           (Int.negSucc 0) q137 q82)) → False) (q2194 : Oom.Miss false q83) (q2195 : Oom.Miss false q2166) (q2196 : Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) q679))) => have q2198 := (fun
           (q2197 : Oom.Miss false q2192) => q2191 q2197 :); have q2205 := (fun (q2199 : Oom.Holds false q2192) => have q2203 := (Oom.fuse_pos _ _ _ _ _ _ q2202 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) true _ q2196 q2199 :); (q2193 q2194 (@Oom.fuse_pos _ _ _ _ q2192 q2166 (@Oom.fuse_both _ _ _ q694 _ q679 q690 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) _ _ q2195 q2199) q2203 :) :); (Oom.pivot _ _ q2198 q2205 :)
         have q2215 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q2219 := fun (q2210 : Oom.Miss false q668 → False) (q2211 : Oom.Miss false q2166 → False) (q2212 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q25 Oom.dotZ))) => have q2217 := (fun
           (q2214 : Oom.Holds false q668) => have q2216 := (Oom.fuse_pos _ _ _ _ _ _ q2215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2212 q2214 :); (q2211 q2216 :) :);
           (Oom.pivot _ _ (fun (q2213 : Oom.Miss false q668) => q2210 q2213) q2217 :)
         have q2221 := fun (q1 : Nat.lt q4 q23) => have q1252 := (fun (q1250 : Oom.Miss true q1233) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q459 q1232 _ q464 rfl) q1250) :);
           have q1255 := (Oom.combine _ _ _ q1230 (Oom.combine _ _ _ q1249 q1252 q1253) q1254 :); have q1257 := (Oom.combine _ _ _ q1190 q1192 (Oom.combine _ _ _ q1213 q1255 q1256) :); have q1263 := (Oom.combine _ _ _ q1153
           (Oom.combine _ _ _ q1173 q1257 q1261) q1262 :); have q1264 := (Oom.combine _ _ _ q1031 q1093 (Oom.combine _ _ _ q1114 q1128 q1263) :); have q1269 := (Oom.combine _ _ _ q988 q990 (Oom.combine _ _ _ q1011 q1264 q1268) :);
           have q1275 := (Oom.combine _ _ _ q863 q943 (Oom.combine _ _ _ q968 q1269 q1274) :); have q1276 := (Oom.combine _ _ _ q803 q816 (Oom.combine _ _ _ q839 q840 q1275) :); have q1281 := (Oom.combine _ _ _ q755 q757
           (Oom.combine _ _ _ q782 q1276 q1280) :); have q1283 := (Oom.combine _ _ _ q656 q707 (Oom.combine _ _ _ q733 q1281 q1282) :); have q1284 := (Oom.combine _ _ _ q547 q548 (Oom.combine _ _ _ q572 q634 q1283) :);
           have q1285 := (Oom.combine _ _ _ q511 (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q4)) q1284 :); have q1286 := (Oom.combine _ _ _ q387 q388 (Oom.combine _ _ _ q452 q457 q1285) :); have q1287 := (Oom.combine _ _ _ q256 q263
           (Oom.combine _ _ _ q307 q317 q1286) :); have q1288 := (Oom.combine _ _ _ q191 (Oom.combine _ _ _ q210 q211 q1287) (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q696)) :); have q1363 := (Oom.combine _ _ _ q1361 q1362
           (Oom.combine _ _ _ q307 q317 q1286) :); have q1364 := (Oom.combine _ _ _ q1303 (Oom.combine _ _ _ q1324 q211 q1363) (Oom.Laws.L_leRow _ _ hw) :); have q1366 := (Oom.combine _ _ _ q151 (Oom.combine _ _ _ q174 q1288 q1364)
           (And.left (And.right q1365)) :); have q1440 := (Oom.combine _ _ _ q1408 (And.right q673) (Oom.combine _ _ _ q1426 q1439 q1364) :); have q1441 := (Oom.combine _ _ _ q119 (Oom.combine _ _ _ q135 q1366 q1367)
           (Oom.combine _ _ _ q1386 q1389 q1440) :); have q1988 := (Oom.combine _ _ _ q1933 (Oom.FM.Forward.lift1 _ _ q1252 q1987) q1253 :); have q1989 := (Oom.combine _ _ _ q1899 (Oom.combine _ _ _ q1915 q1988 q1254) q1256 :);
           have q1990 := (Oom.combine _ _ _ q1864 (Oom.combine _ _ _ q1879 q1192 q1989) q1261 :); have q1991 := (Oom.combine _ _ _ q1822 q1128 (Oom.combine _ _ _ q1845 q1990 q1262) :); have q1992 := (Oom.combine _ _ _ q1786
           (Oom.combine _ _ _ q1804 q1093 q1991) q1268 :); have q1993 := (Oom.combine _ _ _ q1748 (Oom.combine _ _ _ q1766 q990 q1992) q1274 :); have q1994 := (Oom.combine _ _ _ q1704 q840 (Oom.combine _ _ _ q1724 q943 q1993) :);
           have q1995 := (Oom.combine _ _ _ q1664 (Oom.combine _ _ _ q1682 q816 q1994) q1280 :); have q1996 := (Oom.combine _ _ _ q1623 (Oom.combine _ _ _ q1641 q757 q1995) q1282 :); have q1997 := (Oom.combine _ _ _ q1580 q634
           (Oom.combine _ _ _ q1599 q707 q1996) :); have q1998 := (Oom.combine _ _ _ q1534 q263 (Oom.combine _ _ _ q1560 q548 q1997) :); have q1999 := (Oom.combine _ _ _ q1488 (Oom.combine _ _ _ q1504 q211 q1998)
           (Oom.Laws.L_leRow _ _ hw) :); have q2064 := (Oom.combine _ _ _ q2063 q1362 (Oom.combine _ _ _ q1560 q548 q1997) :); have q2065 := (Oom.combine _ _ _ q2015 (Oom.combine _ _ _ q2033 q211 q2064) (Oom.Laws.L_leRow _ _ hw) :);
           have q2155 := (Oom.combine _ _ _ q2154 (Oom.combine _ _ _ q2033 q211 q2064) (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q696)) :); have q2156 := (Oom.combine _ _ _ q2115 (And.left (And.right q1365))
           (Oom.combine _ _ _ q2138 q1288 q2155) :); have q2157 := (Oom.combine _ _ _ q2081 (Oom.combine _ _ _ q2094 q2156 q1367) (Oom.combine _ _ _ q1386 q1389 q1440) :); have q2158 := (Oom.combine _ _ _ q1455
           (Oom.combine _ _ _ q1475 q1999 q2065) q2157 :); have q2160 := (Oom.combine _ _ _ q80 (Oom.combine _ _ _ q102 q1441 q2158) q2159 :); have q2162 := (Oom.combine _ _ _ q65 q2160 (And.left (And.right q2161)) :);
           have q2207 := (Oom.combine _ _ _ q2206 q688 (Oom.combine _ _ _ q1426 q1439 q1364) :); have q2208 := (Oom.combine _ _ _ q2190 (Oom.combine _ _ _ q1475 q1999 q2065) q2207 :); have q2209 := (Oom.combine _ _ _ q50 q2162
           (Oom.combine _ _ _ q2176 (And.right q667) q2208) :); (Oom.combine _ _ _ q36 q2209 (Oom.combine _ _ _ q2219 (And.left q667) q2208) :)
         exact Nat.le_of_not_gt q2221)

variable [Finite ι] [Finite κ] [Nonempty ι] (hn : Nat.card ι + Nat.card κ ≤ n)

/-- Concatenate memory and read claims (and pad). -/
def records (data : ι → α) (keys : κ → ι) (values : κ → α) : Log ι α n :=
  let e := (Finite.equivFin ι).symm
  let f := (Finite.equivFin κ).symm
  let u := Fin.append (fun j => (e j, data (e j)))
    (fun j => (keys (f j), values (f j)))
  let z : ι := Classical.ofNonempty
  fun j => if hj : j.val < Nat.card ι + Nat.card κ then u ⟨j.val, hj⟩ else (z, data z)

omit [Finite (Pin ι)] [Finite (Pin α)] in
lemma records_zero :
    Gates (fun p : (ι → α) × (κ → ι) × (κ → α) =>
      records (n := n) p.1 p.2.1 p.2.2) 0 := by
  unfold records
  (suffices q0 : (((tally fun (i : Fin (Nat.card ι)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + tally fun (i : Fin (Nat.card κ)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + tally fun
     (i : Fin n) => if h : i.val < Nat.card ι + Nat.card κ then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat (nat_lit 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5
      have q1 := @Finite.of_fintype (Fin (Nat.card ι)) (Fin.fintype (Nat.card ι))
      have q4 := @Cost.own ((ι → α) × (κ → ι) × (κ → α)) instBusProd
      have q6 := fun (q2 : Fin (Nat.card ι)) => have q3 := (@Cost.const ((ι → α) × (κ → ι) × (κ → α)) ι qi1 (Deck.own ((ι → α) × (κ → ι) × (κ → α))) (DFunLike.coe (Equiv.symm (Finite.equivFin ι)) q2) :); have q5 := (Cost.eval
        (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q4) (DFunLike.coe (Equiv.symm (Finite.equivFin ι)) q2) :); (Cost.pair q3 q5 :)
      have q7 := @Finite.of_fintype (Fin (Nat.card κ)) (Fin.fintype (Nat.card κ))
      have q9 := Cost.fst (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q4)
      have q11 := Cost.snd (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q4)
      have q13 := fun (q8 : Fin (Nat.card κ)) => have q10 := (Cost.eval q9 (DFunLike.coe (Equiv.symm (Finite.equivFin κ)) q8) :); have q12 := (Cost.eval q11 (DFunLike.coe (Equiv.symm (Finite.equivFin κ)) q8) :); (Cost.pair q10 q12 :)
      have q14 := Cost.pair (@Cost.lam _ _ _ q1 _ _ _ _ q6) (@Cost.lam _ _ _ q7 _ _ _ _ q13)
      have q15 := @Gates.append_fin (ι × α) (Nat.card κ) instBusProd (Nat.card ι)
      have q18 := @Cost.last ((ι → α) × (κ → ι) × (κ → α)) (Fin (Nat.card ι + Nat.card κ) → ι × α) instBusForall (Deck.own ((ι → α) × (κ → ι) × (κ → α))) (fun s => Fin.append (fun j => (DFunLike.coe (Equiv.symm (Finite.equivFin ι)) j, s.1
        (DFunLike.coe (Equiv.symm (Finite.equivFin ι)) j))) fun j => (s.2.1 (DFunLike.coe (Equiv.symm (Finite.equivFin κ)) j), s.2.2 (DFunLike.coe (Equiv.symm (Finite.equivFin κ)) j)))
      have q21 := @Cost.const ((ι → α) × (κ → ι) × (κ → α)) ι qi1 (Deck.add (Deck.own ((ι → α) × (κ → ι) × (κ → α))) fun s => Fin.append (fun j => (DFunLike.coe (Equiv.symm (Finite.equivFin ι)) j, s.1 (DFunLike.coe (Equiv.symm
        (Finite.equivFin ι)) j))) fun j => (s.2.1 (DFunLike.coe (Equiv.symm (Finite.equivFin κ)) j), s.2.2 (DFunLike.coe (Equiv.symm (Finite.equivFin κ)) j))) Classical.ofNonempty
      have q22 := @Cost.weaken _ _ _ (Fin (Nat.card ι + Nat.card κ) → ι × α) _ instBusForall _ (fun s => s) q4 (fun s => Fin.append (fun j => (DFunLike.coe (Equiv.symm (Finite.equivFin ι)) j, s.1 (DFunLike.coe (Equiv.symm
        (Finite.equivFin ι)) j))) fun j => (s.2.1 (DFunLike.coe (Equiv.symm (Finite.equivFin κ)) j), s.2.2 (DFunLike.coe (Equiv.symm (Finite.equivFin κ)) j)))
      have q23 := Cost.pair q21 (Cost.eval (Cost.fst q22) Classical.ofNonempty)
      have q25 := fun (q16 : Fin n) => have q19 := (fun (q17 : q16.val < Nat.card ι + Nat.card κ) => Cost.eval q18 (⟨q16.val, q17⟩) :); have q24 := (fun (q20 : ¬q16.val < Nat.card ι + Nat.card κ) => q23 :);
        (Cost.staticD _ _ _ _ _ q19 q24 :)
      have q26 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin n) (Fin.fintype n)) _ _ _ _ q25
      exact Cost.le (Cost.bind (Cost.map q14 q15) q26) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                              have q2 := @Finite.of_fintype (Fin (Nat.card ι)) (Fin.fintype (Nat.card ι))
                                                              have q3 := @Finite.of_fintype (Fin (Nat.card κ)) (Fin.fintype (Nat.card κ))
                                                              let q4 := tally fun (i : Fin (Nat.card κ)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
                                                              let q5 := (tally fun (i : Fin (Nat.card ι)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + q4
                                                              let q6 := q5 + 0
                                                              have q7 := @Finite.of_fintype (Fin n) (Fin.fintype n)
                                                              let q8 := Nat.card ι + Nat.card κ
                                                              let q9 := tally fun (i : Fin n) => if h : i.val < q8 then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
                                                              let q10 := q6 + q9
                                                              have q11 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q10))
                                                              have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                              let q13 := Oom.L q9
                                                              have q14 := Oom.fuse_left _ _ _ _ _ _ q12 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              let q15 := Oom.L q10
                                                              have q16 := Oom.fuse_cancel _ _ _ _ _ _ q14 q15 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              let q18 := peak fun (i : Fin n) => if h : i.val < q8 then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
                                                              let q19 := Nat.card (Fin n) * q18
                                                              have q20 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q19))
                                                              have q28 := fun (q21 : Fin n) => have q22 := (@dite_up (q21.val < q8) (Nat.decLt q21.val q8) (fun h => 0) (fun h => 0 + 0) :); have q24 := (fun (q23 : PLift (q21.val < q8)) =>
                                                                Nat.le_refl 0 :); have q26 := (fun (q25 : PLift ¬q21.val < q8) => Nat.le_refl (0 + 0) :); have q27 := (Oom.Push.maxi _ _ _ _ (peak_le q24) (peak_le q26) :);
                                                                (Nat.le_trans q22 q27 :)
                                                              have q29 := Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max 0 (0 + 0)))
                                                              have q30 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                              have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                              have q33 := Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                              have q34 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (max 0 (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q37 := Oom.fuse_neg _ _ _ _ _ _ q36 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q33
                                                              have q38 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                              have q39 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q40 := Oom.fuse_pos _ _ _ _ _ _ q39 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                              have q41 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q40
                                                              have q42 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q44 := Oom.fuse_neg _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q33
                                                              have q45 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                                (And.right q38) q44 q41
                                                              have q46 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                              have q48 := Oom.fuse_pos _ _ _ _ _ _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q45)
                                                              have q49 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (max 0 (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q52 := Oom.fuse_neg _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q48
                                                              have q53 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 (0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))))
                                                                (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 (0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)))) _ q29 q37 q52
                                                              have q54 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L (max 0 (0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q53)
                                                              have q57 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L (max 0 (0 + 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              let q58 := Oom.L q18
                                                              have q59 := Oom.fuse_cancel _ _ _ _ _ _ q57 q58 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q61 := Oom.fuse_neg _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q56
                                                              have q62 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q58 (Oom.dot (Int.ofNat 1) (Oom.L (max 0 (0 + 0))) Oom.dotZ)))) _
                                                                (Oom.Laws.L_leRow _ _ (peak_le q28)) q61
                                                              have q63 := Oom.fuse_cancel _ _ _ _ _ _ q30 q58 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                              have q65 := Oom.fuse_pos _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                (Oom.FM.Forward.toHolds _ _ q62)
                                                              let q66 := Oom.L q19
                                                              let q67 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q66 Oom.dotZ)
                                                              have q68 := Oom.FM.Forward.constImp (Oom.Miss false q67) _ q65
                                                              have q69 := Oom.FM.Forward.lift2 (Oom.Miss false q67) _ _ (And.right q20) (@Oom.FM.Forward.trivialImp _) q68
                                                              have q70 := Oom.fuse_cancel _ _ _ _ _ _ q30 q66 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                              have q72 := Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q69)
                                                              have q73 := Oom.fuse_left _ _ _ _ _ _ q12 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              let q74 := @Oom.L (@Finset.sum (Fin n) ℕ _ (@univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => if h : i.val < q8 then 0 else 0 + 0))
                                                              have q75 := Oom.fuse_cancel _ _ _ _ _ _ q73 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q77 := Oom.fuse_neg _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q72
                                                              have q78 := @Oom.sum_bound (Fin n) (Fintype.ofFinite (Fin n)) (fun i => if h : i.val < q8 then 0 else 0 + 0)
                                                              have q79 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q74 (Oom.dot (Int.ofNat 1) q66 Oom.dotZ)))) _
                                                                (Oom.Laws.L_leRow _ _ q78) q77
                                                              have q80 := Oom.fuse_cancel _ _ _ _ _ _ q30 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                              have q82 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q79)
                                                              have q83 := Oom.fuse_left _ _ _ _ _ _ q12 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q82
                                                              have q87 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q74 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q9 _
                                                                (@Oom.eq_le q9 _ rfl)) q86
                                                              have q88 := Oom.fuse_cancel _ _ _ _ _ _ q30 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                              have q90 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q87)
                                                              have q91 := Oom.fuse_neg _ _ _ _ _ _ q17 rfl rfl rfl false false q90
                                                              have q92 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q6))
                                                              have q93 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
                                                              let q94 := Nat.card (Fin (Nat.card κ)) * peak fun (i : Fin (Nat.card κ)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
                                                              have q95 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q94))
                                                              have q97 := fun (q96 : Fin (Nat.card κ)) => Nat.le_refl (0 + 0)
                                                              let q98 := Oom.L (peak fun (i : Fin (Nat.card κ)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
                                                              have q99 := Oom.fuse_cancel _ _ _ _ _ _ q49 q98 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q101 := Oom.fuse_neg _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q48
                                                              have q102 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q98 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
                                                                (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q97)) q101
                                                              have q103 := Oom.fuse_cancel _ _ _ _ _ _ q30 q98 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                              have q105 := Oom.fuse_pos _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                (Oom.FM.Forward.toHolds _ _ q102)
                                                              let q106 := Oom.L q94
                                                              let q107 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q106 Oom.dotZ)
                                                              have q108 := Oom.FM.Forward.constImp (Oom.Miss false q107) _ q105
                                                              have q109 := Oom.FM.Forward.lift2 (Oom.Miss false q107) _ _ (And.right q95) (@Oom.FM.Forward.trivialImp _) q108
                                                              have q110 := Oom.fuse_cancel _ _ _ _ _ _ q30 q106 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                              have q112 := Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q109)
                                                              have q113 := Oom.fuse_left _ _ _ _ _ _ q12 q106 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              let q114 := @Oom.L (@Finset.sum (Fin (Nat.card κ)) ℕ _ (@univ (Fin (Nat.card κ)) (Fintype.ofFinite (Fin (Nat.card κ)))) (fun i => 0 + 0))
                                                              have q115 := Oom.fuse_cancel _ _ _ _ _ _ q113 q114 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q117 := Oom.fuse_neg _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q112
                                                              have q118 := @Oom.sum_bound (Fin (Nat.card κ)) (Fintype.ofFinite (Fin (Nat.card κ))) (fun i => 0 + 0)
                                                              have q119 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q114 (Oom.dot (Int.ofNat 1) q106 Oom.dotZ)))) _
                                                                (Oom.Laws.L_leRow _ _ q118) q117
                                                              have q120 := Oom.fuse_cancel _ _ _ _ _ _ q30 q114 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                              have q122 := Oom.fuse_pos _ _ _ _ _ _ q121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q119)
                                                              have q123 := Oom.fuse_left _ _ _ _ _ _ q12 q114 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              let q124 := Oom.L q4
                                                              have q125 := Oom.fuse_cancel _ _ _ _ _ _ q123 q124 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q127 := Oom.fuse_neg _ _ _ _ _ _ q126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q122
                                                              have q128 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q124 (Oom.dot (Int.ofNat 1) q114 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q4 _
                                                                (@Oom.eq_le q4 _ rfl)) q127
                                                              have q129 := Oom.fuse_cancel _ _ _ _ _ _ q30 q124 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q131 := Oom.fuse_pos _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q128)
                                                              have q132 := Oom.fuse_left _ _ _ _ _ _ q12 q124 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              let q133 := Oom.L q5
                                                              have q134 := Oom.fuse_cancel _ _ _ _ _ _ q132 q133 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q136 := Oom.fuse_neg _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q131
                                                              let q137 := Nat.card (Fin (Nat.card ι)) * peak fun (i : Fin (Nat.card ι)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
                                                              have q138 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q137))
                                                              have q140 := fun (q139 : Fin (Nat.card ι)) => Nat.le_refl (0 + 0)
                                                              let q141 := Oom.L (peak fun (i : Fin (Nat.card ι)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
                                                              have q142 := Oom.fuse_cancel _ _ _ _ _ _ q49 q141 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q144 := Oom.fuse_neg _ _ _ _ _ _ q143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q48
                                                              have q145 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q141 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
                                                                (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q140)) q144
                                                              have q146 := Oom.fuse_cancel _ _ _ _ _ _ q30 q141 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                              have q148 := Oom.fuse_pos _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                (Oom.FM.Forward.toHolds _ _ q145)
                                                              let q149 := Oom.L q137
                                                              let q150 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q149 Oom.dotZ)
                                                              have q151 := Oom.FM.Forward.constImp (Oom.Miss false q150) _ q148
                                                              have q152 := Oom.FM.Forward.lift2 (Oom.Miss false q150) _ _ (And.right q138) (@Oom.FM.Forward.trivialImp _) q151
                                                              have q153 := Oom.fuse_cancel _ _ _ _ _ _ q30 q149 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                              have q155 := Oom.fuse_pos _ _ _ _ _ _ q154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q152)
                                                              have q156 := Oom.fuse_left _ _ _ _ _ _ q12 q149 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              let q157 := @Oom.L (@Finset.sum (Fin (Nat.card ι)) ℕ _ (@univ (Fin (Nat.card ι)) (Fintype.ofFinite (Fin (Nat.card ι)))) (fun i => 0 + 0))
                                                              have q158 := Oom.fuse_cancel _ _ _ _ _ _ q156 q157 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q160 := Oom.fuse_neg _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q155
                                                              have q161 := @Oom.sum_bound (Fin (Nat.card ι)) (Fintype.ofFinite (Fin (Nat.card ι))) (fun i => 0 + 0)
                                                              have q162 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q157 (Oom.dot (Int.ofNat 1) q149 Oom.dotZ)))) _
                                                                (Oom.Laws.L_leRow _ _ q161) q160
                                                              have q163 := Oom.fuse_cancel _ _ _ _ _ _ q30 q157 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                              have q165 := Oom.fuse_pos _ _ _ _ _ _ q164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q162)
                                                              have q166 := Oom.fuse_left _ _ _ _ _ _ q12 q157 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              let q167 := Oom.L (tally fun (i : Fin (Nat.card ι)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
                                                              have q168 := Oom.fuse_cancel _ _ _ _ _ _ q166 q167 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q170 := Oom.fuse_neg _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q165
                                                              have q171 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q167 (Oom.dot (Int.ofNat
                                                                (nat_lit 1)) q157 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q170
                                                              have q172 := Oom.fuse_cancel _ _ _ _ _ _ q30 q167 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                              have q174 := Oom.fuse_pos _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                (Oom.FM.Forward.toHolds _ _ q171)
                                                              have q175 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q133 Oom.dotZ))) _ q174
                                                              have q176 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q133 (Oom.dot (Int.ofNat 1) q124 Oom.dotZ)))) _ _
                                                                (And.right q93) q136 q175
                                                              have q177 := Oom.fuse_cancel _ _ _ _ _ _ q30 q133 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q179 := Oom.fuse_pos _ _ _ _ _ _ q178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                (Oom.FM.Forward.toHolds _ _ q176)
                                                              let q180 := Oom.L q6
                                                              have q181 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q180 Oom.dotZ))) _ q179
                                                              have q182 := Oom.fuse_cancel _ _ _ _ _ _ q34 q180 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q184 := Oom.fuse_neg _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q33
                                                              have q185 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q180 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                                (And.right q92) q184 q181
                                                              have q186 := Oom.fuse_cancel _ _ _ _ _ _ q30 q180 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q188 := Oom.fuse_pos _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                (Oom.FM.Forward.toHolds _ _ q185)
                                                              have q189 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q15 Oom.dotZ))) _ q188
                                                              have q191 := Oom.fuse_cancel _ _ _ _ _ _ q30 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                              have q195 := fun (q1 : Nat.lt 0 q10) => have q190 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q193 := (Oom.fuse_pos _ _ _ _ _ _ q192
                                                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q190 :);
                                                                (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.ofNat 1) q13 Oom.dotZ)))) _ _ (And.right q11) q91 q189 q193 :)
                                                              exact Nat.le_of_not_gt q195)

omit [Bus ι] [Bus α] [Finite (Pin ι)] [Finite (Pin α)] in
include hn in
lemma agrees_records (data : ι → α) (keys : κ → ι) (values : κ → α) :
    Agrees (records (n := n) data keys values) ↔ values = data ∘ keys := by
  constructor
  · intro h
    funext i
    let j := ((Finite.equivFin κ) i).natAdd (Nat.card ι)
    let l := ((Finite.equivFin ι) (keys i)).castAdd (Nat.card κ)
    specialize h (j.castLE hn) (l.castLE hn)
    simp only [records, Fin.val_castLE, dif_pos j.isLt, dif_pos l.isLt, Fin.eta] at h
    simpa [j, l] using h
  · rintro rfl
    let v := records (n := n) data keys (data ∘ keys)
    have e (i : Fin n) : (v i).2 = data (v i).1 := by
      unfold v; simp only [records]
      split
      · generalize (⟨_, _⟩ : Fin _) = j
        induction j using Fin.addCases <;> simp
      · rfl
    intro i j h
    exact (e i).trans ((congrArg data h).trans (e j).symm)

def verify (data : ι → α) (keys : κ → ι) (values : κ → α) (p : Call n w) :
    Prop := test hw (records data keys values) p

def witness (data : ι → α) (keys : κ → ι) (values : κ → α) : Call n w :=
  let u : Log ι α n := records data keys values
  call hw u (Tuple.sort (key u))

include hn in
lemma verify_iff (data : ι → α) (keys : κ → ι) (values : κ → α) (p : Call n w) :
    verify hw data keys values p ∧ p.Valid ↔
      values = data ∘ keys ∧ p = witness hw data keys values := by
  rw [verify, test_iff, agrees_records hn]; rfl

end OAI.NumberTheory.HeckeWeil.Flats.LoadTag
