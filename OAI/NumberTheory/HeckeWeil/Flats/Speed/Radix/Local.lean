-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Mixer
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Certified sort on rows of length b

Use a Tag call per row of length `b`, plus an ordinary circuit for
the order check (adjacent comparisons). Tie-break by row input index,
so with sufficient width the verified table is unique.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

/-- Pad/truncate records to a payload width. -/
def pad (W : ℕ) {α : Type} [Bus α] [Finite (Pin α)] (x : α) : Bits W :=
  fun j => if h : j.val < width α then send x ((Finite.equivFin _).symm ⟨_, h⟩) else false

lemma pad_gates (W : ℕ) (α : Type) [Bus α] [Finite (Pin α)] :
    Gates (fun x : α => pad W x) 0 := by
  (suffices q0 : (tally fun (i : Fin W) => if h : i.val < width α then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat (nat_lit 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q3 := @Cost.send_wire _ _ _ _ _ (fun s => s) (@Cost.own α qi1)
      have q7 := @Cost.const α Bool instBusBool (Deck.own α) false
      have q9 := fun (q1 : Fin W) => have q5 := (fun (q2 : q1.val < width α) => Cost.eval q3 (DFunLike.coe (Equiv.symm (Finite.equivFin (Pin α))) ⟨q1.val, q2⟩) :); (Cost.staticD _ _ _ _ _ q5 (fun (q6 : ¬q1.val < width α) => q7) :)
      have q10 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin W) (Fin.fintype W)) _ _ _ _ q9
      exact @Cost.le _ _ _ _ _ _ (fun x => pad W x) q10 q0)); (set_option backward.isDefEq.respectTransparency false in
                                                               rename_i qi1 _
                                                               have q2 := @Finite.of_fintype (Fin W) (Fin.fintype W)
                                                               let q3 := tally fun (i : Fin W) => if h : i.val < width α then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
                                                               have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                               let q5 := @Oom.L (@Finset.sum (Fin W) ℕ _ (@Finset.univ (Fin W) (Fintype.ofFinite (Fin W))) (fun i => if h : i.val < width α then 0 else 0))
                                                               have q6 := Oom.fuse_left _ _ _ _ _ _ q4 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                               let q9 := peak fun (i : Fin W) => if h : i.val < width α then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
                                                               have q10 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin W) * q9))
                                                               have q18 := fun (q11 : Fin W) => have q12 := (@dite_up (q11.val < width α) (Nat.decLt q11.val (width α)) (fun h => 0) (fun h => 0) :); have q14 := (fun (q13 : PLift
                                                                 (q11.val < width α)) => Nat.le_refl 0 :); have q16 := (fun (q15 : PLift ¬q11.val < width α) => Nat.le_refl 0 :); have q17 := (Oom.Push.maxi _ _ _ _ (peak_le q14)
                                                                 (peak_le q16) :); (Nat.le_trans q12 q17 :)
                                                               have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                               have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                               have q22 := Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                               have q23 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 (Oom.L (max 0 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q26 := Oom.fuse_neg _ _ _ _ _ _ q25 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q22
                                                               have q27 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ))))
                                                                 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ
                                                                 (max 0 0))) q26 q26
                                                               have q28 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                               have q30 := Oom.fuse_pos _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q27)
                                                               have q31 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 (Oom.L q9) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                               have q34 := Oom.fuse_neg _ _ _ _ _ _ q33 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q30
                                                               have q35 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q9) (Oom.dot (Int.ofNat 1) (Oom.L (max 0 0)) Oom.dotZ)))) _
                                                                 (Oom.Laws.L_leRow _ _ (peak_le q18)) q34
                                                               have q36 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L q9) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                               have q38 := Oom.fuse_pos _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                 (Oom.FM.Forward.toHolds _ _ q35)
                                                               let q39 := Oom.L (Nat.card (Fin W) * q9)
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
                                                               have q50 := @Oom.sum_bound (Fin W) (Fintype.ofFinite (Fin W)) (fun i => if h : i.val < width α then 0 else 0)
                                                               have q51 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) q39 Oom.dotZ)))) _
                                                                 (Oom.Laws.L_leRow _ _ q50) q49
                                                               have q52 := Oom.fuse_cancel _ _ _ _ _ _ q19 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                               have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q51)
                                                               have q55 := Oom.fuse_neg _ _ _ _ _ _ q8 rfl rfl rfl false false q54
                                                               have q57 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L q3) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                               have q61 := fun (q1 : Nat.lt 0 q3) => have q56 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q59 := (Oom.fuse_pos _ _ _ _ _ _ q58
                                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q56 :);
                                                                 (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) q5 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q3 _
                                                                    (@Oom.eq_le q3 _ rfl)) q55 q59 :)
                                                               exact Nat.le_of_not_gt q61)

lemma pad_inj {W : ℕ} {α : Type} [Bus α] [Finite (Pin α)] (h : width α ≤ W) :
    Function.Injective (fun x : α => pad W x) := by
  intro x y eq
  apply Bus.inj
  funext i
  let j := Finite.equivFin _ i
  have hj : j.val < width α := j.isLt
  have := congrFun eq (⟨_, hj.trans_le h⟩ : Fin W)
  simp only [pad, dif_pos hj] at this
  change send x ((Finite.equivFin (Pin α)).symm j) =
    send y ((Finite.equivFin (Pin α)).symm j) at this
  simpa only [j, Equiv.symm_apply_apply] using this

/-- Address-keyed record. -/
abbrev Rec (n w : ℕ) := Fin n × Bits w

/-- Rows of records. -/
abbrev Rows (B b n w : ℕ) := Fin B × Fin b → Rec n w

/-- Rows, with claimed gathering indices within their rows. -/
abbrev Table (B b n w : ℕ) := Rows B b n w × (Fin B → Fin b → Fin b)

namespace Local

variable {B b n w : ℕ}

def check (t : Table B b n w) : Prop :=
  ∀ i, StrictMono (fun j => toLex ((t.1 (i, j)).1, t.2 i j))

/-- Verify row rearrangement using backwards tag (new index to old). -/
def socket (x : Rows B b n w) (t : Table B b n w) (i : Fin B) : Call b (4 * w) :=
  ⟨t.2 i, fun j => pad _ (t.1 (i, j)), fun j => pad _ (x (i, j))⟩

def perm (x : Rows B b n w) (i : Fin B) : Equiv.Perm (Fin b) :=
  Tuple.sort (fun j => (x (i, j)).1)

/-- The unique passing table (with sufficient width). -/
def sort (x : Rows B b n w) : Table B b n w :=
  ((fun p => x (p.1, perm x p.1 p.2)), fun i => perm x i)

lemma sorted (x : Rows B b n w) : Sorted (fun p => ((sort x).1 p).1) :=
  fun i => Tuple.monotone_sort (fun j => (x (i, j)).1)

lemma row (x : Rows B b n w) (i : Fin B) :
    Same (fun j => (sort x).1 (i, j)) (fun j => x (i, j)) :=
  ⟨perm x i, fun _ => rfl⟩

lemma same (x : Rows B b n w) : Same (sort x).1 x :=
  .row (row x)

/-- Order check and Tag validity characterize the sort table. -/
lemma verify (x : Rows B b n w) (t : Table B b n w) (h : Nat.clog 2 n ≤ w) :
    check t ∧ (∀ i, (socket x t i).Valid) ↔ t = sort x := by
  constructor
  · rintro ⟨hc, hv⟩
    let e i := Equiv.ofBijective (t.2 i) (hv i).1
    have eq i j : t.1 (i, j) = x (i, e i j) :=
      (pad_inj (α := Rec n w) (W := 4 * w) (by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := 4 * w
                                                let q3 := width (Fin n × (Fin w → Bool))
                                                let q5 := Oom.L (Nat.clog 2 n)
                                                let q6 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 Oom.dotZ)
                                                have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q16 := fun (q4 : Oom.Miss false q6 → False) (q7 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 Oom.dotZ)) → False) => have q14 := (fun
                                                  (q9 : Oom.Holds false q6) => have q13 := (Oom.fuse_pos _ _ _ _ _ _ q12 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q9 :);
                                                  (q7 q13 :) :); (Oom.pivot _ _ (fun (q8 : Oom.Miss false q6) => q4 q8) q14 :)
                                                let q18 := Oom.dot (Int.ofNat 1) (Oom.L w) Oom.dotZ
                                                let q19 := Oom.dot (Int.ofNat 0) Oom.dotU q18
                                                let q21 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L w) Oom.dotZ)
                                                have q25 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q30 := fun (q17 : Oom.Miss false q19 → Oom.Miss false q6 → False) (q20 : Oom.Miss false q21 → Oom.Miss false q6 → False) (q22 : Oom.Miss false q6) => have q28 := (fun
                                                  (q24 : Oom.Holds false q19) => have q27 := (Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q24 :); (q20 q27 q22 :) :);
                                                  (Oom.pivot _ _ (fun (q23 : Oom.Miss false q19) => q17 q23 q22) q28 :)
                                                let q32 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (Fin n))) (Oom.dot (Int.ofNat 1) q5 Oom.dotZ))
                                                let q34 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (width (Fin n))) Oom.dotZ)
                                                have q39 := Oom.fuse_right _ _ _ _ _ _ q10 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (width (Fin n))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q45 := fun (q31 : Oom.Miss false q32 → False) (q33 : Oom.Miss false q19 → Oom.Miss false q34 → False) (q35 : Oom.Miss false q19) (q36 : Oom.Miss false q6) => have q43 := (fun
                                                  (q38 : Oom.Holds false q32) => have q42 := (Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q36 q38 :); (q33 q35 q42 :) :);
                                                  (Oom.pivot _ _ (fun (q37 : Oom.Miss false q32) => q31 q37) q43 :)
                                                have q46 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin n))
                                                let q48 := Oom.L (width (Fin w → Bool))
                                                let q49 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q48 q18)
                                                have q55 := Oom.fuse_right _ _ _ _ _ _ q10 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q48 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q61 := fun (q47 : Oom.Miss false q49 → False) (q50 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q48 Oom.dotZ)) → Oom.Miss false q34 → False)
                                                  (q51 : Oom.Miss false q19) (q52 : Oom.Miss false q34) => have q59 := (fun (q54 : Oom.Holds false q49) => have q58 := (Oom.fuse_pos _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q51 q54 :); (q50 q58 q52 :) :); (Oom.pivot _ _ (fun (q53 : Oom.Miss false q49) => q47 q53) q59 :)
                                                have q63 := @width_pi _ _ _ (@Finite.of_fintype (Fin w) (Fin.fintype w)) (fun (q62 : Fin w) => instFinitePinBool)
                                                have q64 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                have q65 := Oom.fuse_right _ _ _ _ _ _ q64 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q66 := @Finite.of_fintype (Fin w) (Fin.fintype w)
                                                let q67 := Oom.L (tally fun (i : Fin w) => width Bool)
                                                have q68 := Oom.fuse_left _ _ _ _ _ _ q65 q67 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q69 := Oom.fuse_cancel _ _ _ _ _ _ q68 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q71 := @Eq.refl ℕ (@Finset.sum (Fin w) ℕ _ (@Finset.univ (Fin w) (Fintype.ofFinite (Fin w))) (fun i => width Bool))
                                                have q72 := Oom.eq_le (tally fun (i : Fin w) => width Bool) _ q71
                                                let q74 := Oom.L (Nat.card (Fin w) * peak fun (i : Fin w) => width Bool)
                                                have q77 := fun (q73 : Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q74 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (peak fun (i : Fin w) =>
                                                  width Bool)) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (Nat.card (Fin w))) Oom.dotZ))))) (q75 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q74 Oom.dotZ))) =>
                                                  And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q74 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q73) q75
                                                have q78 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.L (Nat.card (Fin w))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q79 := Oom.fuse_left _ _ _ _ _ _ q78 (Oom.L (peak fun (i : Fin w) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 q74 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q82 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q83 := Oom.fuse_left _ _ _ _ _ _ q82 (Oom.L (Nat.card (Fin w))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (peak fun (i : Fin w) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q86 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin w))
                                                have q87 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin w))) q18)) q86
                                                have q88 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.L (Nat.card (Fin w))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q90 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q87
                                                have q92 := peak_le (fun (q91 : Fin w) => Nat.le_refl (width Bool))
                                                have q93 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q95 := Oom.fuse_left _ _ _ _ _ _ q64 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q98 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q100 := Oom.fuse_pos _ _ _ _ _ _ q99 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                                have q101 := Oom.fuse_neg _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q100
                                                have q102 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _
                                                  (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q101
                                                have q103 := Oom.fuse_pos _ _ _ _ _ _ q94 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q102)
                                                have q104 := Oom.fuse_left _ _ _ _ _ _ q64 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 (Oom.L (peak fun (i : Fin w) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q107 := Oom.fuse_neg _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q103
                                                have q108 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin w) => width Bool)) (Oom.dot (Int.ofNat
                                                  (nat_lit 1)) (Oom.L (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q92) q107
                                                have q109 := Oom.fuse_pos _ _ _ _ _ _ q85 rfl rfl rfl true _ q90 (Oom.FM.Forward.toHolds _ _ q108)
                                                have q110 := Oom.fuse_neg _ _ _ _ _ _ q81 rfl rfl rfl false false q109
                                                let q112 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L w) (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))
                                                have q114 := fun (q111 : Oom.Miss false q112) => Oom.Laws.L_leRow _ _ h (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q5 _ _ _ rfl) q111)
                                                have q115 := Oom.fuse_right _ _ _ _ _ _ q10 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q118 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                have q119 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (Nat.clog 2 n))
                                                have q120 := Oom.fuse_pos _ _ _ _ _ _ q118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q119
                                                have q121 := Oom.fuse_pos _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q120 (Oom.FM.Forward.toHolds _ _ q114)
                                                have q122 := Oom.fuse_cancel _ _ _ _ _ _ q65 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q124 := Oom.fuse_neg _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q121
                                                have q125 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q77 q110 q124)
                                                have q126 := Oom.fuse_cancel _ _ _ _ _ _ q25 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q128 := Oom.fuse_pos _ _ _ _ _ _ q127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q125
                                                have q129 := Oom.fuse_left _ _ _ _ _ _ q65 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 (@Oom.L (@Finset.sum (Fin w) ℕ _ (@Finset.univ (Fin w) (Fintype.ofFinite (Fin w))) (fun i => width Bool))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q132 := Oom.fuse_neg _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q128
                                                have q133 := @Oom.sum_bound (Fin w) (Fintype.ofFinite (Fin w)) (fun i => width Bool)
                                                have q134 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin w) ℕ _ (@Finset.univ (Fin w) (Fintype.ofFinite (Fin w)))
                                                  (fun i => width Bool))) (Oom.dot (Int.ofNat 1) q74 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q133) q132
                                                have q135 := Oom.fuse_cancel _ _ _ _ _ _ q25 (@Oom.L (@Finset.sum (Fin w) ℕ _ (@Finset.univ (Fin w) (Fintype.ofFinite (Fin w))) (fun i => width Bool))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q137 := Oom.fuse_pos _ _ _ _ _ _ q136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q134)
                                                have q138 := Oom.fuse_left _ _ _ _ _ _ q65 (@Oom.L (@Finset.sum (Fin w) ℕ _ (@Finset.univ (Fin w) (Fintype.ofFinite (Fin w))) (fun i => width Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q141 := Oom.fuse_neg _ _ _ _ _ _ q140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q137
                                                have q142 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) q67 (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin w) ℕ _ (@Finset.univ (Fin w)
                                                  (Fintype.ofFinite (Fin w))) (fun i => width Bool))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q72) q141
                                                have q143 := Oom.fuse_cancel _ _ _ _ _ _ q25 q67 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q142)
                                                have q146 := Oom.fuse_neg _ _ _ _ _ _ q70 rfl rfl rfl false false q145
                                                have q147 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q48 (Oom.dot (Int.ofNat 1) q67 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                  (Oom.eq_le _ _ q63)) q146
                                                let q149 := Oom.L (width (Fin n) + width (Fin w → Bool))
                                                let q150 := Oom.dot (Int.negSucc 0) q149 (Oom.dot (Int.ofNat 1) (Oom.L (width (Fin n))) Oom.dotZ)
                                                let q151 := Oom.dot (Int.ofNat 0) Oom.dotU q150
                                                let q153 := Oom.dot (Int.ofNat 1) q149 Oom.dotZ
                                                have q159 := Oom.fuse_right _ _ _ _ _ _ q10 (Oom.L (width (Fin n))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 q149 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q164 := fun (q148 : Oom.Miss false q151 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q48 Oom.dotZ)) → False) (q152 : Oom.Miss false (Oom.dot
                                                  (Int.ofNat 0) Oom.dotU q153) → False) (q154 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q48 Oom.dotZ))) (q155 : Oom.Miss false q34) => have q157 := (fun
                                                  (q156 : Oom.Miss false q151) => q148 q156 q154 :); have q163 := (fun (q158 : Oom.Holds false q151) => have q162 := (Oom.fuse_pos _ _ _ _ _ _ q161 rfl rfl rfl false _ q155 q158 :);
                                                  (q152 q162 :) :); (Oom.pivot _ _ q157 q163 :)
                                                have q165 := @Eq.refl ℕ (width (Fin n) + width (Fin w → Bool))
                                                have q166 := And.left (And.right (Oom.Laws.L_add_up _ _ _ q165))
                                                let q168 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) q153)
                                                have q173 := Oom.fuse_right _ _ _ _ _ _ q10 q149 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 (Oom.L q3) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q179 := fun (q167 : Oom.Miss false q168 → False) (q169 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) Oom.dotZ)) → False) (q170 : Oom.Miss false
                                                  (Oom.dot (Int.ofNat 0) Oom.dotU q153)) => have q177 := (fun (q172 : Oom.Holds false q168) => have q176 := (Oom.fuse_pos _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q170 q172 :); (q169 q176 :) :); (Oom.pivot _ _ (fun (q171 : Oom.Miss false q168) => q167 q171) q177 :)
                                                have q180 := @instFinitePinForall _ _ _ q66 (fun (q62 : Fin w) => instFinitePinBool)
                                                have q181 := Oom.eq_le _ _ (@width_prod _ _ _ _ (@instFinitePinFin n) q180)
                                                have q191 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                                have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 (Oom.L 4) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 0) (Int.negSucc 1) (Int.negSucc 0) rfl
                                                have q196 := fun (q184 : Oom.Miss false (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ)) → False) (q185 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L 4) Oom.dotZ)) → Oom.Miss false q21 → Oom.Miss false q6 → False) (q186 : Oom.Miss false q21) (q187 : Oom.Miss false q6) => have q189 := (fun (q188 : Oom.Miss false
                                                  (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ))) => q184 q188 :); have q195 := (fun (q190 : Oom.Holds false (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot
                                                  (Int.ofNat 1) (Oom.L 4) Oom.dotZ))) => have q194 := (Oom.fuse_pos _ _ _ _ _ _ q193 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q190 :); (q185 q194 q186 q187 :) :);
                                                  (Oom.pivot _ _ q189 q195 :)
                                                have q197 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 4) 2 (@Eq.refl Bool true)
                                                let q199 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) (Oom.L 4) (Oom.dot (Int.negSucc 0) (Oom.L w) Oom.dotZ)))
                                                let q201 := Oom.dot (Int.negSucc 0) (Oom.L q2) q18
                                                let q202 := Oom.dot (Int.ofNat 0) Oom.dotU q201
                                                have q210 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q211 := Oom.fuse_right _ _ _ _ _ _ q210 (Oom.L 4) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q216 := fun (q198 : Oom.Miss false q199 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ)) → Oom.Miss false q21 → False)
                                                  (q200 : Oom.Miss false q6 → Oom.Miss true q202 → False) (q203 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))) (q204 : Oom.Miss false q21)
                                                  (q205 : Oom.Miss false q6) => have q207 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ) rfl q203 :); have q208 := (fun
                                                  (q206 : Oom.Miss false q199) => q198 q206 q207 q204 :); have q215 := (fun (q209 : Oom.Holds false q199) => have q214 := (Oom.fuse_pos _ _ _ _ _ _ q213 rfl rfl rfl true _ q203 q209 :);
                                                  (q200 q205 q214 :) :); (Oom.pivot _ _ q208 q215 :)
                                                have q226 := fun (q217 : Oom.Miss false q32 → False) (q218 : Oom.Miss false q34 → Oom.Miss true q202 → False) (q219 : Oom.Miss false q6) (q220 : Oom.Miss true q202) => have q224 := (fun
                                                  (q222 : Oom.Holds false q32) => have q223 := (Oom.fuse_pos _ _ _ _ _ _ q41 rfl rfl rfl false _ q219 q222 :); (q218 q223 q220 :) :);
                                                  (Oom.pivot _ _ (fun (q221 : Oom.Miss false q32) => q217 q221) q224 :)
                                                let q229 := Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ
                                                have q234 := Oom.fuse_left _ _ _ _ _ _ q55 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 q48 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q240 := fun (q227 : Oom.Miss false q49 → False) (q228 : Oom.Miss false q34 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q48 q229)) → False)
                                                  (q230 : Oom.Miss false q34) (q231 : Oom.Miss true q202) => have q238 := (fun (q233 : Oom.Holds false q49) => have q237 := (Oom.fuse_pos _ _ _ _ _ _ q236 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q231 q233 :); (q228 q230 q237 :) :); (Oom.pivot _ _ (fun (q232 : Oom.Miss false q49) => q227 q232) q238 :)
                                                let q242 := Oom.dot (Int.negSucc 0) q149 (Oom.dot (Int.ofNat 1) q48 Oom.dotZ)
                                                let q243 := Oom.dot (Int.ofNat 0) Oom.dotU q242
                                                have q250 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q251 := Oom.fuse_right _ _ _ _ _ _ q250 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q252 := Oom.fuse_cancel _ _ _ _ _ _ q251 q149 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q256 := fun (q241 : Oom.Miss false q243 → Oom.Miss false q34 → False) (q244 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q149 q229)) → False)
                                                  (q245 : Oom.Miss false q34) (q246 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q48 q229))) => have q248 := (fun (q247 : Oom.Miss false q243) => q241 q247 q245 :);
                                                  have q255 := (fun (q249 : Oom.Holds false q243) => have q254 := (Oom.fuse_pos _ _ _ _ _ _ q253 rfl rfl rfl true _ q246 q249 :); (q244 q254 :) :); (Oom.pivot _ _ q248 q255 :)
                                                have q257 := And.right (And.right (Oom.Laws.L_add_up _ _ _ q165))
                                                have q263 := Oom.fuse_right _ _ _ _ _ _ q250 q149 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q264 := Oom.fuse_cancel _ _ _ _ _ _ q263 (Oom.L q3) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q269 := fun (q258 : Oom.Miss false q168 → False) (q259 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) q229)) → False) (q260 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q149 q229))) => have q267 := (fun (q262 : Oom.Holds false q168) => have q266 := (Oom.fuse_pos _ _ _ _ _ _ q265 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q260 q262 :); (q259 q266 :) :); (Oom.pivot _ _ (fun (q261 : Oom.Miss false q168) => q258 q261) q267 :)
                                                have q285 := fun (q277 : Oom.Miss false q112 → False) (q278 : Oom.Miss false q21 → False) (q279 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))) =>
                                                  have q283 := (fun (q281 : Oom.Holds false q112) => q278 (@Oom.fuse_pos _ _ _ q21 q112 _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q279 q281) :);
                                                  (Oom.pivot _ _ (fun (q280 : Oom.Miss false q112) => q277 q280) q283 :)
                                                have q294 := fun (q286 : Oom.Miss false (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ)) → False) (q287 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L 4) Oom.dotZ)) → Oom.Miss false q21 → False) (q288 : Oom.Miss false q21) => have q290 := (fun (q289 : Oom.Miss false (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot
                                                  (Int.ofNat 1) (Oom.L 4) Oom.dotZ))) => q286 q289 :); have q293 := (fun (q291 : Oom.Holds false (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ))) => q287
                                                  (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q10 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q291) q288 :); (Oom.pivot _ _ q290 q293 :)
                                                have q305 := fun (q295 : Oom.Miss false q199 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ)) → Oom.Miss false q21 → False)
                                                  (q296 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q201) → False) (q297 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ)))
                                                  (q298 : Oom.Miss false q21) => have q300 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 1) (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ) rfl q297 :); have q301 := (fun
                                                  (q299 : Oom.Miss false q199) => q295 q299 q300 q298 :); have q304 := (fun (q302 : Oom.Holds false q199) => q296 (@Oom.fuse_pos _ _ _ _ q199 _ (@Oom.fuse_both _ _ _ q201 _ _ q212 _ _ _ _ rfl)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q297 q302) :); (Oom.pivot _ _ q301 q304 :)
                                                let q307 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q149 q18)
                                                have q315 := fun (q306 : Oom.Miss false q307 → False) (q308 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q149 q229)) → False) (q309 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 1) Oom.dotU q201)) => have q313 := (fun (q311 : Oom.Holds false q307) => q308 (@Oom.fuse_pos _ _ _ _ q307 _ (@Oom.fuse_both _ _ _ _ _ q201
                                                  (@Oom.fuse_cancel _ _ _ q229 q18 q201 q234 q149 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q309 q311) :);
                                                  (Oom.pivot _ _ (fun (q310 : Oom.Miss false q307) => q306 q310) q313 :)
                                                have q316 := Oom.fuse_cancel _ _ _ _ _ _ q10 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q319 := Oom.fuse_pos _ _ _ _ _ _ q318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q114)
                                                have q320 := Oom.fuse_left _ _ _ _ _ _ q39 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q321 := Oom.fuse_cancel _ _ _ _ _ _ q320 (Oom.L (width (Fin n))) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q322 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q323 := Oom.fuse_pos _ _ _ _ _ _ q322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q319 (Oom.FM.Forward.toHolds _ q32 q46)
                                                have q324 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.L (width (Fin n))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q325 := Oom.fuse_cancel _ _ _ _ _ _ q324 q149 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q326 := Oom.fuse_both _ _ _ _ _ _ q325 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q327 := Oom.fuse_neg _ _ _ _ _ _ q326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q323
                                                have q328 := Oom.fuse_left _ _ _ _ _ _ q65 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 q149 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q331 := Oom.fuse_cancel _ _ _ _ _ _ q25 q48 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q333 := Oom.fuse_pos _ _ _ _ _ _ q332 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q147)
                                                have q334 := Oom.fuse_neg _ _ _ _ _ _ q330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q333
                                                have q335 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU q150)) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU q242)) _ (And.left
                                                  (Oom.Laws.L_add_up _ _ _ q165)) q327 q334
                                                have q338 := fun (q1 : Nat.lt q2 q3) => have q182 := (Oom.combine _ _ _ q179 (Oom.Laws.L_leRow _ _ q181) (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q183 := (Oom.combine _ _ _ q61 q147
                                                  (Oom.combine _ _ _ q164 q166 q182) :); have q272 := (fun (q270 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) q229))) => And.left (Oom.Laws.L_ltRow _ _ q1)
                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ q229 rfl) q270) :); have q273 := (Oom.combine _ _ _ q269 (Oom.Laws.L_leRow _ _ q181) q272 :); have q274 := (Oom.combine _ _ _ q240 q147
                                                  (Oom.combine _ _ _ q256 q257 q273) :); have q275 := (Oom.combine _ _ _ q216 (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q2)) (Oom.combine _ _ _ q226 q46 q274) :);
                                                  have q276 := (Oom.combine _ _ _ q30 (Oom.combine _ _ _ q45 q46 q183) (Oom.combine _ _ _ q196 q197 q275) :); have q336 := (Oom.combine _ _ _ q305 (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q2))
                                                  (Oom.combine _ _ _ q315 q335 q273) :); have q337 := (Oom.combine _ _ _ q285 q114 (Oom.combine _ _ _ q294 q197 q336) :); (Oom.combine _ _ _ q16 q276 q337 :)
                                                exact Nat.le_of_not_gt q338))) ((hv i).2 j).symm
    have pe i : e i = perm x i := by
      rw [perm, Tuple.eq_sort_iff']
      have := hc i
      simp_rw [eq] at this
      exact this
    exact Prod.ext
      (funext (fun ⟨i, j⟩ => by rw [eq, pe]; rfl))
      (funext (fun i => by change ⇑(e i) = _; rw [pe]; rfl))
  · rintro rfl
    refine ⟨?_, fun i => ⟨(perm x i).bijective, fun _ => rfl⟩⟩
    intro i
    exact (Tuple.eq_sort_iff' (f := fun j => (x (i, j)).1)).1 rfl

lemma check_gates :
    Gates (fun t : Table B b n w => check t)
      (2 ^ 40 * B * b * (1 + Nat.clog 2 n + Nat.clog 2 b)) := by
  cases b with
  | zero =>
    have : ∀ t : Table B 0 n w, check t := fun _ _ i => Fin.elim0 i
    simp_rw [this]
    (suffices q0 : 0 ≤ 2 ^ 40 * B * 0 * (1 + Nat.clog 2 n + Nat.clog 2 0) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Cost.const (Table B 0 n w) Prop instBusProp (Deck.own (Table B 0 n w)) True
        exact Cost.le q1 q0)); (set_option backward.isDefEq.respectTransparency false in
                                have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                have q3 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                have q4 := Oom.fuse_both _ _ _ _ _ _ q3 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                have q7 := fun (q1 : (Nat.lt (2 ^ 40 * B * 0 * (1 + Nat.clog 2 n + Nat.clog 2 0)) 0 :)) => have q5 := (Oom.FM.Forward.toHolds _ _ (And.right (@Oom.Laws.L_ltRow _ _ q1)) :);
                                  have q6 := (Oom.fuse_pos _ _ _ _ _ _ q4 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5 :); (Oom.Laws.L_zeroRow _ rfl q6 :)
                                exact Nat.le_of_not_gt q7)
  | succ b =>
    unfold check
    simp only [Fin.strictMono_iff_lt_succ, Prod.Lex.toLex_lt_toLex]
    (suffices q0 : (tally fun (i : Fin B) => (tally fun (i : Fin b) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 128) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) n) + (OfNat.ofNat
       (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width (Fin n) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 128) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2))
       (b + OfNat.ofNat (nat_lit 1)))) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin b)) + Nat.card (Fin B) ≤ OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 40) * B * (b + OfNat.ofNat (nat_lit 1)) * (OfNat.ofNat
       (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) n + Nat.clog (OfNat.ofNat (nat_lit 2)) (b + OfNat.ofNat (nat_lit 1))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q3 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Table B (b + 1) n w) instBusProd)
        have q5 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Table B (b + 1) n w) instBusProd)
        have q11 := @Gates.allFin _ (@Finite.of_fintype (Fin b) (Fin.fintype b))
        have q12 := fun (q1 : Fin B) => have q9 := (fun (q2 : Fin b) => have q4 := (Cost.pair (Cost.fst (Cost.eval q3 (q1, Fin.castSucc q2))) (Cost.fst (Cost.eval q3 (q1, Fin.succ q2))) :); have q6 := (Cost.pair (Cost.eval (Cost.eval q5 q1)
          (Fin.castSucc q2)) (Cost.eval (Cost.eval q5 q1) (Fin.succ q2)) :); have q7 := (Cost.pair (@Cost.map _ _ _ _ Prop _ _ _ _ _ q4 (@Gates.eq_pin _ _ (@instFinitePinFin n))) (Cost.map q6 (@Gates.fin_lt (b + 1))) :);
          have q8 := (Cost.pair (Cost.map q4 (@Gates.fin_lt n)) (Cost.map q7 Gates.andProp) :); (Cost.map q8 Gates.orProp :) :); have q10 := (@Cost.lam _ _ _ (@Finite.of_fintype (Fin b) (Fin.fintype b)) _ _ _ _ q9 :); (Cost.map q10 q11 :)
        have q13 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin B) (Fin.fintype B)) _ _ _ _ q12
        have q14 := @Gates.allFin _ (@Finite.of_fintype (Fin B) (Fin.fintype B))
        exact Cost.le (Cost.map q13 q14) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := 2 ^ 40 * B * (b + 1)
                                                let q3 := 1 + Nat.clog 2 n
                                                let q4 := Nat.clog 2 (b + 1)
                                                let q5 := q3 + q4
                                                let q6 := q2 * q5
                                                have q7 := @Finite.of_fintype (Fin B) (Fin.fintype B)
                                                have q8 := @Finite.of_fintype (Fin b) (Fin.fintype b)
                                                let q9 := 128 * q3
                                                let q10 := 0 + 0 + q9
                                                let q11 := 0 + 0 + 2 * width (Fin n)
                                                let q12 := 1 + q4
                                                let q13 := 128 * q12
                                                let q14 := 0 + 0 + q13
                                                let q15 := q11 + q14
                                                let q16 := q15 + 1
                                                let q17 := q10 + q16
                                                let q18 := q17 + 1
                                                let q19 := tally fun (i : Fin b) => q18
                                                let q20 := q19 + Nat.card (Fin b)
                                                let q21 := tally fun (i : Fin B) => q20
                                                let q22 := q21 + Nat.card (Fin B)
                                                have q28 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 25)
                                                have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.negSucc 24) (Int.negSucc 0) rfl
                                                have q33 := fun (q23 : Oom.Miss true (Oom.dot (Int.negSucc 24) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) => have q26 := (fun (q25 : Oom.Miss true (Oom.dot (Int.negSucc 24) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q23 q25 :);
                                                  have q32 := (fun (q27 : Oom.Holds true (Oom.dot (Int.negSucc 24) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q31 := (Oom.fuse_pos _ _ _ _ _ _ q30 rfl rfl rfl false _
                                                  (Oom.miss_neg true (Int.negSucc 0) rfl) q27 :); (q24 q31 :) :); (Oom.pivot _ _ q26 q32 :)
                                                have q40 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q45 := fun (q34 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q35 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 24) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q36 : Oom.Miss true (Oom.dot
                                                  (Int.negSucc 24) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q38 := (fun (q37 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
                                                  (Oom.L 1) Oom.dotZ))) => q34 q37 :); have q44 := (fun (q39 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) =>
                                                  have q43 := (Oom.fuse_pos _ _ _ _ _ _ q42 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q39 :); (q35 q43 q36 :) :); (Oom.pivot _ _ q38 q44 :)
                                                have q46 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                                let q48 := Oom.L (Nat.clog 2 n)
                                                let q49 := Oom.dot (Int.ofNat 1) q48 Oom.dotZ
                                                let q50 := Oom.dot (Int.negSucc 32) Oom.dotU q49
                                                have q56 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 34)
                                                have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 q48 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.negSucc 0) (Int.negSucc 32) (Int.negSucc 0) rfl
                                                have q61 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q48 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.negSucc 39) (Int.negSucc 32) (Int.negSucc 72) rfl
                                                have q66 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q48 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.negSucc 24) (Int.negSucc 32) (Int.negSucc 57) rfl
                                                have q72 := fun (q47 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 24) Oom.dotU (Oom.dot (Int.ofNat 1)
                                                  (Oom.L 1) Oom.dotZ)) → Oom.Miss true q50 → False) (q51 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q48 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 39) Oom.dotU (Oom.dot (Int.negSucc 0) q48 (Oom.dot (Int.negSucc 0)
                                                  (Oom.L 1) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.negSucc 24) Oom.dotU (Oom.dot (Int.negSucc 0) q48 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q52 : Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q53 : Oom.Miss true (Oom.dot (Int.negSucc 24) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) =>
                                                  have q60 := (Oom.weaken true false (Int.negSucc 72) (Int.negSucc 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q52 :); have q65 := (Oom.weaken true true (Int.negSucc 57)
                                                  (Int.negSucc 24) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q53 :); have q70 := (fun (q55 : Oom.Holds true q50) => have q59 := (Oom.fuse_pos _ _ _ _ _ _ q58 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q55 :); have q64 := (Oom.fuse_pos _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q60 q55 :); have q69 := (Oom.fuse_pos _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q65 q55 :);
                                                  (q51 q52 q59 q64 q69 :) :); (Oom.pivot _ _ (fun (q54 : Oom.Miss true q50) => q47 q52 q53 q54) q70 :)
                                                let q74 := Oom.L q3
                                                let q75 := Oom.dot (Int.ofNat 1) q74 Oom.dotZ
                                                let q76 := Oom.dot (Int.ofNat 0) Oom.dotU q75
                                                let q78 := Oom.dot (Int.negSucc 0) q74 Oom.dotZ
                                                let q79 := Oom.dot (Int.negSucc 0) Oom.dotU q78
                                                let q80 := Oom.dot (Int.negSucc 0) q74 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)
                                                let q81 := Oom.dot (Int.negSucc 39) Oom.dotU q80
                                                let q82 := Oom.dot (Int.negSucc 0) q74 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                                let q83 := Oom.dot (Int.negSucc 24) Oom.dotU q82
                                                let q84 := Oom.dot (Int.negSucc 0) q74 q49
                                                let q85 := Oom.dot (Int.negSucc 32) Oom.dotU q84
                                                have q91 := Oom.fuse_cancel _ _ _ _ _ _ q40 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q94 := Oom.fuse_left _ _ _ _ _ _ q40 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.negSucc 32) (Int.ofNat 0) (Int.negSucc 32) rfl
                                                have q98 := Oom.fuse_cancel _ _ _ _ _ _ q61 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.negSucc 39) (Int.ofNat 0) (Int.negSucc 39) rfl
                                                have q102 := Oom.fuse_cancel _ _ _ _ _ _ q66 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.negSucc 24) (Int.ofNat 0) (Int.negSucc 24) rfl
                                                have q107 := fun (q73 : Oom.Miss false q76 → False) (q77 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                  (Oom.L 1) Oom.dotZ)) → Oom.Miss false q79 → Oom.Miss true q81 → Oom.Miss true q83 → Oom.Miss true q85 → False) (q86 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q87 : Oom.Miss true (Oom.dot (Int.negSucc 24) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q88 : Oom.Miss true q50) =>
                                                  have q100 := (Oom.weaken true false (Int.negSucc 39) (Int.negSucc 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q86 :); have q105 := (fun (q90 : Oom.Holds false q76) =>
                                                  have q93 := (Oom.fuse_pos _ _ _ _ _ _ q92 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q90 :); have q97 := (Oom.fuse_pos _ _ _ _ _ _ q96 rfl rfl rfl true _ q88 q90 :);
                                                  have q101 := (Oom.fuse_pos _ _ _ _ _ _ q99 rfl rfl rfl true _ q100 q90 :); have q104 := (Oom.fuse_pos _ _ _ _ _ _ q103 rfl rfl rfl true _ q87 q90 :); (q77 q86 q93 q101 q104 q97 :) :);
                                                  (Oom.pivot _ _ (fun (q89 : Oom.Miss false q76) => q73 q89) q105 :)
                                                have q108 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q3))
                                                have q109 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                have q110 := Oom.fuse_left _ _ _ _ _ _ q109 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q113 := Oom.fuse_neg _ _ _ _ _ _ q112 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q41 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q46))
                                                have q114 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q74 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q108 q113
                                                let q116 := Oom.dot (Int.ofNat 1) (Oom.L b) q78
                                                let q117 := Oom.dot (Int.negSucc 24) Oom.dotU q116
                                                let q119 := Oom.dot (Int.negSucc 0) (Oom.L b) Oom.dotZ
                                                let q120 := Oom.dot (Int.negSucc 0) Oom.dotU q119
                                                let q121 := Oom.dot (Int.negSucc 0) (Oom.L b) q78
                                                let q122 := Oom.dot (Int.negSucc 38) Oom.dotU q121
                                                let q123 := Oom.dot (Int.negSucc 25) Oom.dotU q82
                                                have q132 := Oom.fuse_right _ _ _ _ _ _ q40 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.negSucc 0) (Int.negSucc 24) (Int.negSucc 25) rfl
                                                have q137 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                                have q138 := Oom.fuse_both _ _ _ _ _ _ q137 q74 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.negSucc 38) (Int.negSucc 24) (Int.negSucc 31) rfl
                                                have q145 := fun (q115 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                  (Oom.L 1) Oom.dotZ)) → Oom.Miss false q79 → Oom.Miss true q81 → Oom.Miss true q83 → Oom.Miss true q85 → Oom.Miss true q117 → False)
                                                  (q118 : Oom.Miss false q120 → Oom.Miss false q79 → Oom.Miss true q122 → Oom.Miss true q123 → Oom.Miss true q85 → False) (q124 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q125 : Oom.Miss false q79) (q126 : Oom.Miss true q81) (q127 : Oom.Miss true q83) (q128 : Oom.Miss true q85) => have q130 := (fun
                                                  (q129 : Oom.Miss true q117) => q115 q124 q125 q126 q127 q128 q129 :); have q135 := (Oom.weaken true false (Int.negSucc 25) (Int.negSucc 0) q78 rfl q125 :);
                                                  have q141 := (Oom.weaken true false (Int.negSucc 31) (Int.negSucc 0) q78 rfl q125 :); have q143 := (Oom.weaken true true (Int.negSucc 25) (Int.negSucc 24) q82 rfl q127 :); have q144 := (fun
                                                  (q131 : Oom.Holds true q117) => have q136 := (Oom.fuse_pos _ _ _ _ _ _ q134 rfl rfl rfl false _ q135 q131 :); have q142 := (Oom.fuse_pos _ _ _ _ _ _ q140 rfl rfl rfl true _ q141 q131 :);
                                                  (q118 q136 q125 q142 q143 q128 :) :); (Oom.pivot _ _ q130 q144 :)
                                                let q147 := Oom.dot (Int.ofNat 1) (Oom.L b) Oom.dotZ
                                                let q148 := Oom.dot (Int.ofNat 0) Oom.dotU q147
                                                have q159 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q162 := Oom.fuse_left _ _ _ _ _ _ q40 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 (Oom.L b) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.negSucc 38) (Int.ofNat 0) (Int.negSucc 38) rfl
                                                have q168 := fun (q146 : Oom.Miss false q148 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss false q79 → Oom.Miss true q81 → False)
                                                  (q149 : Oom.Miss false q120 → Oom.Miss false q79 → Oom.Miss true q122 → Oom.Miss true q83 → Oom.Miss true q85 → Oom.Miss true q117 → False) (q150 : Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q151 : Oom.Miss false q79) (q152 : Oom.Miss true q81) (q153 : Oom.Miss true q83) (q154 : Oom.Miss true q85)
                                                  (q155 : Oom.Miss true q117) => have q157 := (fun (q156 : Oom.Miss false q148) => q146 q156 q150 q151 q152 :); have q165 := (Oom.weaken true false (Int.negSucc 38)
                                                  (Int.negSucc 0) q78 rfl q151 :); have q167 := (fun (q158 : Oom.Holds false q148) => have q161 := (Oom.fuse_pos _ _ _ _ _ _ q160 rfl rfl rfl false _ (Oom.miss_neg false
                                                  (Int.negSucc 0) rfl) q158 :); have q166 := (Oom.fuse_pos _ _ _ _ _ _ q164 rfl rfl rfl true _ q165 q158 :); (q149 q161 q151 q166 q153 q154 q155 :) :); (Oom.pivot _ _ q157 q167 :)
                                                let q170 := Oom.dot (Int.ofNat 1) (Oom.L B) Oom.dotZ
                                                let q171 := Oom.dot (Int.negSucc 0) Oom.dotU q170
                                                let q173 := Oom.dot (Int.negSucc 0) (Oom.L B) Oom.dotZ
                                                let q174 := Oom.dot (Int.negSucc 0) Oom.dotU q173
                                                let q175 := Oom.dot (Int.negSucc 0) (Oom.L B) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)
                                                let q176 := Oom.dot (Int.negSucc 40) Oom.dotU q175
                                                have q184 := Oom.fuse_cancel _ _ _ _ _ _ q137 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q185 := Oom.fuse_both _ _ _ _ _ _ q184 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q187 := Oom.fuse_cancel _ _ _ _ _ _ q61 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.negSucc 40) (Int.negSucc 0) (Int.negSucc 41) rfl
                                                have q192 := fun (q169 : Oom.Miss false q148 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                  (Oom.L 1) Oom.dotZ)) → Oom.Miss false q79 → Oom.Miss true q81 → Oom.Miss false q171 → False) (q172 : Oom.Miss false q174 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss false q176 → Oom.Miss false q79 → Oom.Miss false q148 → Oom.Miss true q81 → False) (q177 : Oom.Miss false q148) (q178 : Oom.Miss false
                                                  (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q179 : Oom.Miss false q79) (q180 : Oom.Miss true q81) => have q182 := (fun (q181 : Oom.Miss false q171) =>
                                                  q169 q177 q178 q179 q180 q181 :); have q189 := (Oom.weaken false false (Int.negSucc 41) (Int.negSucc 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q178 :); have q191 := (fun
                                                  (q183 : Oom.Holds false q171) => have q186 := (Oom.fuse_pos _ _ _ _ _ _ q185 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q183 :);
                                                  have q190 := (Oom.fuse_pos _ _ _ _ _ _ q188 rfl rfl rfl false _ q189 q183 :); (q172 q186 q178 q190 q179 q177 q180 :) :); (Oom.pivot _ _ q182 q191 :)
                                                let q194 := Oom.dot (Int.ofNat 0) Oom.dotU q170
                                                have q204 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q207 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.negSucc 40) (Int.ofNat 0) (Int.negSucc 40) rfl
                                                have q211 := fun (q193 : Oom.Miss false q148 → Oom.Miss false q194 → False) (q195 : Oom.Miss false q174 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                  (Oom.L 1) Oom.dotZ)) → Oom.Miss false q176 → Oom.Miss false q79 → Oom.Miss false q148 → Oom.Miss true q81 → Oom.Miss false q171 → False) (q196 : Oom.Miss false q148) (q197 : Oom.Miss false
                                                  (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q198 : Oom.Miss false q79) (q199 : Oom.Miss true q81) (q200 : Oom.Miss false q171) => have q202 := (fun
                                                  (q201 : Oom.Miss false q194) => q193 q196 q201 :); have q208 := (Oom.weaken false false (Int.negSucc 40) (Int.negSucc 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q197 :);
                                                  have q210 := (fun (q203 : Oom.Holds false q194) => have q206 := (Oom.fuse_pos _ _ _ _ _ _ q205 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q203 :);
                                                  have q209 := (Oom.fuse_pos _ _ _ _ _ _ q207 rfl rfl rfl false _ q208 q203 :); (q195 q206 q197 q209 q198 q196 q199 q200 :) :); (Oom.pivot _ _ q202 q210 :)
                                                let q213 := Oom.L (Nat.card (Fin B))
                                                let q214 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q213 q170)
                                                let q216 := Oom.dot (Int.ofNat 1) q213 Oom.dotZ
                                                let q217 := Oom.dot (Int.ofNat 0) Oom.dotU q216
                                                have q222 := Oom.fuse_right _ _ _ _ _ _ q40 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q213 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q228 := fun (q212 : Oom.Miss false q214 → False) (q215 : Oom.Miss false q148 → Oom.Miss false q217 → False) (q218 : Oom.Miss false q148) (q219 : Oom.Miss false q194) => have q226 := (fun
                                                  (q221 : Oom.Holds false q214) => have q225 := (Oom.fuse_pos _ _ _ _ _ _ q224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q219 q221 :); (q215 q218 q225 :) :);
                                                  (Oom.pivot _ _ (fun (q220 : Oom.Miss false q214) => q212 q220) q226 :)
                                                have q229 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin B))
                                                let q231 := Oom.L (Nat.card (Fin b))
                                                let q232 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q231 q147)
                                                let q234 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q231 Oom.dotZ)
                                                have q239 := Oom.fuse_right _ _ _ _ _ _ q40 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q240 := Oom.fuse_cancel _ _ _ _ _ _ q239 q231 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q245 := fun (q230 : Oom.Miss false q232 → False) (q233 : Oom.Miss false q234 → Oom.Miss false q217 → False) (q235 : Oom.Miss false q148) (q236 : Oom.Miss false q217) => have q243 := (fun
                                                  (q238 : Oom.Holds false q232) => have q242 := (Oom.fuse_pos _ _ _ _ _ _ q241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q235 q238 :); (q233 q242 q236 :) :);
                                                  (Oom.pivot _ _ (fun (q237 : Oom.Miss false q232) => q230 q237) q243 :)
                                                have q246 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin b))
                                                let q248 := peak fun (i : Fin b) => q18
                                                let q249 := Oom.L (Nat.card (Fin b) * q248)
                                                let q250 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q249 Oom.dotZ)
                                                let q252 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q249 q216)
                                                have q259 := Oom.fuse_left _ _ _ _ _ _ q40 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q249 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q264 := fun (q247 : Oom.Miss false q250 → Oom.Miss false q234 → False) (q251 : Oom.Miss false q234 → Oom.Miss false q217 → Oom.Miss false q252 → False) (q253 : Oom.Miss false q234)
                                                  (q254 : Oom.Miss false q217) => have q256 := (fun (q255 : Oom.Miss false q250) => q247 q255 q253 :); have q258 := (Oom.weaken false false (Int.negSucc 0) (Int.ofNat 0) q216 rfl q254 :);
                                                  have q263 := (fun (q257 : Oom.Holds false q250) => have q262 := (Oom.fuse_pos _ _ _ _ _ _ q261 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q258 q257 :);
                                                  (q251 q253 q254 q262 :) :); (Oom.pivot _ _ q256 q263 :)
                                                have q265 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin b) * q248))
                                                let q267 := Oom.L q19
                                                let q268 := Oom.dot (Int.ofNat 1) q249 Oom.dotZ
                                                let q269 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q267 q268)
                                                let q271 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q267 q216)
                                                have q277 := Oom.fuse_right _ _ _ _ _ _ q259 q249 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 q267 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q283 := fun (q266 : Oom.Miss false q269 → False) (q270 : Oom.Miss false q234 → Oom.Miss false q217 → Oom.Miss false q271 → False) (q272 : Oom.Miss false q234) (q273 : Oom.Miss false q217)
                                                  (q274 : Oom.Miss false q252) => have q281 := (fun (q276 : Oom.Holds false q269) => have q280 := (Oom.fuse_pos _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q274 q276 :); (q270 q272 q273 q280 :) :); (Oom.pivot _ _ (fun (q275 : Oom.Miss false q269) => q266 q275) q281 :)
                                                have q284 := Oom.fuse_right _ _ _ _ _ _ q109 q249 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q285 := Oom.fuse_left _ _ _ _ _ _ q284 (@Oom.L (@Finset.sum (Fin b) ℕ _ (@Finset.univ (Fin b) (Fintype.ofFinite (Fin b))) (fun i => q18))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q286 := Oom.fuse_cancel _ _ _ _ _ _ q285 q267 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q288 := Oom.fuse_cancel _ _ _ _ _ _ q40 q249 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 (@Oom.L (@Finset.sum (Fin b) ℕ _ (@Finset.univ (Fin b) (Fintype.ofFinite (Fin b))) (fun i => q18))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q291 := @Oom.sum_bound (Fin b) (Fintype.ofFinite (Fin b)) (fun i => q18)
                                                have q292 := Oom.FM.Forward.toHolds _ (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin b) ℕ _ (@Finset.univ (Fin b) (Fintype.ofFinite (Fin b))) (fun i =>
                                                  q18))) q268)) (Oom.Laws.L_leRow _ _ q291)
                                                have q293 := Oom.fuse_pos _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q292
                                                have q294 := Oom.fuse_neg _ _ _ _ _ _ q287 rfl rfl rfl false false q293
                                                have q295 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) q267 (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin b) ℕ _ (@Finset.univ
                                                  (Fin b) (Fintype.ofFinite (Fin b))) (fun i => q18))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q19 _ (@Oom.eq_le q19 _ rfl)) q294
                                                let q297 := Oom.L q20
                                                let q298 := Oom.dot (Int.ofNat 1) q267 Oom.dotZ
                                                let q299 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q297 q298)
                                                let q301 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q297 q216)
                                                have q308 := Oom.fuse_right _ _ _ _ _ _ q259 q267 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q309 := Oom.fuse_cancel _ _ _ _ _ _ q308 q297 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q310 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q313 := fun (q296 : Oom.Miss false q299 → Oom.Miss false q234 → False) (q300 : Oom.Miss false q217 → Oom.Miss false q301 → False) (q302 : Oom.Miss false q234) (q303 : Oom.Miss false q217)
                                                  (q304 : Oom.Miss false q271) => have q306 := (fun (q305 : Oom.Miss false q299) => q296 q305 q302 :); have q312 := (fun (q307 : Oom.Holds false q299) =>
                                                  have q311 := (Oom.fuse_pos _ _ _ _ _ _ q310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q304 q307 :); (q300 q303 q311 :) :); (Oom.pivot _ _ q306 q312 :)
                                                have q314 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q20))
                                                let q316 := peak fun (i : Fin B) => q20
                                                let q317 := Oom.L q316
                                                let q318 := Oom.dot (Int.ofNat 1) q297 Oom.dotZ
                                                let q319 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q317 q318)
                                                let q321 := Oom.dot (Int.ofNat 1) q317 q216
                                                let q322 := Oom.dot (Int.ofNat 0) Oom.dotU q321
                                                have q327 := Oom.fuse_right _ _ _ _ _ _ q259 q297 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q328 := Oom.fuse_cancel _ _ _ _ _ _ q327 q317 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q329 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q333 := fun (q315 : Oom.Miss false q319 → False) (q320 : Oom.Miss false q217 → Oom.Miss false q322 → False) (q323 : Oom.Miss false q217) (q324 : Oom.Miss false q301) => have q331 := (fun
                                                  (q326 : Oom.Holds false q319) => have q330 := (Oom.fuse_pos _ _ _ _ _ _ q329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q324 q326 :); (q320 q323 q330 :) :);
                                                  (Oom.pivot _ _ (fun (q325 : Oom.Miss false q319) => q315 q325) q331 :)
                                                have q335 := Oom.Laws.L_leRow _ _ (peak_le (fun (q334 : Fin B) => Nat.le_refl q20))
                                                let q337 := Oom.L (Nat.card (Fin B) * q316)
                                                let q338 := Oom.dot (Int.ofNat 1) q337 Oom.dotZ
                                                let q339 := Oom.dot (Int.ofNat 0) Oom.dotU q338
                                                let q341 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q337 Oom.dotZ)
                                                have q347 := Oom.fuse_left _ _ _ _ _ _ q259 q317 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 q337 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q351 := Oom.fuse_cancel _ _ _ _ _ _ q40 q337 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q355 := fun (q336 : Oom.Miss false q217 → Oom.Miss false q339 → False) (q340 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q337 q321)) → Oom.Miss false q341 → False) (q342 : Oom.Miss false q217) (q343 : Oom.Miss false q322) => have q345 := (fun (q344 : Oom.Miss false q339) => q336 q342 q344 :);
                                                  have q354 := (fun (q346 : Oom.Holds false q339) => have q350 := (Oom.fuse_pos _ _ _ _ _ _ q349 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q343 q346 :);
                                                  have q353 := (Oom.fuse_pos _ _ _ _ _ _ q352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q346 :); (q340 q350 q353 :) :);
                                                  (Oom.pivot _ _ q345 q354 :)
                                                let q357 := Oom.L q21
                                                let q358 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q357 q338)
                                                let q360 := Oom.dot (Int.ofNat 1) q357 Oom.dotZ
                                                let q361 := Oom.dot (Int.ofNat 0) Oom.dotU q360
                                                have q366 := Oom.fuse_right _ _ _ _ _ _ q40 q337 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q367 := Oom.fuse_cancel _ _ _ _ _ _ q366 q357 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q372 := fun (q356 : Oom.Miss false q358 → False) (q359 : Oom.Miss false q217 → Oom.Miss false q361 → False) (q362 : Oom.Miss false q217) (q363 : Oom.Miss false q339) => have q370 := (fun
                                                  (q365 : Oom.Holds false q358) => have q369 := (Oom.fuse_pos _ _ _ _ _ _ q368 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q363 q365 :); (q359 q362 q369 :) :);
                                                  (Oom.pivot _ _ (fun (q364 : Oom.Miss false q358) => q356 q364) q370 :)
                                                have q373 := Oom.fuse_right _ _ _ _ _ _ q109 q337 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q374 := Oom.fuse_left _ _ _ _ _ _ q373 (@Oom.L (@Finset.sum (Fin B) ℕ _ (@Finset.univ (Fin B) (Fintype.ofFinite (Fin B))) (fun i => q20))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 q357 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q377 := Oom.fuse_cancel _ _ _ _ _ _ q351 (@Oom.L (@Finset.sum (Fin B) ℕ _ (@Finset.univ (Fin B) (Fintype.ofFinite (Fin B))) (fun i => q20))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q379 := @Oom.sum_bound (Fin B) (Fintype.ofFinite (Fin B)) (fun i => q20)
                                                have q380 := Oom.FM.Forward.toHolds _ (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin B) ℕ _ (@Finset.univ (Fin B) (Fintype.ofFinite (Fin B))) (fun i =>
                                                  q20))) q338)) (Oom.Laws.L_leRow _ _ q379)
                                                have q381 := Oom.fuse_pos _ _ _ _ _ _ q378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q380
                                                have q382 := Oom.fuse_neg _ _ _ _ _ _ q376 rfl rfl rfl false false q381
                                                have q383 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) q357 (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin B) ℕ _ (@Finset.univ
                                                  (Fin B) (Fintype.ofFinite (Fin B))) (fun i => q20))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q21 _ (@Oom.eq_le q21 _ rfl)) q382
                                                let q385 := Oom.L q22
                                                let q386 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q385 q360)
                                                have q393 := Oom.fuse_right _ _ _ _ _ _ q40 q357 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q394 := Oom.fuse_cancel _ _ _ _ _ _ q393 q385 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q395 := Oom.fuse_both _ _ _ _ _ _ q394 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q398 := fun (q384 : Oom.Miss false q386 → Oom.Miss false q217 → False) (q387 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q385 Oom.dotZ)) → False)
                                                  (q388 : Oom.Miss false q217) (q389 : Oom.Miss false q361) => have q391 := (fun (q390 : Oom.Miss false q386) => q384 q390 q388 :); have q397 := (fun (q392 : Oom.Holds false q386) =>
                                                  have q396 := (Oom.fuse_pos _ _ _ _ _ _ q395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q389 q392 :); (q387 q396 :) :); (Oom.pivot _ _ q391 q397 :)
                                                have q399 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q22))
                                                have q404 := fun (q401 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q337 q321))) (q402 : Oom.Miss false q341) => And.left (@Oom.Laws.L_mulRow_up _ q316 _ rfl)
                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q337 _ q321 _ (@Oom.Order.step _ _ q213 q317 _ q216 rfl) rfl) q401) q402
                                                let q411 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q173
                                                let q412 := Oom.dot (Int.negSucc 0) Oom.dotU q411
                                                let q413 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q175)
                                                let q414 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q80)
                                                have q425 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 41)
                                                have q426 := Oom.fuse_cancel _ _ _ _ _ _ q425 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q427 := Oom.fuse_both _ _ _ _ _ _ q426 Oom.dotU (Int.negSucc 0) (Int.negSucc 39) (Int.negSucc 0) rfl
                                                have q430 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q431 := Oom.fuse_cancel _ _ _ _ _ _ q430 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.negSucc 0) (Int.negSucc 39) (Int.negSucc 40) rfl
                                                have q434 := Oom.fuse_left _ _ _ _ _ _ q61 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q435 := Oom.fuse_cancel _ _ _ _ _ _ q434 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.negSucc 0) (Int.negSucc 39) (Int.negSucc 40) rfl
                                                have q438 := Oom.fuse_left _ _ _ _ _ _ q61 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q439 := Oom.fuse_cancel _ _ _ _ _ _ q438 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.ofNat 0) (Int.negSucc 39) (Int.negSucc 39) rfl
                                                have q444 := fun (q409 : (Oom.Miss false (Oom.dot (Int.negSucc 39) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 40)) Oom.dotZ)) → False :)) (q410 : (Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) Oom.dotZ)) → Oom.Miss false q174 → Oom.Miss false q412 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss false q413 → Oom.Miss false q79 → Oom.Miss false q148 → Oom.Miss true q414 → Oom.Miss false q171 → False :)) (q415 : Oom.Miss false q174)
                                                  (q416 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q417 : Oom.Miss false q176) (q418 : Oom.Miss false q79) (q419 : Oom.Miss false q148)
                                                  (q420 : Oom.Miss true q81) (q421 : Oom.Miss false q171) => have q423 := (fun (q422 : (Oom.Miss false (Oom.dot (Int.negSucc 39) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                                  (2 ^ 40)) Oom.dotZ)) :)) => q409 q422 :); have q429 := (Oom.weaken false false (Int.negSucc 40) (Int.negSucc 0) q173 rfl q415 :); have q443 := (fun (q424 : (Oom.Holds false (Oom.dot
                                                  (Int.negSucc 39) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 40)) Oom.dotZ)) :)) => have q428 := (Oom.fuse_pos _ _ _ _ _ _ q427 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q424 :); have q433 := (Oom.fuse_pos _ _ _ _ _ _ q432 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q429 q424 :); have q437 := (Oom.fuse_pos _ _ _ _ _ _ q436 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q417 q424 :);
                                                  have q441 := (Oom.fuse_pos _ _ _ _ _ _ q440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q420 q424 :); (q410 q428 q415 q433 q416 q437 q418 q419 q441 q421 :) :);
                                                  (Oom.pivot _ _ q423 q443 :)
                                                have q445 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.V 40) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q446 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.ofNat 40) (Int.negSucc 39) (Int.ofNat 0) rfl
                                                have q447 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 39) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 40) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 40)))
                                                have q448 := Oom.fuse_pos _ _ _ _ _ _ q446 rfl rfl rfl true _ Oom.miss_zero q447
                                                have q449 := Oom.fuse_left _ _ _ _ _ _ q109 (Oom.V 40) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q450 := Oom.fuse_cancel _ _ _ _ _ _ q449 (Oom.L (2 ^ 40) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q451 := Oom.fuse_both _ _ _ _ _ _ q450 Oom.dotU (Int.ofNat 0) (Int.negSucc 39) (Int.ofNat 40) rfl
                                                have q452 := Oom.fuse_neg _ _ _ _ _ _ q451 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q448
                                                have q453 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 40)) (Oom.dot (Int.negSucc 0) (Oom.V 40) Oom.dotZ))) :) _
                                                  (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ 40 :))) q452
                                                let q455 := Oom.L (2 ^ 40 * B)
                                                let q456 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q455 q411)
                                                let q458 := Oom.dot (Int.negSucc 0) q455 Oom.dotZ
                                                let q459 := Oom.dot (Int.negSucc 0) Oom.dotU q458
                                                let q460 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))
                                                let q461 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot (Int.ofNat 1) (Oom.L B) q80))
                                                have q474 := Oom.fuse_right _ _ _ _ _ _ q40 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q475 := Oom.fuse_right _ _ _ _ _ _ q474 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q476 := Oom.fuse_cancel _ _ _ _ _ _ q475 q455 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q479 := Oom.fuse_right _ _ _ _ _ _ q61 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q480 := Oom.fuse_right _ _ _ _ _ _ q479 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q481 := Oom.fuse_cancel _ _ _ _ _ _ q480 q455 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q484 := Oom.fuse_cancel _ _ _ _ _ _ q438 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q485 := Oom.fuse_right _ _ _ _ _ _ q484 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 q455 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q490 := fun (q454 : (Oom.Miss false q456 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) Oom.dotZ)) → Oom.Miss false q174 → False :))
                                                  (q457 : Oom.Miss false q459 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                  (Oom.L 1) Oom.dotZ)) → Oom.Miss false q460 → Oom.Miss false q79 → Oom.Miss false q148 → Oom.Miss true q461 → Oom.Miss false q171 → False) (q462 : (Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) Oom.dotZ)) :)) (q463 : Oom.Miss false q174) (q464 : Oom.Miss false q412) (q465 : Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q466 : Oom.Miss false q413) (q467 : Oom.Miss false q79) (q468 : Oom.Miss false q148) (q469 : Oom.Miss true q414)
                                                  (q470 : Oom.Miss false q171) => have q472 := (fun (q471 : Oom.Miss false q456) => q454 q471 q462 q463 :); have q489 := (fun (q473 : Oom.Holds false q456) =>
                                                  have q478 := (Oom.fuse_pos _ _ _ _ _ _ q477 rfl rfl rfl false _ q464 q473 :); have q483 := (Oom.fuse_pos _ _ _ _ _ _ q482 rfl rfl rfl false _ q466 q473 :);
                                                  have q488 := (Oom.fuse_pos _ _ _ _ _ _ q487 rfl rfl rfl true _ q469 q473 :); (q457 q478 q465 q483 q467 q468 q488 q470 :) :); (Oom.pivot _ _ q472 q489 :)
                                                have q491 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (2 ^ 40 * B :))
                                                let q493 := Oom.L (b + 1)
                                                let q494 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q493 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))
                                                let q496 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q493 Oom.dotZ)
                                                let q497 := Oom.dot (Int.negSucc 0) q493 q458
                                                let q498 := Oom.dot (Int.negSucc 0) Oom.dotU q497
                                                let q499 := Oom.dot (Int.ofNat 1) (Oom.L B) q78
                                                let q500 := Oom.dot (Int.negSucc 0) q455 q499
                                                let q501 := Oom.dot (Int.negSucc 0) q493 q500
                                                let q502 := Oom.dot (Int.ofNat 0) Oom.dotU q501
                                                have q512 := Oom.fuse_right _ _ _ _ _ _ q40 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 q493 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q516 := Oom.fuse_left _ _ _ _ _ _ q512 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q517 := Oom.fuse_cancel _ _ _ _ _ _ q516 q493 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q520 := Oom.fuse_left _ _ _ _ _ _ q512 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q521 := Oom.fuse_left _ _ _ _ _ _ q520 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q522 := Oom.fuse_left _ _ _ _ _ _ q521 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q523 := Oom.fuse_cancel _ _ _ _ _ _ q522 q493 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q528 := fun (q492 : Oom.Miss false q494 → False)
                                                  (q495 : Oom.Miss false q459 → Oom.Miss false q496 → Oom.Miss false q498 → Oom.Miss false q79 → Oom.Miss false q148 → Oom.Miss true q502 → Oom.Miss false q171 → False)
                                                  (q503 : Oom.Miss false q459) (q504 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q505 : Oom.Miss false q460) (q506 : Oom.Miss false q79)
                                                  (q507 : Oom.Miss false q148) (q508 : Oom.Miss true q461) (q509 : Oom.Miss false q171) => have q526 := (fun (q511 : Oom.Holds false q494) => have q515 := (Oom.fuse_pos _ _ _ _ _ _ q514
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q504 q511 :); have q519 := (Oom.fuse_pos _ _ _ _ _ _ q518 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q505 q511 :); have q525 := (Oom.fuse_pos _ _ _ _ _ _ q524 rfl rfl rfl true _ q508 q511 :); (q495 q503 q515 q519 q506 q507 q525 q509 :) :);
                                                  (Oom.pivot _ _ (fun (q510 : Oom.Miss false q494) => q492 q510) q526 :)
                                                have q529 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (b + 1)))
                                                let q531 := Oom.L q2
                                                let q532 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q531 q497)
                                                let q534 := Oom.dot (Int.negSucc 0) q531 Oom.dotZ
                                                let q535 := Oom.dot (Int.negSucc 0) Oom.dotU q534
                                                let q536 := Oom.dot (Int.negSucc 0) q531 q499
                                                let q537 := Oom.dot (Int.ofNat 0) Oom.dotU q536
                                                have q548 := Oom.fuse_right _ _ _ _ _ _ q40 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q549 := Oom.fuse_right _ _ _ _ _ _ q548 q493 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q550 := Oom.fuse_cancel _ _ _ _ _ _ q549 q531 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q551 := Oom.fuse_both _ _ _ _ _ _ q550 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q553 := Oom.fuse_left _ _ _ _ _ _ q162 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q554 := Oom.fuse_right _ _ _ _ _ _ q553 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q555 := Oom.fuse_right _ _ _ _ _ _ q554 q493 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q556 := Oom.fuse_cancel _ _ _ _ _ _ q555 q531 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q557 := Oom.fuse_both _ _ _ _ _ _ q556 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q560 := fun (q530 : Oom.Miss false q532 → Oom.Miss false q459 → Oom.Miss false q496 → False)
                                                  (q533 : Oom.Miss false q535 → Oom.Miss false q79 → Oom.Miss false q148 → Oom.Miss true q537 → Oom.Miss false q171 → False) (q538 : Oom.Miss false q459) (q539 : Oom.Miss false q496)
                                                  (q540 : Oom.Miss false q498) (q541 : Oom.Miss false q79) (q542 : Oom.Miss false q148) (q543 : Oom.Miss true q502) (q544 : Oom.Miss false q171) => have q546 := (fun
                                                  (q545 : Oom.Miss false q532) => q530 q545 q538 q539 :); have q559 := (fun (q547 : Oom.Holds false q532) => have q552 := (Oom.fuse_pos _ _ _ _ _ _ q551 rfl rfl rfl false _ q540 q547 :);
                                                  have q558 := (Oom.fuse_pos _ _ _ _ _ _ q557 rfl rfl rfl true _ q543 q547 :); (q533 q552 q541 q542 q558 q544 :) :); (Oom.pivot _ _ q546 q559 :)
                                                have q565 := fun (q561 : Oom.Miss false q532) (q562 : Oom.Miss false q459) (q563 : Oom.Miss false q496) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                  (@Oom.Order.ins _ q531 _ q497 _ (@Oom.Order.step _ _ q455 q493 _ q458 rfl) rfl) q561) q562 q563
                                                let q567 := Oom.L q5
                                                let q568 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q567 q78)
                                                let q570 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q567 Oom.dotZ)
                                                let q571 := Oom.dot (Int.negSucc 0) q567 (Oom.dot (Int.negSucc 0) q531 q170)
                                                let q572 := Oom.dot (Int.ofNat 0) Oom.dotU q571
                                                have q580 := Oom.fuse_cancel _ _ _ _ _ _ q132 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q581 := Oom.fuse_both _ _ _ _ _ _ q580 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q583 := Oom.fuse_left _ _ _ _ _ _ q132 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q584 := Oom.fuse_left _ _ _ _ _ _ q583 q531 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q585 := Oom.fuse_cancel _ _ _ _ _ _ q584 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q586 := Oom.fuse_both _ _ _ _ _ _ q585 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q590 := fun (q566 : Oom.Miss false q568 → False) (q569 : Oom.Miss false q535 → Oom.Miss false q570 → Oom.Miss false q148 → Oom.Miss true q572 → Oom.Miss false q171 → False)
                                                  (q573 : Oom.Miss false q535) (q574 : Oom.Miss false q79) (q575 : Oom.Miss false q148) (q576 : Oom.Miss true q537) (q577 : Oom.Miss false q171) => have q588 := (fun
                                                  (q579 : Oom.Holds false q568) => have q582 := (Oom.fuse_pos _ _ _ _ _ _ q581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q574 q579 :);
                                                  have q587 := (Oom.fuse_pos _ _ _ _ _ _ q586 rfl rfl rfl true _ q576 q579 :); (q569 q573 q582 q575 q587 q577 :) :); (Oom.pivot _ _ (fun (q578 : Oom.Miss false q568) => q566 q578) q588 :)
                                                have q591 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q5))
                                                let q593 := Oom.L q6
                                                let q594 := Oom.dot (Int.negSucc 0) q567 q534
                                                let q595 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q593 q594)
                                                let q597 := Oom.dot (Int.negSucc 0) q593 q170
                                                let q598 := Oom.dot (Int.ofNat 0) Oom.dotU q597
                                                have q607 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q608 := Oom.fuse_right _ _ _ _ _ _ q607 q531 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q609 := Oom.fuse_right _ _ _ _ _ _ q608 q567 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q610 := Oom.fuse_cancel _ _ _ _ _ _ q609 q593 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q611 := Oom.fuse_both _ _ _ _ _ _ q610 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q614 := fun (q592 : Oom.Miss false q595 → Oom.Miss false q535 → Oom.Miss false q570 → False) (q596 : Oom.Miss false q148 → Oom.Miss true q598 → Oom.Miss false q171 → False)
                                                  (q599 : Oom.Miss false q535) (q600 : Oom.Miss false q570) (q601 : Oom.Miss false q148) (q602 : Oom.Miss true q572) (q603 : Oom.Miss false q171) => have q605 := (fun
                                                  (q604 : Oom.Miss false q595) => q592 q604 q599 q600 :); have q613 := (fun (q606 : Oom.Holds false q595) => have q612 := (Oom.fuse_pos _ _ _ _ _ _ q611 rfl rfl rfl true _ q602 q606 :);
                                                  (q596 q601 q612 q603 :) :); (Oom.pivot _ _ q605 q613 :)
                                                have q619 := fun (q615 : Oom.Miss false q595) (q616 : Oom.Miss false q535) (q617 : Oom.Miss false q570) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                  (@Oom.Order.ins _ q593 _ q594 _ (@Oom.Order.step _ _ q531 q567 _ q534 rfl) rfl) q615) q616 q617
                                                let q622 := Oom.dot (Int.negSucc 0) q593 Oom.dotZ
                                                let q623 := Oom.dot (Int.ofNat 1) q213 q622
                                                let q624 := Oom.dot (Int.ofNat 0) Oom.dotU q623
                                                let q625 := Oom.dot (Int.negSucc 0) Oom.dotU q216
                                                have q631 := Oom.fuse_left _ _ _ _ _ _ q222 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q632 := Oom.fuse_cancel _ _ _ _ _ _ q631 q213 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q633 := Oom.fuse_both _ _ _ _ _ _ q632 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q635 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q639 := fun (q620 : Oom.Miss false q214 → False) (q621 : Oom.Miss false q148 → Oom.Miss true q624 → Oom.Miss false q625 → False) (q626 : Oom.Miss false q148) (q627 : Oom.Miss true q598)
                                                  (q628 : Oom.Miss false q171) => have q637 := (fun (q630 : Oom.Holds false q214) => have q634 := (Oom.fuse_pos _ _ _ _ _ _ q633 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q627 q630 :); have q636 := (Oom.fuse_pos _ _ _ _ _ _ q635 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q628 q630 :);
                                                  (q621 q626 q634 q636 :) :); (Oom.pivot _ _ (fun (q629 : Oom.Miss false q214) => q620 q629) q637 :)
                                                have q650 := fun (q640 : Oom.Miss false q232 → False) (q641 : Oom.Miss false q234 → Oom.Miss true q624 → Oom.Miss false q625 → False) (q642 : Oom.Miss false q148) (q643 : Oom.Miss true q624)
                                                  (q644 : Oom.Miss false q625) => have q648 := (fun (q646 : Oom.Holds false q232) => have q647 := (Oom.fuse_pos _ _ _ _ _ _ q241 rfl rfl rfl false _ q642 q646 :); (q641 q647 q643 q644 :) :);
                                                  (Oom.pivot _ _ (fun (q645 : Oom.Miss false q232) => q640 q645) q648 :)
                                                have q661 := fun (q651 : Oom.Miss false q250 → Oom.Miss false q234 → False) (q652 : Oom.Miss false q234 → Oom.Miss true q624 → Oom.Miss false q252 → False) (q653 : Oom.Miss false q234)
                                                  (q654 : Oom.Miss true q624) (q655 : Oom.Miss false q625) => have q657 := (fun (q656 : Oom.Miss false q250) => q651 q656 q653 :); have q660 := (fun (q658 : Oom.Holds false q250) =>
                                                  have q659 := (Oom.fuse_pos _ _ _ _ _ _ q261 rfl rfl rfl false _ q655 q658 :); (q652 q653 q654 q659 :) :); (Oom.pivot _ _ q657 q660 :)
                                                have q672 := fun (q662 : Oom.Miss false q269 → False) (q663 : Oom.Miss false q234 → Oom.Miss true q624 → Oom.Miss false q271 → False) (q664 : Oom.Miss false q234) (q665 : Oom.Miss true q624)
                                                  (q666 : Oom.Miss false q252) => have q670 := (fun (q668 : Oom.Holds false q269) => have q669 := (Oom.fuse_pos _ _ _ _ _ _ q279 rfl rfl rfl false _ q666 q668 :); (q663 q664 q665 q669 :) :);
                                                  (Oom.pivot _ _ (fun (q667 : Oom.Miss false q269) => q662 q667) q670 :)
                                                have q683 := fun (q673 : Oom.Miss false q299 → Oom.Miss false q234 → False) (q674 : Oom.Miss true q624 → Oom.Miss false q301 → False) (q675 : Oom.Miss false q234) (q676 : Oom.Miss true q624)
                                                  (q677 : Oom.Miss false q271) => have q679 := (fun (q678 : Oom.Miss false q299) => q673 q678 q675 :); have q682 := (fun (q680 : Oom.Holds false q299) =>
                                                  have q681 := (Oom.fuse_pos _ _ _ _ _ _ q310 rfl rfl rfl false _ q677 q680 :); (q674 q676 q681 :) :); (Oom.pivot _ _ q679 q682 :)
                                                have q693 := fun (q684 : Oom.Miss false q319 → False) (q685 : Oom.Miss true q624 → Oom.Miss false q322 → False) (q686 : Oom.Miss true q624) (q687 : Oom.Miss false q301) => have q691 := (fun
                                                  (q689 : Oom.Holds false q319) => have q690 := (Oom.fuse_pos _ _ _ _ _ _ q329 rfl rfl rfl false _ q687 q689 :); (q685 q686 q690 :) :);
                                                  (Oom.pivot _ _ (fun (q688 : Oom.Miss false q319) => q684 q688) q691 :)
                                                have q704 := fun (q694 : Oom.Miss false q339 → Oom.Miss true q624 → False) (q695 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q337 q321)) → Oom.Miss false q341 → False) (q696 : Oom.Miss true q624) (q697 : Oom.Miss false q322) => have q699 := (fun (q698 : Oom.Miss false q339) => q694 q698 q696 :);
                                                  have q703 := (fun (q700 : Oom.Holds false q339) => have q701 := (Oom.fuse_pos _ _ _ _ _ _ q352 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q700 :); (q695
                                                  (@Oom.fuse_pos _ _ _ _ q339 q322 q349 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q697 q700) q701 :) :); (Oom.pivot _ _ q699 q703 :)
                                                have q714 := fun (q705 : Oom.Miss false q358 → False) (q706 : Oom.Miss false q361 → Oom.Miss true q624 → False) (q707 : Oom.Miss false q339) (q708 : Oom.Miss true q624) => have q712 := (fun
                                                  (q710 : Oom.Holds false q358) => have q711 := (Oom.fuse_pos _ _ _ _ _ _ q368 rfl rfl rfl false _ q707 q710 :); (q706 q711 q708 :) :);
                                                  (Oom.pivot _ _ (fun (q709 : Oom.Miss false q358) => q705 q709) q712 :)
                                                let q716 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q385 q216)
                                                let q718 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q385 q622)
                                                have q724 := Oom.fuse_left _ _ _ _ _ _ q40 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q725 := Oom.fuse_right _ _ _ _ _ _ q724 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q726 := Oom.fuse_cancel _ _ _ _ _ _ q725 q385 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q727 := Oom.fuse_both _ _ _ _ _ _ q726 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q730 := fun (q715 : Oom.Miss false q716 → Oom.Miss false q361 → False) (q717 : Oom.Miss true q718 → False) (q719 : Oom.Miss false q361) (q720 : Oom.Miss true q624) => have q722 := (fun
                                                  (q721 : Oom.Miss false q716) => q715 q721 q719 :); have q729 := (fun (q723 : Oom.Holds false q716) => have q728 := (Oom.fuse_pos _ _ _ _ _ _ q727 rfl rfl rfl true _ q720 q723 :);
                                                  (q717 q728 :) :); (Oom.pivot _ _ q722 q729 :)
                                                have q759 := fun (q742 : (Oom.Miss false (Oom.dot (Int.negSucc 39) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 40)) Oom.dotZ)) → False :)) (q743 : (Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) Oom.dotZ)) → Oom.Miss false q174 → Oom.Miss false q412 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss false q413 → Oom.Miss false q79 → Oom.Miss false q148 → Oom.Miss true q414 → False :)) (q744 : Oom.Miss false q174) (q745 : Oom.Miss false
                                                  (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q746 : Oom.Miss false q176) (q747 : Oom.Miss false q79) (q748 : Oom.Miss false q148)
                                                  (q749 : Oom.Miss true q81) => have q751 := (fun (q750 : (Oom.Miss false (Oom.dot (Int.negSucc 39) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 40)) Oom.dotZ)) :)) => q742 q750 :);
                                                  have q754 := (Oom.weaken false false (Int.negSucc 40) (Int.negSucc 0) q173 rfl q744 :); have q758 := (fun (q752 : (Oom.Holds false (Oom.dot (Int.negSucc 39) Oom.dotU (Oom.dot (Int.ofNat 1)
                                                  (Oom.L (2 ^ 40)) Oom.dotZ)) :)) => have q753 := (Oom.fuse_pos _ _ _ _ _ _ q427 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q752 :);
                                                  have q755 := (Oom.fuse_pos _ _ _ _ _ _ q432 rfl rfl rfl false _ q754 q752 :); have q756 := (Oom.fuse_pos _ _ _ _ _ _ q436 rfl rfl rfl false _ q746 q752 :);
                                                  have q757 := (Oom.fuse_pos _ _ _ _ _ _ q440 rfl rfl rfl true _ q749 q752 :); (q743 q753 q744 q755 q745 q756 q747 q748 q757 :) :); (Oom.pivot _ _ q751 q758 :)
                                                have q777 := fun (q760 : (Oom.Miss false q456 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) Oom.dotZ)) → Oom.Miss false q174 → False :))
                                                  (q761 : Oom.Miss false q459 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                  (Oom.L 1) Oom.dotZ)) → Oom.Miss false q460 → Oom.Miss false q79 → Oom.Miss false q148 → Oom.Miss true q461 → False) (q762 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L (2 ^ 40)) Oom.dotZ)) :)) (q763 : Oom.Miss false q174) (q764 : Oom.Miss false q412) (q765 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                  (Oom.L 1) Oom.dotZ))) (q766 : Oom.Miss false q413) (q767 : Oom.Miss false q79) (q768 : Oom.Miss false q148) (q769 : Oom.Miss true q414) => have q771 := (fun (q770 : Oom.Miss false q456) =>
                                                  q760 q770 q762 q763 :); have q776 := (fun (q772 : Oom.Holds false q456) => have q773 := (Oom.fuse_pos _ _ _ _ _ _ q477 rfl rfl rfl false _ q764 q772 :);
                                                  have q774 := (Oom.fuse_pos _ _ _ _ _ _ q482 rfl rfl rfl false _ q766 q772 :); have q775 := (Oom.fuse_pos _ _ _ _ _ _ q487 rfl rfl rfl true _ q769 q772 :);
                                                  (q761 q773 q765 q774 q767 q768 q775 :) :); (Oom.pivot _ _ q771 q776 :)
                                                have q793 := fun (q778 : Oom.Miss false q494 → False)
                                                  (q779 : Oom.Miss false q459 → Oom.Miss false q496 → Oom.Miss false q498 → Oom.Miss false q79 → Oom.Miss false q148 → Oom.Miss true q502 → False) (q780 : Oom.Miss false q459)
                                                  (q781 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q782 : Oom.Miss false q460) (q783 : Oom.Miss false q79) (q784 : Oom.Miss false q148)
                                                  (q785 : Oom.Miss true q461) => have q791 := (fun (q787 : Oom.Holds false q494) => have q788 := (Oom.fuse_pos _ _ _ _ _ _ q518 rfl rfl rfl false _ q782 q787 :);
                                                  have q789 := (Oom.fuse_pos _ _ _ _ _ _ q524 rfl rfl rfl true _ q785 q787 :); (q779 q780 (@Oom.fuse_pos _ _ _ q496 q494 _ q514 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ q781 q787) q788 q783 q784 q789 :) :); (Oom.pivot _ _ (fun (q786 : Oom.Miss false q494) => q778 q786) q791 :)
                                                have q808 := fun (q794 : Oom.Miss false q532 → Oom.Miss false q459 → Oom.Miss false q496 → False)
                                                  (q795 : Oom.Miss false q535 → Oom.Miss false q79 → Oom.Miss false q148 → Oom.Miss true q537 → False) (q796 : Oom.Miss false q459) (q797 : Oom.Miss false q496) (q798 : Oom.Miss false q498)
                                                  (q799 : Oom.Miss false q79) (q800 : Oom.Miss false q148) (q801 : Oom.Miss true q502) => have q803 := (fun (q802 : Oom.Miss false q532) => q794 q802 q796 q797 :); have q807 := (fun
                                                  (q804 : Oom.Holds false q532) => have q805 := (Oom.fuse_pos _ _ _ _ _ _ q551 rfl rfl rfl false _ q798 q804 :); have q806 := (Oom.fuse_pos _ _ _ _ _ _ q557 rfl rfl rfl true _ q801 q804 :);
                                                  (q795 q805 q799 q800 q806 :) :); (Oom.pivot _ _ q803 q807 :)
                                                have q821 := fun (q809 : Oom.Miss false q568 → False) (q810 : Oom.Miss false q535 → Oom.Miss false q570 → Oom.Miss false q148 → Oom.Miss true q572 → False) (q811 : Oom.Miss false q535)
                                                  (q812 : Oom.Miss false q79) (q813 : Oom.Miss false q148) (q814 : Oom.Miss true q537) => have q819 := (fun (q816 : Oom.Holds false q568) =>
                                                  have q817 := (Oom.fuse_pos _ _ _ _ _ _ q581 rfl rfl rfl false _ q812 q816 :); have q818 := (Oom.fuse_pos _ _ _ _ _ _ q586 rfl rfl rfl true _ q814 q816 :); (q810 q811 q817 q813 q818 :) :);
                                                  (Oom.pivot _ _ (fun (q815 : Oom.Miss false q568) => q809 q815) q819 :)
                                                have q833 := fun (q822 : Oom.Miss false q595 → Oom.Miss false q535 → Oom.Miss false q570 → False) (q823 : Oom.Miss false q148 → Oom.Miss true q598 → False) (q824 : Oom.Miss false q535)
                                                  (q825 : Oom.Miss false q570) (q826 : Oom.Miss false q148) (q827 : Oom.Miss true q572) => have q829 := (fun (q828 : Oom.Miss false q595) => q822 q828 q824 q825 :); have q832 := (fun
                                                  (q830 : Oom.Holds false q595) => have q831 := (Oom.fuse_pos _ _ _ _ _ _ q611 rfl rfl rfl true _ q827 q830 :); (q823 q826 q831 :) :); (Oom.pivot _ _ q829 q832 :)
                                                have q843 := fun (q834 : Oom.Miss false q214 → False) (q835 : Oom.Miss false q148 → Oom.Miss true q624 → False) (q836 : Oom.Miss false q148) (q837 : Oom.Miss true q598) => have q841 := (fun
                                                  (q839 : Oom.Holds false q214) => have q840 := (Oom.fuse_pos _ _ _ _ _ _ q633 rfl rfl rfl true _ q837 q839 :); (q835 q836 q840 :) :);
                                                  (Oom.pivot _ _ (fun (q838 : Oom.Miss false q214) => q834 q838) q841 :)
                                                have q853 := fun (q844 : Oom.Miss false q232 → False) (q845 : Oom.Miss false q234 → Oom.Miss true q624 → False) (q846 : Oom.Miss false q148) (q847 : Oom.Miss true q624) => have q851 := (fun
                                                  (q849 : Oom.Holds false q232) => have q850 := (Oom.fuse_pos _ _ _ _ _ _ q241 rfl rfl rfl false _ q846 q849 :); (q845 q850 q847 :) :);
                                                  (Oom.pivot _ _ (fun (q848 : Oom.Miss false q232) => q844 q848) q851 :)
                                                have q863 := fun (q854 : Oom.Miss false q250 → Oom.Miss false q234 → False) (q855 : Oom.Miss false q234 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q268) → Oom.Miss true q624 → False)
                                                  (q856 : Oom.Miss false q234) (q857 : Oom.Miss true q624) => have q859 := (fun (q858 : Oom.Miss false q250) => q854 q858 q856 :); have q862 := (fun (q860 : Oom.Holds false q250) => q855 q856
                                                  (@Oom.fuse_pos _ _ _ _ q250 _ (@Oom.fuse_both _ _ _ q268 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q40 q249 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q860) q857 :); (Oom.pivot _ _ q859 q862 :)
                                                have q871 := Oom.fuse_right _ _ _ _ _ _ q40 q249 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q872 := Oom.fuse_cancel _ _ _ _ _ _ q871 q267 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q873 := Oom.fuse_both _ _ _ _ _ _ q872 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q877 := fun (q864 : Oom.Miss false q269 → False) (q865 : Oom.Miss false q234 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q298) → Oom.Miss true q624 → False)
                                                  (q866 : Oom.Miss false q234) (q867 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q268)) (q868 : Oom.Miss true q624) => have q875 := (fun (q870 : Oom.Holds false q269) =>
                                                  have q874 := (Oom.fuse_pos _ _ _ _ _ _ q873 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q867 q870 :); (q865 q866 q874 q868 :) :);
                                                  (Oom.pivot _ _ (fun (q869 : Oom.Miss false q269) => q864 q869) q875 :)
                                                have q886 := Oom.fuse_right _ _ _ _ _ _ q40 q267 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q887 := Oom.fuse_cancel _ _ _ _ _ _ q886 q297 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q888 := Oom.fuse_both _ _ _ _ _ _ q887 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q891 := fun (q878 : Oom.Miss false q299 → Oom.Miss false q234 → False) (q879 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q318) → Oom.Miss true q624 → False)
                                                  (q880 : Oom.Miss false q234) (q881 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q298)) (q882 : Oom.Miss true q624) => have q884 := (fun (q883 : Oom.Miss false q299) => q878 q883 q880 :);
                                                  have q890 := (fun (q885 : Oom.Holds false q299) => have q889 := (Oom.fuse_pos _ _ _ _ _ _ q888 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q881 q885 :);
                                                  (q879 q889 q882 :) :); (Oom.pivot _ _ q884 q890 :)
                                                have q898 := Oom.fuse_right _ _ _ _ _ _ q40 q297 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q899 := Oom.fuse_cancel _ _ _ _ _ _ q898 q317 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q900 := Oom.fuse_both _ _ _ _ _ _ q899 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q904 := fun (q892 : Oom.Miss false q319 → False) (q893 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q317 Oom.dotZ)) → Oom.Miss true q624 → False)
                                                  (q894 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q318)) (q895 : Oom.Miss true q624) => have q902 := (fun (q897 : Oom.Holds false q319) => have q901 := (Oom.fuse_pos _ _ _ _ _ _ q900
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q894 q897 :); (q893 q901 q895 :) :); (Oom.pivot _ _ (fun (q896 : Oom.Miss false q319) => q892 q896) q902 :)
                                                have q912 := Oom.fuse_cancel _ _ _ _ _ _ q40 q337 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q913 := Oom.fuse_both _ _ _ _ _ _ q912 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q916 := fun (q905 : Oom.Miss false q341 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q317 Oom.dotZ)) → False)
                                                  (q906 : Oom.Miss false q339 → Oom.Miss true q624 → False) (q907 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q317 Oom.dotZ))) (q908 : Oom.Miss true q624) =>
                                                  have q910 := (fun (q909 : Oom.Miss false q341) => q905 q909 q907 :); have q915 := (fun (q911 : Oom.Holds false q341) => have q914 := (Oom.fuse_pos _ _ _ _ _ _ q913 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q911 :); (q906 q914 q908 :) :); (Oom.pivot _ _ q910 q915 :)
                                                have q917 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin B) * q316))
                                                let q927 := Oom.dot (Int.negSucc 24) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 b)) q78)
                                                have q938 := Oom.fuse_left _ _ _ _ _ _ q132 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q939 := Oom.fuse_cancel _ _ _ _ _ _ q938 (Oom.L (Nat.clog 2 b)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q940 := Oom.fuse_both _ _ _ _ _ _ q939 Oom.dotU (Int.ofNat 0) (Int.negSucc 24) (Int.negSucc 24) rfl
                                                have q943 := fun (q926 : Oom.Miss false q120 → Oom.Miss false q79 → Oom.Miss true q122 → Oom.Miss true q83 → Oom.Miss true q85 → Oom.Miss true q927 → False) (q928 : Oom.Miss false (Oom.dot
                                                  (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 b)) q147)) → False) (q929 : Oom.Miss false q120) (q930 : Oom.Miss false q79) (q931 : Oom.Miss true q122)
                                                  (q932 : Oom.Miss true q83) (q933 : Oom.Miss true q85) (q934 : Oom.Miss true q117) => have q936 := (fun (q935 : Oom.Miss true q927) => q926 q929 q930 q931 q932 q933 q935 :); have q942 := (fun
                                                  (q937 : Oom.Holds true q927) => have q941 := (Oom.fuse_pos _ _ _ _ _ _ q940 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q934 q937 :); (q928 q941 :) :);
                                                  (Oom.pivot _ _ q936 q942 :)
                                                let q945 := max (Nat.clog 2 b) (Nat.clog 2 1)
                                                let q946 := Oom.L q945
                                                let q947 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q946 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 b)) Oom.dotZ))
                                                have q957 := Oom.fuse_right _ _ _ _ _ _ q162 (Oom.L (Nat.clog 2 b)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q958 := Oom.fuse_cancel _ _ _ _ _ _ q957 q946 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q959 := Oom.fuse_both _ _ _ _ _ _ q958 Oom.dotU (Int.negSucc 24) (Int.ofNat 0) (Int.negSucc 24) (@Eq.refl ℤ (Int.negSucc 24))
                                                have q963 := fun (q944 : Oom.Miss false q947 → False) (q948 : Oom.Miss false q120 → Oom.Miss false q79 → Oom.Miss true q122 → Oom.Miss true q83 → Oom.Miss true q85 → Oom.Miss true (Oom.dot
                                                  (Int.negSucc 24) Oom.dotU (Oom.dot (Int.ofNat 1) q946 q78)) → False) (q949 : Oom.Miss false q120) (q950 : Oom.Miss false q79) (q951 : Oom.Miss true q122) (q952 : Oom.Miss true q83)
                                                  (q953 : Oom.Miss true q85) (q954 : Oom.Miss true q927) => have q961 := (fun (q956 : Oom.Holds false q947) => have q960 := (Oom.fuse_pos _ _ _ _ _ _ q959 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q954 q956 :); (q948 q949 q950 q951 q952 q953 q960 :) :); (Oom.pivot _ _ (fun (q955 : Oom.Miss false q947) => q944 q955) q961 :)
                                                have q964 := Oom.fuse_right _ _ _ _ _ _ q109 (Oom.L (Nat.clog 2 b)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q965 := Oom.fuse_left _ _ _ _ _ _ q964 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q966 := Oom.fuse_cancel _ _ _ _ _ _ q965 q946 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q967 := Oom.fuse_both _ _ _ _ _ _ q966 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q968 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                have q969 := Oom.fuse_left _ _ _ _ _ _ q109 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q970 := Oom.fuse_cancel _ _ _ _ _ _ q969 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q971 := Oom.fuse_both _ _ _ _ _ _ q970 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q972 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q973 := Oom.fuse_both _ _ _ _ _ _ q972 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                have q974 := Oom.fuse_pos _ _ _ _ _ _ q973 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                have q975 := Oom.fuse_neg _ _ _ _ _ _ q971 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q974
                                                have q976 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _
                                                  (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q968)) q975
                                                have q977 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.L (Nat.clog 2 b)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q978 := Oom.fuse_cancel _ _ _ _ _ _ q977 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q979 := Oom.fuse_both _ _ _ _ _ _ q978 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q980 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L (Nat.clog 2 b)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q981 := Oom.fuse_both _ _ _ _ _ _ q980 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                have q982 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (Nat.clog 2 b))
                                                have q983 := Oom.fuse_pos _ _ _ _ _ _ q981 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q982
                                                have q984 := Oom.fuse_pos _ _ _ _ _ _ q979 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q983 (Oom.FM.Forward.toHolds _ _ q976)
                                                have q985 := Oom.fuse_neg _ _ _ _ _ _ q967 rfl rfl rfl false false q984
                                                have q986 := Oom.FM.Forward.lift2 (Oom.Miss false q947) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q946 (Oom.dot (Int.ofNat 1) (Oom.L
                                                  (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q945)) (@Oom.FM.Forward.trivialImp _) q985
                                                let q988 := Oom.dot (Int.negSucc 25) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (q945 + 1)) q78)
                                                have q1000 := Oom.fuse_left _ _ _ _ _ _ q132 q946 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1001 := Oom.fuse_cancel _ _ _ _ _ _ q1000 (Oom.L (q945 + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1002 := Oom.fuse_both _ _ _ _ _ _ q1001 Oom.dotU (Int.ofNat 1) (Int.negSucc 25) (Int.negSucc 24) (@Eq.refl ℤ (Int.negSucc 24))
                                                have q1004 := Oom.fuse_right _ _ _ _ _ _ q66 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1005 := Oom.fuse_cancel _ _ _ _ _ _ q1004 (Oom.L (q945 + 1)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1006 := Oom.fuse_both _ _ _ _ _ _ q1005 Oom.dotU (Int.ofNat 1) (Int.negSucc 25) (Int.negSucc 24) (@Eq.refl ℤ (Int.negSucc 24))
                                                have q1009 := fun (q987 : Oom.Miss false q120 → Oom.Miss false q79 → Oom.Miss true q122 → Oom.Miss true q123 → Oom.Miss true q85 → Oom.Miss true q988 → False) (q989 : Oom.Miss false (Oom.dot
                                                  (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (q945 + 1)) (Oom.dot (Int.ofNat 1) q946 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                                  (q945 + 1)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q990 : Oom.Miss false q120) (q991 : Oom.Miss false q79) (q992 : Oom.Miss true q122) (q993 : Oom.Miss true q83)
                                                  (q994 : Oom.Miss true q85) (q995 : Oom.Miss true (Oom.dot (Int.negSucc 24) Oom.dotU (Oom.dot (Int.ofNat 1) q946 q78))) => have q997 := (Oom.weaken true true (Int.negSucc 25)
                                                  (Int.negSucc 24) q82 rfl q993 :); have q998 := (fun (q996 : Oom.Miss true q988) => q987 q990 q991 q992 q997 q994 q996 :); have q1008 := (fun (q999 : Oom.Holds true q988) =>
                                                  have q1003 := (Oom.fuse_pos _ _ _ _ _ _ q1002 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q995 q999 :); have q1007 := (Oom.fuse_pos _ _ _ _ _ _ q1006
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q993 q999 :); (q989 q1003 q1007 :) :); (Oom.pivot _ _ q998 q1008 :)
                                                let q1011 := Oom.L q4
                                                let q1012 := Oom.dot (Int.ofNat 1) q1011 q78
                                                let q1013 := Oom.dot (Int.negSucc 25) Oom.dotU q1012
                                                have q1024 := Oom.fuse_left _ _ _ _ _ _ q132 (Oom.L (q945 + 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1025 := Oom.fuse_cancel _ _ _ _ _ _ q1024 q1011 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1026 := Oom.fuse_both _ _ _ _ _ _ q1025 Oom.dotU (Int.ofNat 0) (Int.negSucc 25) (Int.negSucc 25) (@Eq.refl ℤ (Int.negSucc 25))
                                                have q1029 := fun (q1010 : Oom.Miss false q120 → Oom.Miss false q79 → Oom.Miss true q122 → Oom.Miss true q123 → Oom.Miss true q85 → Oom.Miss true q1013 → False) (q1014 : Oom.Miss false
                                                  (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1011 (Oom.dot (Int.ofNat 1) (Oom.L (q945 + 1)) Oom.dotZ))) → False) (q1015 : Oom.Miss false q120) (q1016 : Oom.Miss false q79)
                                                  (q1017 : Oom.Miss true q122) (q1018 : Oom.Miss true q123) (q1019 : Oom.Miss true q85) (q1020 : Oom.Miss true q988) => have q1022 := (fun (q1021 : Oom.Miss true q1013) =>
                                                  q1010 q1015 q1016 q1017 q1018 q1019 q1021 :); have q1028 := (fun (q1023 : Oom.Holds true q1013) => have q1027 := (Oom.fuse_pos _ _ _ _ _ _ q1026 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q1020 q1023 :); (q1014 q1027 :) :); (Oom.pivot _ _ q1022 q1028 :)
                                                let q1032 := Oom.dot (Int.negSucc 0) (Oom.L B) q119
                                                let q1033 := Oom.dot (Int.negSucc 40) Oom.dotU q1032
                                                let q1034 := Oom.dot (Int.negSucc 0) (Oom.L B) q121
                                                have q1044 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1045 := Oom.fuse_cancel _ _ _ _ _ _ q1044 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1046 := Oom.fuse_both _ _ _ _ _ _ q1045 Oom.dotU (Int.negSucc 40) (Int.ofNat 0) (Int.negSucc 40) rfl
                                                have q1049 := Oom.fuse_left _ _ _ _ _ _ q162 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1050 := Oom.fuse_cancel _ _ _ _ _ _ q1049 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1051 := Oom.fuse_both _ _ _ _ _ _ q1050 Oom.dotU (Int.negSucc 39) (Int.ofNat 0) (Int.negSucc 39) rfl
                                                have q1057 := fun (q1030 : Oom.Miss false q194 → False) (q1031 : Oom.Miss false q174 → Oom.Miss false q120 → Oom.Miss false q1033 → Oom.Miss false q79 → Oom.Miss true q122 → Oom.Miss true
                                                  (Oom.dot (Int.negSucc 39) Oom.dotU q1034) → Oom.Miss true q123 → Oom.Miss true q85 → Oom.Miss true q1013 → False) (q1035 : Oom.Miss false q120) (q1036 : Oom.Miss false q79)
                                                  (q1037 : Oom.Miss true q122) (q1038 : Oom.Miss true q123) (q1039 : Oom.Miss true q85) (q1040 : Oom.Miss true q1013) => have q1047 := (Oom.weaken false false (Int.negSucc 40)
                                                  (Int.negSucc 0) q119 rfl q1035 :); have q1052 := (Oom.weaken true true (Int.negSucc 39) (Int.negSucc 38) q121 rfl q1037 :); have q1055 := (fun (q1042 : Oom.Holds false q194) =>
                                                  have q1043 := (Oom.fuse_pos _ _ _ _ _ _ q205 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1042 :);
                                                  have q1048 := (Oom.fuse_pos _ _ _ _ _ _ q1046 rfl rfl rfl false _ q1047 q1042 :); have q1053 := (Oom.fuse_pos _ _ _ _ _ _ q1051 rfl rfl rfl true _ q1052 q1042 :);
                                                  (q1031 q1043 q1035 q1048 q1036 q1037 q1053 q1038 q1039 q1040 :) :); (Oom.pivot _ _ (fun (q1041 : Oom.Miss false q194) => q1030 q1041) q1055 :)
                                                have q1066 := fun (q1058 : Oom.Miss false q214 → False) (q1059 : Oom.Miss false q217 → False) (q1060 : Oom.Miss false q194) => have q1064 := (fun (q1062 : Oom.Holds false q214) =>
                                                  have q1063 := (Oom.fuse_pos _ _ _ _ _ _ q224 rfl rfl rfl false _ q1060 q1062 :); (q1059 q1063 :) :); (Oom.pivot _ _ (fun (q1061 : Oom.Miss false q214) => q1058 q1061) q1064 :)
                                                have q1075 := fun (q1067 : Oom.Miss false q341 → Oom.Miss false q217 → False) (q1068 : Oom.Miss false q217 → Oom.Miss false q339 → False) (q1069 : Oom.Miss false q217) => have q1071 := (fun
                                                  (q1070 : Oom.Miss false q341) => q1067 q1070 q1069 :); have q1074 := (fun (q1072 : Oom.Holds false q341) => have q1073 := (Oom.fuse_pos _ _ _ _ _ _ q913 rfl rfl rfl false _
                                                  (Oom.miss_neg false (Int.negSucc 0) rfl) q1072 :); (q1068 q1069 q1073 :) :); (Oom.pivot _ _ q1071 q1074 :)
                                                let q1079 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q1032)
                                                have q1092 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 29)
                                                have q1093 := Oom.fuse_cancel _ _ _ _ _ _ q1092 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1094 := Oom.fuse_both _ _ _ _ _ _ q1093 Oom.dotU (Int.ofNat 11) (Int.negSucc 39) (Int.negSucc 0) rfl
                                                have q1096 := Oom.fuse_left _ _ _ _ _ _ q1044 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1097 := Oom.fuse_cancel _ _ _ _ _ _ q1096 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1098 := Oom.fuse_both _ _ _ _ _ _ q1097 Oom.dotU (Int.negSucc 0) (Int.negSucc 39) (Int.negSucc 40) rfl
                                                have q1100 := Oom.fuse_left _ _ _ _ _ _ q1049 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1101 := Oom.fuse_cancel _ _ _ _ _ _ q1100 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1102 := Oom.fuse_both _ _ _ _ _ _ q1101 Oom.dotU (Int.ofNat 0) (Int.negSucc 39) (Int.negSucc 39) rfl
                                                have q1104 := Oom.fuse_left _ _ _ _ _ _ q66 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1105 := Oom.fuse_cancel _ _ _ _ _ _ q1104 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1106 := Oom.fuse_both _ _ _ _ _ _ q1105 Oom.dotU (Int.ofNat 14) (Int.negSucc 39) (Int.negSucc 25) rfl
                                                have q1108 := Oom.fuse_left _ _ _ _ _ _ q94 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1109 := Oom.fuse_cancel _ _ _ _ _ _ q1108 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1110 := Oom.fuse_both _ _ _ _ _ _ q1109 Oom.dotU (Int.ofNat 7) (Int.negSucc 39) (Int.negSucc 32) rfl
                                                have q1112 := Oom.fuse_left _ _ _ _ _ _ q162 q1011 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1113 := Oom.fuse_cancel _ _ _ _ _ _ q1112 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1114 := Oom.fuse_both _ _ _ _ _ _ q1113 Oom.dotU (Int.ofNat 14) (Int.negSucc 39) (Int.negSucc 25) rfl
                                                have q1118 := Oom.fuse_cancel _ _ _ _ _ _ q1049 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1119 := Oom.fuse_both _ _ _ _ _ _ q1118 Oom.dotU (Int.ofNat 1) (Int.negSucc 39) (Int.negSucc 38) rfl
                                                have q1122 := Oom.fuse_cancel _ _ _ _ _ _ q162 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1123 := Oom.fuse_both _ _ _ _ _ _ q1122 Oom.dotU (Int.ofNat 5) (Int.negSucc 39) (Int.negSucc 34) rfl
                                                have q1127 := fun (q1077 : (Oom.Miss false (Oom.dot (Int.negSucc 39) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 40)) Oom.dotZ)) → False :)) (q1078 : (Oom.Miss true (Oom.dot
                                                  (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                                  (2 ^ 40)) Oom.dotZ)) → Oom.Miss false q174 → Oom.Miss false q412 → Oom.Miss false q120 → Oom.Miss false q1079 → Oom.Miss false q79 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L (2 ^ 40)) q121)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q1034)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q78)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q82)) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q84)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q1012)) → False :))
                                                  (q1080 : Oom.Miss false q174) (q1081 : Oom.Miss false q120) (q1082 : Oom.Miss false q1033) (q1083 : Oom.Miss false q79) (q1084 : Oom.Miss true q122) (q1085 : Oom.Miss true (Oom.dot
                                                  (Int.negSucc 39) Oom.dotU q1034)) (q1086 : Oom.Miss true q123) (q1087 : Oom.Miss true q85) (q1088 : Oom.Miss true q1013) => have q1090 := (fun (q1089 : (Oom.Miss false (Oom.dot
                                                  (Int.negSucc 39) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 40)) Oom.dotZ)) :)) => q1077 q1089 :); have q1116 := (Oom.weaken false false (Int.negSucc 40) (Int.negSucc 0) q173 rfl q1080 :);
                                                  have q1121 := (Oom.weaken true false (Int.negSucc 34) (Int.negSucc 0) q78 rfl q1083 :); have q1126 := (fun (q1091 : (Oom.Holds false (Oom.dot (Int.negSucc 39) Oom.dotU (Oom.dot (Int.ofNat 1)
                                                  (Oom.L (2 ^ 40)) Oom.dotZ)) :)) => have q1095 := (Oom.fuse_pos _ _ _ _ _ _ q1094 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
                                                  (Int.negSucc 0) rfl) q1091 :); have q1099 := (Oom.fuse_pos _ _ _ _ _ _ q1098 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1082 q1091 :);
                                                  have q1103 := (Oom.fuse_pos _ _ _ _ _ _ q1102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1085 q1091 :); have q1107 := (Oom.fuse_pos _ _ _ _ _ _ q1106
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1086 q1091 :); have q1111 := (Oom.fuse_pos _ _ _ _ _ _ q1110 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q1087 q1091 :); have q1115 := (Oom.fuse_pos _ _ _ _ _ _ q1114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1088 q1091 :);
                                                  have q1117 := (Oom.fuse_pos _ _ _ _ _ _ q432 rfl rfl rfl false _ q1116 q1091 :); have q1120 := (Oom.fuse_pos _ _ _ _ _ _ q1119 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q1084 q1091 :); have q1124 := (Oom.fuse_pos _ _ _ _ _ _ q1123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1121 q1091 :);
                                                  (q1078 q1095 q1080 q1117 q1081 q1099 q1083 q1120 q1103 q1124 q1107 q1111 q1115 :) :); (Oom.pivot _ _ q1090 q1126 :)
                                                let q1130 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q455 q119)
                                                let q1131 := Oom.dot (Int.negSucc 0) q455 q170
                                                have q1149 := Oom.fuse_right _ _ _ _ _ _ q1044 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1150 := Oom.fuse_right _ _ _ _ _ _ q1149 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1151 := Oom.fuse_cancel _ _ _ _ _ _ q1150 q455 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1152 := Oom.fuse_both _ _ _ _ _ _ q1151 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1154 := Oom.fuse_cancel _ _ _ _ _ _ q1049 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1155 := Oom.fuse_right _ _ _ _ _ _ q1154 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1156 := Oom.fuse_cancel _ _ _ _ _ _ q1155 q455 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1157 := Oom.fuse_both _ _ _ _ _ _ q1156 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1159 := Oom.fuse_right _ _ _ _ _ _ q1049 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1160 := Oom.fuse_right _ _ _ _ _ _ q1159 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1161 := Oom.fuse_cancel _ _ _ _ _ _ q1160 q455 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1162 := Oom.fuse_both _ _ _ _ _ _ q1161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1164 := Oom.fuse_cancel _ _ _ _ _ _ q162 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1165 := Oom.fuse_right _ _ _ _ _ _ q1164 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1166 := Oom.fuse_cancel _ _ _ _ _ _ q1165 q455 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1167 := Oom.fuse_both _ _ _ _ _ _ q1166 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                                have q1169 := Oom.fuse_cancel _ _ _ _ _ _ q1104 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1170 := Oom.fuse_right _ _ _ _ _ _ q1169 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1171 := Oom.fuse_cancel _ _ _ _ _ _ q1170 q455 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1172 := Oom.fuse_both _ _ _ _ _ _ q1171 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                                have q1174 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1175 := Oom.fuse_right _ _ _ _ _ _ q1174 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1176 := Oom.fuse_cancel _ _ _ _ _ _ q1175 q455 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1177 := Oom.fuse_both _ _ _ _ _ _ q1176 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 11))
                                                have q1179 := Oom.fuse_cancel _ _ _ _ _ _ q1108 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1180 := Oom.fuse_right _ _ _ _ _ _ q1179 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1181 := Oom.fuse_cancel _ _ _ _ _ _ q1180 q455 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1182 := Oom.fuse_both _ _ _ _ _ _ q1181 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q1184 := Oom.fuse_cancel _ _ _ _ _ _ q1112 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1185 := Oom.fuse_right _ _ _ _ _ _ q1184 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1186 := Oom.fuse_cancel _ _ _ _ _ _ q1185 q455 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1187 := Oom.fuse_both _ _ _ _ _ _ q1186 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                                have q1191 := fun (q1128 : (Oom.Miss false q456 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) Oom.dotZ)) → Oom.Miss false q174 → False :))
                                                  (q1129 : Oom.Miss false q459 → Oom.Miss false q120 → Oom.Miss false q1130 → Oom.Miss false q79 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot
                                                  (Int.ofNat 1) (Oom.L B) q121))) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q455 q121)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q500) → Oom.Miss true
                                                  (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot (Int.ofNat 1) (Oom.L B) q82))) → Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU q1131) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot (Int.ofNat 1) (Oom.L B) q84))) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot
                                                  (Int.ofNat 1) (Oom.L B) q1012))) → False) (q1132 : (Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) Oom.dotZ)) :)) (q1133 : Oom.Miss false q174)
                                                  (q1134 : Oom.Miss false q412) (q1135 : Oom.Miss false q120) (q1136 : Oom.Miss false q1079) (q1137 : Oom.Miss false q79) (q1138 : (Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L (2 ^ 40)) q121)) :)) (q1139 : (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q1034)) :)) (q1140 : (Oom.Miss true (Oom.dot
                                                  (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q78)) :)) (q1141 : (Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q82)) :))
                                                  (q1142 : (Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q84)) :)) (q1143 : (Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                  (Oom.L (2 ^ 40)) q1012)) :)) => have q1145 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 11) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) Oom.dotZ :) rfl q1132 :); have q1146 := (fun
                                                  (q1144 : Oom.Miss false q456) => q1128 q1144 q1145 q1133 :); have q1190 := (fun (q1147 : Oom.Holds false q456) =>
                                                  have q1148 := (Oom.fuse_pos _ _ _ _ _ _ q477 rfl rfl rfl false _ q1134 q1147 :); have q1153 := (Oom.fuse_pos _ _ _ _ _ _ q1152 rfl rfl rfl false _ q1136 q1147 :);
                                                  have q1158 := (Oom.fuse_pos _ _ _ _ _ _ q1157 rfl rfl rfl true _ q1138 q1147 :); have q1163 := (Oom.fuse_pos _ _ _ _ _ _ q1162 rfl rfl rfl true _ q1139 q1147 :);
                                                  have q1168 := (Oom.fuse_pos _ _ _ _ _ _ q1167 rfl rfl rfl true _ q1140 q1147 :); have q1173 := (Oom.fuse_pos _ _ _ _ _ _ q1172 rfl rfl rfl true _ q1141 q1147 :);
                                                  have q1178 := (Oom.fuse_pos _ _ _ _ _ _ q1177 rfl rfl rfl true _ q1132 q1147 :); have q1183 := (Oom.fuse_pos _ _ _ _ _ _ q1182 rfl rfl rfl true _ q1142 q1147 :);
                                                  have q1188 := (Oom.fuse_pos _ _ _ _ _ _ q1187 rfl rfl rfl true _ q1143 q1147 :); (q1129 q1148 q1135 q1153 q1137 q1158 q1163 q1168 q1173 q1178 q1183 q1188 :) :); (Oom.pivot _ _ q1146 q1190 :)
                                                let q1193 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q493 q119)
                                                let q1195 := Oom.dot (Int.ofNat 1) (Oom.L B) q116
                                                let q1196 := Oom.dot (Int.ofNat 1) (Oom.L B) (Oom.dot (Int.ofNat 1) (Oom.L b) q82)
                                                let q1197 := Oom.dot (Int.ofNat 1) (Oom.L B) q147
                                                let q1198 := Oom.dot (Int.negSucc 0) q493 (Oom.dot (Int.negSucc 0) q455 q1197)
                                                let q1199 := Oom.dot (Int.ofNat 1) (Oom.L B) (Oom.dot (Int.ofNat 1) (Oom.L b) q84)
                                                let q1200 := Oom.dot (Int.ofNat 1) (Oom.L B) (Oom.dot (Int.ofNat 1) q1011 q116)
                                                have q1215 := Oom.fuse_right _ _ _ _ _ _ q40 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1216 := Oom.fuse_cancel _ _ _ _ _ _ q1215 q493 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1217 := Oom.fuse_both _ _ _ _ _ _ q1216 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1219 := Oom.fuse_left _ _ _ _ _ _ q1215 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1220 := Oom.fuse_cancel _ _ _ _ _ _ q1219 q493 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1221 := Oom.fuse_both _ _ _ _ _ _ q1220 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1223 := Oom.fuse_right _ _ _ _ _ _ q162 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1224 := Oom.fuse_left _ _ _ _ _ _ q1223 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1225 := Oom.fuse_left _ _ _ _ _ _ q1224 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1226 := Oom.fuse_cancel _ _ _ _ _ _ q1225 q493 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1227 := Oom.fuse_both _ _ _ _ _ _ q1226 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                have q1229 := Oom.fuse_left _ _ _ _ _ _ q1223 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1230 := Oom.fuse_cancel _ _ _ _ _ _ q1229 q493 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1231 := Oom.fuse_both _ _ _ _ _ _ q1230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1233 := Oom.fuse_cancel _ _ _ _ _ _ q162 (Oom.L b) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1234 := Oom.fuse_left _ _ _ _ _ _ q1233 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1235 := Oom.fuse_left _ _ _ _ _ _ q1234 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1236 := Oom.fuse_cancel _ _ _ _ _ _ q1235 q493 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1237 := Oom.fuse_both _ _ _ _ _ _ q1236 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                                                have q1239 := Oom.fuse_cancel _ _ _ _ _ _ q1104 (Oom.L b) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1240 := Oom.fuse_left _ _ _ _ _ _ q1239 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1241 := Oom.fuse_left _ _ _ _ _ _ q1240 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1242 := Oom.fuse_cancel _ _ _ _ _ _ q1241 q493 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1243 := Oom.fuse_both _ _ _ _ _ _ q1242 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                have q1245 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L b) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1246 := Oom.fuse_left _ _ _ _ _ _ q1245 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1247 := Oom.fuse_left _ _ _ _ _ _ q1246 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1248 := Oom.fuse_cancel _ _ _ _ _ _ q1247 q493 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1249 := Oom.fuse_both _ _ _ _ _ _ q1248 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) rfl
                                                have q1251 := Oom.fuse_cancel _ _ _ _ _ _ q1108 (Oom.L b) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1252 := Oom.fuse_left _ _ _ _ _ _ q1251 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1253 := Oom.fuse_left _ _ _ _ _ _ q1252 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1254 := Oom.fuse_cancel _ _ _ _ _ _ q1253 q493 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1255 := Oom.fuse_both _ _ _ _ _ _ q1254 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                                                have q1257 := Oom.fuse_left _ _ _ _ _ _ q1233 q1011 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1258 := Oom.fuse_left _ _ _ _ _ _ q1257 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1259 := Oom.fuse_left _ _ _ _ _ _ q1258 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1260 := Oom.fuse_cancel _ _ _ _ _ _ q1259 q493 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1261 := Oom.fuse_both _ _ _ _ _ _ q1260 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                have q1265 := fun (q1192 : Oom.Miss false q1193 → False) (q1194 : Oom.Miss false q459 → Oom.Miss false q496 → Oom.Miss false q498 → Oom.Miss false q79 → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 1) Oom.dotU q501) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot (Int.negSucc 0) q455 q78))) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot (Int.negSucc 0) q455 q1195))) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot
                                                  (Int.negSucc 0) q455 q1196))) → Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU q1198) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot
                                                  (Int.negSucc 0) q455 q1199))) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot (Int.negSucc 0) q455 q1200))) → False) (q1201 : Oom.Miss false q459)
                                                  (q1202 : Oom.Miss false q120) (q1203 : Oom.Miss false q1130) (q1204 : Oom.Miss false q79) (q1205 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot
                                                  (Int.ofNat 1) (Oom.L B) q121)))) (q1206 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q455 q121))) (q1207 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q500))
                                                  (q1208 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot (Int.ofNat 1) (Oom.L B) q82)))) (q1209 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU q1131))
                                                  (q1210 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot (Int.ofNat 1) (Oom.L B) q84)))) (q1211 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q455 (Oom.dot (Int.ofNat 1) (Oom.L B) q1012)))) => have q1213 := (fun (q1212 : Oom.Miss false q1193) => q1192 q1212 :); have q1264 := (fun (q1214 : Oom.Holds false q1193) =>
                                                  have q1218 := (Oom.fuse_pos _ _ _ _ _ _ q1217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1202 q1214 :); have q1222 := (Oom.fuse_pos _ _ _ _ _ _ q1221
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1203 q1214 :); have q1228 := (Oom.fuse_pos _ _ _ _ _ _ q1227 rfl rfl rfl true _ q1205 q1214 :);
                                                  have q1232 := (Oom.fuse_pos _ _ _ _ _ _ q1231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1206 q1214 :);
                                                  have q1238 := (Oom.fuse_pos _ _ _ _ _ _ q1237 rfl rfl rfl true _ q1207 q1214 :); have q1244 := (Oom.fuse_pos _ _ _ _ _ _ q1243 rfl rfl rfl true _ q1208 q1214 :);
                                                  have q1250 := (Oom.fuse_pos _ _ _ _ _ _ q1249 rfl rfl rfl true _ q1209 q1214 :); have q1256 := (Oom.fuse_pos _ _ _ _ _ _ q1255 rfl rfl rfl true _ q1210 q1214 :);
                                                  have q1262 := (Oom.fuse_pos _ _ _ _ _ _ q1261 rfl rfl rfl true _ q1211 q1214 :); (q1194 q1201 q1218 q1222 q1204 q1228 q1232 q1238 q1244 q1250 q1256 q1262 :) :); (Oom.pivot _ _ q1213 q1264 :)
                                                have q1266 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (b + 1)))
                                                let q1269 := Oom.dot (Int.negSucc 0) q531 q1197
                                                have q1285 := Oom.fuse_right _ _ _ _ _ _ q162 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1286 := Oom.fuse_right _ _ _ _ _ _ q1285 q493 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1287 := Oom.fuse_cancel _ _ _ _ _ _ q1286 q531 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1288 := Oom.fuse_both _ _ _ _ _ _ q1287 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1290 := Oom.fuse_left _ _ _ _ _ _ q162 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1291 := Oom.fuse_left _ _ _ _ _ _ q1290 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1292 := Oom.fuse_right _ _ _ _ _ _ q1291 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1293 := Oom.fuse_right _ _ _ _ _ _ q1292 q493 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1294 := Oom.fuse_cancel _ _ _ _ _ _ q1293 q531 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1295 := Oom.fuse_both _ _ _ _ _ _ q1294 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                                                have q1297 := Oom.fuse_left _ _ _ _ _ _ q1104 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1298 := Oom.fuse_left _ _ _ _ _ _ q1297 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1299 := Oom.fuse_right _ _ _ _ _ _ q1298 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1300 := Oom.fuse_right _ _ _ _ _ _ q1299 q493 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1301 := Oom.fuse_cancel _ _ _ _ _ _ q1300 q531 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1302 := Oom.fuse_both _ _ _ _ _ _ q1301 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                have q1304 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1305 := Oom.fuse_left _ _ _ _ _ _ q1304 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1306 := Oom.fuse_right _ _ _ _ _ _ q1305 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1307 := Oom.fuse_right _ _ _ _ _ _ q1306 q493 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1308 := Oom.fuse_cancel _ _ _ _ _ _ q1307 q531 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1309 := Oom.fuse_both _ _ _ _ _ _ q1308 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) rfl
                                                have q1311 := Oom.fuse_left _ _ _ _ _ _ q1108 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1312 := Oom.fuse_left _ _ _ _ _ _ q1311 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1313 := Oom.fuse_right _ _ _ _ _ _ q1312 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1314 := Oom.fuse_right _ _ _ _ _ _ q1313 q493 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1315 := Oom.fuse_cancel _ _ _ _ _ _ q1314 q531 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1316 := Oom.fuse_both _ _ _ _ _ _ q1315 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                                                have q1318 := Oom.fuse_left _ _ _ _ _ _ q1290 q1011 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1319 := Oom.fuse_left _ _ _ _ _ _ q1318 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1320 := Oom.fuse_right _ _ _ _ _ _ q1319 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1321 := Oom.fuse_right _ _ _ _ _ _ q1320 q493 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1322 := Oom.fuse_cancel _ _ _ _ _ _ q1321 q531 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1323 := Oom.fuse_both _ _ _ _ _ _ q1322 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                have q1327 := fun (q1267 : Oom.Miss false q532 → Oom.Miss false q459 → Oom.Miss false q496 → False) (q1268 : Oom.Miss false q535 → Oom.Miss false q79 → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 1) Oom.dotU q536) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q78)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q531 q1195)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q1196)) → Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU q1269) → Oom.Miss true
                                                  (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q1199)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q1200)) → False)
                                                  (q1270 : Oom.Miss false q459) (q1271 : Oom.Miss false q496) (q1272 : Oom.Miss false q498) (q1273 : Oom.Miss false q79) (q1274 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q501))
                                                  (q1275 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot (Int.negSucc 0) q455 q78)))) (q1276 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q493 (Oom.dot (Int.negSucc 0) q455 q1195)))) (q1277 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot (Int.negSucc 0) q455 q1196))))
                                                  (q1278 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU q1198)) (q1279 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot (Int.negSucc 0) q455 q1199))))
                                                  (q1280 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot (Int.negSucc 0) q455 q1200)))) => have q1282 := (fun (q1281 : Oom.Miss false q532) =>
                                                  q1267 q1281 q1270 q1271 :); have q1326 := (fun (q1283 : Oom.Holds false q532) => have q1284 := (Oom.fuse_pos _ _ _ _ _ _ q551 rfl rfl rfl false _ q1272 q1283 :);
                                                  have q1289 := (Oom.fuse_pos _ _ _ _ _ _ q1288 rfl rfl rfl true _ q1275 q1283 :); have q1296 := (Oom.fuse_pos _ _ _ _ _ _ q1295 rfl rfl rfl true _ q1276 q1283 :);
                                                  have q1303 := (Oom.fuse_pos _ _ _ _ _ _ q1302 rfl rfl rfl true _ q1277 q1283 :); have q1310 := (Oom.fuse_pos _ _ _ _ _ _ q1309 rfl rfl rfl true _ q1278 q1283 :);
                                                  have q1317 := (Oom.fuse_pos _ _ _ _ _ _ q1316 rfl rfl rfl true _ q1279 q1283 :); have q1324 := (Oom.fuse_pos _ _ _ _ _ _ q1323 rfl rfl rfl true _ q1280 q1283 :); (q1268 q1284 q1273
                                                  (@Oom.fuse_pos _ _ _ _ q532 _ (@Oom.fuse_both _ _ _ q536 _ q501 q556 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ q1274 q1283) q1289 q1296 q1303 q1310 q1317 q1324 :) :); (Oom.pivot _ _ q1282 q1326 :)
                                                let q1330 := Oom.dot (Int.ofNat 1) (Oom.L b) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                                let q1331 := Oom.dot (Int.ofNat 1) (Oom.L B) q1330
                                                let q1332 := Oom.dot (Int.ofNat 1) (Oom.L b) q75
                                                let q1333 := Oom.dot (Int.ofNat 1) (Oom.L B) q1332
                                                let q1334 := Oom.dot (Int.ofNat 1) (Oom.L b) q49
                                                let q1335 := Oom.dot (Int.ofNat 1) (Oom.L B) q1334
                                                let q1336 := Oom.dot (Int.ofNat 1) q1011 q147
                                                let q1337 := Oom.dot (Int.ofNat 1) (Oom.L B) q1336
                                                have q1350 := Oom.fuse_left _ _ _ _ _ _ q132 q531 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1351 := Oom.fuse_cancel _ _ _ _ _ _ q1350 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1352 := Oom.fuse_both _ _ _ _ _ _ q1351 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1354 := Oom.fuse_left _ _ _ _ _ _ q938 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1355 := Oom.fuse_left _ _ _ _ _ _ q1354 q531 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1356 := Oom.fuse_cancel _ _ _ _ _ _ q1355 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1357 := Oom.fuse_both _ _ _ _ _ _ q1356 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                                have q1359 := Oom.fuse_left _ _ _ _ _ _ q1004 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1360 := Oom.fuse_left _ _ _ _ _ _ q1359 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1361 := Oom.fuse_left _ _ _ _ _ _ q1360 q531 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1362 := Oom.fuse_cancel _ _ _ _ _ _ q1361 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1363 := Oom.fuse_both _ _ _ _ _ _ q1362 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                have q1365 := Oom.fuse_cancel _ _ _ _ _ _ q40 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1366 := Oom.fuse_left _ _ _ _ _ _ q1365 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1367 := Oom.fuse_left _ _ _ _ _ _ q1366 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1368 := Oom.fuse_left _ _ _ _ _ _ q1367 q531 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1369 := Oom.fuse_cancel _ _ _ _ _ _ q1368 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1370 := Oom.fuse_both _ _ _ _ _ _ q1369 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) rfl
                                                have q1372 := Oom.fuse_right _ _ _ _ _ _ q94 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1373 := Oom.fuse_left _ _ _ _ _ _ q1372 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1374 := Oom.fuse_left _ _ _ _ _ _ q1373 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1375 := Oom.fuse_left _ _ _ _ _ _ q1374 q531 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1376 := Oom.fuse_cancel _ _ _ _ _ _ q1375 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1377 := Oom.fuse_both _ _ _ _ _ _ q1376 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                                                have q1379 := Oom.fuse_left _ _ _ _ _ _ q938 q1011 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1380 := Oom.fuse_left _ _ _ _ _ _ q1379 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1381 := Oom.fuse_left _ _ _ _ _ _ q1380 q531 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1382 := Oom.fuse_cancel _ _ _ _ _ _ q1381 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1383 := Oom.fuse_both _ _ _ _ _ _ q1382 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                have q1388 := fun (q1328 : Oom.Miss false q568 → False) (q1329 : Oom.Miss false q535 → Oom.Miss false q570 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q571) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 0) Oom.dotU q594) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q567 q1269)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q567 (Oom.dot (Int.negSucc 0) q531 q1331))) → Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q567 (Oom.dot
                                                  (Int.negSucc 0) q531 q1333))) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q567 (Oom.dot (Int.negSucc 0) q531 q1335))) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q567 (Oom.dot (Int.negSucc 0) q531 q1337))) → False) (q1338 : Oom.Miss false q535) (q1339 : Oom.Miss false q79) (q1340 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 1) Oom.dotU q536)) (q1341 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q78))) (q1342 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) q531 q1195))) (q1343 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q1196))) (q1344 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 11) Oom.dotU q1269)) (q1345 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q1199))) (q1346 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q531 q1200))) => have q1386 := (fun (q1348 : Oom.Holds false q568) => have q1349 := (Oom.fuse_pos _ _ _ _ _ _ q581 rfl rfl rfl false _ q1339 q1348 :);
                                                  have q1353 := (Oom.fuse_pos _ _ _ _ _ _ q1352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1341 q1348 :);
                                                  have q1358 := (Oom.fuse_pos _ _ _ _ _ _ q1357 rfl rfl rfl true _ q1342 q1348 :); have q1364 := (Oom.fuse_pos _ _ _ _ _ _ q1363 rfl rfl rfl true _ q1343 q1348 :);
                                                  have q1371 := (Oom.fuse_pos _ _ _ _ _ _ q1370 rfl rfl rfl true _ q1344 q1348 :); have q1378 := (Oom.fuse_pos _ _ _ _ _ _ q1377 rfl rfl rfl true _ q1345 q1348 :);
                                                  have q1384 := (Oom.fuse_pos _ _ _ _ _ _ q1383 rfl rfl rfl true _ q1346 q1348 :); (q1329 q1338 q1349 (@Oom.fuse_pos _ _ _ _ q568 _ (@Oom.fuse_both _ _ _ q571 _ q536 q585 _ _ _ _ (@Eq.refl ℤ
                                                  (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1340 q1348) q1353 q1358 q1364 q1371 q1378 q1384 :) :);
                                                  (Oom.pivot _ _ (fun (q1347 : Oom.Miss false q568) => q1328 q1347) q1386 :)
                                                let q1391 := Oom.dot (Int.ofNat 0) Oom.dotU q622
                                                have q1404 := Oom.fuse_right _ _ _ _ _ _ q40 q531 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1405 := Oom.fuse_right _ _ _ _ _ _ q1404 q567 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1406 := Oom.fuse_cancel _ _ _ _ _ _ q1405 q593 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1407 := Oom.fuse_both _ _ _ _ _ _ q1406 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1409 := Oom.fuse_right _ _ _ _ _ _ q1305 q531 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1410 := Oom.fuse_right _ _ _ _ _ _ q1409 q567 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1411 := Oom.fuse_cancel _ _ _ _ _ _ q1410 q593 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1412 := Oom.fuse_both _ _ _ _ _ _ q1411 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                                have q1414 := Oom.fuse_left _ _ _ _ _ _ q66 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1415 := Oom.fuse_left _ _ _ _ _ _ q1414 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1416 := Oom.fuse_right _ _ _ _ _ _ q1415 q531 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1417 := Oom.fuse_right _ _ _ _ _ _ q1416 q567 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1418 := Oom.fuse_cancel _ _ _ _ _ _ q1417 q593 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1419 := Oom.fuse_both _ _ _ _ _ _ q1418 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                have q1421 := Oom.fuse_left _ _ _ _ _ _ q40 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1422 := Oom.fuse_left _ _ _ _ _ _ q1421 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1423 := Oom.fuse_left _ _ _ _ _ _ q1422 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1424 := Oom.fuse_right _ _ _ _ _ _ q1423 q531 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1425 := Oom.fuse_right _ _ _ _ _ _ q1424 q567 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1426 := Oom.fuse_cancel _ _ _ _ _ _ q1425 q593 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1427 := Oom.fuse_both _ _ _ _ _ _ q1426 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) rfl
                                                have q1429 := Oom.fuse_left _ _ _ _ _ _ q94 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1430 := Oom.fuse_left _ _ _ _ _ _ q1429 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1431 := Oom.fuse_right _ _ _ _ _ _ q1430 q531 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1432 := Oom.fuse_right _ _ _ _ _ _ q1431 q567 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1433 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q593 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1434 := Oom.fuse_both _ _ _ _ _ _ q1433 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                                                have q1436 := Oom.fuse_left _ _ _ _ _ _ q1304 q1011 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1437 := Oom.fuse_left _ _ _ _ _ _ q1436 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1438 := Oom.fuse_right _ _ _ _ _ _ q1437 q531 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1439 := Oom.fuse_right _ _ _ _ _ _ q1438 q567 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1440 := Oom.fuse_cancel _ _ _ _ _ _ q1439 q593 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1441 := Oom.fuse_both _ _ _ _ _ _ q1440 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                have q1445 := fun (q1389 : Oom.Miss false q595 → Oom.Miss false q535 → Oom.Miss false q570 → False) (q1390 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 1) Oom.dotU q597) → Oom.Miss true q1391 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q593 q1197)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) q593 q1331)) → Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q593 q1333)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q593 q1335)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q593 q1337)) → False) (q1392 : Oom.Miss false q535) (q1393 : Oom.Miss false q570)
                                                  (q1394 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q571)) (q1395 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q594)) (q1396 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q567 q1269))) (q1397 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q567 (Oom.dot (Int.negSucc 0) q531 q1331)))) (q1398 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q567 (Oom.dot (Int.negSucc 0) q531 q1333)))) (q1399 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q567 (Oom.dot
                                                  (Int.negSucc 0) q531 q1335)))) (q1400 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q567 (Oom.dot (Int.negSucc 0) q531 q1337)))) => have q1402 := (fun
                                                  (q1401 : Oom.Miss false q595) => q1389 q1401 q1392 q1393 :); have q1444 := (fun (q1403 : Oom.Holds false q595) =>
                                                  have q1408 := (Oom.fuse_pos _ _ _ _ _ _ q1407 rfl rfl rfl true _ q1395 q1403 :); have q1413 := (Oom.fuse_pos _ _ _ _ _ _ q1412 rfl rfl rfl true _ q1396 q1403 :);
                                                  have q1420 := (Oom.fuse_pos _ _ _ _ _ _ q1419 rfl rfl rfl true _ q1397 q1403 :); have q1428 := (Oom.fuse_pos _ _ _ _ _ _ q1427 rfl rfl rfl true _ q1398 q1403 :);
                                                  have q1435 := (Oom.fuse_pos _ _ _ _ _ _ q1434 rfl rfl rfl true _ q1399 q1403 :); have q1442 := (Oom.fuse_pos _ _ _ _ _ _ q1441 rfl rfl rfl true _ q1400 q1403 :); (q1390
                                                  (@Oom.fuse_pos _ _ _ _ q595 _ (@Oom.fuse_both _ _ _ q597 _ q571 q610 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ q1394 q1403) q1408 q1413 q1420 q1428 q1435 q1442 :) :); (Oom.pivot _ _ q1402 q1444 :)
                                                let q1448 := Oom.dot (Int.ofNat 1) Oom.dotU q623
                                                have q1458 := Oom.fuse_right _ _ _ _ _ _ q1304 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1459 := Oom.fuse_left _ _ _ _ _ _ q1458 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1460 := Oom.fuse_cancel _ _ _ _ _ _ q1459 q213 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1461 := Oom.fuse_both _ _ _ _ _ _ q1460 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                                have q1463 := Oom.fuse_right _ _ _ _ _ _ q1414 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1464 := Oom.fuse_left _ _ _ _ _ _ q1463 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1465 := Oom.fuse_cancel _ _ _ _ _ _ q1464 q213 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1466 := Oom.fuse_both _ _ _ _ _ _ q1465 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                                have q1468 := Oom.fuse_right _ _ _ _ _ _ q1422 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1469 := Oom.fuse_left _ _ _ _ _ _ q1468 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1470 := Oom.fuse_cancel _ _ _ _ _ _ q1469 q213 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1471 := Oom.fuse_both _ _ _ _ _ _ q1470 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 11))
                                                have q1473 := Oom.fuse_right _ _ _ _ _ _ q1429 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1474 := Oom.fuse_left _ _ _ _ _ _ q1473 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1475 := Oom.fuse_cancel _ _ _ _ _ _ q1474 q213 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1476 := Oom.fuse_both _ _ _ _ _ _ q1475 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q1478 := Oom.fuse_right _ _ _ _ _ _ q1436 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1479 := Oom.fuse_left _ _ _ _ _ _ q1478 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1480 := Oom.fuse_cancel _ _ _ _ _ _ q1479 q213 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1481 := Oom.fuse_both _ _ _ _ _ _ q1480 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                                have q1483 := Oom.fuse_both _ _ _ _ _ _ q632 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                have q1487 := fun (q1446 : Oom.Miss false q214 → False) (q1447 : Oom.Miss true q1448 → Oom.Miss true q1391 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q213 (Oom.dot
                                                  (Int.negSucc 0) q593 q147))) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.ofNat 1) q213 (Oom.dot (Int.negSucc 0) q593 q1330))) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 11) Oom.dotU (Oom.dot (Int.ofNat 1) q213 (Oom.dot (Int.negSucc 0) q593 q1332))) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q213 (Oom.dot
                                                  (Int.negSucc 0) q593 q1334))) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.ofNat 1) q213 (Oom.dot (Int.negSucc 0) q593 q1336))) → False) (q1449 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 1) Oom.dotU q597)) (q1450 : Oom.Miss true q1391) (q1451 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q593 q1197))) (q1452 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q593 q1331))) (q1453 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q593 q1333))) (q1454 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q593 q1335))) (q1455 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q593 q1337))) => have q1485 := (fun
                                                  (q1457 : Oom.Holds false q214) => have q1462 := (Oom.fuse_pos _ _ _ _ _ _ q1461 rfl rfl rfl true _ q1451 q1457 :);
                                                  have q1467 := (Oom.fuse_pos _ _ _ _ _ _ q1466 rfl rfl rfl true _ q1452 q1457 :); have q1472 := (Oom.fuse_pos _ _ _ _ _ _ q1471 rfl rfl rfl true _ q1453 q1457 :);
                                                  have q1477 := (Oom.fuse_pos _ _ _ _ _ _ q1476 rfl rfl rfl true _ q1454 q1457 :); have q1482 := (Oom.fuse_pos _ _ _ _ _ _ q1481 rfl rfl rfl true _ q1455 q1457 :);
                                                  have q1484 := (Oom.fuse_pos _ _ _ _ _ _ q1483 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1449 q1457 :); (q1447 q1484 q1450 q1462 q1467 q1472 q1477 q1482 :) :);
                                                  (Oom.pivot _ _ (fun (q1456 : Oom.Miss false q214) => q1446 q1456) q1485 :)
                                                let q1490 := Oom.dot (Int.ofNat 1) q231 q623
                                                let q1491 := Oom.dot (Int.ofNat 5) Oom.dotU q1490
                                                let q1492 := Oom.dot (Int.ofNat 1) q231 (Oom.dot (Int.ofNat 1) q213 (Oom.dot (Int.negSucc 0) q593 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
                                                let q1493 := Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.ofNat 1) q231 (Oom.dot (Int.ofNat 1) q213 (Oom.dot (Int.negSucc 0) q593 q75)))
                                                let q1494 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q231 (Oom.dot (Int.ofNat 1) q213 (Oom.dot (Int.negSucc 0) q593 q49)))
                                                let q1495 := Oom.dot (Int.ofNat 1) q231 (Oom.dot (Int.ofNat 1) q213 (Oom.dot (Int.negSucc 0) q593 (Oom.dot (Int.ofNat 1) q1011 Oom.dotZ)))
                                                have q1505 := Oom.fuse_left _ _ _ _ _ _ q239 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1506 := Oom.fuse_left _ _ _ _ _ _ q1505 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1507 := Oom.fuse_cancel _ _ _ _ _ _ q1506 q231 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1508 := Oom.fuse_both _ _ _ _ _ _ q1507 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                                have q1510 := Oom.fuse_right _ _ _ _ _ _ q66 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1511 := Oom.fuse_left _ _ _ _ _ _ q1510 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1512 := Oom.fuse_left _ _ _ _ _ _ q1511 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1513 := Oom.fuse_cancel _ _ _ _ _ _ q1512 q231 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1514 := Oom.fuse_both _ _ _ _ _ _ q1513 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                have q1516 := Oom.fuse_right _ _ _ _ _ _ q1421 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1517 := Oom.fuse_left _ _ _ _ _ _ q1516 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1518 := Oom.fuse_left _ _ _ _ _ _ q1517 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1519 := Oom.fuse_cancel _ _ _ _ _ _ q1518 q231 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1520 := Oom.fuse_both _ _ _ _ _ _ q1519 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) rfl
                                                have q1522 := Oom.fuse_right _ _ _ _ _ _ q94 (Oom.L b) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1523 := Oom.fuse_left _ _ _ _ _ _ q1522 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1524 := Oom.fuse_left _ _ _ _ _ _ q1523 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1525 := Oom.fuse_cancel _ _ _ _ _ _ q1524 q231 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1526 := Oom.fuse_both _ _ _ _ _ _ q1525 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                                                have q1528 := Oom.fuse_left _ _ _ _ _ _ q239 q1011 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1529 := Oom.fuse_left _ _ _ _ _ _ q1528 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1530 := Oom.fuse_left _ _ _ _ _ _ q1529 q213 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1531 := Oom.fuse_cancel _ _ _ _ _ _ q1530 q231 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1532 := Oom.fuse_both _ _ _ _ _ _ q1531 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                have q1536 := fun (q1488 : Oom.Miss false q232 → False) (q1489 : Oom.Miss true q1448 → Oom.Miss true q1391 → Oom.Miss true q1491 → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 14) Oom.dotU q1492) → Oom.Miss true q1493 → Oom.Miss true q1494 → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q1495) → False) (q1496 : Oom.Miss true q1448)
                                                  (q1497 : Oom.Miss true q1391) (q1498 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q213 (Oom.dot (Int.negSucc 0) q593 q147)))) (q1499 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 14) Oom.dotU (Oom.dot (Int.ofNat 1) q213 (Oom.dot (Int.negSucc 0) q593 q1330)))) (q1500 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.ofNat 1) q213 (Oom.dot
                                                  (Int.negSucc 0) q593 q1332)))) (q1501 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q213 (Oom.dot (Int.negSucc 0) q593 q1334)))) (q1502 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 14) Oom.dotU (Oom.dot (Int.ofNat 1) q213 (Oom.dot (Int.negSucc 0) q593 q1336)))) => have q1534 := (fun (q1504 : Oom.Holds false q232) =>
                                                  have q1509 := (Oom.fuse_pos _ _ _ _ _ _ q1508 rfl rfl rfl true _ q1498 q1504 :); have q1515 := (Oom.fuse_pos _ _ _ _ _ _ q1514 rfl rfl rfl true _ q1499 q1504 :);
                                                  have q1521 := (Oom.fuse_pos _ _ _ _ _ _ q1520 rfl rfl rfl true _ q1500 q1504 :); have q1527 := (Oom.fuse_pos _ _ _ _ _ _ q1526 rfl rfl rfl true _ q1501 q1504 :);
                                                  have q1533 := (Oom.fuse_pos _ _ _ _ _ _ q1532 rfl rfl rfl true _ q1502 q1504 :); (q1489 q1496 q1497 q1509 q1515 q1521 q1527 q1533 :) :);
                                                  (Oom.pivot _ _ (fun (q1503 : Oom.Miss false q232) => q1488 q1503) q1534 :)
                                                let q1539 := Oom.dot (Int.ofNat 5) Oom.dotU q1492
                                                let q1540 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 128) q1492)
                                                let q1541 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 128) q1495)
                                                have q1553 := Oom.fuse_left _ _ _ _ _ _ q66 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1554 := Oom.fuse_left _ _ _ _ _ _ q1553 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1555 := Oom.fuse_left _ _ _ _ _ _ q1554 q231 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1556 := Oom.fuse_cancel _ _ _ _ _ _ q1555 (Oom.L 128) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1557 := Oom.fuse_both _ _ _ _ _ _ q1556 Oom.dotU (Int.ofNat 7) (Int.ofNat 7) (Int.ofNat 14) rfl
                                                have q1559 := Oom.fuse_left _ _ _ _ _ _ q40 q1011 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1560 := Oom.fuse_left _ _ _ _ _ _ q1559 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1561 := Oom.fuse_left _ _ _ _ _ _ q1560 q213 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1562 := Oom.fuse_left _ _ _ _ _ _ q1561 q231 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1563 := Oom.fuse_cancel _ _ _ _ _ _ q1562 (Oom.L 128) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1564 := Oom.fuse_both _ _ _ _ _ _ q1563 Oom.dotU (Int.ofNat 7) (Int.ofNat 7) (Int.ofNat 14) rfl
                                                have q1568 := fun (q1537 : Oom.Miss false (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ)) → False)
                                                  (q1538 : Oom.Miss true q1448 → Oom.Miss true q1391 → Oom.Miss true q1491 → Oom.Miss true q1539 → Oom.Miss true q1493 → Oom.Miss true q1494 → Oom.Miss true q1540 → Oom.Miss true q1541 → False)
                                                  (q1542 : Oom.Miss true q1448) (q1543 : Oom.Miss true q1391) (q1544 : Oom.Miss true q1491) (q1545 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q1492)) (q1546 : Oom.Miss true q1493)
                                                  (q1547 : Oom.Miss true q1494) (q1548 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q1495)) => have q1550 := (fun (q1549 : Oom.Miss false (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L 128) Oom.dotZ))) => q1537 q1549 :); have q1552 := (Oom.weaken true true (Int.ofNat 5) (Int.ofNat 14) q1492 rfl q1545 :); have q1567 := (fun (q1551 : Oom.Holds false
                                                  (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ))) => have q1558 := (Oom.fuse_pos _ _ _ _ _ _ q1557 rfl rfl rfl true _ q1545 q1551 :);
                                                  have q1565 := (Oom.fuse_pos _ _ _ _ _ _ q1564 rfl rfl rfl true _ q1548 q1551 :); (q1538 q1542 q1543 q1544 q1552 q1546 q1547 q1558 q1565 :) :); (Oom.pivot _ _ q1550 q1567 :)
                                                have q1569 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 128) 7 (@Eq.refl Bool true)
                                                let q1571 := Oom.L q10
                                                let q1572 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q1571 q75)
                                                let q1574 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1571 q1490)
                                                have q1586 := Oom.fuse_right _ _ _ _ _ _ q40 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1587 := Oom.fuse_left _ _ _ _ _ _ q1586 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1588 := Oom.fuse_left _ _ _ _ _ _ q1587 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1589 := Oom.fuse_left _ _ _ _ _ _ q1588 q231 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1590 := Oom.fuse_cancel _ _ _ _ _ _ q1589 q1571 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1591 := Oom.fuse_both _ _ _ _ _ _ q1590 Oom.dotU (Int.ofNat 4) (Int.ofNat 7) (Int.ofNat 11) rfl
                                                have q1595 := fun (q1570 : Oom.Miss false q1572 → False)
                                                  (q1573 : Oom.Miss true q1448 → Oom.Miss true q1391 → Oom.Miss true q1491 → Oom.Miss true q1539 → Oom.Miss true q1574 → Oom.Miss true q1494 → Oom.Miss true q1540 → Oom.Miss true q1541 → False)
                                                  (q1575 : Oom.Miss true q1448) (q1576 : Oom.Miss true q1391) (q1577 : Oom.Miss true q1491) (q1578 : Oom.Miss true q1539) (q1579 : Oom.Miss true q1493) (q1580 : Oom.Miss true q1494)
                                                  (q1581 : Oom.Miss true q1540) (q1582 : Oom.Miss true q1541) => have q1584 := (fun (q1583 : Oom.Miss false q1572) => q1570 q1583 :); have q1594 := (fun (q1585 : Oom.Holds false q1572) =>
                                                  have q1592 := (Oom.fuse_pos _ _ _ _ _ _ q1591 rfl rfl rfl true _ q1579 q1585 :); (q1573 q1575 q1576 q1577 q1578 q1592 q1580 q1581 q1582 :) :); (Oom.pivot _ _ q1584 q1594 :)
                                                have q1596 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q10))
                                                have q1597 := Oom.fuse_right _ _ _ _ _ _ q109 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                let q1598 := Oom.L q9
                                                have q1599 := Oom.fuse_left _ _ _ _ _ _ q1597 q1598 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1600 := Oom.fuse_cancel _ _ _ _ _ _ q1599 q1571 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1601 := Oom.fuse_both _ _ _ _ _ _ q1600 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                have q1602 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q9))
                                                have q1603 := Oom.fuse_cancel _ _ _ _ _ _ q109 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1604 := Oom.fuse_left _ _ _ _ _ _ q1603 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1605 := Oom.fuse_cancel _ _ _ _ _ _ q1604 q1598 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1606 := Oom.fuse_both _ _ _ _ _ _ q1605 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                have q1607 := Oom.fuse_neg _ _ _ _ _ _ q1606 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q40 _ _ _ (@Eq.refl ℤ
                                                  (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q1569))
                                                have q1608 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
                                                have q1609 := Oom.fuse_cancel _ _ _ _ _ _ q1608 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1610 := Oom.fuse_both _ _ _ _ _ _ q1609 Oom.dotU (Int.negSucc 7) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1611 := Oom.fuse_pos _ _ _ _ _ _ q1610 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q114)
                                                have q1612 := Oom.fuse_cancel _ _ _ _ _ _ q1597 q1598 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1613 := Oom.fuse_both _ _ _ _ _ _ q1612 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) rfl
                                                have q1614 := Oom.fuse_neg _ _ _ _ _ _ q1613 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1611
                                                have q1615 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1598 (Oom.dot (Int.ofNat 1) (Oom.L 128) q75)))) (Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1598 Oom.dotZ))) _ q1602 q1607 q1614
                                                have q1616 := Oom.fuse_cancel _ _ _ _ _ _ q91 q1598 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1617 := Oom.fuse_both _ _ _ _ _ _ q1616 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                have q1618 := Oom.fuse_pos _ _ _ _ _ _ q1617 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1615)
                                                have q1619 := Oom.fuse_neg _ _ _ _ _ _ q1601 rfl rfl rfl false false q1618
                                                have q1620 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                have q1621 := Oom.fuse_both _ _ _ _ _ _ q972 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1622 := Oom.fuse_pos _ _ _ _ _ _ q1621 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                have q1623 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q1622
                                                have q1624 := Oom.fuse_cancel _ _ _ _ _ _ q969 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1625 := Oom.fuse_both _ _ _ _ _ _ q1624 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1626 := Oom.fuse_neg _ _ _ _ _ _ q1625 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q974
                                                have q1627 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                  (And.right q1620) q1626 q1623
                                                have q1628 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1629 := Oom.fuse_both _ _ _ _ _ _ q1628 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1630 := Oom.fuse_pos _ _ _ _ _ _ q1629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1627)
                                                have q1631 := Oom.FM.Forward.constImp (Oom.Miss false q1572) _ q1630
                                                have q1632 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1571 (Oom.dot (Int.ofNat 1) q1598 Oom.dotZ)))) _ _ (And.right q1596) q1619 q1631
                                                let q1634 := Oom.L q11
                                                let q1635 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1634 q49)
                                                let q1637 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1634 q1490)
                                                have q1649 := Oom.fuse_right _ _ _ _ _ _ q40 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1650 := Oom.fuse_left _ _ _ _ _ _ q1649 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1651 := Oom.fuse_left _ _ _ _ _ _ q1650 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1652 := Oom.fuse_left _ _ _ _ _ _ q1651 q231 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1653 := Oom.fuse_cancel _ _ _ _ _ _ q1652 q1634 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1654 := Oom.fuse_both _ _ _ _ _ _ q1653 Oom.dotU (Int.ofNat 6) (Int.ofNat 1) (Int.ofNat 7) rfl
                                                have q1658 := fun (q1633 : Oom.Miss false q1635 → False)
                                                  (q1636 : Oom.Miss true q1448 → Oom.Miss true q1391 → Oom.Miss true q1491 → Oom.Miss true q1539 → Oom.Miss true q1574 → Oom.Miss true q1637 → Oom.Miss true q1540 → Oom.Miss true q1541 → False)
                                                  (q1638 : Oom.Miss true q1448) (q1639 : Oom.Miss true q1391) (q1640 : Oom.Miss true q1491) (q1641 : Oom.Miss true q1539) (q1642 : Oom.Miss true q1574) (q1643 : Oom.Miss true q1494)
                                                  (q1644 : Oom.Miss true q1540) (q1645 : Oom.Miss true q1541) => have q1647 := (fun (q1646 : Oom.Miss false q1635) => q1633 q1646 :); have q1657 := (fun (q1648 : Oom.Holds false q1635) =>
                                                  have q1655 := (Oom.fuse_pos _ _ _ _ _ _ q1654 rfl rfl rfl true _ q1643 q1648 :); (q1636 q1638 q1639 q1640 q1641 q1642 q1655 q1644 q1645 :) :); (Oom.pivot _ _ q1647 q1657 :)
                                                have q1659 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
                                                have q1660 := Oom.fuse_right _ _ _ _ _ _ q109 q48 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                let q1661 := Oom.L (2 * width (Fin n))
                                                have q1662 := Oom.fuse_left _ _ _ _ _ _ q1660 q1661 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1663 := Oom.fuse_cancel _ _ _ _ _ _ q1662 q1634 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1664 := Oom.fuse_both _ _ _ _ _ _ q1663 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1667 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * width (Fin n)))
                                                have q1669 := fun (q1665 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1661 (Oom.dot (Int.ofNat 1) (Oom.L (width (Fin n))) (Oom.dot (Int.ofNat 1)
                                                  (Oom.L 2) Oom.dotZ))))) (q1666 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1661 Oom.dotZ))) => And.left q1667 (@Oom.Order.restore _ _ _ _
                                                  (@Oom.Order.ins _ q1661 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1665) q1666
                                                have q1670 := Oom.fuse_left _ _ _ _ _ _ q1660 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1671 := Oom.fuse_left _ _ _ _ _ _ q1670 (Oom.L (width (Fin n))) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1672 := Oom.fuse_cancel _ _ _ _ _ _ q1671 q1661 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1673 := Oom.fuse_both _ _ _ _ _ _ q1672 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1674 := Oom.fuse_cancel _ _ _ _ _ _ q40 q48 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1675 := Oom.fuse_left _ _ _ _ _ _ q1674 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1676 := Oom.fuse_cancel _ _ _ _ _ _ q1675 (Oom.L (width (Fin n))) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1677 := Oom.fuse_both _ _ _ _ _ _ q1676 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1678 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin n))
                                                have q1679 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (Fin n))) q49)) q1678
                                                have q1680 := Oom.fuse_pos _ _ _ _ _ _ q1677 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q40 _ _ _ (@Eq.refl ℤ
                                                  (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _
                                                  (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))) q1679
                                                have q1681 := Oom.fuse_neg _ _ _ _ _ _ q1673 rfl rfl rfl false false q1680
                                                have q1682 := Oom.fuse_cancel _ _ _ _ _ _ q1660 q1661 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1683 := Oom.fuse_both _ _ _ _ _ _ q1682 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                have q1684 := Oom.fuse_both _ _ _ _ _ _ q1674 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1685 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (Nat.clog 2 n))
                                                have q1686 := Oom.fuse_pos _ _ _ _ _ _ q1684 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1685
                                                have q1687 := Oom.fuse_neg _ _ _ _ _ _ q1683 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1686
                                                have q1688 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1669 q1681 q1687)
                                                have q1689 := Oom.fuse_cancel _ _ _ _ _ _ q1674 q1661 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1690 := Oom.fuse_both _ _ _ _ _ _ q1689 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1691 := Oom.fuse_pos _ _ _ _ _ _ q1690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1688
                                                have q1692 := Oom.fuse_neg _ _ _ _ _ _ q1664 rfl rfl rfl false false q1691
                                                have q1693 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1634 (Oom.dot (Int.ofNat 1) q1661 Oom.dotZ)))) _ _ (And.right q1659) q1692
                                                  (@Oom.FM.Forward.constImp _ _ q1630)
                                                let q1695 := Oom.L q12
                                                let q1696 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1695 (Oom.dot (Int.ofNat 1) (Oom.L 128) q1490))
                                                have q1709 := Oom.fuse_right _ _ _ _ _ _ q66 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1710 := Oom.fuse_right _ _ _ _ _ _ q1709 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1711 := Oom.fuse_right _ _ _ _ _ _ q1710 q231 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1712 := Oom.fuse_right _ _ _ _ _ _ q1711 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1713 := Oom.fuse_cancel _ _ _ _ _ _ q1712 q1695 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1714 := Oom.fuse_both _ _ _ _ _ _ q1713 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 7) rfl
                                                have q1716 := Oom.fuse_right _ _ _ _ _ _ q1559 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1717 := Oom.fuse_right _ _ _ _ _ _ q1716 q213 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1718 := Oom.fuse_right _ _ _ _ _ _ q1717 q231 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1719 := Oom.fuse_right _ _ _ _ _ _ q1718 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1720 := Oom.fuse_cancel _ _ _ _ _ _ q1719 q1695 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1721 := Oom.fuse_both _ _ _ _ _ _ q1720 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 7) rfl
                                                have q1724 := fun (q1694 : Oom.Miss true q1448 → Oom.Miss true q1391 → Oom.Miss true q1491 → Oom.Miss true q1539 → Oom.Miss true q1574 → Oom.Miss true q1637 → Oom.Miss true q1696 → False)
                                                  (q1697 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1695 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1695 (Oom.dot (Int.ofNat 1) q1011 Oom.dotZ))) → False) (q1698 : Oom.Miss true q1448) (q1699 : Oom.Miss true q1391) (q1700 : Oom.Miss true q1491)
                                                  (q1701 : Oom.Miss true q1539) (q1702 : Oom.Miss true q1574) (q1703 : Oom.Miss true q1637) (q1704 : Oom.Miss true q1540) (q1705 : Oom.Miss true q1541) => have q1707 := (fun
                                                  (q1706 : Oom.Miss true q1696) => q1694 q1698 q1699 q1700 q1701 q1702 q1703 q1706 :); have q1723 := (fun (q1708 : Oom.Holds true q1696) =>
                                                  have q1715 := (Oom.fuse_pos _ _ _ _ _ _ q1714 rfl rfl rfl false _ q1704 q1708 :); have q1722 := (Oom.fuse_pos _ _ _ _ _ _ q1721 rfl rfl rfl false _ q1705 q1708 :); (q1697 q1715 q1722 :) :);
                                                  (Oom.pivot _ _ q1707 q1723 :)
                                                let q1726 := Oom.dot (Int.ofNat 2) Oom.dotU q1490
                                                let q1727 := Oom.L q13
                                                let q1728 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1727 q1490)
                                                have q1741 := Oom.fuse_right _ _ _ _ _ _ q40 q593 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1742 := Oom.fuse_right _ _ _ _ _ _ q1741 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1743 := Oom.fuse_right _ _ _ _ _ _ q1742 q231 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1744 := Oom.fuse_left _ _ _ _ _ _ q1743 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1745 := Oom.fuse_left _ _ _ _ _ _ q1744 q1695 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1746 := Oom.fuse_cancel _ _ _ _ _ _ q1745 q1727 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1747 := Oom.fuse_both _ _ _ _ _ _ q1746 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.ofNat 6) rfl
                                                have q1751 := fun (q1725 : Oom.Miss true q1448 → Oom.Miss true q1391 → Oom.Miss true q1726 → Oom.Miss true q1539 → Oom.Miss true q1574 → Oom.Miss true q1637 → Oom.Miss true q1728 → False)
                                                  (q1729 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1727 (Oom.dot (Int.ofNat 1) q1695 (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ)))) → Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1727 Oom.dotZ)) → False) (q1730 : Oom.Miss true q1448) (q1731 : Oom.Miss true q1391) (q1732 : Oom.Miss true q1491)
                                                  (q1733 : Oom.Miss true q1539) (q1734 : Oom.Miss true q1574) (q1735 : Oom.Miss true q1637) (q1736 : Oom.Miss true q1696) => have q1738 := (Oom.weaken true true (Int.ofNat 2)
                                                  (Int.ofNat 5) q1490 rfl q1732 :); have q1739 := (fun (q1737 : Oom.Miss true q1728) => q1725 q1730 q1731 q1738 q1733 q1734 q1735 q1737 :); have q1750 := (fun (q1740 : Oom.Holds true q1728) =>
                                                  have q1748 := (Oom.fuse_pos _ _ _ _ _ _ q1747 rfl rfl rfl false _ q1736 q1740 :); (q1729 q1748 (@Oom.fuse_pos _ _ _ _ q1728 q1491 (@Oom.fuse_both _ _ _ _ _ q1490
                                                  (@Oom.fuse_cancel _ _ _ _ q1490 q1490 q1743 q1727 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ q1732 q1740) :) :); (Oom.pivot _ _ q1739 q1750 :)
                                                let q1753 := Oom.L q14
                                                let q1754 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1753 (Oom.dot (Int.ofNat 1) q1727 Oom.dotZ))
                                                have q1766 := Oom.fuse_left _ _ _ _ _ _ q724 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1767 := Oom.fuse_left _ _ _ _ _ _ q1766 q231 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1768 := Oom.fuse_right _ _ _ _ _ _ q1767 q1727 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1769 := Oom.fuse_cancel _ _ _ _ _ _ q1768 q1753 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1770 := Oom.fuse_both _ _ _ _ _ _ q1769 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
                                                have q1773 := fun (q1752 : Oom.Miss false q1754 → False)
                                                  (q1755 : Oom.Miss true q1448 → Oom.Miss true q1391 → Oom.Miss true q1726 → Oom.Miss true q1539 → Oom.Miss true q1574 → Oom.Miss true q1637 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU
                                                  (Oom.dot (Int.ofNat 1) q1753 q1490)) → False) (q1756 : Oom.Miss true q1448) (q1757 : Oom.Miss true q1391) (q1758 : Oom.Miss true q1726) (q1759 : Oom.Miss true q1539)
                                                  (q1760 : Oom.Miss true q1574) (q1761 : Oom.Miss true q1637) (q1762 : Oom.Miss true q1728) => have q1764 := (fun (q1763 : Oom.Miss false q1754) => q1752 q1763 :); have q1772 := (fun
                                                  (q1765 : Oom.Holds false q1754) => have q1771 := (Oom.fuse_pos _ _ _ _ _ _ q1770 rfl rfl rfl true _ q1762 q1765 :); (q1755 q1756 q1757 q1758 q1759 q1760 q1761 q1771 :) :);
                                                  (Oom.pivot _ _ q1764 q1772 :)
                                                have q1774 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q14))
                                                have q1775 := Oom.FM.Forward.lift2 (Oom.Miss false q1754) _ _ (And.right q1774) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q1630)
                                                let q1777 := Oom.L q15
                                                let q1778 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1777 q1490)
                                                have q1790 := Oom.fuse_left _ _ _ _ _ _ q1743 q1634 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1791 := Oom.fuse_cancel _ _ _ _ _ _ q1790 q1777 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1792 := Oom.fuse_both _ _ _ _ _ _ q1791 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
                                                have q1794 := Oom.fuse_left _ _ _ _ _ _ q1743 q1753 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1795 := Oom.fuse_cancel _ _ _ _ _ _ q1794 q1777 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1796 := Oom.fuse_both _ _ _ _ _ _ q1795 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
                                                have q1799 := fun (q1776 : Oom.Miss true q1448 → Oom.Miss true q1391 → Oom.Miss true q1726 → Oom.Miss true q1539 → Oom.Miss true q1574 → Oom.Miss true q1778 → False) (q1779 : Oom.Miss false
                                                  (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1777 (Oom.dot (Int.ofNat 1) q1634 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1777
                                                  (Oom.dot (Int.ofNat 1) q1753 Oom.dotZ))) → False) (q1780 : Oom.Miss true q1448) (q1781 : Oom.Miss true q1391) (q1782 : Oom.Miss true q1726) (q1783 : Oom.Miss true q1539)
                                                  (q1784 : Oom.Miss true q1574) (q1785 : Oom.Miss true q1637) (q1786 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1753 q1490))) => have q1788 := (fun
                                                  (q1787 : Oom.Miss true q1778) => q1776 q1780 q1781 q1782 q1783 q1784 q1787 :); have q1798 := (fun (q1789 : Oom.Holds true q1778) => have q1793 := (Oom.fuse_pos _ _ _ _ _ _ q1792
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1785 q1789 :); have q1797 := (Oom.fuse_pos _ _ _ _ _ _ q1796 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q1786 q1789 :); (q1779 q1793 q1797 :) :); (Oom.pivot _ _ q1788 q1798 :)
                                                let q1801 := Oom.dot (Int.ofNat 3) Oom.dotU q1492
                                                let q1802 := Oom.L q16
                                                let q1803 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1802 q1490)
                                                have q1815 := Oom.fuse_left _ _ _ _ _ _ q1743 q1777 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1816 := Oom.fuse_cancel _ _ _ _ _ _ q1815 q1802 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1817 := Oom.fuse_both _ _ _ _ _ _ q1816 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                                have q1821 := fun (q1800 : Oom.Miss true q1448 → Oom.Miss true q1391 → Oom.Miss true q1726 → Oom.Miss true q1801 → Oom.Miss true q1574 → Oom.Miss true q1803 → False) (q1804 : Oom.Miss false
                                                  (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1802 (Oom.dot (Int.ofNat 1) q1777 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1802
                                                  (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q1805 : Oom.Miss true q1448) (q1806 : Oom.Miss true q1391) (q1807 : Oom.Miss true q1726) (q1808 : Oom.Miss true q1539)
                                                  (q1809 : Oom.Miss true q1574) (q1810 : Oom.Miss true q1778) => have q1812 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 5) q1492 rfl q1808 :); have q1813 := (fun
                                                  (q1811 : Oom.Miss true q1803) => q1800 q1805 q1806 q1807 q1812 q1809 q1811 :); have q1820 := (fun (q1814 : Oom.Holds true q1803) => have q1818 := (Oom.fuse_pos _ _ _ _ _ _ q1817
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1810 q1814 :); (q1804 q1818 (@Oom.fuse_pos _ _ _ _ q1803 q1539 (@Oom.fuse_both _ _ _ _ _ q1492
                                                  (@Oom.fuse_cancel _ _ _ _ q1490 q1492 q1711 q1802 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ q1808 q1814) :) :); (Oom.pivot _ _ q1813 q1820 :)
                                                let q1823 := Oom.L q17
                                                let q1824 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1823 q1490)
                                                have q1835 := Oom.fuse_left _ _ _ _ _ _ q1743 q1571 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1836 := Oom.fuse_cancel _ _ _ _ _ _ q1835 q1823 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1837 := Oom.fuse_both _ _ _ _ _ _ q1836 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                                                have q1839 := Oom.fuse_left _ _ _ _ _ _ q1743 q1802 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1840 := Oom.fuse_cancel _ _ _ _ _ _ q1839 q1823 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1841 := Oom.fuse_both _ _ _ _ _ _ q1840 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                                                have q1844 := fun (q1822 : Oom.Miss true q1448 → Oom.Miss true q1391 → Oom.Miss true q1726 → Oom.Miss true q1824 → Oom.Miss true q1801 → False) (q1825 : Oom.Miss false (Oom.dot
                                                  (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1823 (Oom.dot (Int.ofNat 1) q1571 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1823 (Oom.dot
                                                  (Int.ofNat 1) q1802 Oom.dotZ))) → False) (q1826 : Oom.Miss true q1448) (q1827 : Oom.Miss true q1391) (q1828 : Oom.Miss true q1726) (q1829 : Oom.Miss true q1801) (q1830 : Oom.Miss true q1574)
                                                  (q1831 : Oom.Miss true q1803) => have q1833 := (fun (q1832 : Oom.Miss true q1824) => q1822 q1826 q1827 q1828 q1832 q1829 :); have q1843 := (fun (q1834 : Oom.Holds true q1824) =>
                                                  have q1838 := (Oom.fuse_pos _ _ _ _ _ _ q1837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1830 q1834 :); have q1842 := (Oom.fuse_pos _ _ _ _ _ _ q1841
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1831 q1834 :); (q1825 q1838 q1842 :) :); (Oom.pivot _ _ q1833 q1843 :)
                                                let q1846 := Oom.L q18
                                                let q1847 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1846 q1490)
                                                have q1857 := Oom.fuse_left _ _ _ _ _ _ q1743 q1823 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1858 := Oom.fuse_cancel _ _ _ _ _ _ q1857 q1846 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1859 := Oom.fuse_both _ _ _ _ _ _ q1858 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                have q1863 := fun (q1845 : Oom.Miss true q1448 → Oom.Miss true q1391 → Oom.Miss true q1726 → Oom.Miss true q1847 → False) (q1848 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q1846 (Oom.dot (Int.ofNat 1) q1823 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1846 (Oom.dot (Int.ofNat 1)
                                                  (Oom.L 1) Oom.dotZ))) → False) (q1849 : Oom.Miss true q1448) (q1850 : Oom.Miss true q1391) (q1851 : Oom.Miss true q1726) (q1852 : Oom.Miss true q1824) (q1853 : Oom.Miss true q1801) =>
                                                  have q1855 := (fun (q1854 : Oom.Miss true q1847) => q1845 q1849 q1850 q1851 q1854 :); have q1862 := (fun (q1856 : Oom.Holds true q1847) => have q1860 := (Oom.fuse_pos _ _ _ _ _ _ q1859
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1852 q1856 :); (q1848 q1860 (@Oom.fuse_pos _ _ _ _ q1847 q1801 (@Oom.fuse_both _ _ _ _ _ q1492
                                                  (@Oom.fuse_cancel _ _ _ _ q1490 q1492 q1711 q1846 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ q1853 q1856) :) :); (Oom.pivot _ _ q1855 q1862 :)
                                                let q1865 := Oom.L q248
                                                let q1866 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1865 (Oom.dot (Int.ofNat 1) q1846 Oom.dotZ))
                                                have q1875 := Oom.fuse_right _ _ _ _ _ _ q1767 q1846 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1876 := Oom.fuse_cancel _ _ _ _ _ _ q1875 q1865 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1877 := Oom.fuse_both _ _ _ _ _ _ q1876 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                have q1880 := fun (q1864 : Oom.Miss false q1866 → False) (q1867 : Oom.Miss true q1448 → Oom.Miss true q1391 → Oom.Miss true q1726 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                                  (Int.ofNat 1) q1865 q1490)) → False) (q1868 : Oom.Miss true q1448) (q1869 : Oom.Miss true q1391) (q1870 : Oom.Miss true q1726) (q1871 : Oom.Miss true q1847) => have q1873 := (fun
                                                  (q1872 : Oom.Miss false q1866) => q1864 q1872 :); have q1879 := (fun (q1874 : Oom.Holds false q1866) => have q1878 := (Oom.fuse_pos _ _ _ _ _ _ q1877 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1871 q1874 :); (q1867 q1868 q1869 q1870 q1878 :) :); (Oom.pivot _ _ q1873 q1879 :)
                                                have q1882 := Oom.Laws.L_leRow _ _ (peak_le (fun (q1881 : Fin b) => Nat.le_refl q18))
                                                let q1884 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q249 q623)
                                                have q1893 := Oom.fuse_left _ _ _ _ _ _ q1742 q231 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1894 := Oom.fuse_left _ _ _ _ _ _ q1893 q1865 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1895 := Oom.fuse_cancel _ _ _ _ _ _ q1894 q249 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1896 := Oom.fuse_both _ _ _ _ _ _ q1895 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                have q1898 := Oom.fuse_cancel _ _ _ _ _ _ q1742 q249 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1899 := Oom.fuse_both _ _ _ _ _ _ q1898 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                                                have q1902 := fun (q1883 : Oom.Miss true q1448 → Oom.Miss true q1391 → Oom.Miss true q1884 → Oom.Miss true q1726 → False) (q1885 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q249 (Oom.dot (Int.ofNat 1) q1865 (Oom.dot (Int.ofNat 1) q231 Oom.dotZ)))) → Oom.Miss false q250 → False) (q1886 : Oom.Miss true q1448) (q1887 : Oom.Miss true q1391)
                                                  (q1888 : Oom.Miss true q1726) (q1889 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1865 q1490))) => have q1891 := (fun (q1890 : Oom.Miss true q1884) =>
                                                  q1883 q1886 q1887 q1890 q1888 :); have q1901 := (fun (q1892 : Oom.Holds true q1884) => have q1897 := (Oom.fuse_pos _ _ _ _ _ _ q1896 rfl rfl rfl false _ q1889 q1892 :);
                                                  have q1900 := (Oom.fuse_pos _ _ _ _ _ _ q1899 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1886 q1892 :); (q1885 q1897 q1900 :) :); (Oom.pivot _ _ q1891 q1901 :)
                                                have q1911 := Oom.fuse_right _ _ _ _ _ _ q1766 q249 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1912 := Oom.fuse_cancel _ _ _ _ _ _ q1911 q267 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1913 := Oom.fuse_both _ _ _ _ _ _ q1912 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                have q1917 := fun (q1903 : Oom.Miss false q269 → False) (q1904 : Oom.Miss true q1448 → Oom.Miss true q1391 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                                  (Int.ofNat 1) q267 q623)) → Oom.Miss true q1726 → False) (q1905 : Oom.Miss true q1448) (q1906 : Oom.Miss true q1391) (q1907 : Oom.Miss true q1884) (q1908 : Oom.Miss true q1726) =>
                                                  have q1915 := (fun (q1910 : Oom.Holds false q269) => have q1914 := (Oom.fuse_pos _ _ _ _ _ _ q1913 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1907 q1910 :);
                                                  (q1904 q1905 q1906 q1914 q1908 :) :); (Oom.pivot _ _ (fun (q1909 : Oom.Miss false q269) => q1903 q1909) q1915 :)
                                                let q1919 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q297 q623)
                                                have q1928 := Oom.fuse_left _ _ _ _ _ _ q1742 q267 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1929 := Oom.fuse_cancel _ _ _ _ _ _ q1928 q297 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1930 := Oom.fuse_both _ _ _ _ _ _ q1929 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                                have q1934 := fun (q1918 : Oom.Miss true q1448 → Oom.Miss true q1919 → Oom.Miss true q1391 → False) (q1920 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q297 q298)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q297 (Oom.dot (Int.ofNat 1) q231 Oom.dotZ))) → False) (q1921 : Oom.Miss true q1448)
                                                  (q1922 : Oom.Miss true q1391) (q1923 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q267 q623))) (q1924 : Oom.Miss true q1726) => have q1926 := (fun
                                                  (q1925 : Oom.Miss true q1919) => q1918 q1921 q1925 q1922 :); have q1933 := (fun (q1927 : Oom.Holds true q1919) => have q1931 := (Oom.fuse_pos _ _ _ _ _ _ q1930 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1923 q1927 :); (q1920 q1931 (@Oom.fuse_pos _ _ _ _ q1919 q1726 (@Oom.fuse_both _ _ _ _ _ q1490
                                                  (@Oom.fuse_cancel _ _ _ _ q623 q1490 q1893 q297 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) _ _ q1924 q1927) :) :); (Oom.pivot _ _ q1926 q1933 :)
                                                have q1942 := Oom.fuse_right _ _ _ _ _ _ q1766 q297 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1943 := Oom.fuse_cancel _ _ _ _ _ _ q1942 q317 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1944 := Oom.fuse_both _ _ _ _ _ _ q1943 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1948 := fun (q1935 : Oom.Miss false q319 → False) (q1936 : Oom.Miss true q1448 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                  (Int.ofNat 1) q317 q623)) → Oom.Miss true q1391 → False) (q1937 : Oom.Miss true q1448) (q1938 : Oom.Miss true q1919) (q1939 : Oom.Miss true q1391) => have q1946 := (fun
                                                  (q1941 : Oom.Holds false q319) => have q1945 := (Oom.fuse_pos _ _ _ _ _ _ q1944 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1938 q1941 :);
                                                  (q1936 q1937 q1945 q1939 :) :); (Oom.pivot _ _ (fun (q1940 : Oom.Miss false q319) => q1935 q1940) q1946 :)
                                                let q1950 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q337 q622)
                                                have q1958 := Oom.fuse_left _ _ _ _ _ _ q1741 q213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1959 := Oom.fuse_left _ _ _ _ _ _ q1958 q317 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1960 := Oom.fuse_cancel _ _ _ _ _ _ q1959 q337 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1961 := Oom.fuse_both _ _ _ _ _ _ q1960 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1963 := Oom.fuse_cancel _ _ _ _ _ _ q1741 q337 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1964 := Oom.fuse_both _ _ _ _ _ _ q1963 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                have q1967 := fun (q1949 : Oom.Miss true q1950 → Oom.Miss true q1448 → False) (q1951 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q337 q321)) → Oom.Miss false q341 → False) (q1952 : Oom.Miss true q1448) (q1953 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q317 q623)))
                                                  (q1954 : Oom.Miss true q1391) => have q1956 := (fun (q1955 : Oom.Miss true q1950) => q1949 q1955 q1952 :); have q1966 := (fun (q1957 : Oom.Holds true q1950) =>
                                                  have q1962 := (Oom.fuse_pos _ _ _ _ _ _ q1961 rfl rfl rfl false _ q1953 q1957 :); have q1965 := (Oom.fuse_pos _ _ _ _ _ _ q1964 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q1954 q1957 :); (q1951 q1962 q1965 :) :); (Oom.pivot _ _ q1956 q1966 :)
                                                have q1974 := Oom.fuse_right _ _ _ _ _ _ q724 q337 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1975 := Oom.fuse_cancel _ _ _ _ _ _ q1974 q357 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1976 := Oom.fuse_both _ _ _ _ _ _ q1975 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1980 := fun (q1968 : Oom.Miss false q358 → False) (q1969 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q357 q622)) → Oom.Miss true q1448 → False)
                                                  (q1970 : Oom.Miss true q1950) (q1971 : Oom.Miss true q1448) => have q1978 := (fun (q1973 : Oom.Holds false q358) => have q1977 := (Oom.fuse_pos _ _ _ _ _ _ q1976 (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1970 q1973 :); (q1969 q1977 q1971 :) :); (Oom.pivot _ _ (fun (q1972 : Oom.Miss false q358) => q1968 q1972) q1978 :)
                                                have q1987 := Oom.fuse_left _ _ _ _ _ _ q1741 q357 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1988 := Oom.fuse_cancel _ _ _ _ _ _ q1987 q385 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1989 := Oom.fuse_both _ _ _ _ _ _ q1988 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1994 := fun (q1981 : Oom.Miss true q718 → False) (q1982 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q385 q360)) → Oom.Miss false (Oom.dot
                                                  (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q385 q216)) → False) (q1983 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q357 q622)))
                                                  (q1984 : Oom.Miss true q1448) => have q1992 := (fun (q1986 : Oom.Holds true q718) => have q1990 := (Oom.fuse_pos _ _ _ _ _ _ q1989 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) false _ q1983 q1986 :); (q1982 q1990 (@Oom.fuse_pos _ _ _ _ q718 q1448 (@Oom.fuse_both _ _ _ _ _ q623 (@Oom.fuse_cancel _ _ _ q216 q622 q623 q1958 q385 _ _ (@Eq.refl ℤ
                                                  (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1984 q1986) :) :);
                                                  (Oom.pivot _ _ (fun (q1985 : Oom.Miss true q718) => q1981 q1985) q1992 :)
                                                have q1995 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q22))
                                                have q1998 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q20))
                                                have q2003 := fun (q2000 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q249 (Oom.dot (Int.ofNat 1) q1865 (Oom.dot (Int.ofNat 1) q231 Oom.dotZ)))))
                                                  (q2001 : Oom.Miss false q250) => And.left q265 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q249 _ _ _ (@Oom.Order.step _ _ q231 q1865 _ _ rfl) rfl) q2000) q2001
                                                have q2005 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q18))
                                                have q2006 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q17))
                                                have q2008 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q16))
                                                have q2009 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q15))
                                                have q2014 := fun (q2011 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1727 (Oom.dot (Int.ofNat 1) q1695 (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ)))))
                                                  (q2012 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1727 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q13)) (@Oom.Order.restore _ _ _ _
                                                  (@Oom.Order.ins _ q1727 _ _ _ (@Oom.Order.step _ _ _ q1695 _ _ rfl) rfl) q2011) q2012
                                                have q2016 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q12))
                                                have q2025 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q945 + 1)))
                                                let q2030 := Oom.dot (Int.negSucc 0) q1011 Oom.dotZ
                                                let q2031 := Oom.dot (Int.negSucc 0) Oom.dotU q2030
                                                let q2032 := Oom.dot (Int.negSucc 0) q1011 q119
                                                let q2033 := Oom.dot (Int.negSucc 38) Oom.dotU q2032
                                                let q2034 := Oom.dot (Int.negSucc 0) q1011 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                                let q2035 := Oom.dot (Int.negSucc 25) Oom.dotU q2034
                                                let q2036 := Oom.dot (Int.negSucc 0) q1011 q75
                                                let q2037 := Oom.dot (Int.negSucc 28) Oom.dotU q2036
                                                let q2038 := Oom.dot (Int.negSucc 0) q1011 q49
                                                let q2039 := Oom.dot (Int.negSucc 32) Oom.dotU q2038
                                                have q2048 := Oom.fuse_left _ _ _ _ _ _ q132 (Oom.L b) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2049 := Oom.fuse_cancel _ _ _ _ _ _ q2048 q1011 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2050 := Oom.fuse_both _ _ _ _ _ _ q2049 Oom.dotU (Int.negSucc 38) (Int.negSucc 25) (Int.negSucc 64) rfl
                                                have q2053 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 55)
                                                have q2054 := Oom.fuse_cancel _ _ _ _ _ _ q2053 q74 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q2055 := Oom.fuse_cancel _ _ _ _ _ _ q2054 q1011 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2056 := Oom.fuse_both _ _ _ _ _ _ q2055 Oom.dotU (Int.negSucc 28) (Int.negSucc 25) (Int.negSucc 0) rfl
                                                have q2058 := Oom.fuse_cancel _ _ _ _ _ _ q132 q1011 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2059 := Oom.fuse_both _ _ _ _ _ _ q2058 Oom.dotU (Int.negSucc 0) (Int.negSucc 25) (Int.negSucc 26) rfl
                                                have q2062 := Oom.fuse_cancel _ _ _ _ _ _ q1004 q1011 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2063 := Oom.fuse_both _ _ _ _ _ _ q2062 Oom.dotU (Int.negSucc 25) (Int.negSucc 25) (Int.negSucc 51) rfl
                                                have q2066 := Oom.fuse_cancel _ _ _ _ _ _ q1372 q1011 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2067 := Oom.fuse_both _ _ _ _ _ _ q2066 Oom.dotU (Int.negSucc 32) (Int.negSucc 25) (Int.negSucc 58) rfl
                                                have q2071 := fun (q2028 : Oom.Miss false q120 → Oom.Miss false q79 → Oom.Miss true q122 → Oom.Miss true q123 → Oom.Miss true q85 → Oom.Miss true q1013 → False)
                                                  (q2029 : Oom.Miss false q120 → Oom.Miss false q2031 → Oom.Miss true q2033 → Oom.Miss true q2035 → Oom.Miss true q2037 → Oom.Miss true q2039 → False) (q2040 : Oom.Miss false q120)
                                                  (q2041 : Oom.Miss false q79) (q2042 : Oom.Miss true q122) (q2043 : Oom.Miss true q123) (q2044 : Oom.Miss true q85) => have q2046 := (fun (q2045 : Oom.Miss true q1013) =>
                                                  q2028 q2040 q2041 q2042 q2043 q2044 q2045 :); have q2051 := (Oom.weaken true true (Int.negSucc 64) (Int.negSucc 38) q121 rfl q2042 :); have q2060 := (Oom.weaken true false (Int.negSucc 26)
                                                  (Int.negSucc 0) q78 rfl q2041 :); have q2064 := (Oom.weaken true true (Int.negSucc 51) (Int.negSucc 25) q82 rfl q2043 :); have q2068 := (Oom.weaken true true (Int.negSucc 58)
                                                  (Int.negSucc 32) q84 rfl q2044 :); have q2070 := (fun (q2047 : Oom.Holds true q1013) => have q2052 := (Oom.fuse_pos _ _ _ _ _ _ q2050 rfl rfl rfl true _ q2051 q2047 :);
                                                  have q2057 := (Oom.fuse_pos _ _ _ _ _ _ q2056 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2047 :);
                                                  have q2061 := (Oom.fuse_pos _ _ _ _ _ _ q2059 rfl rfl rfl false _ q2060 q2047 :); have q2065 := (Oom.fuse_pos _ _ _ _ _ _ q2063 rfl rfl rfl true _ q2064 q2047 :);
                                                  have q2069 := (Oom.fuse_pos _ _ _ _ _ _ q2067 rfl rfl rfl true _ q2068 q2047 :); (q2029 q2040 q2061 q2052 q2065 q2057 q2069 :) :); (Oom.pivot _ _ q2046 q2070 :)
                                                let q2074 := Oom.dot (Int.negSucc 0) (Oom.L B) q2032
                                                have q2084 := Oom.fuse_left _ _ _ _ _ _ q1044 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2085 := Oom.fuse_cancel _ _ _ _ _ _ q2084 (Oom.L B) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2086 := Oom.fuse_both _ _ _ _ _ _ q2085 Oom.dotU (Int.negSucc 39) (Int.ofNat 0) (Int.negSucc 39) rfl
                                                have q2094 := fun (q2072 : Oom.Miss false q194 → False) (q2073 : Oom.Miss false q174 → Oom.Miss false q120 → Oom.Miss false q1033 → Oom.Miss false q2031 → Oom.Miss true q2033 → Oom.Miss true
                                                  (Oom.dot (Int.negSucc 39) Oom.dotU q2074) → Oom.Miss true q2035 → Oom.Miss true q2037 → Oom.Miss true q2039 → False) (q2075 : Oom.Miss false q120) (q2076 : Oom.Miss false q2031)
                                                  (q2077 : Oom.Miss true q2033) (q2078 : Oom.Miss true q2035) (q2079 : Oom.Miss true q2037) (q2080 : Oom.Miss true q2039) => have q2087 := (Oom.weaken true true (Int.negSucc 39)
                                                  (Int.negSucc 38) q2032 rfl q2077 :); have q2089 := (Oom.weaken false false (Int.negSucc 40) (Int.negSucc 0) q119 rfl q2075 :); have q2092 := (fun (q2082 : Oom.Holds false q194) =>
                                                  have q2083 := (Oom.fuse_pos _ _ _ _ _ _ q205 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2082 :);
                                                  have q2088 := (Oom.fuse_pos _ _ _ _ _ _ q2086 rfl rfl rfl true _ q2087 q2082 :); have q2090 := (Oom.fuse_pos _ _ _ _ _ _ q1046 rfl rfl rfl false _ q2089 q2082 :);
                                                  (q2073 q2083 q2075 q2090 q2076 q2077 q2088 q2078 q2079 q2080 :) :); (Oom.pivot _ _ (fun (q2081 : Oom.Miss false q194) => q2072 q2081) q2092 :)
                                                have q2109 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 26)
                                                have q2110 := Oom.fuse_cancel _ _ _ _ _ _ q2109 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2111 := Oom.fuse_both _ _ _ _ _ _ q2110 Oom.dotU (Int.ofNat 14) (Int.negSucc 39) (Int.negSucc 0) rfl
                                                have q2113 := Oom.fuse_left _ _ _ _ _ _ q2084 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2114 := Oom.fuse_cancel _ _ _ _ _ _ q2113 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2115 := Oom.fuse_both _ _ _ _ _ _ q2114 Oom.dotU (Int.ofNat 0) (Int.negSucc 39) (Int.negSucc 39) rfl
                                                have q2118 := Oom.fuse_left _ _ _ _ _ _ q40 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2119 := Oom.fuse_cancel _ _ _ _ _ _ q2118 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2120 := Oom.fuse_both _ _ _ _ _ _ q2119 Oom.dotU (Int.ofNat 5) (Int.negSucc 39) (Int.negSucc 34) rfl
                                                have q2122 := Oom.fuse_left _ _ _ _ _ _ q66 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2123 := Oom.fuse_cancel _ _ _ _ _ _ q2122 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2124 := Oom.fuse_both _ _ _ _ _ _ q2123 Oom.dotU (Int.ofNat 14) (Int.negSucc 39) (Int.negSucc 25) rfl
                                                have q2126 := Oom.fuse_left _ _ _ _ _ _ q1421 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2127 := Oom.fuse_cancel _ _ _ _ _ _ q2126 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2128 := Oom.fuse_both _ _ _ _ _ _ q2127 Oom.dotU (Int.ofNat 11) (Int.negSucc 39) (Int.negSucc 28) rfl
                                                have q2130 := Oom.fuse_left _ _ _ _ _ _ q94 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2131 := Oom.fuse_cancel _ _ _ _ _ _ q2130 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2132 := Oom.fuse_both _ _ _ _ _ _ q2131 Oom.dotU (Int.ofNat 7) (Int.negSucc 39) (Int.negSucc 32) rfl
                                                have q2137 := Oom.fuse_cancel _ _ _ _ _ _ q2084 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2138 := Oom.fuse_both _ _ _ _ _ _ q2137 Oom.dotU (Int.ofNat 1) (Int.negSucc 39) (Int.negSucc 38) rfl
                                                have q2142 := fun (q2095 : (Oom.Miss false (Oom.dot (Int.negSucc 39) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 40)) Oom.dotZ)) → False :)) (q2096 : (Oom.Miss true (Oom.dot
                                                  (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                                  (2 ^ 40)) Oom.dotZ)) → Oom.Miss false q174 → Oom.Miss false q412 → Oom.Miss false q120 → Oom.Miss false q1079 → Oom.Miss false q2031 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L (2 ^ 40)) q2032)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q2074)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU
                                                  (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q2030)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q2034)) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q2036)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q2038)) → False :))
                                                  (q2097 : Oom.Miss false q174) (q2098 : Oom.Miss false q120) (q2099 : Oom.Miss false q1033) (q2100 : Oom.Miss false q2031) (q2101 : Oom.Miss true q2033) (q2102 : Oom.Miss true (Oom.dot
                                                  (Int.negSucc 39) Oom.dotU q2074)) (q2103 : Oom.Miss true q2035) (q2104 : Oom.Miss true q2037) (q2105 : Oom.Miss true q2039) => have q2107 := (fun (q2106 : (Oom.Miss false (Oom.dot
                                                  (Int.negSucc 39) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 40)) Oom.dotZ)) :)) => q2095 q2106 :); have q2117 := (Oom.weaken true false (Int.negSucc 34) (Int.negSucc 0) q2030 rfl q2100 :);
                                                  have q2134 := (Oom.weaken false false (Int.negSucc 40) (Int.negSucc 0) q173 rfl q2097 :); have q2141 := (fun (q2108 : (Oom.Holds false (Oom.dot (Int.negSucc 39) Oom.dotU (Oom.dot
                                                  (Int.ofNat 1) (Oom.L (2 ^ 40)) Oom.dotZ)) :)) => have q2112 := (Oom.fuse_pos _ _ _ _ _ _ q2111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
                                                  (Int.negSucc 0) rfl) q2108 :); have q2116 := (Oom.fuse_pos _ _ _ _ _ _ q2115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2102 q2108 :);
                                                  have q2121 := (Oom.fuse_pos _ _ _ _ _ _ q2120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2117 q2108 :); have q2125 := (Oom.fuse_pos _ _ _ _ _ _ q2124
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2103 q2108 :); have q2129 := (Oom.fuse_pos _ _ _ _ _ _ q2128 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q2104 q2108 :); have q2133 := (Oom.fuse_pos _ _ _ _ _ _ q2132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2105 q2108 :);
                                                  have q2135 := (Oom.fuse_pos _ _ _ _ _ _ q432 rfl rfl rfl false _ q2134 q2108 :); have q2136 := (Oom.fuse_pos _ _ _ _ _ _ q1098 rfl rfl rfl false _ q2099 q2108 :);
                                                  have q2139 := (Oom.fuse_pos _ _ _ _ _ _ q2138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2101 q2108 :);
                                                  (q2096 q2112 q2097 q2135 q2098 q2136 q2100 q2139 q2116 q2121 q2125 q2129 q2133 :) :); (Oom.pivot _ _ q2107 q2141 :)
                                                let q2145 := Oom.dot (Int.ofNat 1) (Oom.L B) q2030
                                                let q2146 := Oom.dot (Int.negSucc 0) q455 q2145
                                                have q2165 := Oom.fuse_cancel _ _ _ _ _ _ q2084 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q2166 := Oom.fuse_right _ _ _ _ _ _ q2165 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2167 := Oom.fuse_cancel _ _ _ _ _ _ q2166 q455 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q2168 := Oom.fuse_both _ _ _ _ _ _ q2167 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q2170 := Oom.fuse_right _ _ _ _ _ _ q2084 (Oom.L B) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2171 := Oom.fuse_right _ _ _ _ _ _ q2170 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2172 := Oom.fuse_cancel _ _ _ _ _ _ q2171 q455 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2173 := Oom.fuse_both _ _ _ _ _ _ q2172 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q2175 := Oom.fuse_cancel _ _ _ _ _ _ q2118 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q2176 := Oom.fuse_right _ _ _ _ _ _ q2175 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2177 := Oom.fuse_cancel _ _ _ _ _ _ q2176 q455 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2178 := Oom.fuse_both _ _ _ _ _ _ q2177 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                                have q2180 := Oom.fuse_cancel _ _ _ _ _ _ q2122 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q2181 := Oom.fuse_right _ _ _ _ _ _ q2180 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2182 := Oom.fuse_cancel _ _ _ _ _ _ q2181 q455 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q2183 := Oom.fuse_both _ _ _ _ _ _ q2182 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                                have q2185 := Oom.fuse_cancel _ _ _ _ _ _ q2126 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q2186 := Oom.fuse_right _ _ _ _ _ _ q2185 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2187 := Oom.fuse_cancel _ _ _ _ _ _ q2186 q455 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q2188 := Oom.fuse_both _ _ _ _ _ _ q2187 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 11))
                                                have q2190 := Oom.fuse_cancel _ _ _ _ _ _ q2130 (Oom.L B) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q2191 := Oom.fuse_right _ _ _ _ _ _ q2190 (Oom.L (2 ^ 40) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2192 := Oom.fuse_cancel _ _ _ _ _ _ q2191 q455 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q2193 := Oom.fuse_both _ _ _ _ _ _ q2192 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                have q2197 := fun (q2143 : (Oom.Miss false q456 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) Oom.dotZ)) → Oom.Miss false q174 → False :))
                                                  (q2144 : Oom.Miss false q459 → Oom.Miss false q120 → Oom.Miss false q1130 → Oom.Miss false q2031 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot
                                                  (Int.ofNat 1) (Oom.L B) q2032))) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q455 q2032)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q2146) → Oom.Miss true
                                                  (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot (Int.ofNat 1) (Oom.L B) q2034))) → Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q455
                                                  (Oom.dot (Int.ofNat 1) (Oom.L B) q2036))) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot (Int.ofNat 1) (Oom.L B) q2038))) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 14) Oom.dotU q1131) → False) (q2147 : (Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) Oom.dotZ)) :)) (q2148 : Oom.Miss false q174)
                                                  (q2149 : Oom.Miss false q412) (q2150 : Oom.Miss false q120) (q2151 : Oom.Miss false q1079) (q2152 : Oom.Miss false q2031) (q2153 : (Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L (2 ^ 40)) q2032)) :)) (q2154 : (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q2074)) :)) (q2155 : (Oom.Miss true (Oom.dot
                                                  (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q2030)) :)) (q2156 : (Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q2034)) :))
                                                  (q2157 : (Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) q2036)) :)) (q2158 : (Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L (2 ^ 40)) q2038)) :)) => have q2160 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 14) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 40)) Oom.dotZ :) rfl q2147 :);
                                                  have q2161 := (fun (q2159 : Oom.Miss false q456) => q2143 q2159 q2160 q2148 :); have q2196 := (fun (q2162 : Oom.Holds false q456) =>
                                                  have q2163 := (Oom.fuse_pos _ _ _ _ _ _ q477 rfl rfl rfl false _ q2149 q2162 :); have q2164 := (Oom.fuse_pos _ _ _ _ _ _ q1152 rfl rfl rfl false _ q2151 q2162 :);
                                                  have q2169 := (Oom.fuse_pos _ _ _ _ _ _ q2168 rfl rfl rfl true _ q2153 q2162 :); have q2174 := (Oom.fuse_pos _ _ _ _ _ _ q2173 rfl rfl rfl true _ q2154 q2162 :);
                                                  have q2179 := (Oom.fuse_pos _ _ _ _ _ _ q2178 rfl rfl rfl true _ q2155 q2162 :); have q2184 := (Oom.fuse_pos _ _ _ _ _ _ q2183 rfl rfl rfl true _ q2156 q2162 :);
                                                  have q2189 := (Oom.fuse_pos _ _ _ _ _ _ q2188 rfl rfl rfl true _ q2157 q2162 :); have q2194 := (Oom.fuse_pos _ _ _ _ _ _ q2193 rfl rfl rfl true _ q2158 q2162 :);
                                                  (q2144 q2163 q2150 q2164 q2152 q2169 q2174 q2179 q2184 q2189 q2194 (@Oom.fuse_pos _ _ _ _ q456 _ (@Oom.fuse_both _ _ _ q1131 _ _ q1176 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 14)))
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2147 q2162) :) :); (Oom.pivot _ _ q2161 q2196 :)
                                                let q2200 := Oom.dot (Int.ofNat 1) (Oom.L B) (Oom.dot (Int.negSucc 0) q1011 q147)
                                                let q2201 := Oom.dot (Int.ofNat 1) (Oom.L B) (Oom.dot (Int.negSucc 0) q1011 q1330)
                                                let q2202 := Oom.dot (Int.ofNat 1) (Oom.L B) (Oom.dot (Int.negSucc 0) q1011 q1332)
                                                let q2203 := Oom.dot (Int.ofNat 1) (Oom.L B) (Oom.dot (Int.negSucc 0) q1011 q1334)
                                                have q2220 := Oom.fuse_left _ _ _ _ _ _ q1215 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2221 := Oom.fuse_left _ _ _ _ _ _ q2220 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2222 := Oom.fuse_left _ _ _ _ _ _ q2221 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2223 := Oom.fuse_cancel _ _ _ _ _ _ q2222 q493 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q2224 := Oom.fuse_both _ _ _ _ _ _ q2223 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                have q2226 := Oom.fuse_left _ _ _ _ _ _ q2220 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2227 := Oom.fuse_cancel _ _ _ _ _ _ q2226 q493 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2228 := Oom.fuse_both _ _ _ _ _ _ q2227 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q2230 := Oom.fuse_left _ _ _ _ _ _ q1245 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2231 := Oom.fuse_left _ _ _ _ _ _ q2230 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2232 := Oom.fuse_left _ _ _ _ _ _ q2231 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q2233 := Oom.fuse_cancel _ _ _ _ _ _ q2232 q493 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2234 := Oom.fuse_both _ _ _ _ _ _ q2233 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                                                have q2236 := Oom.fuse_cancel _ _ _ _ _ _ q66 (Oom.L b) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q2237 := Oom.fuse_left _ _ _ _ _ _ q2236 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2238 := Oom.fuse_left _ _ _ _ _ _ q2237 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2239 := Oom.fuse_left _ _ _ _ _ _ q2238 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q2240 := Oom.fuse_cancel _ _ _ _ _ _ q2239 q493 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2241 := Oom.fuse_both _ _ _ _ _ _ q2240 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                have q2243 := Oom.fuse_cancel _ _ _ _ _ _ q1421 (Oom.L b) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q2244 := Oom.fuse_left _ _ _ _ _ _ q2243 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2245 := Oom.fuse_left _ _ _ _ _ _ q2244 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2246 := Oom.fuse_left _ _ _ _ _ _ q2245 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q2247 := Oom.fuse_cancel _ _ _ _ _ _ q2246 q493 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2248 := Oom.fuse_both _ _ _ _ _ _ q2247 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) rfl
                                                have q2250 := Oom.fuse_cancel _ _ _ _ _ _ q94 (Oom.L b) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q2251 := Oom.fuse_left _ _ _ _ _ _ q2250 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2252 := Oom.fuse_left _ _ _ _ _ _ q2251 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2253 := Oom.fuse_left _ _ _ _ _ _ q2252 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q2254 := Oom.fuse_cancel _ _ _ _ _ _ q2253 q493 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2255 := Oom.fuse_both _ _ _ _ _ _ q2254 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                                                have q2259 := fun (q2198 : Oom.Miss false q1193 → False) (q2199 : Oom.Miss false q459 → Oom.Miss false q496 → Oom.Miss false q498 → Oom.Miss false q2031 → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q493 q2146)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot
                                                  (Int.negSucc 0) q455 q2030))) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot (Int.negSucc 0) q455 q2200))) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot (Int.negSucc 0) q455 q2201))) → Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot
                                                  (Int.negSucc 0) q455 q2202))) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot (Int.negSucc 0) q455 q2203))) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 14) Oom.dotU q1198) → False) (q2204 : Oom.Miss false q459) (q2205 : Oom.Miss false q120) (q2206 : Oom.Miss false q1130) (q2207 : Oom.Miss false q2031) (q2208 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot (Int.ofNat 1) (Oom.L B) q2032)))) (q2209 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q455 q2032))) (q2210 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q2146)) (q2211 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot
                                                  (Int.ofNat 1) (Oom.L B) q2034)))) (q2212 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot (Int.ofNat 1) (Oom.L B) q2036)))) (q2213 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot (Int.ofNat 1) (Oom.L B) q2038)))) (q2214 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q1131)) => have q2216 := (fun
                                                  (q2215 : Oom.Miss false q1193) => q2198 q2215 :); have q2258 := (fun (q2217 : Oom.Holds false q1193) => have q2218 := (Oom.fuse_pos _ _ _ _ _ _ q1217 rfl rfl rfl false _ q2205 q2217 :);
                                                  have q2219 := (Oom.fuse_pos _ _ _ _ _ _ q1221 rfl rfl rfl false _ q2206 q2217 :); have q2225 := (Oom.fuse_pos _ _ _ _ _ _ q2224 rfl rfl rfl true _ q2208 q2217 :);
                                                  have q2229 := (Oom.fuse_pos _ _ _ _ _ _ q2228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2209 q2217 :);
                                                  have q2235 := (Oom.fuse_pos _ _ _ _ _ _ q2234 rfl rfl rfl true _ q2210 q2217 :); have q2242 := (Oom.fuse_pos _ _ _ _ _ _ q2241 rfl rfl rfl true _ q2211 q2217 :);
                                                  have q2249 := (Oom.fuse_pos _ _ _ _ _ _ q2248 rfl rfl rfl true _ q2212 q2217 :); have q2256 := (Oom.fuse_pos _ _ _ _ _ _ q2255 rfl rfl rfl true _ q2213 q2217 :);
                                                  (q2199 q2204 q2218 q2219 q2207 q2225 q2229 q2235 q2242 q2249 q2256 (@Oom.fuse_pos _ _ _ _ q1193 _ (@Oom.fuse_both _ _ _ q1198 _ q1131 q1248 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 14)))
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2214 q2217) :) :); (Oom.pivot _ _ q2216 q2258 :)
                                                have q2277 := Oom.fuse_left _ _ _ _ _ _ q2118 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2278 := Oom.fuse_right _ _ _ _ _ _ q2277 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2279 := Oom.fuse_right _ _ _ _ _ _ q2278 q493 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2280 := Oom.fuse_cancel _ _ _ _ _ _ q2279 q531 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2281 := Oom.fuse_both _ _ _ _ _ _ q2280 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                have q2283 := Oom.fuse_right _ _ _ _ _ _ q2118 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2284 := Oom.fuse_right _ _ _ _ _ _ q2283 q493 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2285 := Oom.fuse_cancel _ _ _ _ _ _ q2284 q531 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q2286 := Oom.fuse_both _ _ _ _ _ _ q2285 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q2288 := Oom.fuse_left _ _ _ _ _ _ q1304 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2289 := Oom.fuse_left _ _ _ _ _ _ q2288 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2290 := Oom.fuse_right _ _ _ _ _ _ q2289 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q2291 := Oom.fuse_right _ _ _ _ _ _ q2290 q493 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2292 := Oom.fuse_cancel _ _ _ _ _ _ q2291 q531 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2293 := Oom.fuse_both _ _ _ _ _ _ q2292 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                                                have q2295 := Oom.fuse_left _ _ _ _ _ _ q1414 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2296 := Oom.fuse_left _ _ _ _ _ _ q2295 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2297 := Oom.fuse_right _ _ _ _ _ _ q2296 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q2298 := Oom.fuse_right _ _ _ _ _ _ q2297 q493 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2299 := Oom.fuse_cancel _ _ _ _ _ _ q2298 q531 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2300 := Oom.fuse_both _ _ _ _ _ _ q2299 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                have q2302 := Oom.fuse_left _ _ _ _ _ _ q1422 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2303 := Oom.fuse_left _ _ _ _ _ _ q2302 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2304 := Oom.fuse_right _ _ _ _ _ _ q2303 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q2305 := Oom.fuse_right _ _ _ _ _ _ q2304 q493 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2306 := Oom.fuse_cancel _ _ _ _ _ _ q2305 q531 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2307 := Oom.fuse_both _ _ _ _ _ _ q2306 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) rfl
                                                have q2309 := Oom.fuse_left _ _ _ _ _ _ q1429 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2310 := Oom.fuse_left _ _ _ _ _ _ q2309 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2311 := Oom.fuse_right _ _ _ _ _ _ q2310 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q2312 := Oom.fuse_right _ _ _ _ _ _ q2311 q493 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2313 := Oom.fuse_cancel _ _ _ _ _ _ q2312 q531 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2314 := Oom.fuse_both _ _ _ _ _ _ q2313 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                                                have q2318 := fun (q2260 : Oom.Miss false q532 → Oom.Miss false q459 → Oom.Miss false q496 → False) (q2261 : Oom.Miss false q535 → Oom.Miss false q2031 → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q2145)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q2030)) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q2200)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q2201)) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q2202)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q2203)) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 14) Oom.dotU q1269) → False) (q2262 : Oom.Miss false q459) (q2263 : Oom.Miss false q496) (q2264 : Oom.Miss false q498) (q2265 : Oom.Miss false q2031) (q2266 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q493 q2146))) (q2267 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot
                                                  (Int.negSucc 0) q455 q2030)))) (q2268 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot (Int.negSucc 0) q455 q2200)))) (q2269 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot (Int.negSucc 0) q455 q2201)))) (q2270 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot
                                                  (Int.negSucc 0) q455 q2202)))) (q2271 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q493 (Oom.dot (Int.negSucc 0) q455 q2203)))) (q2272 : Oom.Miss true (Oom.dot
                                                  (Int.ofNat 14) Oom.dotU q1198)) => have q2274 := (fun (q2273 : Oom.Miss false q532) => q2260 q2273 q2262 q2263 :); have q2317 := (fun (q2275 : Oom.Holds false q532) =>
                                                  have q2276 := (Oom.fuse_pos _ _ _ _ _ _ q551 rfl rfl rfl false _ q2264 q2275 :); have q2282 := (Oom.fuse_pos _ _ _ _ _ _ q2281 rfl rfl rfl true _ q2266 q2275 :);
                                                  have q2287 := (Oom.fuse_pos _ _ _ _ _ _ q2286 rfl rfl rfl true _ q2267 q2275 :); have q2294 := (Oom.fuse_pos _ _ _ _ _ _ q2293 rfl rfl rfl true _ q2268 q2275 :);
                                                  have q2301 := (Oom.fuse_pos _ _ _ _ _ _ q2300 rfl rfl rfl true _ q2269 q2275 :); have q2308 := (Oom.fuse_pos _ _ _ _ _ _ q2307 rfl rfl rfl true _ q2270 q2275 :);
                                                  have q2315 := (Oom.fuse_pos _ _ _ _ _ _ q2314 rfl rfl rfl true _ q2271 q2275 :); (q2261 q2276 q2265 q2282 q2287 q2294 q2301 q2308 q2315 (@Oom.fuse_pos _ _ _ _ q532 _
                                                  (@Oom.fuse_both _ _ _ q1269 _ q1198 q1308 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 14))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2272 q2275) :) :);
                                                  (Oom.pivot _ _ q2274 q2317 :)
                                                let q2320 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q567 q2030)
                                                have q2334 := Oom.fuse_right _ _ _ _ _ _ q40 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2335 := Oom.fuse_cancel _ _ _ _ _ _ q2334 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2336 := Oom.fuse_both _ _ _ _ _ _ q2335 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q2338 := Oom.fuse_left _ _ _ _ _ _ q2334 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2339 := Oom.fuse_left _ _ _ _ _ _ q2338 q531 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2340 := Oom.fuse_cancel _ _ _ _ _ _ q2339 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2341 := Oom.fuse_both _ _ _ _ _ _ q2340 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q2343 := Oom.fuse_left _ _ _ _ _ _ q2334 q531 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2344 := Oom.fuse_cancel _ _ _ _ _ _ q2343 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2345 := Oom.fuse_both _ _ _ _ _ _ q2344 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q2347 := Oom.fuse_right _ _ _ _ _ _ q1304 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2348 := Oom.fuse_left _ _ _ _ _ _ q2347 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2349 := Oom.fuse_left _ _ _ _ _ _ q2348 q531 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q2350 := Oom.fuse_cancel _ _ _ _ _ _ q2349 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2351 := Oom.fuse_both _ _ _ _ _ _ q2350 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                                                have q2353 := Oom.fuse_right _ _ _ _ _ _ q1414 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2354 := Oom.fuse_left _ _ _ _ _ _ q2353 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2355 := Oom.fuse_left _ _ _ _ _ _ q2354 q531 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q2356 := Oom.fuse_cancel _ _ _ _ _ _ q2355 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2357 := Oom.fuse_both _ _ _ _ _ _ q2356 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                have q2359 := Oom.fuse_right _ _ _ _ _ _ q1422 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2360 := Oom.fuse_left _ _ _ _ _ _ q2359 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2361 := Oom.fuse_left _ _ _ _ _ _ q2360 q531 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q2362 := Oom.fuse_cancel _ _ _ _ _ _ q2361 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2363 := Oom.fuse_both _ _ _ _ _ _ q2362 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) rfl
                                                have q2365 := Oom.fuse_right _ _ _ _ _ _ q1429 q1011 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2366 := Oom.fuse_left _ _ _ _ _ _ q2365 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2367 := Oom.fuse_left _ _ _ _ _ _ q2366 q531 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q2368 := Oom.fuse_cancel _ _ _ _ _ _ q2367 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2369 := Oom.fuse_both _ _ _ _ _ _ q2368 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                                                have q2371 := Oom.fuse_cancel _ _ _ _ _ _ q1304 q1011 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q2372 := Oom.fuse_left _ _ _ _ _ _ q2371 (Oom.L B) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q2373 := Oom.fuse_left _ _ _ _ _ _ q2372 q531 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2374 := Oom.fuse_cancel _ _ _ _ _ _ q2373 q567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2375 := Oom.fuse_both _ _ _ _ _ _ q2374 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                have q2379 := fun (q2319 : Oom.Miss false q2320 → False) (q2321 : Oom.Miss false q535 → Oom.Miss false q570 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q571) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 0) Oom.dotU q594) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q567 q1269)) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) q567 (Oom.dot (Int.negSucc 0) q531 q1331))) → Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q567 (Oom.dot
                                                  (Int.negSucc 0) q531 q1333))) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q567 (Oom.dot (Int.negSucc 0) q531 q1335))) → Oom.Miss true (Oom.dot
                                                  (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q567 (Oom.dot (Int.negSucc 0) q531 q1337))) → False) (q2322 : Oom.Miss false q535) (q2323 : Oom.Miss false q2031) (q2324 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q2145))) (q2325 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q2030))) (q2326 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q2200))) (q2327 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q2201))) (q2328 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q2202))) (q2329 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q531 q2203))) (q2330 : Oom.Miss true
                                                  (Oom.dot (Int.ofNat 14) Oom.dotU q1269)) => have q2332 := (fun (q2331 : Oom.Miss false q2320) => q2319 q2331 :); have q2378 := (fun (q2333 : Oom.Holds false q2320) =>
                                                  have q2337 := (Oom.fuse_pos _ _ _ _ _ _ q2336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2323 q2333 :);
                                                  have q2342 := (Oom.fuse_pos _ _ _ _ _ _ q2341 rfl rfl rfl true _ q2324 q2333 :); have q2346 := (Oom.fuse_pos _ _ _ _ _ _ q2345 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q2325 q2333 :); have q2352 := (Oom.fuse_pos _ _ _ _ _ _ q2351 rfl rfl rfl true _ q2326 q2333 :);
                                                  have q2358 := (Oom.fuse_pos _ _ _ _ _ _ q2357 rfl rfl rfl true _ q2327 q2333 :); have q2364 := (Oom.fuse_pos _ _ _ _ _ _ q2363 rfl rfl rfl true _ q2328 q2333 :);
                                                  have q2370 := (Oom.fuse_pos _ _ _ _ _ _ q2369 rfl rfl rfl true _ q2329 q2333 :); have q2376 := (Oom.fuse_pos _ _ _ _ _ _ q2375 rfl rfl rfl true _ q2330 q2333 :);
                                                  (q2321 q2322 q2337 q2342 q2346 q2352 q2358 q2364 q2370 q2376 :) :); (Oom.pivot _ _ q2332 q2378 :)
                                                have q2380 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q5))
                                                let q2387 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q74 (Oom.dot (Int.negSucc 0) q48 Oom.dotZ))
                                                have q2396 := Oom.fuse_right _ _ _ _ _ _ q40 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2397 := Oom.fuse_cancel _ _ _ _ _ _ q2396 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2398 := Oom.fuse_both _ _ _ _ _ _ q2397 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q2400 := Oom.fuse_right _ _ _ _ _ _ q61 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2401 := Oom.fuse_cancel _ _ _ _ _ _ q2400 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2402 := Oom.fuse_both _ _ _ _ _ _ q2401 Oom.dotU (Int.negSucc 39) (Int.ofNat 0) (Int.negSucc 39) (@Eq.refl ℤ (Int.negSucc 39))
                                                have q2404 := Oom.fuse_right _ _ _ _ _ _ q66 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q2405 := Oom.fuse_cancel _ _ _ _ _ _ q2404 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2406 := Oom.fuse_both _ _ _ _ _ _ q2405 Oom.dotU (Int.negSucc 24) (Int.ofNat 0) (Int.negSucc 24) (@Eq.refl ℤ (Int.negSucc 24))
                                                have q2408 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 33)
                                                have q2409 := Oom.fuse_cancel _ _ _ _ _ _ q2408 q48 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q2410 := Oom.fuse_cancel _ _ _ _ _ _ q2409 q74 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q2411 := Oom.fuse_both _ _ _ _ _ _ q2410 Oom.dotU (Int.negSucc 32) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 32))
                                                have q2414 := fun (q2386 : Oom.Miss false q2387 → False) (q2388 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                  (Oom.L 1) Oom.dotZ)) → Oom.Miss false q79 → Oom.Miss true q81 → Oom.Miss true q83 → Oom.Miss true q85 → False) (q2389 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                  (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q2390 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q48 Oom.dotZ))) (q2391 : Oom.Miss true (Oom.dot
                                                  (Int.negSucc 39) Oom.dotU (Oom.dot (Int.negSucc 0) q48 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) (q2392 : Oom.Miss true (Oom.dot (Int.negSucc 24) Oom.dotU (Oom.dot (Int.negSucc 0) q48
                                                  (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) => have q2394 := (fun (q2393 : Oom.Miss false q2387) => q2386 q2393 :); have q2413 := (fun (q2395 : Oom.Holds false q2387) =>
                                                  have q2399 := (Oom.fuse_pos _ _ _ _ _ _ q2398 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2390 q2395 :); have q2403 := (Oom.fuse_pos _ _ _ _ _ _ q2402
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2391 q2395 :); have q2407 := (Oom.fuse_pos _ _ _ _ _ _ q2406 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  (@Eq.refl Bool true) true _ q2392 q2395 :); have q2412 := (Oom.fuse_pos _ _ _ _ _ _ q2411 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2395 :);
                                                  (q2388 q2389 q2399 q2403 q2407 q2412 :) :); (Oom.pivot _ _ q2394 q2413 :)
                                                have q2415 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q3))
                                                have q2417 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                                have q2419 := fun (q1 : Nat.lt q6 q22) => have q400 := (Oom.combine _ _ _ q398 (And.left q399) (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q405 := (Oom.combine _ _ _ q355
                                                  (Oom.combine _ _ _ q372 q383 q400) q404 :); have q406 := (Oom.combine _ _ _ q313 (And.left q314) (Oom.combine _ _ _ q333 q335 q405) :); have q407 := (Oom.combine _ _ _ q264 (And.left
                                                  (And.right q265)) (Oom.combine _ _ _ q283 q295 q406) :); have q408 := (Oom.combine _ _ _ q228 q229 (Oom.combine _ _ _ q245 q246 q407) :); have q733 := (fun (q731 : Oom.Miss true q718) =>
                                                  And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q593 q385 _ q622 rfl) q731) :); have q734 := (Oom.combine _ _ _ q714 q383 (Oom.combine _ _ _ q730
                                                  (And.right q399) q733) :); have q735 := (Oom.combine _ _ _ q693 q335 (Oom.combine _ _ _ q704 q734 q404) :); have q736 := (Oom.combine _ _ _ q672 q295 (Oom.combine _ _ _ q683
                                                  (And.left q314) q735) :); have q737 := (Oom.combine _ _ _ q661 (And.left (And.right q265)) q736 :); have q738 := (Oom.combine _ _ _ q639 q229 (Oom.combine _ _ _ q650 q246 q737) :);
                                                  have q739 := (Oom.combine _ _ _ q590 q591 (Oom.combine _ _ _ q614 q619 q738) :); have q740 := (Oom.combine _ _ _ q528 q529 (Oom.combine _ _ _ q560 q565 q739) :);
                                                  have q741 := (Oom.combine _ _ _ q444 q453 (Oom.combine _ _ _ q490 q491 q740) :); have q918 := (Oom.combine _ _ _ q916 (And.right (And.right q917)) q734 :);
                                                  have q919 := (Oom.combine _ _ _ q891 (And.left q314) (Oom.combine _ _ _ q904 q335 q918) :); have q920 := (Oom.combine _ _ _ q863 (And.left (And.right q265))
                                                  (Oom.combine _ _ _ q877 q295 q919) :); have q921 := (Oom.combine _ _ _ q843 q229 (Oom.combine _ _ _ q853 q246 q920) :); have q922 := (Oom.combine _ _ _ q821 q591
                                                  (Oom.combine _ _ _ q833 q619 q921) :); have q923 := (Oom.combine _ _ _ q793 q529 (Oom.combine _ _ _ q808 q565 q922) :); have q924 := (Oom.combine _ _ _ q759 q453
                                                  (Oom.combine _ _ _ q777 q491 q923) :); have q925 := (Oom.combine _ _ _ q192 (Oom.combine _ _ _ q211 q408 q741) q924 :); have q1076 := (Oom.combine _ _ _ q1075 (And.left (And.right q917))
                                                  (Oom.combine _ _ _ q372 q383 q400) :); have q1996 := (Oom.combine _ _ _ q1980 q383 (Oom.combine _ _ _ q1994 q733 q1995) :); have q1997 := (Oom.combine _ _ _ q1948 q335
                                                  (Oom.combine _ _ _ q1967 q1996 q404) :); have q1999 := (Oom.combine _ _ _ q1917 q295 (Oom.combine _ _ _ q1934 q1997 q1998) :); have q2004 := (Oom.combine _ _ _ q1880 q1882
                                                  (Oom.combine _ _ _ q1902 q1999 q2003) :); have q2007 := (Oom.combine _ _ _ q1844 (Oom.combine _ _ _ q1863 q2004 q2005) q2006 :); have q2010 := (Oom.combine _ _ _ q1799
                                                  (Oom.combine _ _ _ q1821 q2007 q2008) q2009 :); have q2015 := (Oom.combine _ _ _ q1751 (Oom.combine _ _ _ q1773 q1775 q2010) q2014 :); have q2017 := (Oom.combine _ _ _ q1658 q1693
                                                  (Oom.combine _ _ _ q1724 q2015 q2016) :); have q2018 := (Oom.combine _ _ _ q1568 q1569 (Oom.combine _ _ _ q1595 q1632 q2017) :); have q2019 := (Oom.combine _ _ _ q1487 q229
                                                  (Oom.combine _ _ _ q1536 q246 q2018) :); have q2020 := (Oom.combine _ _ _ q1388 q591 (Oom.combine _ _ _ q1445 q619 q2019) :); have q2021 := (Oom.combine _ _ _ q1265 q1266
                                                  (Oom.combine _ _ _ q1327 q565 q2020) :); have q2022 := (Oom.combine _ _ _ q1127 q453 (Oom.combine _ _ _ q1191 q491 q2021) :); have q2023 := (Oom.combine _ _ _ q1057
                                                  (Oom.combine _ _ _ q1066 q229 q1076) q2022 :); have q2024 := (Oom.combine _ _ _ q1029 q2023 (@Oom.Laws.L_leRow q4 _ (@Oom.C.add b _)) :); have q2026 := (Oom.combine _ _ _ q963 q986
                                                  (Oom.combine _ _ _ q1009 q2024 q2025) :); have q2027 := (Oom.combine _ _ _ q943 q2026 (Oom.Laws.L_leRow _ _ (Oom.C.self b)) :); have q2381 := (Oom.combine _ _ _ q2379 q2380
                                                  (Oom.combine _ _ _ q1445 q619 q2019) :); have q2382 := (Oom.combine _ _ _ q2259 q1266 (Oom.combine _ _ _ q2318 q565 q2381) :); have q2383 := (Oom.combine _ _ _ q2142 q453
                                                  (Oom.combine _ _ _ q2197 q491 q2382) :); have q2384 := (Oom.combine _ _ _ q2094 (Oom.combine _ _ _ q1066 q229 q1076) q2383 :); have q2385 := (Oom.combine _ _ _ q145
                                                  (Oom.combine _ _ _ q168 q925 q2027) (Oom.combine _ _ _ q2071 q2023 q2384) :); have q2416 := (Oom.combine _ _ _ q72 (Oom.combine _ _ _ q107 q114 q2385)
                                                  (Oom.combine _ _ _ q2414 q2415 q2385) :); (Oom.combine _ _ _ q33 (Oom.combine _ _ _ q45 q46 q2416) q2417 :)
                                                exact Nat.le_of_not_gt q2419)

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Local
