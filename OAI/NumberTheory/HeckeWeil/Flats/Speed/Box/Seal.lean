-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.StampSpec

/-!
# Stamp normalization

Split each supply edge into truly independent endpoints (even in
the presence of loops). Recover the stamp by summing against equality tests
on prescribed prefixes. As a result we have unconditional
locality of the vertex operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

/-- Logic inside a sign. -/
def check (P : Prop) : SignType := if P then 1 else 0

lemma check_yes {P : Prop} (h : P) : check P = 1 := if_pos h
lemma check_no {P : Prop} (h : ¬P) : check P = 0 := if_neg h

lemma check_ne {P : Prop} : check P ≠ 0 ↔ P := by simp [check]

lemma check_cast (P : Prop) [Decidable P] :
    (check P : ℚ) = if P then 1 else 0 := by by_cases h : P <;> simp [check, h]

lemma check_pair (P Q : Prop) : check P * check Q = check (P ∧ Q) := by
  by_cases h : P <;> simp [check, h]

lemma check_prod {I : Type} [Fintype I] (P : I → Prop) :
    ∏ i, check (P i) = check (∀ i, P i) := by
  by_cases h : ∀ i, P i
  · simp [check, h]
  obtain ⟨i, ni⟩ := not_forall.mp h
  rw [check_no h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (check_no ni)

abbrev Stack (A : Type) (w : ℕ) := A → Bool → Bits w

variable {D A : Type} {w b : ℕ}

def Tied (K : Key A w b) (Y : Stack A w) (a : A) : Prop :=
  ∀ i : Fin w, i.val < (K.width a).val → Y a false i = Y a true i

def double {K : Key A w b} (y : Load K) : Stack A w := fun a _ => pad y a

lemma double_inj (K : Key A w b) : Function.Injective (double (K := K)) := by
  intro y z h
  funext a i
  have eq := congrFun (congrFun (congrFun h a) false) ⟨i.val, by omega⟩
  simpa [double, pad, i.isLt] using eq

variable (M : Market)

def Trim (s : M.S) (K : Key M.A w b) (Y : Stack M.A w) : Prop :=
  ∀ a t, M.edge a t = s → ∀ i : Fin w, (K.width a).val ≤ i.val → Y a t i = false

lemma trim_double {K : Key M.A w b} (y : Load K) (s : M.S) : Trim M s K (double y) := by
  intro a t _ i le
  simp [double, pad, le]

lemma trim_range (K : Key M.A w b) (Y : Stack M.A w)
    (trim : ∀ s, Trim M s K Y) (tie : ∀ a, Tied K Y a) : ∃ y : Load K, double y = Y := by
  refine ⟨fun a i => Y a false ⟨i.val, by omega⟩, ?_⟩
  funext a t i
  unfold double pad
  split
  · cases t
    · rfl
    · exact tie a i ‹_›
  · exact (trim _ a t rfl i (by omega)).symm

def feed (s : M.S) (Y : Stack M.A w) (a : M.A) : Bits w :=
  if M.edge a false = s then Y a false
  else if M.edge a true = s then Y a true else fun _ => false

variable (r : Request M.S D) (F : Form M.S M.A r.width w b)

def demandAt (s : M.S) (x : Pins r.width) : Pins r.width :=
  fun i t => if r.edge i t = s then x i t else fun _ => false

/-- Local sign. Zero-fill outside site and check padding at site.
For a loop, both endpoints are here; use the `false` endpoint to feed
that supply input (at recovery, both agree by ties and padding). -/
def signet (s : M.S) (K : Key M.A w b) (x : Pins r.width) (Y : Stack M.A w) : SignType :=
  check (Trim M s K Y) *
    F.sign s K (demandAt M r s x) (fun a => feed M s Y a)

lemma signet_local (s : M.S) (K : Key M.A w b)
    {x x' : Pins r.width} {Y Y' : Stack M.A w}
    (hx : ∀ i t, r.edge i t = s → x i t = x' i t)
    (hy : ∀ a t, M.edge a t = s → Y a t = Y' a t) :
    signet M r F s K x Y = signet M r F s K x' Y' := by
  have ht : Trim M s K Y = Trim M s K Y' := by
    apply propext
    unfold Trim
    refine forall_congr' fun a => forall_congr' fun t => forall_congr' fun h => ?_
    rw [hy _ _ h]
  have hd : demandAt M r s x = demandAt M r s x' := by
    funext i t
    unfold demandAt
    split
    · exact hx _ _ ‹_›
    · rfl
  have hf : feed M s Y = feed M s Y' := by
    funext a
    unfold feed
    split_ifs <;> first | rfl | exact hy _ _ ‹_›
  unfold signet
  rw [ht, hd, hf]

def signetCost (w k : ℕ) :=
  2 ^ 20 * (k + (1 + Nat.card M.A) * (1 + w) * (1 + Nat.clog 2 w))

set_option maxHeartbeats 4000000 in
lemma signet_gates [Finite D] (s : M.S) {k : ℕ}
    (h : Gates (fun p : _ × _ × _ => F.sign s p.1 p.2.1 p.2.2) k) :
    Gates (fun p : _ × _ × _ => signet M r F s p.1 p.2.1 p.2.2) (signetCost M w k) := by
  unfold signet
  (suffices q0 : (tally fun (i : M.A) => (tally fun (i_1 : Bool) => OfNat.ofNat (nat_lit 0) + ((tally fun (i_2 : Fin w) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat
     (nat_lit 16) * max (span fun (s : Key M.A w b × Pins r.width × Stack M.A w) => (s.1.width i).val) (span fun (s : Key M.A w b × Pins r.width × Stack M.A w) => i_2.val) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin w)) + OfNat.ofNat (nat_lit 1)) + Nat.card Bool) + Nat.card M.A + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat
     (nat_lit 4) * width SignType + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : D) => tally fun (i_1 : Bool) => if r.edge i i_1 = s then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) + tally fun (i : M.A) =>
     if M.edge i false = s then OfNat.ofNat (nat_lit 0) else if M.edge i true = s then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) + k) + OfNat.ofNat (nat_lit 65536) ≤ signetCost M w k from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q4 := @Key.bus_finite _ (@Finite.of_fintype M.A M.finA) w b
      have q11 := fun (q5 : D) => have q7 := (@Finite.of_fintype (Fin (r.width q5)) (Fin.fintype (r.width q5)) :); have q9 := (@Pi.finite _ _ q7 (fun (q8 : Fin (r.width q5)) => Bool.instFinite) :); (@Pi.finite _ _ Bool.instFinite (fun
        (q6 : Bool) => q9) :)
      have q15 := @Pi.finite _ _ (@Finite.of_fintype (Fin w) (Fin.fintype w)) (fun (q14 : Fin w) => Bool.instFinite)
      have q16 := @Pi.finite _ _ Bool.instFinite (fun (q13 : Bool) => q15)
      have q17 := @Pi.finite _ _ (@Finite.of_fintype M.A M.finA) (fun (q12 : M.A) => q16)
      have q18 := @Finite.instProd _ _ (@Pi.finite _ _ qi1 q11) q17
      let q19 := r.width
      have q20 := @Cost.own (Key M.A w b × Pins q19 × Stack M.A w) instBusProd
      have q21 := Cost.map (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q20) (Key.bus_proj_width M.A w b)
      let q23 := Deck.own (Key M.A w b × Pins q19 × Stack M.A w)
      have q26 := Cost.snd (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q20)
      have q27 := @Cost.const (Key M.A w b × Pins q19 × Stack M.A w) Bool instBusBool q23 false
      have q32 := @Gates.allFin _ (@Finite.of_fintype (Fin w) (Fin.fintype w))
      have q37 := fun (q1 : M.A) => have q22 := (Cost.map (Cost.eval q21 q1) (@Gates.fin_val (w + 1)) :); have q35 := (fun (q2 : Bool) => have q30 := (fun (q3 : Fin w) => have q24 := (@Cost.const
        (Key M.A w b × Pins q19 × Stack M.A w) ℕ instBusNat q23 q3.val :); have q25 := (@Cost.leNat _ _ _ _ _ _ (@Finite.instProd _ _ q4 q18) q22 q24 :); have q28 := (Cost.pair (Cost.eval (Cost.eval (Cost.eval q26 q1) q2) q3) q27 :);
        have q29 := (Cost.map q28 (@Gates.eq_pin _ _ instFinitePinBool) :); (Cost.map (Cost.pair q25 q29) Gates.impProp :) :); have q31 := (@Cost.lam _ _ _ (@Finite.of_fintype (Fin w) (Fin.fintype w)) _ _ _ _ q30 :);
        have q33 := (@Cost.const (Key M.A w b × Pins q19 × Stack M.A w) Prop instBusProp q23 (M.edge q1 q2 = s) :); (Cost.map (Cost.pair q33 (Cost.map q31 q32)) Gates.impProp :) :);
        (Cost.map (@Cost.lam _ _ _ Bool.instFinite _ _ _ _ q35) (@Gates.allFin _ Bool.instFinite) :)
      have q38 := @Cost.lam _ _ _ (@Finite.of_fintype M.A M.finA) _ _ _ _ q37
      have q39 := Cost.map q38 (@Gates.allFin _ (@Finite.of_fintype M.A M.finA))
      have q40 := @Cost.const (Key M.A w b × Pins q19 × Stack M.A w) SignType instBusSignType q23 1
      have q41 := @Cost.const (Key M.A w b × Pins q19 × Stack M.A w) SignType instBusSignType q23 0
      have q42 := @Cost.itePin _ _ _ _ _ _ _ (fun s_1 => Trim M s s_1.1 s_1.2.2) (fun s_1 => Classical.propDecidable (Trim M s s_1.1 s_1.2.2)) _ _ instFinitePinSignType q39 q40 q41
      have q49 := fun (q43 : D) => have q46 := (@Cost.const (Key M.A w b × Pins q19 × Stack M.A w) (Bits (r.width q43)) instBusForall q23 (fun x => false) :); have q48 := (fun (q44 : Bool) => have q45 := (Cost.eval
        (@Cost.eval _ _ q23 D _ _ _ (@Cost.fst _ _ _ _ _ _ q23 _ (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q20)) q43) q44 :); (@Cost.static _ _ _ _ _ _ _ _ (r.edge q43 q44 = s) (Classical.propDecidable (r.edge q43 q44 = s)) q45 q46 :) :);
        (@Cost.lam _ _ _ Bool.instFinite _ _ _ _ q48 :)
      have q53 := @Cost.const (Key M.A w b × Pins q19 × Stack M.A w) (Bits w) instBusForall q23 (fun x => false)
      have q56 := fun (q50 : M.A) => have q51 := (Cost.eval (@Cost.eval _ _ q23 _ _ _ _ q26 q50) false :); have q52 := (Cost.eval (@Cost.eval _ _ q23 _ _ _ _ q26 q50) true :); have q54 := (@Cost.static _ _ _ _ _ _ _ _ (M.edge q50 true = s)
        (Classical.propDecidable (M.edge q50 true = s)) q52 q53 :); (@Cost.static _ _ _ _ _ _ _ _ (M.edge q50 false = s) (Classical.propDecidable (M.edge q50 false = s)) q51 q54 :)
      have q57 := @Cost.lam (Key M.A w b × Pins q19 × Stack M.A w) M.A q23 (@Finite.of_fintype M.A M.finA) (fun i => Bits w) _ (fun s_1 i => feed M s s_1.2.2 i) (fun i =>
        if M.edge i false = s then 0 else if M.edge i true = s then 0 else 0) q56
      have q58 := @Cost.pair _ _ _ _ _ _ _ _ (fun s_1 => demandAt M r s s_1.2.1) _ (@Cost.lam _ _ _ qi1 _ _ _ _ q49) q57
      have q59 := Cost.pair (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q20) q58
      have q60 := @Cost.pair _ _ _ _ _ _ _ _ (fun s_1 => check (Trim M s s_1.1 s_1.2.2)) _ q42 (Cost.map q59 h)
      exact Cost.le (Cost.map q60 Gates.mul_sign) q0))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Finite.of_fintype M.A M.finA
   have q3 := @Finite.of_fintype (Fin w) (Fin.fintype w)
   let q4 := w + 1
   let q5 := tally fun (i : M.A) => (tally fun (i_1 : Bool) => OfNat.ofNat (nat_lit 0) + ((tally fun (i_2 : Fin w) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat
                                       (nat_lit 16) * max (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => (s.1.width i).val) (span fun (s : Key M.A w b × ((i : D) → Bool → Fin
                                       (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => i_2.val) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat
                                       (nat_lit 1)) + Nat.card (Fin w)) + OfNat.ofNat (nat_lit 1)) + Nat.card Bool
   let q6 := Nat.card M.A
   let q7 := q5 + q6
   let q8 := q7 + (0 + 0)
   let q9 := q8 + 4 * width SignType
   let q10 := tally fun i => tally fun i_1 => if r.edge i i_1 = s then 0 else 0
   let q11 := tally fun i => if M.edge i false = s then 0 else if M.edge i true = s then 0 else 0
   let q12 := q10 + q11
   let q13 := 0 + q12
   let q14 := q13 + k
   let q15 := q9 + q14
   let q16 := q15 + 65536
   let q18 := Oom.dot (Int.ofNat 1) (Oom.L k) Oom.dotZ
   let q19 := Oom.dot (Int.negSucc 45) Oom.dotU q18
   let q21 := Oom.dot (Int.negSucc 0) (Oom.L k) Oom.dotZ
   let q22 := Oom.dot (Int.ofNat 4) Oom.dotU q21
   let q23 := Oom.dot (Int.negSucc 4) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L k) Oom.dotZ)
   have q26 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 42)
   have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 4) (Int.negSucc 45) (Int.negSucc 0) rfl
   have q30 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 97)
   have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L k) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.negSucc 4) (Int.negSucc 45) (Int.negSucc 0) rfl
   have q36 := fun (q17 : Oom.Miss true q19 → False) (q20 : Oom.Miss true q22 → Oom.Miss true q23 → False) => have q34 := (fun (q25 : Oom.Holds true q19) => have q29 := (Oom.fuse_pos _ _ _ _ _ _ q28 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q25 :); have q33 := (Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q25 :); (q20 q29 q33 :) :); (Oom.pivot _ _ (fun (q24 : Oom.Miss true q19) => q17 q24) q34 :)
   let q38 := Oom.dot (Int.negSucc 39) Oom.dotU q18
   have q43 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 36)
   have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 4) (Int.negSucc 39) (Int.negSucc 0) rfl
   have q47 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 85)
   have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 (Oom.L k) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.negSucc 4) (Int.negSucc 39) (Int.negSucc 0) rfl
   have q53 := fun (q37 : Oom.Miss true q38 → False) (q39 : Oom.Miss true q22 → Oom.Miss true q23 → Oom.Miss true q19 → False) (q40 : Oom.Miss true q19) => have q51 := (fun (q42 : Oom.Holds true q38) =>
     have q46 := (Oom.fuse_pos _ _ _ _ _ _ q45 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q42 :); have q50 := (Oom.fuse_pos _ _ _ _ _ _ q49 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q42 :);
     (q39 q46 q50 q40 :) :); (Oom.pivot _ _ (fun (q41 : Oom.Miss true q38) => q37 q41) q51 :)
   let q55 := Oom.dot (Int.negSucc 24) Oom.dotU q18
   have q60 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 21)
   have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 4) (Int.negSucc 24) (Int.negSucc 0) rfl
   have q64 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 55)
   have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 (Oom.L k) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.negSucc 4) (Int.negSucc 24) (Int.negSucc 0) rfl
   have q70 := fun (q54 : Oom.Miss true q55 → False) (q56 : Oom.Miss true q22 → Oom.Miss true q23 → Oom.Miss true q38 → False) (q57 : Oom.Miss true q38) => have q68 := (fun (q59 : Oom.Holds true q55) =>
     have q63 := (Oom.fuse_pos _ _ _ _ _ _ q62 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q59 :); have q67 := (Oom.fuse_pos _ _ _ _ _ _ q66 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q59 :);
     (q56 q63 q67 q57 :) :); (Oom.pivot _ _ (fun (q58 : Oom.Miss true q55) => q54 q58) q68 :)
   let q72 := Oom.dot (Int.negSucc 23) Oom.dotU q18
   have q77 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
   have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 4) (Int.negSucc 23) (Int.negSucc 0) rfl
   have q81 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 53)
   have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 (Oom.L k) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.negSucc 4) (Int.negSucc 23) (Int.negSucc 0) rfl
   have q87 := fun (q71 : Oom.Miss true q72 → False) (q73 : Oom.Miss true q22 → Oom.Miss true q23 → Oom.Miss true q55 → False) (q74 : Oom.Miss true q55) => have q85 := (fun (q76 : Oom.Holds true q72) =>
     have q80 := (Oom.fuse_pos _ _ _ _ _ _ q79 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q76 :); have q84 := (Oom.fuse_pos _ _ _ _ _ _ q83 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q76 :);
     (q73 q80 q84 q74 :) :); (Oom.pivot _ _ (fun (q75 : Oom.Miss true q72) => q71 q75) q85 :)
   let q89 := Oom.dot (Int.negSucc 21) Oom.dotU q18
   let q91 := Oom.dot (Int.ofNat 3) Oom.dotU q21
   have q95 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 19)
   have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 3) (Int.negSucc 21) (Int.negSucc 0) rfl
   have q99 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 49)
   have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.L k) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.negSucc 4) (Int.negSucc 21) (Int.negSucc 0) rfl
   have q105 := fun (q88 : Oom.Miss true q89 → False) (q90 : Oom.Miss true q91 → Oom.Miss true q23 → Oom.Miss true q72 → False) (q92 : Oom.Miss true q72) => have q103 := (fun (q94 : Oom.Holds true q89) =>
     have q98 := (Oom.fuse_pos _ _ _ _ _ _ q97 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q94 :); have q102 := (Oom.fuse_pos _ _ _ _ _ _ q101 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q94 :);
     (q90 q98 q102 q92 :) :); (Oom.pivot _ _ (fun (q93 : Oom.Miss true q89) => q88 q93) q103 :)
   let q107 := Oom.dot (Int.negSucc 20) Oom.dotU q18
   have q112 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 18)
   have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 3) (Int.negSucc 20) (Int.negSucc 0) rfl
   have q116 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 47)
   have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 (Oom.L k) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.negSucc 4) (Int.negSucc 20) (Int.negSucc 0) rfl
   have q122 := fun (q106 : Oom.Miss true q107 → False) (q108 : Oom.Miss true q91 → Oom.Miss true q23 → Oom.Miss true q89 → False) (q109 : Oom.Miss true q89) => have q120 := (fun (q111 : Oom.Holds true q107) =>
     have q115 := (Oom.fuse_pos _ _ _ _ _ _ q114 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q111 :); have q119 := (Oom.fuse_pos _ _ _ _ _ _ q118 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q111 :);
     (q108 q115 q119 q109 :) :); (Oom.pivot _ _ (fun (q110 : Oom.Miss true q107) => q106 q110) q120 :)
   let q124 := Oom.dot (Int.negSucc 38) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L k) Oom.dotZ)
   let q126 := Oom.dot (Int.negSucc 0) Oom.dotU q21
   have q129 := Oom.fuse_nil (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 3)
   have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.L k) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.negSucc 20) (Int.negSucc 38) (Int.negSucc 0) rfl
   have q135 := Oom.fuse_nil (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 41)
   have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 (Oom.L k) (Int.negSucc 0) (Int.ofNat 2) rfl
   have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.negSucc 0) (Int.negSucc 38) (Int.negSucc 0) rfl
   have q139 := Oom.fuse_nil (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 88)
   have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 (Oom.L k) (Int.negSucc 1) (Int.ofNat 2) rfl
   have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.negSucc 4) (Int.negSucc 38) (Int.negSucc 0) rfl
   have q144 := fun (q123 : Oom.Miss true q124 → Oom.Miss true q107 → False) (q125 : Oom.Miss false q126 → Oom.Miss true q23 → Oom.Miss true q107 → False) (q127 : Oom.Miss true q107) => have q133 := (fun (q128 : Oom.Miss true q124) =>
     have q132 := (Oom.fuse_neg _ _ _ _ _ _ q131 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q128 :); (q123 q128 q132 :) :); have q143 := (fun (q134 : Oom.Holds true q124) =>
     have q138 := (Oom.fuse_pos _ _ _ _ _ _ q137 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q134 :); have q142 := (Oom.fuse_pos _ _ _ _ _ _ q141 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q134 :);
     (q125 q138 q142 q127 :) :); (Oom.pivot _ _ q133 q143 :)
   let q146 := Oom.dot (Int.ofNat 0) Oom.dotU q18
   have q152 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q156 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 5)
   have q157 := Oom.fuse_cancel _ _ _ _ _ _ q156 (Oom.L k) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q162 := fun (q145 : Oom.Miss false q146 → False) (q147 : Oom.Miss false q126 → Oom.Miss true q23 → Oom.Miss true q124 → Oom.Miss true q107 → False) (q148 : Oom.Miss true q124) (q149 : Oom.Miss true q107) => have q160 := (fun
     (q151 : Oom.Holds false q146) => have q155 := (Oom.fuse_pos _ _ _ _ _ _ q154 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q151 :); have q159 := (Oom.fuse_pos _ _ _ _ _ _ q158 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q151 :); (q147 q155 q159 q148 q149 :) :); (Oom.pivot _ _ (fun (q150 : Oom.Miss false q146) => q145 q150) q160 :)
   have q171 := fun (q163 : Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q164 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → False) (q165 : Oom.Miss false q146) => have q167 := (fun (q166 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q163 q165 q166 :); have q170 := (fun
     (q168 : Oom.Holds true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q164 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
     (@Oom.fuse_cancel _ _ _ _ _ _ q152 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ Oom.miss_zero q168) :); (Oom.pivot _ _ q167 q170 :)
   have q181 := fun (q172 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q173 : Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q174 : Oom.Miss false q146) (q175 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) => have q177 := (fun (q176 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q172 q176 :); have q180 := (fun (q178 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q173 q174 q175 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q152 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q178) :); (Oom.pivot _ _ q177 q180 :)
   have q182 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   let q184 := Oom.dot (Int.ofNat 1) (Oom.L w) Oom.dotZ
   let q185 := Oom.dot (Int.negSucc 5) Oom.dotU q184
   let q186 := Oom.dot (Int.ofNat 1) (Oom.L w) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   let q187 := Oom.dot (Int.negSucc 4) Oom.dotU q186
   let q189 := Oom.dot (Int.negSucc 0) (Oom.L w) Oom.dotZ
   let q190 := Oom.dot (Int.negSucc 0) Oom.dotU q189
   let q191 := Oom.dot (Int.negSucc 0) (Oom.L w) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)
   let q192 := Oom.dot (Int.negSucc 9) Oom.dotU q191
   let q193 := Oom.dot (Int.negSucc 0) (Oom.L w) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   let q194 := Oom.dot (Int.negSucc 4) Oom.dotU q193
   have q199 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q200 := Oom.fuse_right _ _ _ _ _ _ q199 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.negSucc 5) (Int.negSucc 4) (Int.negSucc 0) rfl
   have q206 := Oom.fuse_right _ _ _ _ _ _ q152 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q207 := Oom.fuse_cancel _ _ _ _ _ _ q206 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.negSucc 0) (Int.negSucc 4) (Int.negSucc 5) rfl
   have q211 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 15)
   have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q213 := Oom.fuse_cancel _ _ _ _ _ _ q212 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.negSucc 9) (Int.negSucc 4) (Int.negSucc 0) rfl
   have q218 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
   have q219 := Oom.fuse_both _ _ _ _ _ _ q218 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q220 := Oom.fuse_cancel _ _ _ _ _ _ q219 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.negSucc 4) (Int.negSucc 4) (Int.negSucc 4) rfl
   have q225 := fun (q183 : Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q185 → Oom.Miss true q187 → False)
     (q188 : Oom.Miss false q190 → Oom.Miss false q146 → Oom.Miss true q192 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q194 → False) (q195 : Oom.Miss false q146) (q196 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q197 : Oom.Miss true (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q204 := (fun (q198 : Oom.Miss true q187) => have q203 := (Oom.fuse_neg _ _ _ _ _ _ q202 rfl rfl rfl true _ q197 q198 :); (q183 q195 q196 q203 q198 :) :);
     have q209 := (Oom.weaken true true (Int.negSucc 5) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q196 :); have q216 := (Oom.weaken true true (Int.negSucc 1) (Int.negSucc 0) (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ) rfl q197 :); have q217 := (Oom.weaken true true (Int.negSucc 3) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q196 :); have q222 := (Oom.weaken true true (Int.negSucc 4) (Int.ofNat 0) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q196 :); have q224 := (fun (q205 : Oom.Holds true q187) => have q210 := (Oom.fuse_pos _ _ _ _ _ _ q208 rfl rfl rfl false _ q209 q205 :);
     have q215 := (Oom.fuse_pos _ _ _ _ _ _ q214 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q205 :); have q223 := (Oom.fuse_pos _ _ _ _ _ _ q221 rfl rfl rfl true _ q222 q205 :); (q188 q210 q195 q215 q216 q217 q223 :) :);
     (Oom.pivot _ _ q204 q224 :)
   let q227 := Oom.dot (Int.negSucc 3) Oom.dotU q184
   let q228 := Oom.dot (Int.negSucc 3) Oom.dotU q186
   let q230 := Oom.dot (Int.negSucc 9) Oom.dotU q193
   have q237 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 0) rfl
   have q243 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
   have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q247 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.negSucc 9) (Int.negSucc 3) (Int.negSucc 13) rfl
   have q253 := fun (q226 : Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q227 → Oom.Miss true q228 → False) (q229 : Oom.Miss false q146 → Oom.Miss true
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q185 → Oom.Miss true q187 → Oom.Miss false q190 → Oom.Miss true q230 → False) (q231 : Oom.Miss false q146) (q232 : Oom.Miss true (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q233 : Oom.Miss true q185) (q234 : Oom.Miss true q187) => have q236 := (Oom.weaken true true (Int.negSucc 1) (Int.ofNat 0) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ) rfl q232 :); have q241 := (fun (q235 : Oom.Miss true q227) => have q240 := (Oom.fuse_neg _ _ _ _ _ _ q239 rfl rfl rfl true _ q232 q235 :); (q226 q231 q236 q235 q240 :) :); have q250 := (Oom.weaken true true
     (Int.negSucc 13) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q232 :); have q252 := (fun (q242 : Oom.Holds true q227) => have q246 := (Oom.fuse_pos _ _ _ _ _ _ q245 rfl rfl rfl false _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q242 :); have q251 := (Oom.fuse_pos _ _ _ _ _ _ q249 rfl rfl rfl true _ q250 q242 :); (q229 q231 q232 q233 q234 q246 q251 :) :); (Oom.pivot _ _ q241 q252 :)
   let q255 := Oom.dot (Int.negSucc 1) Oom.dotU q184
   let q257 := Oom.dot (Int.negSucc 13) Oom.dotU q193
   have q268 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
   have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.negSucc 0) (Int.negSucc 1) (Int.negSucc 0) rfl
   have q272 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.negSucc 13) (Int.negSucc 1) (Int.negSucc 15) rfl
   have q276 := fun (q254 : Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q255 → Oom.Miss true q228 → False) (q256 : Oom.Miss false q146 → Oom.Miss true
     (Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q227 → Oom.Miss true q228 → Oom.Miss false q190 → Oom.Miss true q257 → False) (q258 : Oom.Miss false q146) (q259 : Oom.Miss true (Oom.dot
     (Int.negSucc 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q260 : Oom.Miss true q227) (q261 : Oom.Miss true q228) => have q263 := (Oom.weaken true true (Int.negSucc 13) (Int.negSucc 1) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ) rfl q259 :); have q265 := (fun (q262 : Oom.Miss true q255) => q254 q258 q263 q262 (@Oom.fuse_neg _ _ _ q228 q255 _ (@Oom.fuse_both _ _ _ q186 q184 _ q238 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q259 q262) :); have q267 := (Oom.weaken true true (Int.negSucc 3) (Int.negSucc 1) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q259 :); have q273 := (Oom.weaken true true (Int.negSucc 15) (Int.negSucc 1)
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q259 :); have q275 := (fun (q266 : Oom.Holds true q255) => have q271 := (Oom.fuse_pos _ _ _ _ _ _ q270 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q266 :);
     have q274 := (Oom.fuse_pos _ _ _ _ _ _ q272 rfl rfl rfl true _ q273 q266 :); (q256 q258 q267 q260 q261 q271 q274 :) :); (Oom.pivot _ _ q265 q275 :)
   let q278 := Oom.L (Nat.clog 2 w)
   let q279 := Oom.dot (Int.ofNat 1) q278 q184
   let q280 := Oom.dot (Int.negSucc 3) Oom.dotU q279
   let q282 := Oom.dot (Int.negSucc 0) q278 q184
   let q283 := Oom.dot (Int.ofNat 0) Oom.dotU q282
   have q292 := Oom.fuse_both _ _ _ _ _ _ q218 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q293 := Oom.fuse_cancel _ _ _ _ _ _ q292 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q294 := Oom.fuse_both _ _ _ _ _ _ q293 Oom.dotU (Int.ofNat 0) (Int.negSucc 3) (Int.negSucc 1) rfl
   have q297 := fun (q277 : Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q185 → Oom.Miss true q228 → Oom.Miss true q280 → False)
     (q281 : Oom.Miss false q283 → False) (q284 : Oom.Miss false q146) (q285 : Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q286 : Oom.Miss true q255) (q287 : Oom.Miss true q228) =>
     have q289 := (Oom.weaken true true (Int.negSucc 5) (Int.negSucc 1) q184 rfl q286 :); have q290 := (fun (q288 : Oom.Miss true q280) => q277 q284 q285 q289 q287 q288 :); have q296 := (fun (q291 : Oom.Holds true q280) =>
     have q295 := (Oom.fuse_pos _ _ _ _ _ _ q294 rfl rfl rfl false _ q286 q291 :); (q281 q295 :) :); (Oom.pivot _ _ q290 q296 :)
   let q299 := Oom.L q6
   let q300 := Oom.dot (Int.negSucc 0) q299 Oom.dotZ
   let q301 := Oom.dot (Int.negSucc 0) Oom.dotU q300
   let q303 := Oom.dot (Int.ofNat 1) q299 Oom.dotZ
   let q304 := Oom.dot (Int.negSucc 13) Oom.dotU q303
   let q305 := Oom.dot (Int.ofNat 1) q299 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   let q306 := Oom.dot (Int.negSucc 13) Oom.dotU q305
   let q307 := Oom.dot (Int.ofNat 1) q299 q184
   let q308 := Oom.dot (Int.negSucc 5) Oom.dotU q307
   let q309 := Oom.dot (Int.ofNat 1) q299 q186
   let q310 := Oom.dot (Int.ofNat 1) q299 q279
   have q319 := Oom.fuse_cancel _ _ _ _ _ _ q211 q299 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.negSucc 13) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q322 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q299 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.negSucc 5) (Int.negSucc 0) (Int.negSucc 6) rfl
   have q327 := Oom.fuse_left _ _ _ _ _ _ q247 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q328 := Oom.fuse_cancel _ _ _ _ _ _ q327 q299 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q329 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.negSucc 3) (Int.negSucc 0) (Int.negSucc 4) rfl
   have q332 := Oom.fuse_left _ _ _ _ _ _ q322 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q299 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q334 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.negSucc 3) (Int.negSucc 0) (Int.negSucc 4) rfl
   have q337 := Oom.fuse_cancel _ _ _ _ _ _ q247 q299 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.negSucc 13) (Int.negSucc 0) (Int.negSucc 14) rfl
   have q342 := fun (q298 : Oom.Miss false q301 → Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q185 → Oom.Miss true q228 → Oom.Miss true q280 → False)
     (q302 : Oom.Miss false q146 → Oom.Miss true q304 → Oom.Miss true q306 → Oom.Miss true q308 → Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU q309) → Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU q310) → False)
     (q311 : Oom.Miss false q146) (q312 : Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q313 : Oom.Miss true q185) (q314 : Oom.Miss true q228) (q315 : Oom.Miss true q280) => have q317 := (fun
     (q316 : Oom.Miss false q301) => q298 q316 q311 q312 q313 q314 q315 :); have q325 := (Oom.weaken true true (Int.negSucc 6) (Int.negSucc 5) q184 rfl q313 :); have q330 := (Oom.weaken true true (Int.negSucc 4)
     (Int.negSucc 3) q186 rfl q314 :); have q335 := (Oom.weaken true true (Int.negSucc 4) (Int.negSucc 3) q279 rfl q315 :); have q339 := (Oom.weaken true true (Int.negSucc 14) (Int.negSucc 13) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ) rfl q312 :); have q341 := (fun (q318 : Oom.Holds false q301) => have q321 := (Oom.fuse_pos _ _ _ _ _ _ q320 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318 :);
     have q326 := (Oom.fuse_pos _ _ _ _ _ _ q324 rfl rfl rfl true _ q325 q318 :); have q331 := (Oom.fuse_pos _ _ _ _ _ _ q329 rfl rfl rfl true _ q330 q318 :); have q336 := (Oom.fuse_pos _ _ _ _ _ _ q334 rfl rfl rfl true _ q335 q318 :);
     have q340 := (Oom.fuse_pos _ _ _ _ _ _ q338 rfl rfl rfl true _ q339 q318 :); (q302 q311 q321 q340 q326 q331 q336 :) :); (Oom.pivot _ _ q317 q341 :)
   let q345 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q300)
   let q346 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q184
   let q347 := Oom.dot (Int.ofNat 14) Oom.dotU q346
   let q348 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q186
   let q349 := Oom.dot (Int.ofNat 16) Oom.dotU q348
   let q350 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q279
   have q360 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 14)
   have q361 := Oom.fuse_cancel _ _ _ _ _ _ q360 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.ofNat 6) (Int.negSucc 19) (Int.negSucc 0) rfl
   have q365 := Oom.fuse_left _ _ _ _ _ _ q152 q299 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q371 := fun (q343 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q344 : (Oom.Miss false q301 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q146 → Oom.Miss true q345 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true q347 → Oom.Miss true q349 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q350) → False :)) (q351 : Oom.Miss false q301) (q352 : Oom.Miss false q146) (q353 : Oom.Miss true (Oom.dot
     (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q354 : Oom.Miss true q185) (q355 : Oom.Miss true q228) (q356 : Oom.Miss true q280) => have q358 := (fun (q357 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q343 q357 :); have q364 := (Oom.weaken true false (Int.negSucc 2) (Int.negSucc 0) q300 rfl q351 :); have q370 := (fun (q359 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => have q363 := (Oom.fuse_pos _ _ _ _ _ _ q362 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q359 :);
     have q368 := (Oom.fuse_pos _ _ _ _ _ _ q367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q364 q359 :); (q344 q351 q363 q352 q368 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
     (@Oom.fuse_cancel _ _ _ _ _ _ q247 _ _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q353 q359) (@Oom.fuse_pos _ _ _ q347 _ q185 (@Oom.fuse_both _ _ _ q346 _ q184
     (@Oom.fuse_cancel _ _ _ q184 _ q184 q322 _ _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q354 q359) (@Oom.fuse_pos _ _ _ q349 _ q228 (@Oom.fuse_both _ _ _ q348 _ q186
     (@Oom.fuse_cancel _ _ _ q186 _ q186 q327 _ _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q355 q359) (@Oom.fuse_pos _ _ _ _ _ q280 (@Oom.fuse_both _ _ _ q350 _ q279
     (@Oom.fuse_cancel _ _ _ q279 _ q279 q332 _ _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q356 q359) :) :); (Oom.pivot _ _ q358 q370 :)
   have q372 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.V 20) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) rfl
   have q374 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 20) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 20)))
   have q375 := Oom.fuse_pos _ _ _ _ _ _ q373 rfl rfl rfl true _ Oom.miss_zero q374
   have q376 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.V 20) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q377 := Oom.fuse_cancel _ _ _ _ _ _ q376 (Oom.L (2 ^ 20) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) rfl
   have q379 := Oom.fuse_neg _ _ _ _ _ _ q378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q375
   have q380 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) (Oom.dot (Int.negSucc 0) (Oom.V 20) Oom.dotZ))) :) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ 20 :))) q379
   let q382 := Oom.L (1 + q6)
   let q383 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q382 q300)
   let q385 := Oom.dot (Int.negSucc 0) q382 Oom.dotZ
   let q386 := Oom.dot (Int.negSucc 0) Oom.dotU q385
   let q387 := Oom.dot (Int.negSucc 0) q382 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)
   let q388 := Oom.dot (Int.ofNat 17) Oom.dotU q387
   let q389 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q303
   let q390 := Oom.dot (Int.negSucc 0) q382 q389
   let q391 := Oom.dot (Int.ofNat 6) Oom.dotU q390
   let q392 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q305
   let q393 := Oom.dot (Int.negSucc 0) q382 q392
   let q394 := Oom.dot (Int.ofNat 6) Oom.dotU q393
   let q395 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q307
   let q396 := Oom.dot (Int.negSucc 0) q382 q395
   let q397 := Oom.dot (Int.ofNat 14) Oom.dotU q396
   let q398 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q309
   let q399 := Oom.dot (Int.negSucc 0) q382 q398
   let q400 := Oom.dot (Int.ofNat 16) Oom.dotU q399
   let q401 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q310
   let q402 := Oom.dot (Int.negSucc 0) q382 q401
   have q413 := Oom.fuse_right _ _ _ _ _ _ q152 q299 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q414 := Oom.fuse_cancel _ _ _ _ _ _ q413 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q415 := Oom.fuse_both _ _ _ _ _ _ q414 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q417 := Oom.fuse_left _ _ _ _ _ _ q413 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q418 := Oom.fuse_cancel _ _ _ _ _ _ q417 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q419 := Oom.fuse_both _ _ _ _ _ _ q418 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q421 := Oom.fuse_cancel _ _ _ _ _ _ q152 q299 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q422 := Oom.fuse_left _ _ _ _ _ _ q421 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q426 := Oom.fuse_left _ _ _ _ _ _ q337 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q427 := Oom.fuse_cancel _ _ _ _ _ _ q426 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q428 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q430 := Oom.fuse_left _ _ _ _ _ _ q323 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q431 := Oom.fuse_cancel _ _ _ _ _ _ q430 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q434 := Oom.fuse_left _ _ _ _ _ _ q328 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q435 := Oom.fuse_cancel _ _ _ _ _ _ q434 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q438 := Oom.fuse_left _ _ _ _ _ _ q333 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q439 := Oom.fuse_cancel _ _ _ _ _ _ q438 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q446 := fun (q381 : Oom.Miss false q383 → False) (q384 : (Oom.Miss false q386 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q146 → Oom.Miss true q388 → Oom.Miss true q391 → Oom.Miss true q394 → Oom.Miss true q397 → Oom.Miss true q400 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q402) → False :))
     (q403 : Oom.Miss false q301) (q404 : (Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q405 : Oom.Miss false q146) (q406 : Oom.Miss true q345) (q407 : (Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) :)) (q408 : Oom.Miss true q347) (q409 : Oom.Miss true q349) (q410 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q350)) =>
     have q442 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 6) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ :) rfl q404 :); have q444 := (fun (q412 : Oom.Holds false q383) => have q416 := (Oom.fuse_pos _ _ _ _ _ _ q415
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q403 q412 :); have q420 := (Oom.fuse_pos _ _ _ _ _ _ q419 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q406 q412 :);
     have q425 := (Oom.fuse_pos _ _ _ _ _ _ q424 rfl rfl rfl true _ q404 q412 :); have q429 := (Oom.fuse_pos _ _ _ _ _ _ q428 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q407 q412 :);
     have q433 := (Oom.fuse_pos _ _ _ _ _ _ q432 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q408 q412 :); have q437 := (Oom.fuse_pos _ _ _ _ _ _ q436 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q409 q412 :); have q441 := (Oom.fuse_pos _ _ _ _ _ _ q440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q410 q412 :); (q384 q416 q442 q405 q420 q425 q429 q433 q437 q441 :) :);
     (Oom.pivot _ _ (fun (q411 : Oom.Miss false q383) => q381 q411) q444 :)
   have q447 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + q6)))
   let q449 := Oom.L (1 + w)
   let q450 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q449 Oom.dotZ)
   let q452 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q449 Oom.dotZ)
   let q453 := Oom.dot (Int.negSucc 0) q449 q385
   let q454 := Oom.dot (Int.negSucc 0) Oom.dotU q453
   let q455 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q449 q387)
   let q456 := Oom.dot (Int.negSucc 0) q449 q390
   let q457 := Oom.dot (Int.ofNat 6) Oom.dotU q456
   let q458 := Oom.dot (Int.negSucc 0) q449 q393
   let q459 := Oom.dot (Int.ofNat 6) Oom.dotU q458
   let q460 := Oom.dot (Int.negSucc 0) q449 q396
   let q461 := Oom.dot (Int.ofNat 14) Oom.dotU q460
   let q462 := Oom.dot (Int.negSucc 0) q449 q399
   let q463 := Oom.dot (Int.ofNat 16) Oom.dotU q462
   let q464 := Oom.dot (Int.negSucc 0) q449 q402
   have q476 := Oom.fuse_cancel _ _ _ _ _ _ q152 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q479 := Oom.fuse_left _ _ _ _ _ _ q152 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q480 := Oom.fuse_cancel _ _ _ _ _ _ q479 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q481 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q483 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q484 := Oom.fuse_left _ _ _ _ _ _ q483 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q485 := Oom.fuse_cancel _ _ _ _ _ _ q484 q449 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q488 := Oom.fuse_left _ _ _ _ _ _ q152 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q489 := Oom.fuse_left _ _ _ _ _ _ q488 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q490 := Oom.fuse_left _ _ _ _ _ _ q489 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q491 := Oom.fuse_cancel _ _ _ _ _ _ q490 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q492 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q494 := Oom.fuse_left _ _ _ _ _ _ q247 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q495 := Oom.fuse_left _ _ _ _ _ _ q494 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q496 := Oom.fuse_left _ _ _ _ _ _ q495 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q500 := Oom.fuse_left _ _ _ _ _ _ q322 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q501 := Oom.fuse_left _ _ _ _ _ _ q500 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q502 := Oom.fuse_left _ _ _ _ _ _ q501 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q503 := Oom.fuse_cancel _ _ _ _ _ _ q502 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q504 := Oom.fuse_both _ _ _ _ _ _ q503 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q506 := Oom.fuse_left _ _ _ _ _ _ q327 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q507 := Oom.fuse_left _ _ _ _ _ _ q506 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q508 := Oom.fuse_left _ _ _ _ _ _ q507 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q509 := Oom.fuse_cancel _ _ _ _ _ _ q508 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q510 := Oom.fuse_both _ _ _ _ _ _ q509 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q512 := Oom.fuse_left _ _ _ _ _ _ q332 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q513 := Oom.fuse_left _ _ _ _ _ _ q512 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q514 := Oom.fuse_left _ _ _ _ _ _ q513 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q515 := Oom.fuse_cancel _ _ _ _ _ _ q514 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q516 := Oom.fuse_both _ _ _ _ _ _ q515 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q521 := fun (q448 : Oom.Miss false q450 → False) (q451 : (Oom.Miss false q386 → Oom.Miss false q452 → Oom.Miss false q454 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q146 → Oom.Miss true q455 → Oom.Miss true q457 → Oom.Miss true q459 → Oom.Miss true q461 → Oom.Miss true q463 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q464) → False :))
     (q465 : Oom.Miss false q386) (q466 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q467 : Oom.Miss false q146) (q468 : Oom.Miss true q388) (q469 : Oom.Miss true q391)
     (q470 : Oom.Miss true q394) (q471 : Oom.Miss true q397) (q472 : Oom.Miss true q400) (q473 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q402)) => have q519 := (fun (q475 : Oom.Holds false q450) =>
     have q478 := (Oom.fuse_pos _ _ _ _ _ _ q477 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q475 :); have q482 := (Oom.fuse_pos _ _ _ _ _ _ q481 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q465 q475 :); have q487 := (Oom.fuse_pos _ _ _ _ _ _ q486 rfl rfl rfl true _ q468 q475 :); have q493 := (Oom.fuse_pos _ _ _ _ _ _ q492 rfl rfl rfl true _ q469 q475 :);
     have q499 := (Oom.fuse_pos _ _ _ _ _ _ q498 rfl rfl rfl true _ q470 q475 :); have q505 := (Oom.fuse_pos _ _ _ _ _ _ q504 rfl rfl rfl true _ q471 q475 :); have q511 := (Oom.fuse_pos _ _ _ _ _ _ q510 rfl rfl rfl true _ q472 q475 :);
     have q517 := (Oom.fuse_pos _ _ _ _ _ _ q516 rfl rfl rfl true _ q473 q475 :); (q451 q465 q478 q482 q466 q467 q487 q493 q499 q505 q511 q517 :) :); (Oom.pivot _ _ (fun (q474 : Oom.Miss false q450) => q448 q474) q519 :)
   have q522 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + w)))
   have q523 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q524 := Oom.fuse_cancel _ _ _ _ _ _ q523 q449 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q525 := Oom.fuse_both _ _ _ _ _ _ q524 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q526 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q528 := Oom.fuse_pos _ _ _ _ _ _ q527 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q182)
   have q529 := Oom.fuse_neg _ _ _ _ _ _ q525 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q528
   have q530 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q449 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q522 q529
   let q532 := (1 + q6) * (1 + w)
   let q533 := Oom.L q532
   let q534 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q533 q453)
   let q536 := Oom.dot (Int.negSucc 0) q533 Oom.dotZ
   let q537 := Oom.dot (Int.negSucc 0) Oom.dotU q536
   let q538 := Oom.dot (Int.negSucc 0) q533 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)
   let q539 := Oom.dot (Int.ofNat 17) Oom.dotU q538
   let q540 := Oom.dot (Int.negSucc 0) q533 q389
   let q541 := Oom.dot (Int.ofNat 6) Oom.dotU q540
   let q542 := Oom.dot (Int.negSucc 0) q533 q392
   let q543 := Oom.dot (Int.ofNat 6) Oom.dotU q542
   let q544 := Oom.dot (Int.negSucc 0) q533 q395
   let q545 := Oom.dot (Int.ofNat 14) Oom.dotU q544
   let q546 := Oom.dot (Int.negSucc 0) q533 q398
   let q547 := Oom.dot (Int.ofNat 16) Oom.dotU q546
   let q548 := Oom.dot (Int.negSucc 0) q533 q401
   have q563 := Oom.fuse_right _ _ _ _ _ _ q152 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q564 := Oom.fuse_right _ _ _ _ _ _ q563 q449 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q565 := Oom.fuse_cancel _ _ _ _ _ _ q564 q533 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q566 := Oom.fuse_both _ _ _ _ _ _ q565 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q568 := Oom.fuse_right _ _ _ _ _ _ q483 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q569 := Oom.fuse_right _ _ _ _ _ _ q568 q449 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q570 := Oom.fuse_cancel _ _ _ _ _ _ q569 q533 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q571 := Oom.fuse_both _ _ _ _ _ _ q570 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q573 := Oom.fuse_right _ _ _ _ _ _ q489 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q574 := Oom.fuse_right _ _ _ _ _ _ q573 q449 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q575 := Oom.fuse_cancel _ _ _ _ _ _ q574 q533 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q576 := Oom.fuse_both _ _ _ _ _ _ q575 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q578 := Oom.fuse_right _ _ _ _ _ _ q495 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q579 := Oom.fuse_right _ _ _ _ _ _ q578 q449 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q580 := Oom.fuse_cancel _ _ _ _ _ _ q579 q533 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q581 := Oom.fuse_both _ _ _ _ _ _ q580 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q583 := Oom.fuse_right _ _ _ _ _ _ q501 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q584 := Oom.fuse_right _ _ _ _ _ _ q583 q449 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q585 := Oom.fuse_cancel _ _ _ _ _ _ q584 q533 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q586 := Oom.fuse_both _ _ _ _ _ _ q585 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q588 := Oom.fuse_right _ _ _ _ _ _ q507 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q589 := Oom.fuse_right _ _ _ _ _ _ q588 q449 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 q533 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q593 := Oom.fuse_right _ _ _ _ _ _ q513 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q594 := Oom.fuse_right _ _ _ _ _ _ q593 q449 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q595 := Oom.fuse_cancel _ _ _ _ _ _ q594 q533 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q596 := Oom.fuse_both _ _ _ _ _ _ q595 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q600 := fun (q531 : Oom.Miss false q534 → Oom.Miss false q386 → Oom.Miss false q452 → False) (q535 : (Oom.Miss false q537 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q146 → Oom.Miss true q539 → Oom.Miss true q541 → Oom.Miss true q543 → Oom.Miss true q545 → Oom.Miss true q547 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q548) → False :))
     (q549 : Oom.Miss false q386) (q550 : Oom.Miss false q452) (q551 : Oom.Miss false q454) (q552 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q553 : Oom.Miss false q146)
     (q554 : Oom.Miss true q455) (q555 : Oom.Miss true q457) (q556 : Oom.Miss true q459) (q557 : Oom.Miss true q461) (q558 : Oom.Miss true q463) (q559 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q464)) => have q561 := (fun
     (q560 : Oom.Miss false q534) => q531 q560 q549 q550 :); have q599 := (fun (q562 : Oom.Holds false q534) => have q567 := (Oom.fuse_pos _ _ _ _ _ _ q566 rfl rfl rfl false _ q551 q562 :);
     have q572 := (Oom.fuse_pos _ _ _ _ _ _ q571 rfl rfl rfl true _ q554 q562 :); have q577 := (Oom.fuse_pos _ _ _ _ _ _ q576 rfl rfl rfl true _ q555 q562 :); have q582 := (Oom.fuse_pos _ _ _ _ _ _ q581 rfl rfl rfl true _ q556 q562 :);
     have q587 := (Oom.fuse_pos _ _ _ _ _ _ q586 rfl rfl rfl true _ q557 q562 :); have q592 := (Oom.fuse_pos _ _ _ _ _ _ q591 rfl rfl rfl true _ q558 q562 :); have q597 := (Oom.fuse_pos _ _ _ _ _ _ q596 rfl rfl rfl true _ q559 q562 :);
     (q535 q567 q552 q553 q572 q577 q582 q587 q592 q597 :) :); (Oom.pivot _ _ q561 q599 :)
   have q605 := fun (q601 : Oom.Miss false q534) (q602 : Oom.Miss false q386) (q603 : Oom.Miss false q452) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q533 _ q453 _
     (@Oom.Order.step _ _ q382 q449 _ q385 rfl) rfl) q601) q602 q603
   let q607 := Oom.L (1 + Nat.clog 2 w)
   let q608 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q607 Oom.dotZ)
   let q610 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q607 Oom.dotZ)
   let q611 := Oom.dot (Int.negSucc 0) q607 q536
   let q612 := Oom.dot (Int.negSucc 0) Oom.dotU q611
   let q613 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q607 q538)
   let q614 := Oom.dot (Int.negSucc 0) q607 q540
   let q615 := Oom.dot (Int.ofNat 6) Oom.dotU q614
   let q616 := Oom.dot (Int.negSucc 0) q607 q542
   let q617 := Oom.dot (Int.ofNat 6) Oom.dotU q616
   let q618 := Oom.dot (Int.negSucc 0) q607 q544
   let q619 := Oom.dot (Int.ofNat 14) Oom.dotU q618
   let q620 := Oom.dot (Int.negSucc 0) q607 q546
   let q621 := Oom.dot (Int.ofNat 16) Oom.dotU q620
   let q622 := Oom.dot (Int.negSucc 0) q607 q548
   have q634 := Oom.fuse_cancel _ _ _ _ _ _ q152 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q635 := Oom.fuse_both _ _ _ _ _ _ q634 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q637 := Oom.fuse_left _ _ _ _ _ _ q152 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q638 := Oom.fuse_cancel _ _ _ _ _ _ q637 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q639 := Oom.fuse_both _ _ _ _ _ _ q638 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q641 := Oom.fuse_left _ _ _ _ _ _ q483 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q642 := Oom.fuse_cancel _ _ _ _ _ _ q641 q607 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q643 := Oom.fuse_both _ _ _ _ _ _ q642 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q645 := Oom.fuse_left _ _ _ _ _ _ q489 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q646 := Oom.fuse_cancel _ _ _ _ _ _ q645 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q647 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q649 := Oom.fuse_left _ _ _ _ _ _ q495 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q650 := Oom.fuse_cancel _ _ _ _ _ _ q649 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q651 := Oom.fuse_both _ _ _ _ _ _ q650 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q653 := Oom.fuse_left _ _ _ _ _ _ q501 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q654 := Oom.fuse_cancel _ _ _ _ _ _ q653 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q657 := Oom.fuse_left _ _ _ _ _ _ q507 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q658 := Oom.fuse_cancel _ _ _ _ _ _ q657 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q661 := Oom.fuse_left _ _ _ _ _ _ q513 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q662 := Oom.fuse_cancel _ _ _ _ _ _ q661 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q663 := Oom.fuse_both _ _ _ _ _ _ q662 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q668 := fun (q606 : Oom.Miss false q608 → False) (q609 : (Oom.Miss false q537 → Oom.Miss false q610 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q612 → Oom.Miss false q146 → Oom.Miss true q613 → Oom.Miss true q615 → Oom.Miss true q617 → Oom.Miss true q619 → Oom.Miss true q621 → Oom.Miss true (Oom.dot
     (Int.ofNat 16) Oom.dotU q622) → False :)) (q623 : Oom.Miss false q537) (q624 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q625 : Oom.Miss false q146)
     (q626 : Oom.Miss true q539) (q627 : Oom.Miss true q541) (q628 : Oom.Miss true q543) (q629 : Oom.Miss true q545) (q630 : Oom.Miss true q547) (q631 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q548)) => have q666 := (fun
     (q633 : Oom.Holds false q608) => have q636 := (Oom.fuse_pos _ _ _ _ _ _ q635 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q633 :);
     have q640 := (Oom.fuse_pos _ _ _ _ _ _ q639 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q623 q633 :); have q644 := (Oom.fuse_pos _ _ _ _ _ _ q643 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q626 q633 :); have q648 := (Oom.fuse_pos _ _ _ _ _ _ q647 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q627 q633 :); have q652 := (Oom.fuse_pos _ _ _ _ _ _ q651 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q628 q633 :); have q656 := (Oom.fuse_pos _ _ _ _ _ _ q655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q629 q633 :); have q660 := (Oom.fuse_pos _ _ _ _ _ _ q659
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q630 q633 :); have q664 := (Oom.fuse_pos _ _ _ _ _ _ q663 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q631 q633 :);
     (q609 q623 q636 q624 q640 q625 q644 q648 q652 q656 q660 q664 :) :); (Oom.pivot _ _ (fun (q632 : Oom.Miss false q608) => q606 q632) q666 :)
   have q669 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + Nat.clog 2 w))
   have q670 := Oom.fuse_cancel _ _ _ _ _ _ q523 q607 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q671 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q672 := Oom.fuse_neg _ _ _ _ _ _ q671 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q528
   have q673 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q607 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ (And.left q669) q672
   let q675 := q532 * (1 + Nat.clog 2 w)
   let q676 := Oom.L q675
   let q677 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q676 q611)
   let q679 := Oom.dot (Int.negSucc 0) q676 Oom.dotZ
   let q680 := Oom.dot (Int.negSucc 0) Oom.dotU q679
   let q681 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q676 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ))
   let q682 := Oom.dot (Int.negSucc 0) q676 q389
   let q683 := Oom.dot (Int.ofNat 6) Oom.dotU q682
   let q684 := Oom.dot (Int.negSucc 0) q676 q392
   let q685 := Oom.dot (Int.ofNat 6) Oom.dotU q684
   let q686 := Oom.dot (Int.negSucc 0) q676 q395
   let q687 := Oom.dot (Int.ofNat 14) Oom.dotU q686
   let q688 := Oom.dot (Int.negSucc 0) q676 q398
   let q689 := Oom.dot (Int.ofNat 16) Oom.dotU q688
   let q690 := Oom.dot (Int.negSucc 0) q676 q401
   have q705 := Oom.fuse_right _ _ _ _ _ _ q152 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q706 := Oom.fuse_right _ _ _ _ _ _ q705 q607 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q707 := Oom.fuse_cancel _ _ _ _ _ _ q706 q676 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q708 := Oom.fuse_both _ _ _ _ _ _ q707 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q710 := Oom.fuse_right _ _ _ _ _ _ q483 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q711 := Oom.fuse_right _ _ _ _ _ _ q710 q607 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q712 := Oom.fuse_cancel _ _ _ _ _ _ q711 q676 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q713 := Oom.fuse_both _ _ _ _ _ _ q712 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q715 := Oom.fuse_right _ _ _ _ _ _ q489 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q716 := Oom.fuse_right _ _ _ _ _ _ q715 q607 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q717 := Oom.fuse_cancel _ _ _ _ _ _ q716 q676 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q718 := Oom.fuse_both _ _ _ _ _ _ q717 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q720 := Oom.fuse_right _ _ _ _ _ _ q495 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q721 := Oom.fuse_right _ _ _ _ _ _ q720 q607 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q722 := Oom.fuse_cancel _ _ _ _ _ _ q721 q676 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q723 := Oom.fuse_both _ _ _ _ _ _ q722 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q725 := Oom.fuse_right _ _ _ _ _ _ q501 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q726 := Oom.fuse_right _ _ _ _ _ _ q725 q607 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q727 := Oom.fuse_cancel _ _ _ _ _ _ q726 q676 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q728 := Oom.fuse_both _ _ _ _ _ _ q727 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q730 := Oom.fuse_right _ _ _ _ _ _ q507 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q731 := Oom.fuse_right _ _ _ _ _ _ q730 q607 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q732 := Oom.fuse_cancel _ _ _ _ _ _ q731 q676 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q733 := Oom.fuse_both _ _ _ _ _ _ q732 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q735 := Oom.fuse_right _ _ _ _ _ _ q513 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q736 := Oom.fuse_right _ _ _ _ _ _ q735 q607 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q737 := Oom.fuse_cancel _ _ _ _ _ _ q736 q676 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q738 := Oom.fuse_both _ _ _ _ _ _ q737 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q742 := fun (q674 : Oom.Miss false q677 → Oom.Miss false q537 → Oom.Miss false q610 → False) (q678 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q680 → Oom.Miss false q146 → Oom.Miss true q681 → Oom.Miss true q683 → Oom.Miss true q685 → Oom.Miss true q687 → Oom.Miss true q689 → Oom.Miss true (Oom.dot
     (Int.ofNat 16) Oom.dotU q690) → False :)) (q691 : Oom.Miss false q537) (q692 : Oom.Miss false q610) (q693 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :))
     (q694 : Oom.Miss false q612) (q695 : Oom.Miss false q146) (q696 : Oom.Miss true q613) (q697 : Oom.Miss true q615) (q698 : Oom.Miss true q617) (q699 : Oom.Miss true q619) (q700 : Oom.Miss true q621) (q701 : Oom.Miss true (Oom.dot
     (Int.ofNat 16) Oom.dotU q622)) => have q703 := (fun (q702 : Oom.Miss false q677) => q674 q702 q691 q692 :); have q741 := (fun (q704 : Oom.Holds false q677) =>
     have q709 := (Oom.fuse_pos _ _ _ _ _ _ q708 rfl rfl rfl false _ q694 q704 :); have q714 := (Oom.fuse_pos _ _ _ _ _ _ q713 rfl rfl rfl true _ q696 q704 :); have q719 := (Oom.fuse_pos _ _ _ _ _ _ q718 rfl rfl rfl true _ q697 q704 :);
     have q724 := (Oom.fuse_pos _ _ _ _ _ _ q723 rfl rfl rfl true _ q698 q704 :); have q729 := (Oom.fuse_pos _ _ _ _ _ _ q728 rfl rfl rfl true _ q699 q704 :); have q734 := (Oom.fuse_pos _ _ _ _ _ _ q733 rfl rfl rfl true _ q700 q704 :);
     have q739 := (Oom.fuse_pos _ _ _ _ _ _ q738 rfl rfl rfl true _ q701 q704 :); (q678 q693 q709 q695 q714 q719 q724 q729 q734 q739 :) :); (Oom.pivot _ _ q703 q741 :)
   have q747 := fun (q743 : Oom.Miss false q677) (q744 : Oom.Miss false q537) (q745 : Oom.Miss false q610) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q676 _ q611 _
     (@Oom.Order.step _ _ q533 q607 _ q536 rfl) rfl) q743) q744 q745
   let q749 := k + q675
   let q750 := Oom.L q749
   let q751 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q750 q679)
   let q753 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q750 Oom.dotZ)
   let q754 := Oom.dot (Int.negSucc 0) q750 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)
   let q755 := Oom.dot (Int.ofNat 17) Oom.dotU q754
   let q756 := Oom.dot (Int.negSucc 0) q750 q389
   let q757 := Oom.dot (Int.ofNat 6) Oom.dotU q756
   let q758 := Oom.dot (Int.negSucc 0) q750 q392
   let q759 := Oom.dot (Int.ofNat 6) Oom.dotU q758
   let q760 := Oom.dot (Int.negSucc 0) q750 q395
   let q761 := Oom.dot (Int.ofNat 14) Oom.dotU q760
   let q762 := Oom.dot (Int.negSucc 0) q750 q398
   let q763 := Oom.dot (Int.ofNat 16) Oom.dotU q762
   let q764 := Oom.dot (Int.negSucc 0) q750 q401
   have q776 := Oom.fuse_right _ _ _ _ _ _ q152 q676 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q777 := Oom.fuse_cancel _ _ _ _ _ _ q776 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q778 := Oom.fuse_both _ _ _ _ _ _ q777 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q780 := Oom.fuse_right _ _ _ _ _ _ q483 q676 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q781 := Oom.fuse_cancel _ _ _ _ _ _ q780 q750 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q782 := Oom.fuse_both _ _ _ _ _ _ q781 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q784 := Oom.fuse_right _ _ _ _ _ _ q489 q676 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q785 := Oom.fuse_cancel _ _ _ _ _ _ q784 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q786 := Oom.fuse_both _ _ _ _ _ _ q785 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q788 := Oom.fuse_right _ _ _ _ _ _ q495 q676 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q789 := Oom.fuse_cancel _ _ _ _ _ _ q788 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q790 := Oom.fuse_both _ _ _ _ _ _ q789 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q792 := Oom.fuse_right _ _ _ _ _ _ q501 q676 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q793 := Oom.fuse_cancel _ _ _ _ _ _ q792 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q794 := Oom.fuse_both _ _ _ _ _ _ q793 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q796 := Oom.fuse_right _ _ _ _ _ _ q507 q676 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q797 := Oom.fuse_cancel _ _ _ _ _ _ q796 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q798 := Oom.fuse_both _ _ _ _ _ _ q797 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q800 := Oom.fuse_right _ _ _ _ _ _ q513 q676 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q801 := Oom.fuse_cancel _ _ _ _ _ _ q800 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q802 := Oom.fuse_both _ _ _ _ _ _ q801 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q807 := fun (q748 : Oom.Miss false q751 → False) (q752 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q753 → Oom.Miss false q146 → Oom.Miss true q755 → Oom.Miss true q757 → Oom.Miss true q759 → Oom.Miss true q761 → Oom.Miss true q763 → Oom.Miss true (Oom.dot
     (Int.ofNat 16) Oom.dotU q764) → False :)) (q765 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q766 : Oom.Miss false q680) (q767 : Oom.Miss false q146)
     (q768 : Oom.Miss true q681) (q769 : Oom.Miss true q683) (q770 : Oom.Miss true q685) (q771 : Oom.Miss true q687) (q772 : Oom.Miss true q689) (q773 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q690)) => have q805 := (fun
     (q775 : Oom.Holds false q751) => have q779 := (Oom.fuse_pos _ _ _ _ _ _ q778 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q766 q775 :); have q783 := (Oom.fuse_pos _ _ _ _ _ _ q782 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q768 q775 :); have q787 := (Oom.fuse_pos _ _ _ _ _ _ q786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q769 q775 :); have q791 := (Oom.fuse_pos _ _ _ _ _ _ q790
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q770 q775 :); have q795 := (Oom.fuse_pos _ _ _ _ _ _ q794 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q771 q775 :);
     have q799 := (Oom.fuse_pos _ _ _ _ _ _ q798 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q772 q775 :); have q803 := (Oom.fuse_pos _ _ _ _ _ _ q802 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q773 q775 :); (q752 q765 q779 q767 q783 q787 q791 q795 q799 q803 :) :); (Oom.pivot _ _ (fun (q774 : Oom.Miss false q751) => q748 q774) q805 :)
   have q808 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q749))
   let q810 := Oom.L (2 ^ 20 * q749)
   let q811 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q810 q754)
   let q813 := Oom.dot (Int.negSucc 0) q810 Oom.dotZ
   let q814 := Oom.dot (Int.ofNat 17) Oom.dotU q813
   let q815 := Oom.dot (Int.negSucc 0) q810 q303
   let q816 := Oom.dot (Int.ofNat 6) Oom.dotU q815
   let q817 := Oom.dot (Int.negSucc 0) q810 q305
   let q818 := Oom.dot (Int.ofNat 6) Oom.dotU q817
   let q819 := Oom.dot (Int.negSucc 0) q810 q307
   let q820 := Oom.dot (Int.ofNat 14) Oom.dotU q819
   let q821 := Oom.dot (Int.negSucc 0) q810 q309
   let q822 := Oom.dot (Int.ofNat 16) Oom.dotU q821
   let q823 := Oom.dot (Int.negSucc 0) q810 q310
   have q836 := Oom.fuse_right _ _ _ _ _ _ q152 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q837 := Oom.fuse_right _ _ _ _ _ _ q836 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q838 := Oom.fuse_cancel _ _ _ _ _ _ q837 q810 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q839 := Oom.fuse_both _ _ _ _ _ _ q838 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q841 := Oom.fuse_right _ _ _ _ _ _ q488 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q842 := Oom.fuse_right _ _ _ _ _ _ q841 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q843 := Oom.fuse_cancel _ _ _ _ _ _ q842 q810 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q844 := Oom.fuse_both _ _ _ _ _ _ q843 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q846 := Oom.fuse_right _ _ _ _ _ _ q494 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q847 := Oom.fuse_right _ _ _ _ _ _ q846 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q848 := Oom.fuse_cancel _ _ _ _ _ _ q847 q810 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q849 := Oom.fuse_both _ _ _ _ _ _ q848 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q851 := Oom.fuse_right _ _ _ _ _ _ q500 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q852 := Oom.fuse_right _ _ _ _ _ _ q851 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q853 := Oom.fuse_cancel _ _ _ _ _ _ q852 q810 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q854 := Oom.fuse_both _ _ _ _ _ _ q853 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q856 := Oom.fuse_right _ _ _ _ _ _ q506 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q857 := Oom.fuse_right _ _ _ _ _ _ q856 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q858 := Oom.fuse_cancel _ _ _ _ _ _ q857 q810 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q859 := Oom.fuse_both _ _ _ _ _ _ q858 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q861 := Oom.fuse_right _ _ _ _ _ _ q512 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q862 := Oom.fuse_right _ _ _ _ _ _ q861 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q863 := Oom.fuse_cancel _ _ _ _ _ _ q862 q810 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q864 := Oom.fuse_both _ _ _ _ _ _ q863 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q867 := fun (q809 : (Oom.Miss false q811 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q753 → False :))
     (q812 : Oom.Miss false q146 → Oom.Miss true q814 → Oom.Miss true q816 → Oom.Miss true q818 → Oom.Miss true q820 → Oom.Miss true q822 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q823) → False) (q824 : (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q825 : Oom.Miss false q753) (q826 : Oom.Miss false q146) (q827 : Oom.Miss true q755) (q828 : Oom.Miss true q757) (q829 : Oom.Miss true q759)
     (q830 : Oom.Miss true q761) (q831 : Oom.Miss true q763) (q832 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q764)) => have q834 := (fun (q833 : Oom.Miss false q811) => q809 q833 q824 q825 :); have q866 := (fun
     (q835 : Oom.Holds false q811) => have q840 := (Oom.fuse_pos _ _ _ _ _ _ q839 rfl rfl rfl true _ q827 q835 :); have q845 := (Oom.fuse_pos _ _ _ _ _ _ q844 rfl rfl rfl true _ q828 q835 :);
     have q850 := (Oom.fuse_pos _ _ _ _ _ _ q849 rfl rfl rfl true _ q829 q835 :); have q855 := (Oom.fuse_pos _ _ _ _ _ _ q854 rfl rfl rfl true _ q830 q835 :); have q860 := (Oom.fuse_pos _ _ _ _ _ _ q859 rfl rfl rfl true _ q831 q835 :);
     have q865 := (Oom.fuse_pos _ _ _ _ _ _ q864 rfl rfl rfl true _ q832 q835 :); (q812 q826 q840 q845 q850 q855 q860 q865 :) :); (Oom.pivot _ _ q834 q866 :)
   have q872 := fun (q868 : Oom.Miss false q811) (q869 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q870 : Oom.Miss false q753) => Oom.Laws.L_mulRow_lo _ _ _ rfl
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q810 _ q754 _ (@Oom.Order.step _ _ _ q750 _ _ rfl) rfl) q868) q869 q870
   let q874 := Oom.L (signetCost M w k)
   let q875 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q874 q813)
   let q877 := Oom.dot (Int.negSucc 0) q874 Oom.dotZ
   let q878 := Oom.dot (Int.ofNat 17) Oom.dotU q877
   let q879 := Oom.dot (Int.negSucc 0) q874 q303
   let q880 := Oom.dot (Int.ofNat 6) Oom.dotU q879
   let q881 := Oom.dot (Int.negSucc 0) q874 q305
   let q882 := Oom.dot (Int.ofNat 6) Oom.dotU q881
   let q883 := Oom.dot (Int.negSucc 0) q874 q307
   let q884 := Oom.dot (Int.ofNat 14) Oom.dotU q883
   let q885 := Oom.dot (Int.negSucc 0) q874 q309
   let q886 := Oom.dot (Int.ofNat 16) Oom.dotU q885
   let q887 := Oom.dot (Int.negSucc 0) q874 q310
   have q897 := Oom.fuse_right _ _ _ _ _ _ q152 q810 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q898 := Oom.fuse_cancel _ _ _ _ _ _ q897 q874 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q899 := Oom.fuse_both _ _ _ _ _ _ q898 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q901 := Oom.fuse_right _ _ _ _ _ _ q488 q810 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q902 := Oom.fuse_cancel _ _ _ _ _ _ q901 q874 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q903 := Oom.fuse_both _ _ _ _ _ _ q902 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q905 := Oom.fuse_right _ _ _ _ _ _ q494 q810 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q906 := Oom.fuse_cancel _ _ _ _ _ _ q905 q874 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q907 := Oom.fuse_both _ _ _ _ _ _ q906 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q909 := Oom.fuse_right _ _ _ _ _ _ q500 q810 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q910 := Oom.fuse_cancel _ _ _ _ _ _ q909 q874 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q911 := Oom.fuse_both _ _ _ _ _ _ q910 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q913 := Oom.fuse_right _ _ _ _ _ _ q506 q810 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q914 := Oom.fuse_cancel _ _ _ _ _ _ q913 q874 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q915 := Oom.fuse_both _ _ _ _ _ _ q914 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q917 := Oom.fuse_right _ _ _ _ _ _ q512 q810 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q918 := Oom.fuse_cancel _ _ _ _ _ _ q917 q874 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q919 := Oom.fuse_both _ _ _ _ _ _ q918 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q923 := fun (q873 : Oom.Miss false q875 → False) (q876 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q880 → Oom.Miss true q882 → Oom.Miss true q884 → Oom.Miss true q886 → Oom.Miss true (Oom.dot
     (Int.ofNat 16) Oom.dotU q887) → False) (q888 : Oom.Miss false q146) (q889 : Oom.Miss true q814) (q890 : Oom.Miss true q816) (q891 : Oom.Miss true q818) (q892 : Oom.Miss true q820) (q893 : Oom.Miss true q822) (q894 : Oom.Miss true
     (Oom.dot (Int.ofNat 16) Oom.dotU q823)) => have q921 := (fun (q896 : Oom.Holds false q875) => have q900 := (Oom.fuse_pos _ _ _ _ _ _ q899 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q889 q896 :);
     have q904 := (Oom.fuse_pos _ _ _ _ _ _ q903 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q890 q896 :); have q908 := (Oom.fuse_pos _ _ _ _ _ _ q907 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q891 q896 :); have q912 := (Oom.fuse_pos _ _ _ _ _ _ q911 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q892 q896 :); have q916 := (Oom.fuse_pos _ _ _ _ _ _ q915 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q893 q896 :); have q920 := (Oom.fuse_pos _ _ _ _ _ _ q919 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q894 q896 :);
     (q876 q888 q900 q904 q908 q912 q916 q920 :) :); (Oom.pivot _ _ (fun (q895 : Oom.Miss false q875) => q873 q895) q921 :)
   have q926 := fun (q924 : Oom.Miss false q875) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q810 q874 _ q813 rfl) q924)
   let q929 := Oom.dot (Int.ofNat 3) Oom.dotU q879
   let q930 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) q879
   let q931 := Oom.dot (Int.ofNat 5) Oom.dotU q930
   let q932 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) q881
   let q933 := Oom.dot (Int.ofNat 5) Oom.dotU q932
   let q934 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) q883
   let q935 := Oom.dot (Int.ofNat 13) Oom.dotU q934
   let q936 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) q885
   let q937 := Oom.dot (Int.ofNat 15) Oom.dotU q936
   let q938 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) q887
   have q950 := Oom.fuse_left _ _ _ _ _ _ q488 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q951 := Oom.fuse_cancel _ _ _ _ _ _ q950 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q952 := Oom.fuse_both _ _ _ _ _ _ q951 Oom.dotU (Int.ofNat 5) (Int.ofNat 1) (Int.ofNat 6) rfl
   have q954 := Oom.fuse_left _ _ _ _ _ _ q494 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q955 := Oom.fuse_cancel _ _ _ _ _ _ q954 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q956 := Oom.fuse_both _ _ _ _ _ _ q955 Oom.dotU (Int.ofNat 5) (Int.ofNat 1) (Int.ofNat 6) rfl
   have q958 := Oom.fuse_left _ _ _ _ _ _ q500 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q959 := Oom.fuse_cancel _ _ _ _ _ _ q958 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q960 := Oom.fuse_both _ _ _ _ _ _ q959 Oom.dotU (Int.ofNat 13) (Int.ofNat 1) (Int.ofNat 14) rfl
   have q962 := Oom.fuse_left _ _ _ _ _ _ q506 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q963 := Oom.fuse_cancel _ _ _ _ _ _ q962 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q964 := Oom.fuse_both _ _ _ _ _ _ q963 Oom.dotU (Int.ofNat 15) (Int.ofNat 1) (Int.ofNat 16) rfl
   have q966 := Oom.fuse_left _ _ _ _ _ _ q512 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q967 := Oom.fuse_cancel _ _ _ _ _ _ q966 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q968 := Oom.fuse_both _ _ _ _ _ _ q967 Oom.dotU (Int.ofNat 15) (Int.ofNat 1) (Int.ofNat 16) rfl
   have q971 := fun (q927 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ)) → False)
     (q928 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q935 → Oom.Miss true q937 → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q938) → False)
     (q939 : Oom.Miss false q146) (q940 : Oom.Miss true q878) (q941 : Oom.Miss true q880) (q942 : Oom.Miss true q882) (q943 : Oom.Miss true q884) (q944 : Oom.Miss true q886) (q945 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q887)) =>
     have q947 := (fun (q946 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) => q927 q946 :); have q949 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 6) q879 rfl q941 :);
     have q970 := (fun (q948 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) => have q953 := (Oom.fuse_pos _ _ _ _ _ _ q952 rfl rfl rfl true _ q941 q948 :);
     have q957 := (Oom.fuse_pos _ _ _ _ _ _ q956 rfl rfl rfl true _ q942 q948 :); have q961 := (Oom.fuse_pos _ _ _ _ _ _ q960 rfl rfl rfl true _ q943 q948 :); have q965 := (Oom.fuse_pos _ _ _ _ _ _ q964 rfl rfl rfl true _ q944 q948 :);
     have q969 := (Oom.fuse_pos _ _ _ _ _ _ q968 rfl rfl rfl true _ q945 q948 :); (q928 q939 q940 q949 q953 q957 q961 q965 q969 :) :); (Oom.pivot _ _ q947 q970 :)
   have q972 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
   have q973 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q974 := Oom.fuse_cancel _ _ _ _ _ _ q973 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q975 := Oom.fuse_both _ _ _ _ _ _ q974 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q976 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q977 := Oom.fuse_both _ _ _ _ _ _ q976 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q978 := Oom.fuse_pos _ _ _ _ _ _ q977 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
   have q979 := Oom.fuse_neg _ _ _ _ _ _ q975 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q978
   have q980 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ q972 q979
   let q982 := Oom.L (Nat.card (Fin w))
   let q983 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q982 q184)
   let q985 := Oom.dot (Int.ofNat 1) q982 q930
   let q986 := Oom.dot (Int.ofNat 13) Oom.dotU q985
   let q987 := Oom.dot (Int.ofNat 1) q982 q932
   let q988 := Oom.dot (Int.ofNat 15) Oom.dotU q987
   let q989 := Oom.dot (Int.ofNat 1) q278 Oom.dotZ
   let q990 := Oom.dot (Int.ofNat 1) q299 q989
   let q991 := Oom.dot (Int.ofNat 1) q982 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) (Oom.dot (Int.negSucc 0) q874 q990))
   have q1002 := Oom.fuse_right _ _ _ _ _ _ q152 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1003 := Oom.fuse_left _ _ _ _ _ _ q1002 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1004 := Oom.fuse_left _ _ _ _ _ _ q1003 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1005 := Oom.fuse_left _ _ _ _ _ _ q1004 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1006 := Oom.fuse_cancel _ _ _ _ _ _ q1005 q982 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1007 := Oom.fuse_both _ _ _ _ _ _ q1006 Oom.dotU (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 13) rfl
   have q1009 := Oom.fuse_right _ _ _ _ _ _ q247 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1010 := Oom.fuse_left _ _ _ _ _ _ q1009 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1011 := Oom.fuse_left _ _ _ _ _ _ q1010 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1012 := Oom.fuse_left _ _ _ _ _ _ q1011 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1013 := Oom.fuse_cancel _ _ _ _ _ _ q1012 q982 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1014 := Oom.fuse_both _ _ _ _ _ _ q1013 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q1016 := Oom.fuse_left _ _ _ _ _ _ q1002 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1017 := Oom.fuse_left _ _ _ _ _ _ q1016 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1018 := Oom.fuse_left _ _ _ _ _ _ q1017 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1019 := Oom.fuse_left _ _ _ _ _ _ q1018 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1020 := Oom.fuse_cancel _ _ _ _ _ _ q1019 q982 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1021 := Oom.fuse_both _ _ _ _ _ _ q1020 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q1025 := fun (q981 : Oom.Miss false q983 → False) (q984 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q986 → Oom.Miss true q988 → Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU q991) → False) (q992 : Oom.Miss false q146) (q993 : Oom.Miss true q878) (q994 : Oom.Miss true q929) (q995 : Oom.Miss true q931) (q996 : Oom.Miss true q933) (q997 : Oom.Miss true q935) (q998 : Oom.Miss true q937)
     (q999 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q938)) => have q1023 := (fun (q1001 : Oom.Holds false q983) => have q1008 := (Oom.fuse_pos _ _ _ _ _ _ q1007 rfl rfl rfl true _ q997 q1001 :);
     have q1015 := (Oom.fuse_pos _ _ _ _ _ _ q1014 rfl rfl rfl true _ q998 q1001 :); have q1022 := (Oom.fuse_pos _ _ _ _ _ _ q1021 rfl rfl rfl true _ q999 q1001 :); (q984 q992 q993 q994 q995 q996 q1008 q1015 q1022 :) :);
     (Oom.pivot _ _ (fun (q1000 : Oom.Miss false q983) => q981 q1000) q1023 :)
   have q1026 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin w))
   let q1029 := Oom.dot (Int.ofNat 9) Oom.dotU q985
   let q1030 := Oom.dot (Int.ofNat 9) Oom.dotU q987
   let q1031 := Oom.dot (Int.ofNat 1) (Oom.L 16) q987
   let q1032 := Oom.dot (Int.ofNat 11) Oom.dotU q1031
   let q1033 := Oom.dot (Int.ofNat 1) (Oom.L 16) q985
   let q1034 := Oom.dot (Int.ofNat 9) Oom.dotU q1033
   let q1035 := Oom.dot (Int.ofNat 1) (Oom.L 16) q991
   let q1036 := Oom.dot (Int.ofNat 11) Oom.dotU q1035
   have q1050 := Oom.fuse_left _ _ _ _ _ _ q954 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1051 := Oom.fuse_left _ _ _ _ _ _ q1050 q982 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1052 := Oom.fuse_cancel _ _ _ _ _ _ q1051 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1053 := Oom.fuse_both _ _ _ _ _ _ q1052 Oom.dotU (Int.ofNat 11) (Int.ofNat 4) (Int.ofNat 15) rfl
   have q1055 := Oom.fuse_left _ _ _ _ _ _ q950 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1056 := Oom.fuse_left _ _ _ _ _ _ q1055 q982 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1057 := Oom.fuse_cancel _ _ _ _ _ _ q1056 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1058 := Oom.fuse_both _ _ _ _ _ _ q1057 Oom.dotU (Int.ofNat 9) (Int.ofNat 4) (Int.ofNat 13) rfl
   have q1060 := Oom.fuse_left _ _ _ _ _ _ q152 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1061 := Oom.fuse_left _ _ _ _ _ _ q1060 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1062 := Oom.fuse_left _ _ _ _ _ _ q1061 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1063 := Oom.fuse_left _ _ _ _ _ _ q1062 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1064 := Oom.fuse_left _ _ _ _ _ _ q1063 q982 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1065 := Oom.fuse_cancel _ _ _ _ _ _ q1064 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1066 := Oom.fuse_both _ _ _ _ _ _ q1065 Oom.dotU (Int.ofNat 11) (Int.ofNat 4) (Int.ofNat 15) rfl
   have q1070 := fun (q1027 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q1028 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1030 → Oom.Miss true q1032 → Oom.Miss true q1034 → Oom.Miss true q1036 → False)
     (q1037 : Oom.Miss false q146) (q1038 : Oom.Miss true q878) (q1039 : Oom.Miss true q929) (q1040 : Oom.Miss true q931) (q1041 : Oom.Miss true q933) (q1042 : Oom.Miss true q986) (q1043 : Oom.Miss true q988) (q1044 : Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU q991)) => have q1046 := (fun (q1045 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q1027 q1045 :); have q1048 := (Oom.weaken true true (Int.ofNat 9)
     (Int.ofNat 13) q985 rfl q1042 :); have q1049 := (Oom.weaken true true (Int.ofNat 9) (Int.ofNat 15) q987 rfl q1043 :); have q1069 := (fun (q1047 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 16) Oom.dotZ))) => have q1054 := (Oom.fuse_pos _ _ _ _ _ _ q1053 rfl rfl rfl true _ q1043 q1047 :); have q1059 := (Oom.fuse_pos _ _ _ _ _ _ q1058 rfl rfl rfl true _ q1042 q1047 :);
     have q1067 := (Oom.fuse_pos _ _ _ _ _ _ q1066 rfl rfl rfl true _ q1044 q1047 :); (q1028 q1037 q1038 q1039 q1040 q1041 q1048 q1049 q1054 q1059 q1067 :) :); (Oom.pivot _ _ q1046 q1069 :)
   have q1071 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 16) 4 (@Eq.refl Bool true)
   let q1074 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) q1033
   let q1075 := Oom.dot (Int.ofNat 10) Oom.dotU q1074
   have q1089 := Oom.fuse_left _ _ _ _ _ _ q1056 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1090 := Oom.fuse_cancel _ _ _ _ _ _ q1089 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1091 := Oom.fuse_both _ _ _ _ _ _ q1090 Oom.dotU (Int.ofNat 10) (Int.negSucc 0) (Int.ofNat 9) rfl
   have q1095 := fun (q1072 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ)) → False)
     (q1073 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1030 → Oom.Miss true q1032 → Oom.Miss true q1075 → Oom.Miss true q1036 → False)
     (q1076 : Oom.Miss false q146) (q1077 : Oom.Miss true q878) (q1078 : Oom.Miss true q929) (q1079 : Oom.Miss true q931) (q1080 : Oom.Miss true q933) (q1081 : Oom.Miss true q1029) (q1082 : Oom.Miss true q1030) (q1083 : Oom.Miss true q1032)
     (q1084 : Oom.Miss true q1034) (q1085 : Oom.Miss true q1036) => have q1087 := (fun (q1086 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q1072 q1086 :);
     have q1094 := (fun (q1088 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => have q1092 := (Oom.fuse_pos _ _ _ _ _ _ q1091 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1084 q1088 :); (q1073 q1076 q1077 q1078 q1079 q1080 q1081 q1082 q1083 q1092 q1085 :) :); (Oom.pivot _ _ q1087 q1094 :)
   have q1096 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q1097 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1098 := Oom.fuse_cancel _ _ _ _ _ _ q1097 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1099 := Oom.fuse_both _ _ _ _ _ _ q1098 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1100 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1101 := Oom.fuse_both _ _ _ _ _ _ q1100 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1102 := Oom.fuse_pos _ _ _ _ _ _ q1101 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q1103 := Oom.fuse_neg _ _ _ _ _ _ q1099 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1102
   have q1104 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1096)) q1103
   let q1106 := max (Nat.clog 2 w) (Nat.clog 2 1)
   let q1107 := Oom.L q1106
   let q1108 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1107 q989)
   let q1110 := Oom.dot (Int.ofNat 1) q1107 q1033
   have q1124 := Oom.fuse_right _ _ _ _ _ _ q152 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1125 := Oom.fuse_left _ _ _ _ _ _ q1124 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1126 := Oom.fuse_left _ _ _ _ _ _ q1125 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1127 := Oom.fuse_left _ _ _ _ _ _ q1126 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1128 := Oom.fuse_left _ _ _ _ _ _ q1127 q982 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1129 := Oom.fuse_left _ _ _ _ _ _ q1128 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1130 := Oom.fuse_cancel _ _ _ _ _ _ q1129 q1107 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1131 := Oom.fuse_both _ _ _ _ _ _ q1130 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) rfl
   have q1135 := fun (q1105 : Oom.Miss false q1108 → False)
     (q1109 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1030 → Oom.Miss true q1032 → Oom.Miss true q1075 → Oom.Miss true (Oom.dot
     (Int.ofNat 11) Oom.dotU q1110) → False) (q1111 : Oom.Miss false q146) (q1112 : Oom.Miss true q878) (q1113 : Oom.Miss true q929) (q1114 : Oom.Miss true q931) (q1115 : Oom.Miss true q933) (q1116 : Oom.Miss true q1029)
     (q1117 : Oom.Miss true q1030) (q1118 : Oom.Miss true q1032) (q1119 : Oom.Miss true q1075) (q1120 : Oom.Miss true q1036) => have q1122 := (fun (q1121 : Oom.Miss false q1108) => q1105 q1121 :); have q1134 := (fun
     (q1123 : Oom.Holds false q1108) => have q1132 := (Oom.fuse_pos _ _ _ _ _ _ q1131 rfl rfl rfl true _ q1120 q1123 :); (q1109 q1111 q1112 q1113 q1114 q1115 q1116 q1117 q1118 q1119 q1132 :) :); (Oom.pivot _ _ q1122 q1134 :)
   have q1136 := Oom.fuse_right _ _ _ _ _ _ q199 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1137 := Oom.fuse_left _ _ _ _ _ _ q1136 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1138 := Oom.fuse_cancel _ _ _ _ _ _ q1137 q1107 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1139 := Oom.fuse_both _ _ _ _ _ _ q1138 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1140 := Oom.fuse_left _ _ _ _ _ _ q152 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1141 := Oom.fuse_cancel _ _ _ _ _ _ q1140 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1142 := Oom.fuse_both _ _ _ _ _ _ q1141 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1143 := Oom.fuse_cancel _ _ _ _ _ _ q152 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1144 := Oom.fuse_both _ _ _ _ _ _ q1143 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1145 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (Nat.clog 2 w))
   have q1146 := Oom.fuse_pos _ _ _ _ _ _ q1144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1145
   have q1147 := Oom.fuse_pos _ _ _ _ _ _ q1142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1146 (Oom.FM.Forward.toHolds _ _ q1104)
   have q1148 := Oom.fuse_neg _ _ _ _ _ _ q1139 rfl rfl rfl false false q1147
   have q1149 := Oom.FM.Forward.lift2 (Oom.Miss false q1108) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1107 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _
     (@Eq.refl ℕ q1106)) (@Oom.FM.Forward.trivialImp _) q1148
   let q1151 := Oom.L (q1106 + 1)
   let q1152 := Oom.dot (Int.ofNat 1) q1151 q1033
   let q1153 := Oom.dot (Int.ofNat 10) Oom.dotU q1152
   let q1154 := Oom.dot (Int.ofNat 10) Oom.dotU q1031
   have q1171 := Oom.fuse_right _ _ _ _ _ _ q152 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1172 := Oom.fuse_right _ _ _ _ _ _ q1171 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1173 := Oom.fuse_right _ _ _ _ _ _ q1172 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1174 := Oom.fuse_right _ _ _ _ _ _ q1173 q982 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1175 := Oom.fuse_right _ _ _ _ _ _ q1174 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1176 := Oom.fuse_left _ _ _ _ _ _ q1175 q1107 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1177 := Oom.fuse_cancel _ _ _ _ _ _ q1176 q1151 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1178 := Oom.fuse_both _ _ _ _ _ _ q1177 Oom.dotU (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 11) rfl
   have q1180 := Oom.fuse_right _ _ _ _ _ _ q247 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1181 := Oom.fuse_right _ _ _ _ _ _ q1180 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1182 := Oom.fuse_right _ _ _ _ _ _ q1181 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1183 := Oom.fuse_right _ _ _ _ _ _ q1182 q982 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1184 := Oom.fuse_right _ _ _ _ _ _ q1183 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1185 := Oom.fuse_cancel _ _ _ _ _ _ q1184 q1151 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1186 := Oom.fuse_both _ _ _ _ _ _ q1185 Oom.dotU (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 11) rfl
   have q1189 := fun (q1150 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1030 → Oom.Miss true q1153 → Oom.Miss true q1154 → Oom.Miss true q1075 → False)
     (q1155 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 (Oom.dot (Int.ofNat 1) q1107 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q1156 : Oom.Miss false q146) (q1157 : Oom.Miss true q878) (q1158 : Oom.Miss true q929) (q1159 : Oom.Miss true q931) (q1160 : Oom.Miss true q933) (q1161 : Oom.Miss true q1029)
     (q1162 : Oom.Miss true q1030) (q1163 : Oom.Miss true q1032) (q1164 : Oom.Miss true q1075) (q1165 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU q1110)) => have q1167 := (Oom.weaken true true (Int.ofNat 10)
     (Int.ofNat 11) q1031 rfl q1163 :); have q1169 := (fun (q1166 : Oom.Miss true q1153) => q1150 q1156 q1157 q1158 q1159 q1160 q1161 q1162 q1166 q1167 q1164 :); have q1188 := (fun (q1170 : Oom.Holds true q1153) =>
     have q1179 := (Oom.fuse_pos _ _ _ _ _ _ q1178 rfl rfl rfl false _ q1165 q1170 :); have q1187 := (Oom.fuse_pos _ _ _ _ _ _ q1186 rfl rfl rfl false _ q1163 q1170 :); (q1155 q1179 q1187 :) :); (Oom.pivot _ _ q1169 q1188 :)
   let q1191 := Nat.clog 2 q4
   let q1192 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1191) (Oom.dot (Int.ofNat 1) q1151 Oom.dotZ))
   let q1194 := Oom.dot (Int.ofNat 1) (Oom.L q1191) q1033
   let q1195 := Oom.dot (Int.ofNat 10) Oom.dotU q1194
   have q1209 := Oom.fuse_right _ _ _ _ _ _ q1089 q1151 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1210 := Oom.fuse_cancel _ _ _ _ _ _ q1209 (Oom.L q1191) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1211 := Oom.fuse_both _ _ _ _ _ _ q1210 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
   have q1215 := fun (q1190 : Oom.Miss false q1192 → False)
     (q1193 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1030 → Oom.Miss true q1195 → Oom.Miss true q1154 → Oom.Miss true q1075 → False)
     (q1196 : Oom.Miss false q146) (q1197 : Oom.Miss true q878) (q1198 : Oom.Miss true q929) (q1199 : Oom.Miss true q931) (q1200 : Oom.Miss true q933) (q1201 : Oom.Miss true q1029) (q1202 : Oom.Miss true q1030) (q1203 : Oom.Miss true q1153)
     (q1204 : Oom.Miss true q1154) (q1205 : Oom.Miss true q1075) => have q1207 := (fun (q1206 : Oom.Miss false q1192) => q1190 q1206 :); have q1214 := (fun (q1208 : Oom.Holds false q1192) => have q1212 := (Oom.fuse_pos _ _ _ _ _ _ q1211
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1203 q1208 :); (q1193 q1196 q1197 q1198 q1199 q1200 q1201 q1202 q1212 q1204 q1205 :) :); (Oom.pivot _ _ q1207 q1214 :)
   let q1217 := Oom.dot (Int.ofNat 9) Oom.dotU q1194
   let q1218 := max q1191 (Nat.clog 2 1)
   let q1219 := Oom.dot (Int.ofNat 1) (Oom.L q1218) q1033
   let q1220 := Oom.dot (Int.ofNat 10) Oom.dotU q1219
   have q1237 := Oom.fuse_left _ _ _ _ _ _ q1175 (Oom.L q1191) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1238 := Oom.fuse_cancel _ _ _ _ _ _ q1237 (Oom.L q1218) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1239 := Oom.fuse_both _ _ _ _ _ _ q1238 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
   have q1241 := Oom.fuse_left _ _ _ _ _ _ q1175 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1242 := Oom.fuse_cancel _ _ _ _ _ _ q1241 (Oom.L q1218) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1243 := Oom.fuse_both _ _ _ _ _ _ q1242 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
   have q1246 := fun (q1216 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1030 → Oom.Miss true q1217 → Oom.Miss true q1220 → Oom.Miss true q1154 → False)
     (q1221 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1218) (Oom.dot (Int.ofNat 1) (Oom.L q1191) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1218)
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) → False) (q1222 : Oom.Miss false q146) (q1223 : Oom.Miss true q878) (q1224 : Oom.Miss true q929) (q1225 : Oom.Miss true q931) (q1226 : Oom.Miss true q933)
     (q1227 : Oom.Miss true q1029) (q1228 : Oom.Miss true q1030) (q1229 : Oom.Miss true q1195) (q1230 : Oom.Miss true q1154) (q1231 : Oom.Miss true q1075) => have q1233 := (Oom.weaken true true (Int.ofNat 9)
     (Int.ofNat 10) q1194 rfl q1229 :); have q1235 := (fun (q1232 : Oom.Miss true q1220) => q1216 q1222 q1223 q1224 q1225 q1226 q1227 q1228 q1233 q1232 q1230 :); have q1245 := (fun (q1236 : Oom.Holds true q1220) =>
     have q1240 := (Oom.fuse_pos _ _ _ _ _ _ q1239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1229 q1236 :); have q1244 := (Oom.fuse_pos _ _ _ _ _ _ q1243 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1231 q1236 :); (q1221 q1240 q1244 :) :); (Oom.pivot _ _ q1235 q1245 :)
   let q1248 := Oom.L (q1218 + 1)
   let q1249 := Oom.dot (Int.ofNat 1) q1248 q1033
   let q1250 := Oom.dot (Int.ofNat 9) Oom.dotU q1249
   have q1266 := Oom.fuse_left _ _ _ _ _ _ q1175 (Oom.L q1218) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1267 := Oom.fuse_cancel _ _ _ _ _ _ q1266 q1248 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1268 := Oom.fuse_both _ _ _ _ _ _ q1267 Oom.dotU (Int.ofNat 1) (Int.ofNat 9) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
   have q1272 := fun (q1247 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1030 → Oom.Miss true q1250 → Oom.Miss true q1217 → False)
     (q1251 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1248 (Oom.dot (Int.ofNat 1) (Oom.L q1218) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1248 (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q1252 : Oom.Miss false q146) (q1253 : Oom.Miss true q878) (q1254 : Oom.Miss true q929) (q1255 : Oom.Miss true q931) (q1256 : Oom.Miss true q933) (q1257 : Oom.Miss true q1029)
     (q1258 : Oom.Miss true q1030) (q1259 : Oom.Miss true q1217) (q1260 : Oom.Miss true q1220) (q1261 : Oom.Miss true q1154) => have q1264 := (fun (q1262 : Oom.Miss true q1250) =>
     q1247 q1252 q1253 q1254 q1255 q1256 q1257 q1258 q1262 q1259 :); have q1271 := (fun (q1265 : Oom.Holds true q1250) => have q1269 := (Oom.fuse_pos _ _ _ _ _ _ q1268 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1260 q1265 :); (q1251 q1269 (@Oom.fuse_pos _ _ _ _ q1250 q1154 (@Oom.fuse_both _ _ _ _ q1249 q1031 (@Oom.fuse_cancel _ _ _ _ q1033 q1031 q1184 q1248 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 10))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1261 q1265) :) :); (Oom.pivot _ _ q1264 q1271 :)
   let q1274 := Nat.clog 2 (q4 + 1)
   let q1275 := Oom.L q1274
   let q1276 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1275 (Oom.dot (Int.ofNat 1) q1248 Oom.dotZ))
   let q1278 := Oom.dot (Int.ofNat 1) q1275 q1033
   have q1291 := Oom.fuse_right _ _ _ _ _ _ q1089 q1248 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1292 := Oom.fuse_cancel _ _ _ _ _ _ q1291 q1275 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1293 := Oom.fuse_both _ _ _ _ _ _ q1292 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q1297 := fun (q1273 : Oom.Miss false q1276 → False) (q1277 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1030 → Oom.Miss true
     (Oom.dot (Int.ofNat 9) Oom.dotU q1278) → Oom.Miss true q1217 → False) (q1279 : Oom.Miss false q146) (q1280 : Oom.Miss true q878) (q1281 : Oom.Miss true q929) (q1282 : Oom.Miss true q931) (q1283 : Oom.Miss true q933)
     (q1284 : Oom.Miss true q1029) (q1285 : Oom.Miss true q1030) (q1286 : Oom.Miss true q1250) (q1287 : Oom.Miss true q1217) => have q1289 := (fun (q1288 : Oom.Miss false q1276) => q1273 q1288 :); have q1296 := (fun
     (q1290 : Oom.Holds false q1276) => have q1294 := (Oom.fuse_pos _ _ _ _ _ _ q1293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1286 q1290 :); (q1277 q1279 q1280 q1281 q1282 q1283 q1284 q1285 q1294 q1287 :) :);
     (Oom.pivot _ _ q1289 q1296 :)
   let q1299 := max q1274 q1191
   let q1300 := Oom.L q1299
   let q1301 := Oom.dot (Int.ofNat 1) q1300 q1033
   let q1302 := Oom.dot (Int.ofNat 9) Oom.dotU q1301
   have q1317 := Oom.fuse_left _ _ _ _ _ _ q1175 q1275 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1318 := Oom.fuse_cancel _ _ _ _ _ _ q1317 q1300 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1319 := Oom.fuse_both _ _ _ _ _ _ q1318 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q1323 := fun (q1298 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1030 → Oom.Miss true q1302 → False) (q1303 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1300 (Oom.dot (Int.ofNat 1) q1275 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1300 (Oom.dot (Int.ofNat 1)
     (Oom.L q1191) Oom.dotZ))) → False) (q1304 : Oom.Miss false q146) (q1305 : Oom.Miss true q878) (q1306 : Oom.Miss true q929) (q1307 : Oom.Miss true q931) (q1308 : Oom.Miss true q933) (q1309 : Oom.Miss true q1029)
     (q1310 : Oom.Miss true q1030) (q1311 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU q1278)) (q1312 : Oom.Miss true q1217) => have q1315 := (fun (q1313 : Oom.Miss true q1302) => q1298 q1304 q1305 q1306 q1307 q1308 q1309 q1310 q1313 :);
     have q1322 := (fun (q1316 : Oom.Holds true q1302) => have q1320 := (Oom.fuse_pos _ _ _ _ _ _ q1319 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1311 q1316 :); (q1303 q1320 (@Oom.fuse_pos _ _ _ _ q1302 q1217
     (@Oom.fuse_both _ _ _ _ q1301 q1194 (@Oom.fuse_cancel _ _ _ _ q1033 q1194 q1237 q1300 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 9))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q1312 q1316) :) :); (Oom.pivot _ _ q1315 q1322 :)
   let q1325 := 16 * q1299
   let q1326 := Oom.L q1325
   let q1327 := Oom.dot (Int.ofNat 1) q1326 q985
   let q1328 := Oom.dot (Int.ofNat 9) Oom.dotU q1327
   have q1342 := Oom.fuse_left _ _ _ _ _ _ q1174 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1343 := Oom.fuse_left _ _ _ _ _ _ q1342 q1300 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1344 := Oom.fuse_cancel _ _ _ _ _ _ q1343 q1326 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1345 := Oom.fuse_both _ _ _ _ _ _ q1344 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q1348 := Oom.fuse_cancel _ _ _ _ _ _ q1174 q1326 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1349 := Oom.fuse_both _ _ _ _ _ _ q1348 Oom.dotU (Int.negSucc 0) (Int.ofNat 9) (Int.ofNat 8) rfl
   have q1352 := fun (q1324 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1030 → Oom.Miss true q1328 → False) (q1329 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1326 (Oom.dot (Int.ofNat 1) q1300 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1326 Oom.dotZ)) → False) (q1330 : Oom.Miss false q146) (q1331 : Oom.Miss true q878) (q1332 : Oom.Miss true q929) (q1333 : Oom.Miss true q931) (q1334 : Oom.Miss true q933) (q1335 : Oom.Miss true q1029)
     (q1336 : Oom.Miss true q1030) (q1337 : Oom.Miss true q1302) => have q1340 := (fun (q1338 : Oom.Miss true q1328) => q1324 q1330 q1331 q1332 q1333 q1334 q1335 q1336 q1338 :); have q1347 := (Oom.weaken true true (Int.ofNat 8)
     (Int.ofNat 9) q985 rfl q1335 :); have q1351 := (fun (q1341 : Oom.Holds true q1328) => have q1346 := (Oom.fuse_pos _ _ _ _ _ _ q1345 rfl rfl rfl false _ q1337 q1341 :); have q1350 := (Oom.fuse_pos _ _ _ _ _ _ q1349 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1347 q1341 :); (q1329 q1346 q1350 :) :); (Oom.pivot _ _ q1340 q1351 :)
   let q1354 := Oom.dot (Int.ofNat 7) Oom.dotU q987
   let q1355 := q1325 + 1
   let q1356 := Oom.L q1355
   let q1357 := Oom.dot (Int.ofNat 1) q1356 q985
   let q1358 := Oom.dot (Int.ofNat 8) Oom.dotU q1357
   have q1373 := Oom.fuse_left _ _ _ _ _ _ q1174 q1326 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1374 := Oom.fuse_cancel _ _ _ _ _ _ q1373 q1356 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1375 := Oom.fuse_both _ _ _ _ _ _ q1374 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q1379 := fun (q1353 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1354 → Oom.Miss true q1358 → False) (q1359 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1356 (Oom.dot (Int.ofNat 1) q1326 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1356 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q1360 : Oom.Miss false q146) (q1361 : Oom.Miss true q878) (q1362 : Oom.Miss true q929) (q1363 : Oom.Miss true q931) (q1364 : Oom.Miss true q933) (q1365 : Oom.Miss true q1029)
     (q1366 : Oom.Miss true q1030) (q1367 : Oom.Miss true q1328) => have q1369 := (Oom.weaken true true (Int.ofNat 7) (Int.ofNat 9) q987 rfl q1366 :); have q1371 := (fun (q1368 : Oom.Miss true q1358) =>
     q1353 q1360 q1361 q1362 q1363 q1364 q1365 q1369 q1368 :); have q1378 := (fun (q1372 : Oom.Holds true q1358) => have q1376 := (Oom.fuse_pos _ _ _ _ _ _ q1375 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1367 q1372 :); (q1359 q1376 (@Oom.fuse_pos _ _ _ _ q1358 q1030 (@Oom.fuse_both _ _ _ _ q1357 q987 (@Oom.fuse_cancel _ _ _ _ q985 q987 q1183 q1356 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 9))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1366 q1372) :) :); (Oom.pivot _ _ q1371 q1378 :)
   let q1381 := 0 + 0 + 0 + 0 + q1355
   let q1382 := Oom.L q1381
   let q1383 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1382 (Oom.dot (Int.ofNat 1) q1356 Oom.dotZ))
   let q1385 := Oom.dot (Int.ofNat 1) q1382 q985
   let q1386 := Oom.dot (Int.ofNat 8) Oom.dotU q1385
   have q1398 := Oom.fuse_right _ _ _ _ _ _ q1056 q1356 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1399 := Oom.fuse_cancel _ _ _ _ _ _ q1398 q1382 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1400 := Oom.fuse_both _ _ _ _ _ _ q1399 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
   have q1404 := fun (q1380 : Oom.Miss false q1383 → False)
     (q1384 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1354 → Oom.Miss true q1386 → False) (q1387 : Oom.Miss false q146)
     (q1388 : Oom.Miss true q878) (q1389 : Oom.Miss true q929) (q1390 : Oom.Miss true q931) (q1391 : Oom.Miss true q933) (q1392 : Oom.Miss true q1029) (q1393 : Oom.Miss true q1354) (q1394 : Oom.Miss true q1358) => have q1396 := (fun
     (q1395 : Oom.Miss false q1383) => q1380 q1395 :); have q1403 := (fun (q1397 : Oom.Holds false q1383) => have q1401 := (Oom.fuse_pos _ _ _ _ _ _ q1400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1394 q1397 :);
     (q1384 q1387 q1388 q1389 q1390 q1391 q1392 q1393 q1401 :) :); (Oom.pivot _ _ q1396 q1403 :)
   have q1405 := And.right (And.right (@Oom.Laws.L_add_up _ q1355 q1381 rfl))
   have q1406 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0 + 0))
   have q1407 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
   have q1408 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
   have q1409 := Oom.fuse_both _ _ _ _ _ _ q1100 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1410 := Oom.fuse_pos _ _ _ _ _ _ q1409 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q1411 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q1410
   have q1412 := Oom.fuse_cancel _ _ _ _ _ _ q1097 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1413 := Oom.fuse_both _ _ _ _ _ _ q1412 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1414 := Oom.fuse_neg _ _ _ _ _ _ q1413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1102
   have q1415 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1408) q1414 q1411
   have q1416 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1417 := Oom.fuse_both _ _ _ _ _ _ q1416 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1418 := Oom.fuse_pos _ _ _ _ _ _ q1417 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1415)
   have q1419 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q1418
   have q1420 := Oom.fuse_cancel _ _ _ _ _ _ q1097 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1421 := Oom.fuse_both _ _ _ _ _ _ q1420 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1422 := Oom.fuse_neg _ _ _ _ _ _ q1421 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1102
   have q1423 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1407) q1422 q1419
   have q1424 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1425 := Oom.fuse_both _ _ _ _ _ _ q1424 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1426 := Oom.fuse_pos _ _ _ _ _ _ q1425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1423)
   have q1427 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0 + 0)) Oom.dotZ))) _ q1426
   have q1428 := Oom.fuse_cancel _ _ _ _ _ _ q1097 (Oom.L (0 + 0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1429 := Oom.fuse_both _ _ _ _ _ _ q1428 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1430 := Oom.fuse_neg _ _ _ _ _ _ q1429 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1102
   have q1431 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right (And.right q1406)) q1430 q1427
   have q1432 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L (0 + 0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1433 := Oom.fuse_both _ _ _ _ _ _ q1432 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1434 := Oom.fuse_pos _ _ _ _ _ _ q1433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1431)
   have q1435 := Oom.FM.Forward.constImp (Oom.Miss false q1383) _ q1434
   have q1436 := Oom.FM.Forward.lift2 (Oom.Miss false q1383) _ _ q1405 (@Oom.FM.Forward.trivialImp _) q1435
   let q1439 := Oom.dot (Int.ofNat 6) Oom.dotU q985
   let q1440 := Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 2 * width Bool)) q985
   have q1455 := fun (q1437 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 2 * width Bool)) Oom.dotZ)) → False)
     (q1438 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1439 → Oom.Miss true q1354 → Oom.Miss true q1386 → Oom.Miss true (Oom.dot
     (Int.ofNat 8) Oom.dotU q1440) → False) (q1441 : Oom.Miss false q146) (q1442 : Oom.Miss true q878) (q1443 : Oom.Miss true q929) (q1444 : Oom.Miss true q931) (q1445 : Oom.Miss true q933) (q1446 : Oom.Miss true q1029)
     (q1447 : Oom.Miss true q1354) (q1448 : Oom.Miss true q1386) => have q1450 := (fun (q1449 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 2 * width Bool)) Oom.dotZ))) => q1437 q1449 :);
     have q1452 := (Oom.weaken true true (Int.ofNat 6) (Int.ofNat 9) q985 rfl q1446 :); have q1454 := (fun (q1451 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 2 * width Bool)) Oom.dotZ))) =>
     q1438 q1441 q1442 q1443 q1444 q1445 q1452 q1447 q1448 (@Oom.fuse_pos _ _ _ _ _ q1029 (@Oom.fuse_both _ _ _ q1440 _ q985 (@Oom.fuse_cancel _ _ _ q985 _ q985 q1056 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 9)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1446 q1451) :); (Oom.pivot _ _ q1450 q1454 :)
   have q1456 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 2 * width Bool))
   have q1459 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * width Bool))
   have q1461 := fun (q1457 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 * width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))))
     (q1458 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 * width Bool)) Oom.dotZ))) => And.left q1459 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
     (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1457) q1458
   have q1462 := Oom.fuse_cancel _ _ _ _ _ _ q237 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1463 := Oom.fuse_both _ _ _ _ _ _ q1462 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1464 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1465 := Oom.fuse_both _ _ _ _ _ _ q1464 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1466 := Oom.fuse_pos _ _ _ _ _ _ q1465 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)))
   have q1467 := Oom.fuse_neg _ _ _ _ _ _ q1463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1466
   have q1468 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q1467
   have q1469 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1470 := Oom.fuse_cancel _ _ _ _ _ _ q1469 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1471 := Oom.fuse_both _ _ _ _ _ _ q1470 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1472 := Oom.fuse_pos _ _ _ _ _ _ q1471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q978 (Oom.FM.Forward.toHolds _ _ q1468)
   have q1473 := Oom.fuse_left _ _ _ _ _ _ q973 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1474 := Oom.fuse_cancel _ _ _ _ _ _ q1473 (Oom.L (2 * width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1475 := Oom.fuse_both _ _ _ _ _ _ q1474 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1476 := Oom.fuse_neg _ _ _ _ _ _ q1475 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1472
   have q1477 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
   have q1478 := Oom.fuse_cancel _ _ _ _ _ _ q1477 (Oom.L (2 * width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1479 := Oom.fuse_both _ _ _ _ _ _ q1478 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1480 := Oom.fuse_neg _ _ _ _ _ _ q1479 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q1481 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1461 q1476 q1480)
   have q1482 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L (2 * width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1483 := Oom.fuse_both _ _ _ _ _ _ q1482 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1484 := Oom.fuse_pos _ _ _ _ _ _ q1483 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1481
   have q1485 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L (2 * width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1486 := Oom.fuse_cancel _ _ _ _ _ _ q1485 (Oom.L (0 + 0 + 2 * width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1487 := Oom.fuse_both _ _ _ _ _ _ q1486 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1488 := Oom.fuse_neg _ _ _ _ _ _ q1487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1484
   have q1489 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 2 * width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L (2 * width Bool)) Oom.dotZ)))) _ _ (And.right
     (And.right q1456)) q1488 (@Oom.FM.Forward.constImp _ _ q1418)
   let q1491 := q1381 + (0 + 0 + 2 * width Bool)
   let q1492 := Oom.dot (Int.ofNat 1) (Oom.L q1491) q985
   let q1493 := Oom.dot (Int.ofNat 7) Oom.dotU q1492
   have q1508 := Oom.fuse_left _ _ _ _ _ _ q1174 q1382 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1509 := Oom.fuse_cancel _ _ _ _ _ _ q1508 (Oom.L q1491) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1510 := Oom.fuse_both _ _ _ _ _ _ q1509 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
   have q1512 := Oom.fuse_left _ _ _ _ _ _ q1174 (Oom.L (0 + 0 + 2 * width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1513 := Oom.fuse_cancel _ _ _ _ _ _ q1512 (Oom.L q1491) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1514 := Oom.fuse_both _ _ _ _ _ _ q1513 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
   have q1517 := fun (q1490 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1439 → Oom.Miss true q1493 → Oom.Miss true q1354 → False) (q1494 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1491) (Oom.dot (Int.ofNat 1) q1382 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1491) (Oom.dot (Int.ofNat 1) (Oom.L
     (0 + 0 + 2 * width Bool)) Oom.dotZ))) → False) (q1495 : Oom.Miss false q146) (q1496 : Oom.Miss true q878) (q1497 : Oom.Miss true q929) (q1498 : Oom.Miss true q931) (q1499 : Oom.Miss true q933) (q1500 : Oom.Miss true q1439)
     (q1501 : Oom.Miss true q1354) (q1502 : Oom.Miss true q1386) (q1503 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU q1440)) => have q1506 := (fun (q1504 : Oom.Miss true q1493) => q1490 q1495 q1496 q1497 q1498 q1499 q1500 q1504 q1501 :);
     have q1516 := (fun (q1507 : Oom.Holds true q1493) => have q1511 := (Oom.fuse_pos _ _ _ _ _ _ q1510 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1502 q1507 :); have q1515 := (Oom.fuse_pos _ _ _ _ _ _ q1514
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1503 q1507 :); (q1494 q1511 q1515 :) :); (Oom.pivot _ _ q1506 q1516 :)
   let q1519 := q1491 + 1
   let q1520 := Oom.L q1519
   let q1521 := Oom.dot (Int.ofNat 1) q1520 q985
   let q1522 := Oom.dot (Int.ofNat 6) Oom.dotU q1521
   have q1535 := Oom.fuse_left _ _ _ _ _ _ q1174 (Oom.L q1491) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1536 := Oom.fuse_cancel _ _ _ _ _ _ q1535 q1520 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1537 := Oom.fuse_both _ _ _ _ _ _ q1536 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
   have q1541 := fun (q1518 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1439 → Oom.Miss true q1522 → False) (q1523 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1520 (Oom.dot (Int.ofNat 1) (Oom.L q1491) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1520 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q1524 : Oom.Miss false q146) (q1525 : Oom.Miss true q878) (q1526 : Oom.Miss true q929) (q1527 : Oom.Miss true q931) (q1528 : Oom.Miss true q933) (q1529 : Oom.Miss true q1439)
     (q1530 : Oom.Miss true q1493) (q1531 : Oom.Miss true q1354) => have q1533 := (fun (q1532 : Oom.Miss true q1522) => q1518 q1524 q1525 q1526 q1527 q1528 q1529 q1532 :); have q1540 := (fun (q1534 : Oom.Holds true q1522) =>
     have q1538 := (Oom.fuse_pos _ _ _ _ _ _ q1537 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1530 q1534 :); (q1523 q1538 (@Oom.fuse_pos _ _ _ _ q1522 q1354 (@Oom.fuse_both _ _ _ _ q1521 q987
     (@Oom.fuse_cancel _ _ _ _ q985 q987 q1183 q1520 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1531 q1534) :) :); (Oom.pivot _ _ q1533 q1540 :)
   let q1543 := Oom.dot (Int.ofNat 4) Oom.dotU q930
   let q1544 := Nat.card (Fin w) * q1519
   let q1545 := Oom.L q1544
   let q1546 := Oom.dot (Int.ofNat 1) q1545 q930
   let q1547 := Oom.dot (Int.ofNat 6) Oom.dotU q1546
   let q1549 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1545 Oom.dotZ)
   have q1561 := Oom.fuse_left _ _ _ _ _ _ q1173 q982 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1562 := Oom.fuse_left _ _ _ _ _ _ q1561 q1520 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1563 := Oom.fuse_cancel _ _ _ _ _ _ q1562 q1545 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1564 := Oom.fuse_both _ _ _ _ _ _ q1563 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q1566 := Oom.fuse_cancel _ _ _ _ _ _ q1173 q1545 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1567 := Oom.fuse_both _ _ _ _ _ _ q1566 Oom.dotU (Int.negSucc 0) (Int.ofNat 6) (Int.ofNat 5) rfl
   have q1570 := fun (q1542 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q1543 → Oom.Miss true q933 → Oom.Miss true q1547 → Oom.Miss true q1439 → False) (q1548 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1545 (Oom.dot (Int.ofNat 1) q1520 (Oom.dot (Int.ofNat 1) q982 Oom.dotZ)))) → Oom.Miss false q1549 → False) (q1550 : Oom.Miss false q146) (q1551 : Oom.Miss true q878)
     (q1552 : Oom.Miss true q929) (q1553 : Oom.Miss true q931) (q1554 : Oom.Miss true q933) (q1555 : Oom.Miss true q1439) (q1556 : Oom.Miss true q1522) => have q1558 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 5) q930 rfl q1553 :);
     have q1559 := (fun (q1557 : Oom.Miss true q1547) => q1542 q1550 q1551 q1552 q1558 q1554 q1557 q1555 :); have q1569 := (fun (q1560 : Oom.Holds true q1547) =>
     have q1565 := (Oom.fuse_pos _ _ _ _ _ _ q1564 rfl rfl rfl false _ q1556 q1560 :); have q1568 := (Oom.fuse_pos _ _ _ _ _ _ q1567 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1553 q1560 :);
     (q1548 q1565 q1568 :) :); (Oom.pivot _ _ q1559 q1569 :)
   let q1572 := q1544 + Nat.card (Fin w)
   let q1573 := Oom.L q1572
   let q1574 := Oom.dot (Int.ofNat 1) q1573 q930
   let q1575 := Oom.dot (Int.ofNat 5) Oom.dotU q1574
   let q1577 := Oom.dot (Int.ofNat 1) q1545 Oom.dotZ
   have q1588 := Oom.fuse_left _ _ _ _ _ _ q1173 q1545 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1589 := Oom.fuse_cancel _ _ _ _ _ _ q1588 q1573 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1590 := Oom.fuse_both _ _ _ _ _ _ q1589 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) rfl
   have q1594 := fun (q1571 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q1543 → Oom.Miss true q1575 → Oom.Miss true q933 → False) (q1576 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1573 q1577)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1573 (Oom.dot (Int.ofNat 1) q982 Oom.dotZ))) → False) (q1578 : Oom.Miss false q146) (q1579 : Oom.Miss true q878)
     (q1580 : Oom.Miss true q929) (q1581 : Oom.Miss true q1543) (q1582 : Oom.Miss true q933) (q1583 : Oom.Miss true q1547) (q1584 : Oom.Miss true q1439) => have q1586 := (fun (q1585 : Oom.Miss true q1575) =>
     q1571 q1578 q1579 q1580 q1581 q1585 q1582 :); have q1593 := (fun (q1587 : Oom.Holds true q1575) => have q1591 := (Oom.fuse_pos _ _ _ _ _ _ q1590 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1583 q1587 :);
     (q1576 q1591 (@Oom.fuse_pos _ _ _ _ q1575 q1439 (@Oom.fuse_both _ _ _ _ q1574 q985 (@Oom.fuse_cancel _ _ _ _ q930 q985 q1561 q1573 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 6))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1584 q1587) :) :); (Oom.pivot _ _ q1586 q1593 :)
   let q1596 := 0 + q1572
   let q1597 := Oom.L q1596
   let q1598 := Oom.dot (Int.ofNat 1) q1573 Oom.dotZ
   let q1599 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1597 q1598)
   let q1601 := Oom.dot (Int.ofNat 1) q1597 q930
   have q1611 := Oom.fuse_right _ _ _ _ _ _ q1055 q1573 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1612 := Oom.fuse_cancel _ _ _ _ _ _ q1611 q1597 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1613 := Oom.fuse_both _ _ _ _ _ _ q1612 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
   have q1616 := fun (q1595 : Oom.Miss false q1599 → False) (q1600 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q1543 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q1601) → Oom.Miss true q933 → False)
     (q1602 : Oom.Miss false q146) (q1603 : Oom.Miss true q878) (q1604 : Oom.Miss true q929) (q1605 : Oom.Miss true q1543) (q1606 : Oom.Miss true q1575) (q1607 : Oom.Miss true q933) => have q1609 := (fun (q1608 : Oom.Miss false q1599) =>
     q1595 q1608 :); have q1615 := (fun (q1610 : Oom.Holds false q1599) => have q1614 := (Oom.fuse_pos _ _ _ _ _ _ q1613 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1606 q1610 :);
     (q1600 q1602 q1603 q1604 q1605 q1614 q1607 :) :); (Oom.pivot _ _ q1609 q1615 :)
   have q1617 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1596))
   have q1618 := Oom.FM.Forward.lift2 (Oom.Miss false q1599) _ _ (And.right q1617) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q1410)
   let q1620 := q1596 + 1
   let q1621 := Oom.L q1620
   let q1622 := Oom.dot (Int.ofNat 1) q1621 q930
   let q1623 := Oom.dot (Int.ofNat 4) Oom.dotU q1622
   have q1634 := Oom.fuse_left _ _ _ _ _ _ q1173 q1597 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1635 := Oom.fuse_cancel _ _ _ _ _ _ q1634 q1621 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1636 := Oom.fuse_both _ _ _ _ _ _ q1635 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1640 := fun (q1619 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q1543 → Oom.Miss true q1623 → False) (q1624 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1621 (Oom.dot
     (Int.ofNat 1) q1597 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1621 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q1625 : Oom.Miss false q146) (q1626 : Oom.Miss true q878)
     (q1627 : Oom.Miss true q929) (q1628 : Oom.Miss true q1543) (q1629 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q1601)) (q1630 : Oom.Miss true q933) => have q1632 := (fun (q1631 : Oom.Miss true q1623) =>
     q1619 q1625 q1626 q1627 q1628 q1631 :); have q1639 := (fun (q1633 : Oom.Holds true q1623) => have q1637 := (Oom.fuse_pos _ _ _ _ _ _ q1636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1629 q1633 :);
     (q1624 q1637 (@Oom.fuse_pos _ _ _ _ q1623 q933 (@Oom.fuse_both _ _ _ _ q1622 q932 (@Oom.fuse_cancel _ _ _ _ q930 q932 q1182 q1621 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1630 q1633) :) :); (Oom.pivot _ _ q1632 q1639 :)
   let q1642 := Nat.card Bool * q1620
   let q1643 := Oom.L q1642
   let q1644 := Oom.dot (Int.ofNat 1) q1643 q879
   let q1645 := Oom.dot (Int.ofNat 4) Oom.dotU q1644
   have q1655 := Oom.fuse_left _ _ _ _ _ _ q1172 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1656 := Oom.fuse_left _ _ _ _ _ _ q1655 q1621 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1657 := Oom.fuse_cancel _ _ _ _ _ _ q1656 q1643 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1658 := Oom.fuse_both _ _ _ _ _ _ q1657 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1662 := fun (q1641 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q1645 → Oom.Miss true q1543 → False) (q1646 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1643 (Oom.dot
     (Int.ofNat 1) q1621 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1643 Oom.dotZ)) → False) (q1647 : Oom.Miss false q146)
     (q1648 : Oom.Miss true q878) (q1649 : Oom.Miss true q929) (q1650 : Oom.Miss true q1543) (q1651 : Oom.Miss true q1623) => have q1653 := (fun (q1652 : Oom.Miss true q1645) => q1641 q1647 q1648 q1649 q1652 q1650 :); have q1661 := (fun
     (q1654 : Oom.Holds true q1645) => have q1659 := (Oom.fuse_pos _ _ _ _ _ _ q1658 rfl rfl rfl false _ q1651 q1654 :); (q1646 q1659 (@Oom.fuse_pos _ _ _ _ q1645 q929 (@Oom.fuse_both _ _ _ _ q1644 q879
     (@Oom.fuse_cancel _ _ _ _ q879 q879 q1172 q1643 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1649 q1654) :) :); (Oom.pivot _ _ q1653 q1661 :)
   let q1664 := Oom.L (q1642 + Nat.card Bool)
   let q1665 := Oom.dot (Int.ofNat 1) q1664 q879
   let q1666 := Oom.dot (Int.ofNat 3) Oom.dotU q1665
   have q1676 := Oom.fuse_left _ _ _ _ _ _ q1172 q1643 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1677 := Oom.fuse_cancel _ _ _ _ _ _ q1676 q1664 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1678 := Oom.fuse_both _ _ _ _ _ _ q1677 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1682 := fun (q1663 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q1666 → False) (q1667 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1664 (Oom.dot
     (Int.ofNat 1) q1643 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1664 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))) → False) (q1668 : Oom.Miss false q146)
     (q1669 : Oom.Miss true q878) (q1670 : Oom.Miss true q929) (q1671 : Oom.Miss true q1645) (q1672 : Oom.Miss true q1543) => have q1674 := (fun (q1673 : Oom.Miss true q1666) => q1663 q1668 q1669 q1670 q1673 :); have q1681 := (fun
     (q1675 : Oom.Holds true q1666) => have q1679 := (Oom.fuse_pos _ _ _ _ _ _ q1678 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1671 q1675 :); (q1667 q1679 (@Oom.fuse_pos _ _ _ _ q1666 q1543
     (@Oom.fuse_both _ _ _ _ q1665 q930 (@Oom.fuse_cancel _ _ _ _ q879 q930 q1655 q1664 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q1672 q1675) :) :); (Oom.pivot _ _ q1674 q1681 :)
   let q1684 := peak fun (i : M.A) => (tally fun (i_1 : Bool) => OfNat.ofNat (nat_lit 0) + ((tally fun (i_2 : Fin w) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat
                                         (nat_lit 16) * max (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => (s.1.width i).val) (span fun (s : Key M.A w b × ((i : D) → Bool → Fin
                                         (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => i_2.val) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat
                                         (nat_lit 1)) + Nat.card (Fin w)) + OfNat.ofNat (nat_lit 1)) + Nat.card Bool
   let q1685 := Oom.L q1684
   let q1686 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1685 (Oom.dot (Int.ofNat 1) q1664 Oom.dotZ))
   let q1688 := Oom.dot (Int.ofNat 1) q1685 q879
   have q1696 := Oom.fuse_right _ _ _ _ _ _ q950 q1664 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1697 := Oom.fuse_cancel _ _ _ _ _ _ q1696 q1685 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1698 := Oom.fuse_both _ _ _ _ _ _ q1697 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1701 := fun (q1683 : Oom.Miss false q1686 → False) (q1687 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q1688) → False) (q1689 : Oom.Miss false q146)
     (q1690 : Oom.Miss true q878) (q1691 : Oom.Miss true q929) (q1692 : Oom.Miss true q1666) => have q1694 := (fun (q1693 : Oom.Miss false q1686) => q1683 q1693 :); have q1700 := (fun (q1695 : Oom.Holds false q1686) =>
     have q1699 := (Oom.fuse_pos _ _ _ _ _ _ q1698 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1692 q1695 :); (q1687 q1689 q1690 q1691 q1699 :) :); (Oom.pivot _ _ q1694 q1700 :)
   have q1733 := fun (q1702 : M.A) => have q1707 := (fun (q1705 : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => have q1706 := (Nat.le_of_lt (@Oom.fin_lt q4 (q1705.1.width q1702)) :);
     (Nat.le_trans q1706 (Nat.le_refl q4) :) :); have q1708 := (Oom.Push.add _ _ _ _ (peak_le q1707) (Nat.le_refl 1) :); have q1709 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : Key M.A w b × ((i : D) → Bool → Fin
     (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => (s.1.width q1702).val) + OfNat.ofNat (nat_lit 1))) :); have q1710 := (Oom.eq_le (span fun (s : Key M.A w b × ((i : D) → Bool → Fin
     (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => (s.1.width q1702).val) _ q1709 :); have q1721 := (fun (q1704 : Fin w) => have q1712 := (Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt w q1704)) (Nat.le_refl w) :); have q1713 := (fun
     (q1711 : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => q1712 :); have q1714 := (Oom.Push.add _ _ _ _ (peak_le q1713) (Nat.le_refl 1) :); have q1715 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat
     (nat_lit 2)) ((peak fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => q1704.val) + OfNat.ofNat (nat_lit 1))) :); have q1716 := (Oom.eq_le (span fun
     (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => q1704.val) _ q1715 :); have q1717 := (Oom.Push.maxi _ _ _ _ (Nat.le_trans q1710 (Oom.Push.cLog _ _ q1708)) (Nat.le_trans q1716
     (Oom.Push.cLog _ _ q1714)) :); have q1718 := (Oom.Push.add _ _ _ _ (Oom.Push.mul _ _ _ _ (Nat.le_refl 16) q1717) (Nat.le_refl 1) :); have q1719 := (Oom.Push.add _ _ _ _ (Nat.le_refl (0 + 0 + 0 + 0)) q1718 :);
     have q1720 := (Oom.Push.add _ _ _ _ q1719 (Nat.le_refl (0 + 0 + 2 * width Bool)) :); (Oom.Push.add _ _ _ _ q1720 (Nat.le_refl 1) :) :); have q1722 := (Oom.Push.mul _ _ _ _ (Nat.le_refl (Nat.card (Fin w))) (peak_le q1721) :);
     have q1723 := (@Oom.sum_bound (Fin w) (Fintype.ofFinite (Fin w)) (fun (i : Fin w) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 16) * max (span fun
     (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => (s.1.width q1702).val) (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) =>
     i.val) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1)) :); have q1724 := (@Eq.refl ℕ (@Finset.sum (Fin w) ℕ _ (@Finset.univ (Fin w)
     (Fintype.ofFinite (Fin w))) (fun (i : Fin w) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 16) * max (span fun (s : Key M.A w b × ((i : D) → Bool → Fin
     (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => (s.1.width q1702).val) (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => i.val) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1))) :); have q1725 := (Oom.eq_le (tally fun (i : Fin w) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 16) * max (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => (s.1.width q1702).val) (span fun
     (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => i.val) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat
     (nat_lit 1)) _ q1724 :); have q1726 := (Oom.Push.add _ _ _ _ (Nat.le_trans q1725 (Nat.le_trans q1723 q1722)) (Nat.le_refl (Nat.card (Fin w))) :); have q1727 := (Oom.Push.add _ _ _ _ (Oom.Push.add _ _ _ _ (Nat.le_refl 0) q1726)
     (Nat.le_refl 1) :); have q1728 := (Oom.Push.mul _ _ _ _ (Nat.le_refl (Nat.card Bool)) (peak_le (fun (q1703 : Bool) => q1727)) :); have q1729 := (@Oom.sum_bound Bool (Fintype.ofFinite Bool) (fun (i : Bool) => OfNat.ofNat
     (nat_lit 0) + ((tally fun (i : Fin w) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 16) * max (span fun (s : Key M.A w b × ((i : D) → Bool → Fin
     (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => (s.1.width q1702).val) (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => i.val) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin w)) + OfNat.ofNat (nat_lit 1)) :); have q1730 := (@Eq.refl ℕ (@Finset.sum Bool ℕ _ (@Finset.univ Bool
     (Fintype.ofFinite Bool)) (fun (i : Bool) => OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin w) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 16) * max
     (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => (s.1.width q1702).val) (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) =>
     i.val) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin w)) + OfNat.ofNat (nat_lit 1))) :); have q1731 := (Oom.eq_le
     (tally fun (i : Bool) => OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin w) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 16) * max (span fun
     (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => (s.1.width q1702).val) (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) =>
     i.val) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin w)) + OfNat.ofNat (nat_lit 1)) _ q1730 :);
     (Oom.Push.add _ _ _ _ (Nat.le_trans q1731 (Nat.le_trans q1729 q1728)) (Nat.le_refl (Nat.card Bool)) :)
   let q1735 := Oom.L (q6 * q1684)
   let q1736 := Oom.dot (Int.ofNat 1) q1735 q877
   let q1737 := Oom.dot (Int.ofNat 3) Oom.dotU q1736
   have q1746 := Oom.fuse_right _ _ _ _ _ _ q488 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1747 := Oom.fuse_left _ _ _ _ _ _ q1746 q1685 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1748 := Oom.fuse_cancel _ _ _ _ _ _ q1747 q1735 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1749 := Oom.fuse_both _ _ _ _ _ _ q1748 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1752 := Oom.fuse_right _ _ _ _ _ _ q152 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1753 := Oom.fuse_cancel _ _ _ _ _ _ q1752 q1735 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1754 := Oom.fuse_both _ _ _ _ _ _ q1753 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) rfl
   have q1757 := fun (q1734 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q1737 → Oom.Miss true q929 → False) (q1738 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1735 (Oom.dot
     (Int.ofNat 1) q1685 q303))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1735 Oom.dotZ)) → False) (q1739 : Oom.Miss false q146) (q1740 : Oom.Miss true q878) (q1741 : Oom.Miss true q929)
     (q1742 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q1688)) => have q1744 := (fun (q1743 : Oom.Miss true q1737) => q1734 q1739 q1740 q1743 q1741 :); have q1751 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 17) q877 rfl q1740 :);
     have q1756 := (fun (q1745 : Oom.Holds true q1737) => have q1750 := (Oom.fuse_pos _ _ _ _ _ _ q1749 rfl rfl rfl false _ q1742 q1745 :); have q1755 := (Oom.fuse_pos _ _ _ _ _ _ q1754 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1751 q1745 :); (q1738 q1750 q1755 :) :); (Oom.pivot _ _ q1744 q1756 :)
   let q1759 := Oom.L q5
   let q1760 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1759 (Oom.dot (Int.ofNat 1) q1735 Oom.dotZ))
   let q1762 := Oom.dot (Int.ofNat 1) q1759 q877
   have q1770 := Oom.fuse_left _ _ _ _ _ _ q152 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1771 := Oom.fuse_right _ _ _ _ _ _ q1770 q1735 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1772 := Oom.fuse_cancel _ _ _ _ _ _ q1771 q1759 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1773 := Oom.fuse_both _ _ _ _ _ _ q1772 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1776 := fun (q1758 : Oom.Miss false q1760 → False) (q1761 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q1762) → Oom.Miss true q929 → False) (q1763 : Oom.Miss false q146)
     (q1764 : Oom.Miss true q878) (q1765 : Oom.Miss true q1737) (q1766 : Oom.Miss true q929) => have q1768 := (fun (q1767 : Oom.Miss false q1760) => q1758 q1767 :); have q1775 := (fun (q1769 : Oom.Holds false q1760) =>
     have q1774 := (Oom.fuse_pos _ _ _ _ _ _ q1773 rfl rfl rfl true _ q1765 q1769 :); (q1761 q1763 q1764 q1774 q1766 :) :); (Oom.pivot _ _ q1768 q1775 :)
   have q1777 := Oom.fuse_right _ _ _ _ _ _ q199 q1735 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1778 := Oom.fuse_left _ _ _ _ _ _ q1777 (@Oom.L (@Finset.sum M.A ℕ _ (@Finset.univ M.A (Fintype.ofFinite M.A)) (fun (i : M.A) => (tally fun (i_1 : Bool) => OfNat.ofNat (nat_lit 0) + ((tally fun (i_2 : Fin w) => OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 16) * max (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) =>
     (s.1.width i).val) (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => i_2.val) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin w)) + OfNat.ofNat (nat_lit 1)) + Nat.card Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1779 := Oom.fuse_cancel _ _ _ _ _ _ q1778 q1759 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1780 := Oom.fuse_both _ _ _ _ _ _ q1779 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1781 := Oom.fuse_cancel _ _ _ _ _ _ q152 q1735 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1782 := Oom.fuse_cancel _ _ _ _ _ _ q1781 (@Oom.L (@Finset.sum M.A ℕ _ (@Finset.univ M.A (Fintype.ofFinite M.A)) (fun (i : M.A) => (tally fun (i_1 : Bool) => OfNat.ofNat (nat_lit 0) + ((tally fun (i_2 : Fin w) => OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 16) * max (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) =>
     (s.1.width i).val) (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => i_2.val) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin w)) + OfNat.ofNat (nat_lit 1)) + Nat.card Bool))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1783 := Oom.fuse_both _ _ _ _ _ _ q1782 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1784 := @Oom.sum_bound M.A (Fintype.ofFinite M.A) (fun (i : M.A) => (tally fun (i_1 : Bool) => OfNat.ofNat (nat_lit 0) + ((tally fun (i_2 : Fin w) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 16) * max (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => (s.1.width i).val) (span fun
     (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => i_2.val) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin w)) + OfNat.ofNat (nat_lit 1)) + Nat.card Bool)
   have q1785 := Oom.FM.Forward.toHolds _ (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum M.A ℕ _ (@Finset.univ M.A (Fintype.ofFinite M.A)) (fun (i : M.A) => (tally fun (i_1 : Bool) => OfNat.ofNat
     (nat_lit 0) + ((tally fun (i_2 : Fin w) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 16) * max (span fun (s : Key M.A w b × ((i : D) → Bool → Fin
     (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => (s.1.width i).val) (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => i_2.val) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin w)) + OfNat.ofNat (nat_lit 1)) + Nat.card Bool))) (Oom.dot (Int.ofNat 1) q1735 Oom.dotZ)))
     (Oom.Laws.L_leRow _ _ q1784)
   have q1786 := Oom.fuse_pos _ _ _ _ _ _ q1783 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1785
   have q1787 := Oom.fuse_neg _ _ _ _ _ _ q1780 rfl rfl rfl false false q1786
   have q1788 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) q1759 (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum M.A ℕ _ (@Finset.univ M.A (Fintype.ofFinite M.A)) (fun (i : M.A) => (tally
     fun (i_1 : Bool) => OfNat.ofNat (nat_lit 0) + ((tally fun (i_2 : Fin w) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 16) * max (span fun
     (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) => (s.1.width i).val) (span fun (s : Key M.A w b × ((i : D) → Bool → Fin (r.width i) → Bool) × (M.A → Bool → Fin w → Bool)) =>
     i_2.val) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin w)) + OfNat.ofNat
     (nat_lit 1)) + Nat.card Bool))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q5 _ (@Oom.eq_le q5 _ rfl)) q1787
   let q1790 := Oom.L q7
   let q1791 := Oom.dot (Int.ofNat 1) q1790 q877
   let q1792 := Oom.dot (Int.ofNat 2) Oom.dotU q1791
   have q1801 := Oom.fuse_left _ _ _ _ _ _ q1752 q1759 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1802 := Oom.fuse_cancel _ _ _ _ _ _ q1801 q1790 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1803 := Oom.fuse_both _ _ _ _ _ _ q1802 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1807 := fun (q1789 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q1792 → False) (q1793 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1790 (Oom.dot
     (Int.ofNat 1) q1759 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1790 q303)) → False) (q1794 : Oom.Miss false q146) (q1795 : Oom.Miss true q878) (q1796 : Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU q1762)) (q1797 : Oom.Miss true q929) => have q1799 := (fun (q1798 : Oom.Miss true q1792) => q1789 q1794 q1795 q1798 :); have q1806 := (fun (q1800 : Oom.Holds true q1792) =>
     have q1804 := (Oom.fuse_pos _ _ _ _ _ _ q1803 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1796 q1800 :); (q1793 q1804 (@Oom.fuse_pos _ _ _ _ q1792 q929 (@Oom.fuse_both _ _ _ _ q1791 q879
     (@Oom.fuse_cancel _ _ _ q303 q877 q879 q1746 q1790 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1797 q1800) :) :); (Oom.pivot _ _ q1799 q1806 :)
   let q1809 := Oom.L q8
   let q1810 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1809 (Oom.dot (Int.ofNat 1) q1790 Oom.dotZ))
   let q1812 := Oom.dot (Int.ofNat 1) q1809 q877
   let q1813 := Oom.dot (Int.ofNat 2) Oom.dotU q1812
   have q1820 := Oom.fuse_right _ _ _ _ _ _ q1770 q1790 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1821 := Oom.fuse_cancel _ _ _ _ _ _ q1820 q1809 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1822 := Oom.fuse_both _ _ _ _ _ _ q1821 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1825 := fun (q1808 : Oom.Miss false q1810 → False) (q1811 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q1813 → False) (q1814 : Oom.Miss false q146) (q1815 : Oom.Miss true q878) (q1816 : Oom.Miss true q1792) =>
     have q1818 := (fun (q1817 : Oom.Miss false q1810) => q1808 q1817 :); have q1824 := (fun (q1819 : Oom.Holds false q1810) => have q1823 := (Oom.fuse_pos _ _ _ _ _ _ q1822 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1816 q1819 :); (q1811 q1814 q1815 q1823 :) :); (Oom.pivot _ _ q1818 q1824 :)
   have q1826 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
   have q1827 := Oom.FM.Forward.lift2 (Oom.Miss false q1810) _ _ (And.left q1826) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q1418)
   let q1830 := Oom.dot (Int.ofNat 1) (Oom.L (4 * width SignType)) q877
   have q1838 := Oom.fuse_cancel _ _ _ _ _ _ q1770 (Oom.L (4 * width SignType)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1839 := Oom.fuse_both _ _ _ _ _ _ q1838 Oom.dotU (Int.ofNat 2) (Int.ofNat 3) (Int.ofNat 5) rfl
   have q1842 := fun (q1828 : Oom.Miss false (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) Oom.dotZ)) → False) (q1829 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q1813 → Oom.Miss true
     (Oom.dot (Int.ofNat 2) Oom.dotU q1830) → False) (q1831 : Oom.Miss false q146) (q1832 : Oom.Miss true q878) (q1833 : Oom.Miss true q1813) => have q1835 := (fun (q1834 : Oom.Miss false (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (4 * width SignType)) Oom.dotZ))) => q1828 q1834 :); have q1837 := (Oom.weaken true true (Int.ofNat 5) (Int.ofNat 17) q877 rfl q1832 :); have q1841 := (fun (q1836 : Oom.Holds false (Oom.dot (Int.ofNat 3) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) Oom.dotZ))) => have q1840 := (Oom.fuse_pos _ _ _ _ _ _ q1839 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1837 q1836 :);
     (q1829 q1831 q1832 q1833 q1840 :) :); (Oom.pivot _ _ q1835 q1841 :)
   have q1845 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4 * width SignType))
   have q1847 := fun (q1843 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L (width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ)))))
     (q1844 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) Oom.dotZ))) => And.left q1845 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
     (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1843) q1844
   have q1848 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1849 := Oom.fuse_left _ _ _ _ _ _ q1848 (Oom.L (width SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1850 := Oom.fuse_cancel _ _ _ _ _ _ q1849 (Oom.L (4 * width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1851 := Oom.fuse_both _ _ _ _ _ _ q1850 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q1852 := Oom.fuse_cancel _ _ _ _ _ _ q973 (Oom.L (width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1853 := Oom.fuse_both _ _ _ _ _ _ q1852 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1854 := Oom.fuse_neg _ _ _ _ _ _ q1853 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q978
   have q1855 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_sign)) q1854
   have q1856 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1857 := Oom.fuse_cancel _ _ _ _ _ _ q1856 (Oom.L (width SignType)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1858 := Oom.fuse_both _ _ _ _ _ _ q1857 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q1859 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1860 := Oom.fuse_both _ _ _ _ _ _ q1859 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q1861 := Oom.fuse_pos _ _ _ _ _ _ q1860 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 rfl 2 (@Eq.refl Bool true)))
   have q1862 := Oom.fuse_pos _ _ _ _ _ _ q1858 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1861 (Oom.FM.Forward.toHolds _ _ q1855)
   have q1863 := Oom.fuse_neg _ _ _ _ _ _ q1851 rfl rfl rfl false false q1862
   have q1864 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
   have q1865 := Oom.fuse_cancel _ _ _ _ _ _ q1864 (Oom.L (4 * width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1866 := Oom.fuse_both _ _ _ _ _ _ q1865 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 0) rfl
   have q1867 := Oom.fuse_neg _ _ _ _ _ _ q1866 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   let q1869 := Oom.L q9
   let q1870 := Oom.dot (Int.ofNat 1) q1869 q877
   let q1871 := Oom.dot (Int.ofNat 1) Oom.dotU q1870
   have q1880 := Oom.fuse_left _ _ _ _ _ _ q1752 q1809 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1881 := Oom.fuse_cancel _ _ _ _ _ _ q1880 q1869 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1882 := Oom.fuse_both _ _ _ _ _ _ q1881 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1884 := Oom.fuse_left _ _ _ _ _ _ q1752 (Oom.L (4 * width SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1885 := Oom.fuse_cancel _ _ _ _ _ _ q1884 q1869 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1886 := Oom.fuse_both _ _ _ _ _ _ q1885 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1889 := fun (q1868 : Oom.Miss false q146 → Oom.Miss true q1871 → Oom.Miss true q878 → False) (q1872 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1869 (Oom.dot
     (Int.ofNat 1) q1809 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1869 (Oom.dot (Int.ofNat 1) (Oom.L (4 * width SignType)) Oom.dotZ))) → False) (q1873 : Oom.Miss false q146)
     (q1874 : Oom.Miss true q878) (q1875 : Oom.Miss true q1813) (q1876 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q1830)) => have q1878 := (fun (q1877 : Oom.Miss true q1871) => q1868 q1873 q1877 q1874 :); have q1888 := (fun
     (q1879 : Oom.Holds true q1871) => have q1883 := (Oom.fuse_pos _ _ _ _ _ _ q1882 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1875 q1879 :); have q1887 := (Oom.fuse_pos _ _ _ _ _ _ q1886 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1876 q1879 :); (q1872 q1883 q1887 :) :); (Oom.pivot _ _ q1878 q1888 :)
   let q1891 := Oom.L q14
   let q1892 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1891 q18)
   have q1900 := Oom.fuse_right _ _ _ _ _ _ q152 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1901 := Oom.fuse_cancel _ _ _ _ _ _ q1900 q1891 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1902 := Oom.fuse_both _ _ _ _ _ _ q1901 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1905 := fun (q1890 : Oom.Miss false q1892 → False) (q1893 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1891 Oom.dotZ)) → Oom.Miss true q1871 → Oom.Miss true q878 → False) (q1894 : Oom.Miss false q146)
     (q1895 : Oom.Miss true q1871) (q1896 : Oom.Miss true q878) => have q1898 := (fun (q1897 : Oom.Miss false q1892) => q1890 q1897 :); have q1904 := (fun (q1899 : Oom.Holds false q1892) => have q1903 := (Oom.fuse_pos _ _ _ _ _ _ q1902
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1894 q1899 :); (q1893 q1903 q1895 q1896 :) :); (Oom.pivot _ _ q1898 q1904 :)
   have q1906 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q14))
   have q1907 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q13))
   have q1908 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q12))
   let q1909 := peak fun i => if M.edge i false = s then 0 else if M.edge i true = s then 0 else 0
   have q1910 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q6 * q1909))
   have q1915 := fun (q1911 : M.A) => have q1912 := (@Oom.ite_up (M.edge q1911 false = s) (Classical.propDecidable (M.edge q1911 false = s)) 0 (if M.edge q1911 true = s then 0 else 0) :); have q1913 := (@Oom.ite_up (M.edge q1911 true = s)
     (Classical.propDecidable (M.edge q1911 true = s)) 0 0 :); have q1914 := (Oom.Push.maxi _ _ _ _ (Nat.le_refl 0) (Nat.le_trans q1913 (Nat.le_refl (max 0 0))) :); (Nat.le_trans q1912 q1914 :)
   have q1916 := Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max 0 (max 0 0)))
   have q1917 := Oom.fuse_cancel _ _ _ _ _ _ q1097 (Oom.L (max 0 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1918 := Oom.fuse_both _ _ _ _ _ _ q1917 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1919 := Oom.fuse_neg _ _ _ _ _ _ q1918 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1102
   have q1920 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max 0 0))) q1919 q1919
   have q1921 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1922 := Oom.fuse_both _ _ _ _ _ _ q1921 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1923 := Oom.fuse_pos _ _ _ _ _ _ q1922 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1920)
   have q1924 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1925 := Oom.fuse_cancel _ _ _ _ _ _ q1924 (Oom.L (max 0 (max 0 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1926 := Oom.fuse_both _ _ _ _ _ _ q1925 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1927 := Oom.fuse_neg _ _ _ _ _ _ q1926 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1923
   have q1928 := Oom.fuse_cancel _ _ _ _ _ _ q1097 (Oom.L (max 0 (max 0 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1929 := Oom.fuse_both _ _ _ _ _ _ q1928 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1930 := Oom.fuse_neg _ _ _ _ _ _ q1929 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1102
   have q1931 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 (max 0 0))) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (max 0 (max 0 0))) (Oom.dot (Int.ofNat 1) (Oom.L (max 0 0)) Oom.dotZ)))) _ q1916 q1930 q1927
   have q1932 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L (max 0 (max 0 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1933 := Oom.fuse_both _ _ _ _ _ _ q1932 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1934 := Oom.fuse_pos _ _ _ _ _ _ q1933 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1931)
   have q1935 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L (max 0 (max 0 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1936 := Oom.fuse_cancel _ _ _ _ _ _ q1935 (Oom.L q1909) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1937 := Oom.fuse_both _ _ _ _ _ _ q1936 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1938 := Oom.fuse_neg _ _ _ _ _ _ q1937 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1934
   have q1939 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1909) (Oom.dot (Int.ofNat 1) (Oom.L (max 0 (max 0 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q1915)) q1938
   have q1940 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L q1909) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1941 := Oom.fuse_both _ _ _ _ _ _ q1940 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1942 := Oom.fuse_pos _ _ _ _ _ _ q1941 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1939)
   let q1943 := Oom.L (q6 * q1909)
   let q1944 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1943 Oom.dotZ)
   have q1945 := Oom.FM.Forward.constImp (Oom.Miss false q1944) _ q1942
   have q1946 := Oom.FM.Forward.lift2 (Oom.Miss false q1944) _ _ (And.right (And.right q1910)) (@Oom.FM.Forward.trivialImp _) q1945
   have q1947 := Oom.fuse_cancel _ _ _ _ _ _ q152 q1943 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1948 := Oom.fuse_both _ _ _ _ _ _ q1947 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1949 := Oom.fuse_pos _ _ _ _ _ _ q1948 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1946)
   have q1950 := Oom.fuse_left _ _ _ _ _ _ q199 q1943 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1951 := @Oom.L (@Finset.sum M.A ℕ _ (@Finset.univ M.A (Fintype.ofFinite M.A)) (fun i => if M.edge i false = s then 0 else if M.edge i true = s then 0 else 0))
   have q1952 := Oom.fuse_cancel _ _ _ _ _ _ q1950 q1951 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1953 := Oom.fuse_both _ _ _ _ _ _ q1952 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1954 := Oom.fuse_neg _ _ _ _ _ _ q1953 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1949
   have q1955 := @Oom.sum_bound M.A (Fintype.ofFinite M.A) (fun i => if M.edge i false = s then 0 else if M.edge i true = s then 0 else 0)
   have q1956 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1951 (Oom.dot (Int.ofNat 1) q1943 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1955) q1954
   have q1957 := Oom.fuse_cancel _ _ _ _ _ _ q152 q1951 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1958 := Oom.fuse_both _ _ _ _ _ _ q1957 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1959 := Oom.fuse_pos _ _ _ _ _ _ q1958 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1956)
   have q1960 := Oom.fuse_left _ _ _ _ _ _ q199 q1951 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1961 := Oom.L q11
   have q1962 := Oom.fuse_cancel _ _ _ _ _ _ q1960 q1961 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1963 := Oom.fuse_both _ _ _ _ _ _ q1962 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1964 := Oom.fuse_neg _ _ _ _ _ _ q1963 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1959
   have q1965 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1961 (Oom.dot (Int.ofNat 1) q1951 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q11 _ (@Oom.eq_le q11 _ rfl)) q1964
   have q1966 := Oom.fuse_cancel _ _ _ _ _ _ q152 q1961 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1967 := Oom.fuse_both _ _ _ _ _ _ q1966 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1968 := Oom.fuse_pos _ _ _ _ _ _ q1967 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1965)
   have q1969 := Oom.fuse_left _ _ _ _ _ _ q199 q1961 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1970 := Oom.L q12
   have q1971 := Oom.fuse_cancel _ _ _ _ _ _ q1969 q1970 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1972 := Oom.fuse_both _ _ _ _ _ _ q1971 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1973 := Oom.fuse_neg _ _ _ _ _ _ q1972 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1968
   let q1974 := peak fun i => tally fun i_1 => if r.edge i i_1 = s then 0 else 0
   have q1975 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card D * q1974))
   have q1984 := fun (q1976 : D) => have q1979 := (fun (q1977 : Bool) => have q1978 := (@Oom.ite_up (r.edge q1976 q1977 = s) (Classical.propDecidable (r.edge q1976 q1977 = s)) 0 0 :); (Nat.le_trans q1978 (Nat.le_refl (max 0 0)) :) :);
     have q1980 := (Oom.Push.mul _ _ _ _ (Nat.le_refl (Nat.card Bool)) (peak_le q1979) :); have q1981 := (@Oom.sum_bound Bool (Fintype.ofFinite Bool) (fun i => if r.edge q1976 i = s then 0 else 0) :); have q1982 := (@Eq.refl ℕ
     (@Finset.sum Bool ℕ _ (@Finset.univ Bool (Fintype.ofFinite Bool)) (fun i => if r.edge q1976 i = s then 0 else 0)) :); have q1983 := (Oom.eq_le (tally fun i => if r.edge q1976 i = s then 0 else 0) _ q1982 :);
     (Nat.le_trans q1983 (Nat.le_trans q1981 q1980) :)
   have q1985 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card Bool * max 0 0))
   have q1986 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool * max 0 0)) Oom.dotZ))) _ _ (And.right (And.right q1985)) (@Oom.FM.Forward.trivialImp _)
     (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q1921 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false
     (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1920)))
   have q1987 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L (Nat.card Bool * max 0 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1988 := Oom.fuse_both _ _ _ _ _ _ q1987 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1989 := Oom.fuse_pos _ _ _ _ _ _ q1988 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1986)
   have q1990 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L (Nat.card Bool * max 0 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1991 := Oom.fuse_cancel _ _ _ _ _ _ q1990 (Oom.L q1974) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1992 := Oom.fuse_both _ _ _ _ _ _ q1991 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1993 := Oom.fuse_neg _ _ _ _ _ _ q1992 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1989
   have q1994 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1974) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool * max 0 0)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
     (peak_le q1984)) q1993
   have q1995 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L q1974) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1996 := Oom.fuse_both _ _ _ _ _ _ q1995 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1997 := Oom.fuse_pos _ _ _ _ _ _ q1996 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1994)
   let q1998 := Oom.L (Nat.card D * q1974)
   let q1999 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1998 Oom.dotZ)
   have q2000 := Oom.FM.Forward.constImp (Oom.Miss false q1999) _ q1997
   have q2001 := Oom.FM.Forward.lift2 (Oom.Miss false q1999) _ _ (And.right (And.right q1975)) (@Oom.FM.Forward.trivialImp _) q2000
   have q2002 := Oom.fuse_cancel _ _ _ _ _ _ q152 q1998 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2003 := Oom.fuse_both _ _ _ _ _ _ q2002 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q2004 := Oom.fuse_pos _ _ _ _ _ _ q2003 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2001)
   have q2005 := Oom.fuse_left _ _ _ _ _ _ q199 q1998 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2006 := @Oom.L (@Finset.sum D ℕ _ (@Finset.univ D (Fintype.ofFinite D)) (fun i => tally fun i_1 => if r.edge i i_1 = s then 0 else 0))
   have q2007 := Oom.fuse_cancel _ _ _ _ _ _ q2005 q2006 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2008 := Oom.fuse_both _ _ _ _ _ _ q2007 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2009 := Oom.fuse_neg _ _ _ _ _ _ q2008 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2004
   have q2010 := @Oom.sum_bound D (Fintype.ofFinite D) (fun i => tally fun i_1 => if r.edge i i_1 = s then 0 else 0)
   have q2011 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2006 (Oom.dot (Int.ofNat 1) q1998 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2010) q2009
   have q2012 := Oom.fuse_cancel _ _ _ _ _ _ q152 q2006 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2013 := Oom.fuse_both _ _ _ _ _ _ q2012 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q2014 := Oom.fuse_pos _ _ _ _ _ _ q2013 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2011)
   have q2015 := Oom.fuse_left _ _ _ _ _ _ q199 q2006 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2016 := Oom.fuse_cancel _ _ _ _ _ _ q2015 (Oom.L q10) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2017 := Oom.fuse_both _ _ _ _ _ _ q2016 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2018 := Oom.fuse_neg _ _ _ _ _ _ q2017 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2014
   have q2019 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q10) (Oom.dot (Int.ofNat 1) q2006 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q10 _ (@Oom.eq_le q10 _ rfl)) q2018
   have q2020 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L q10) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2021 := Oom.fuse_both _ _ _ _ _ _ q2020 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2022 := Oom.fuse_pos _ _ _ _ _ _ q2021 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2019)
   have q2023 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1970 Oom.dotZ))) _ q2022
   have q2024 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1970 (Oom.dot (Int.ofNat 1) q1961 Oom.dotZ)))) _ _ (And.right q1908) q1973 q2023
   have q2025 := Oom.fuse_cancel _ _ _ _ _ _ q152 q1970 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2026 := Oom.fuse_both _ _ _ _ _ _ q2025 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q2027 := Oom.fuse_pos _ _ _ _ _ _ q2026 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2024)
   have q2028 := Oom.fuse_left _ _ _ _ _ _ q199 q1970 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2029 := Oom.L q13
   have q2030 := Oom.fuse_cancel _ _ _ _ _ _ q2028 q2029 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2031 := Oom.fuse_both _ _ _ _ _ _ q2030 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2032 := Oom.fuse_neg _ _ _ _ _ _ q2031 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2027
   have q2033 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2029 (Oom.dot (Int.ofNat 1) q1970 Oom.dotZ)))) _ _ (And.right q1907) q2032 (@Oom.FM.Forward.constImp _ _ q1410)
   have q2034 := Oom.fuse_cancel _ _ _ _ _ _ q152 q2029 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2035 := Oom.fuse_both _ _ _ _ _ _ q2034 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2036 := Oom.fuse_pos _ _ _ _ _ _ q2035 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2033)
   have q2037 := Oom.FM.Forward.constImp (Oom.Miss false q1892) _ q2036
   have q2038 := Oom.FM.Forward.lift2 (Oom.Miss false q1892) _ _ (And.right q1906) (@Oom.FM.Forward.trivialImp _) q2037
   let q2040 := Oom.L q15
   let q2041 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2040 (Oom.dot (Int.ofNat 1) q1869 Oom.dotZ))
   let q2043 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2040 q877)
   have q2050 := Oom.fuse_right _ _ _ _ _ _ q1770 q1869 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2051 := Oom.fuse_cancel _ _ _ _ _ _ q2050 q2040 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2052 := Oom.fuse_both _ _ _ _ _ _ q2051 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2055 := fun (q2039 : Oom.Miss false q2041 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1891 Oom.dotZ)) → False) (q2042 : Oom.Miss true q2043 → Oom.Miss true q878 → False) (q2044 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1891 Oom.dotZ))) (q2045 : Oom.Miss true q1871) (q2046 : Oom.Miss true q878) => have q2048 := (fun (q2047 : Oom.Miss false q2041) => q2039 q2047 q2044 :); have q2054 := (fun
     (q2049 : Oom.Holds false q2041) => have q2053 := (Oom.fuse_pos _ _ _ _ _ _ q2052 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2045 q2049 :); (q2042 q2053 q2046 :) :); (Oom.pivot _ _ q2048 q2054 :)
   have q2056 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q15))
   have q2066 := fun (q2057 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)) → False) (q2058 : Oom.Miss true q2043 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 65536) q877)) → False) (q2059 : Oom.Miss true q2043) (q2060 : Oom.Miss true q878) => have q2062 := (fun (q2061 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) =>
     q2057 q2061 :); have q2065 := (fun (q2063 : Oom.Holds false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) => q2058 q2059 (@Oom.fuse_pos _ _ _ _ _ q878 (@Oom.fuse_both _ _ _ _ _ q877
     (@Oom.fuse_cancel _ _ _ q877 _ q877 q1770 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2060 q2063) :); (Oom.pivot _ _ q2062 q2065 :)
   have q2067 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 65536) 16 (@Eq.refl Bool true)
   let q2069 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q16) q877)
   have q2075 := Oom.fuse_left _ _ _ _ _ _ q1752 q2040 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2076 := Oom.fuse_cancel _ _ _ _ _ _ q2075 (Oom.L q16) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2077 := Oom.fuse_both _ _ _ _ _ _ q2076 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2079 := Oom.fuse_left _ _ _ _ _ _ q1752 (Oom.L 65536) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2080 := Oom.fuse_cancel _ _ _ _ _ _ q2079 (Oom.L q16) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2081 := Oom.fuse_both _ _ _ _ _ _ q2080 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2085 := fun (q2068 : Oom.Miss true q2069 → False) (q2070 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q16) (Oom.dot (Int.ofNat 1) q2040 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q16) (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ))) → False) (q2071 : Oom.Miss true q2043) (q2072 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 65536) q877))) => have q2083 := (fun (q2074 : Oom.Holds true q2069) => have q2078 := (Oom.fuse_pos _ _ _ _ _ _ q2077 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2071 q2074 :);
     have q2082 := (Oom.fuse_pos _ _ _ _ _ _ q2081 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2072 q2074 :); (q2070 q2078 q2082 :) :); (Oom.pivot _ _ (fun (q2073 : Oom.Miss true q2069) => q2068 q2073) q2083 :)
   have q2089 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q16))
   have q2092 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
   have q2094 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
   have q2099 := fun (q2096 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1735 (Oom.dot (Int.ofNat 1) q1685 q303)))) (q2097 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1735 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q6 q1684 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1735 _ _ _ (@Oom.Order.step _ _ q299 q1685 _ q303 rfl) rfl) q2096) q2097
   have q2102 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1642 + Nat.card Bool))
   have q2106 := fun (q2103 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1643 (Oom.dot (Int.ofNat 1) q1621 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))))) (q2104 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1643 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1642)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1643 _ _ _
     (@Oom.Order.step _ _ _ q1621 _ _ rfl) rfl) q2103) q2104
   have q2108 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1620))
   have q2110 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1572))
   have q2114 := fun (q2111 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1545 (Oom.dot (Int.ofNat 1) q1520 (Oom.dot (Int.ofNat 1) q982 Oom.dotZ))))) (q2112 : Oom.Miss false q1549) => And.left
     (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1544)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1545 _ _ _ (@Oom.Order.step _ _ q982 q1520 _ _ rfl) rfl) q2111) q2112
   have q2116 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1519))
   have q2119 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1355))
   have q2123 := fun (q2120 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1326 (Oom.dot (Int.ofNat 1) q1300 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ))))) (q2121 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1326 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1325)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1326 _ _ _
     (@Oom.Order.step _ _ _ q1300 _ _ rfl) rfl) q2120) q2121
   have q2127 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1218 + 1)))
   have q2130 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1106 + 1)))
   let q2140 := Oom.dot (Int.ofNat 6) Oom.dotU q389
   let q2141 := Oom.dot (Int.ofNat 6) Oom.dotU q392
   let q2142 := Oom.dot (Int.ofNat 14) Oom.dotU q395
   have q2154 := fun (q2138 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q2139 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q146 → Oom.Miss true q2140 → Oom.Miss true q2141 → Oom.Miss true q2142 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q398) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q401) → False :))
     (q2143 : Oom.Miss false q146) (q2144 : Oom.Miss true q304) (q2145 : Oom.Miss true q306) (q2146 : Oom.Miss true q308) (q2147 : Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU q309)) (q2148 : Oom.Miss true (Oom.dot
     (Int.negSucc 3) Oom.dotU q310)) => have q2150 := (fun (q2149 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q2138 q2149 :); have q2153 := (fun (q2151 : (Oom.Holds false
     (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q2139 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q268 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
     (@Eq.refl ℤ (Int.negSucc 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2151) q2143 (@Oom.fuse_pos _ _ _ q2140 _ q304 (@Oom.fuse_both _ _ _ q389 _ q303
     (@Oom.fuse_cancel _ _ _ q303 _ q303 q488 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2144 q2151) (@Oom.fuse_pos _ _ _ q2141 _ q306 (@Oom.fuse_both _ _ _ q392 _ q305
     (@Oom.fuse_cancel _ _ _ q305 _ q305 q494 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2145 q2151) (@Oom.fuse_pos _ _ _ q2142 _ q308 (@Oom.fuse_both _ _ _ q395 _ q307
     (@Oom.fuse_cancel _ _ _ q307 _ q307 q500 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2146 q2151) (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q398 _ q309
     (@Oom.fuse_cancel _ _ _ q309 _ q309 q506 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2147 q2151) (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q401 _ q310
     (@Oom.fuse_cancel _ _ _ q310 _ q310 q512 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2148 q2151) :); (Oom.pivot _ _ q2150 q2153 :)
   let q2156 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q676 Oom.dotZ)
   have q2168 := Oom.fuse_cancel _ _ _ _ _ _ q152 q676 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2169 := Oom.fuse_both _ _ _ _ _ _ q2168 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2171 := Oom.fuse_cancel _ _ _ _ _ _ q489 q676 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2172 := Oom.fuse_both _ _ _ _ _ _ q2171 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q2174 := Oom.fuse_cancel _ _ _ _ _ _ q495 q676 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2175 := Oom.fuse_both _ _ _ _ _ _ q2174 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q2177 := Oom.fuse_cancel _ _ _ _ _ _ q501 q676 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2178 := Oom.fuse_both _ _ _ _ _ _ q2177 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q2181 := Oom.fuse_cancel _ _ _ _ _ _ q483 q676 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2182 := Oom.fuse_both _ _ _ _ _ _ q2181 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q2184 := Oom.fuse_cancel _ _ _ _ _ _ q507 q676 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2185 := Oom.fuse_both _ _ _ _ _ _ q2184 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q2187 := Oom.fuse_cancel _ _ _ _ _ _ q513 q676 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2188 := Oom.fuse_both _ _ _ _ _ _ q2187 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q2192 := fun (q2155 : Oom.Miss false q2156 → False) (q2157 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q680 → Oom.Miss false q146 → Oom.Miss true q681 → Oom.Miss true q683 → Oom.Miss true q685 → Oom.Miss true q687 → Oom.Miss true q689 → Oom.Miss true (Oom.dot
     (Int.ofNat 16) Oom.dotU q690) → False :)) (q2158 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q2159 : Oom.Miss false q146) (q2160 : Oom.Miss true q2140)
     (q2161 : Oom.Miss true q2141) (q2162 : Oom.Miss true q2142) (q2163 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q398)) (q2164 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q401)) => have q2166 := (fun
     (q2165 : Oom.Miss false q2156) => q2155 q2165 :); have q2180 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 17) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ :) rfl q2158 :); have q2191 := (fun
     (q2167 : Oom.Holds false q2156) => have q2170 := (Oom.fuse_pos _ _ _ _ _ _ q2169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2167 :);
     have q2173 := (Oom.fuse_pos _ _ _ _ _ _ q2172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2160 q2167 :); have q2176 := (Oom.fuse_pos _ _ _ _ _ _ q2175 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2161 q2167 :); have q2179 := (Oom.fuse_pos _ _ _ _ _ _ q2178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2162 q2167 :); have q2183 := (Oom.fuse_pos _ _ _ _ _ _ q2182
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2158 q2167 :); have q2186 := (Oom.fuse_pos _ _ _ _ _ _ q2185 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2163 q2167 :);
     have q2189 := (Oom.fuse_pos _ _ _ _ _ _ q2188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2164 q2167 :); (q2157 q2180 q2170 q2159 q2183 q2173 q2176 q2179 q2186 q2189 :) :); (Oom.pivot _ _ q2166 q2191 :)
   have q2193 := Oom.fuse_left _ _ _ _ _ _ q199 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2194 := Oom.fuse_left _ _ _ _ _ _ q2193 q607 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2195 := Oom.fuse_cancel _ _ _ _ _ _ q2194 q676 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2196 := Oom.fuse_both _ _ _ _ _ _ q2195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2197 := Oom.fuse_left _ _ _ _ _ _ q199 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2198 := Oom.fuse_left _ _ _ _ _ _ q2197 q449 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2199 := Oom.fuse_cancel _ _ _ _ _ _ q2198 q533 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2200 := Oom.fuse_both _ _ _ _ _ _ q2199 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2201 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + q6)))
   have q2202 := Oom.fuse_cancel _ _ _ _ _ _ q523 q382 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2203 := Oom.fuse_both _ _ _ _ _ _ q2202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2204 := Oom.fuse_neg _ _ _ _ _ _ q2203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q528
   have q2205 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q382 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q2201 q2204
   have q2206 := Oom.fuse_cancel _ _ _ _ _ _ q152 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2207 := Oom.fuse_both _ _ _ _ _ _ q2206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2208 := Oom.fuse_pos _ _ _ _ _ _ q2207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2205)
   have q2209 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2210 := Oom.fuse_pos _ _ _ _ _ _ q2209 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2208 (Oom.FM.Forward.toHolds _ _ q530)
   have q2211 := Oom.fuse_neg _ _ _ _ _ _ q2200 rfl rfl rfl false false q2210
   have q2212 := Oom.FM.Forward.lift3 _ _ _ _ q605 q2211 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ q386 _ _ (@Oom.fuse_both _ _ _ q385 _ _ q2206 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2205))) (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ q452 q450 _ q477 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q530)))
   have q2213 := Oom.fuse_cancel _ _ _ _ _ _ q152 q533 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2214 := Oom.fuse_both _ _ _ _ _ _ q2213 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2215 := Oom.fuse_pos _ _ _ _ _ _ q2214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2212)
   have q2216 := Oom.fuse_both _ _ _ _ _ _ q638 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2217 := Oom.fuse_pos _ _ _ _ _ _ q2216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2215 (Oom.FM.Forward.toHolds _ _ q673)
   have q2218 := Oom.fuse_neg _ _ _ _ _ _ q2196 rfl rfl rfl false false q2217
   have q2219 := Oom.FM.Forward.lift3 _ _ _ _ q747 q2218 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ q537 _ _ (@Oom.fuse_both _ _ _ q536 _ _ q2213 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2212))) (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ q610 q608 _ q635 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q673)))
   let q2225 := Oom.dot (Int.negSucc 3) Oom.dotU q989
   let q2226 := Oom.dot (Int.ofNat 1) q278 q189
   let q2227 := Oom.dot (Int.negSucc 4) Oom.dotU q2226
   have q2237 := Oom.fuse_cancel _ _ _ _ _ _ q1002 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2238 := Oom.fuse_both _ _ _ _ _ _ q2237 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) rfl
   have q2240 := Oom.fuse_cancel _ _ _ _ _ _ q244 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2241 := Oom.fuse_both _ _ _ _ _ _ q2240 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2246 := fun (q2223 : Oom.Miss false q283 → False) (q2224 : Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q185 → Oom.Miss true q228 → Oom.Miss false q190 → Oom.Miss true q2225 → Oom.Miss true q2227 → Oom.Miss true q257 → False) (q2228 : Oom.Miss false q146) (q2229 : Oom.Miss true (Oom.dot
     (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q2230 : Oom.Miss true q227) (q2231 : Oom.Miss true q228) (q2232 : Oom.Miss false q190) (q2233 : Oom.Miss true q257) => have q2236 := (Oom.weaken true true
     (Int.negSucc 5) (Int.negSucc 3) q184 rfl q2230 :); have q2244 := (fun (q2235 : Oom.Holds false q283) => have q2239 := (Oom.fuse_pos _ _ _ _ _ _ q2238 rfl rfl rfl true _ q2230 q2235 :);
     have q2242 := (Oom.fuse_pos _ _ _ _ _ _ q2241 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2235 :); (q2224 q2228 q2229 q2236 q2231 q2232 q2239 q2242 q2233 :) :);
     (Oom.pivot _ _ (fun (q2234 : Oom.Miss false q283) => q2223 q2234) q2244 :)
   let q2249 := Oom.dot (Int.negSucc 0) q278 q189
   let q2250 := Oom.dot (Int.negSucc 9) Oom.dotU q2249
   let q2251 := Oom.dot (Int.negSucc 0) q278 q193
   let q2252 := Oom.dot (Int.negSucc 9) Oom.dotU q2251
   let q2253 := Oom.dot (Int.negSucc 0) q278 Oom.dotZ
   let q2254 := Oom.dot (Int.negSucc 1) Oom.dotU q2253
   let q2255 := Oom.dot (Int.negSucc 0) q278 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   let q2256 := Oom.dot (Int.ofNat 0) Oom.dotU q2255
   have q2269 := Oom.fuse_cancel _ _ _ _ _ _ q360 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2270 := Oom.fuse_cancel _ _ _ _ _ _ q2269 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2271 := Oom.fuse_both _ _ _ _ _ _ q2270 Oom.dotU (Int.negSucc 9) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q2273 := Oom.fuse_cancel _ _ _ _ _ _ q1002 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2274 := Oom.fuse_both _ _ _ _ _ _ q2273 Oom.dotU (Int.negSucc 1) (Int.negSucc 3) (Int.negSucc 5) rfl
   have q2276 := Oom.fuse_cancel _ _ _ _ _ _ q1009 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2277 := Oom.fuse_both _ _ _ _ _ _ q2276 Oom.dotU (Int.ofNat 0) (Int.negSucc 3) (Int.negSucc 3) rfl
   have q2281 := fun (q2247 : Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q185 → Oom.Miss true q228 → Oom.Miss true q280 → False)
     (q2248 : Oom.Miss false q190 → Oom.Miss false q146 → Oom.Miss true q2250 → Oom.Miss true q2252 → Oom.Miss true q2254 → Oom.Miss true q2256 → Oom.Miss true q2225 → Oom.Miss true q2227 → Oom.Miss true q257 → Oom.Miss true (Oom.dot
     (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q2257 : Oom.Miss false q146) (q2258 : Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q2259 : Oom.Miss true q185) (q2260 : Oom.Miss true q228) (q2261 : Oom.Miss false q190) (q2262 : Oom.Miss true q2225) (q2263 : Oom.Miss true q2227) (q2264 : Oom.Miss true q257) => have q2266 := (Oom.weaken true true (Int.negSucc 13)
     (Int.negSucc 3) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q2258 :); have q2267 := (fun (q2265 : Oom.Miss true q280) => q2247 q2257 q2266 q2259 q2260 q2265 :); have q2280 := (fun (q2268 : Oom.Holds true q280) =>
     have q2272 := (Oom.fuse_pos _ _ _ _ _ _ q2271 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2268 :); have q2275 := (Oom.fuse_pos _ _ _ _ _ _ q2274 rfl rfl rfl true _ q2259 q2268 :);
     have q2278 := (Oom.fuse_pos _ _ _ _ _ _ q2277 rfl rfl rfl true _ q2260 q2268 :); (q2248 q2261 q2257 q2272 (@Oom.fuse_pos _ _ _ q2252 q280 _ (@Oom.fuse_both _ _ _ q2251 q279 _ (@Oom.fuse_cancel _ _ _ q193 q184 _ q248 q278 _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2266 q2268) q2275 q2278 q2262 q2263 q2264 q2258 :) :); (Oom.pivot _ _ q2267 q2280 :)
   let q2283 := Oom.dot (Int.ofNat 1) q299 q189
   let q2284 := Oom.dot (Int.ofNat 1) q299 q193
   let q2285 := Oom.dot (Int.negSucc 3) Oom.dotU q305
   let q2286 := Oom.dot (Int.negSucc 3) Oom.dotU q990
   let q2288 := Oom.dot (Int.negSucc 0) q299 q189
   let q2289 := Oom.dot (Int.negSucc 0) Oom.dotU q2288
   have q2301 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2302 := Oom.fuse_right _ _ _ _ _ _ q2301 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2303 := Oom.fuse_cancel _ _ _ _ _ _ q2302 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2304 := Oom.fuse_both _ _ _ _ _ _ q2303 Oom.dotU (Int.negSucc 13) (Int.negSucc 3) (Int.negSucc 9) rfl
   have q2306 := Oom.fuse_left _ _ _ _ _ _ q237 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2307 := Oom.fuse_right _ _ _ _ _ _ q2306 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2308 := Oom.fuse_cancel _ _ _ _ _ _ q2307 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2309 := Oom.fuse_both _ _ _ _ _ _ q2308 Oom.dotU (Int.negSucc 13) (Int.negSucc 3) (Int.negSucc 9) rfl
   have q2311 := Oom.fuse_right _ _ _ _ _ _ q237 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2312 := Oom.fuse_cancel _ _ _ _ _ _ q2311 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2313 := Oom.fuse_both _ _ _ _ _ _ q2312 Oom.dotU (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 0) rfl
   have q2318 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2319 := Oom.fuse_right _ _ _ _ _ _ q2318 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2320 := Oom.fuse_cancel _ _ _ _ _ _ q2319 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2321 := Oom.fuse_both _ _ _ _ _ _ q2320 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 4) rfl
   have q2323 := Oom.fuse_cancel _ _ _ _ _ _ q1124 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2324 := Oom.fuse_both _ _ _ _ _ _ q2323 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 4) rfl
   have q2328 := fun (q2282 : Oom.Miss false q190 → Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU q2283) → Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU q2284) → Oom.Miss true (Oom.dot
     (Int.negSucc 5) Oom.dotU q303) → Oom.Miss true q2285 → Oom.Miss true q2286 → False) (q2287 : Oom.Miss false q301 → Oom.Miss false q190 → Oom.Miss false q2289 → Oom.Miss false q146 → Oom.Miss true q257 → Oom.Miss true (Oom.dot
     (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q2225 → False) (q2290 : Oom.Miss false q190) (q2291 : Oom.Miss false q146) (q2292 : Oom.Miss true q2250) (q2293 : Oom.Miss true q2252)
     (q2294 : Oom.Miss true q2254) (q2295 : Oom.Miss true q2256) (q2296 : Oom.Miss true q2225) (q2297 : Oom.Miss true q2227) (q2298 : Oom.Miss true q257) (q2299 : Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) => have q2316 := (fun (q2300 : Oom.Miss true q2286) => have q2305 := (Oom.fuse_neg _ _ _ _ _ _ q2304 rfl rfl rfl true _ q2292 q2300 :);
     have q2310 := (Oom.fuse_neg _ _ _ _ _ _ q2309 rfl rfl rfl true _ q2293 q2300 :); have q2314 := (Oom.fuse_neg _ _ _ _ _ _ q2313 rfl rfl rfl true _ q2295 q2300 :); (q2282 q2290 q2291 q2305 q2310 (@Oom.fuse_neg _ _ _ _ q2286 q2254
     (@Oom.fuse_both _ _ _ q303 q990 q2253 (@Oom.fuse_cancel _ _ _ _ q989 q2253 q1136 q299 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2294 q2300) q2314 q2300 :) :);
     have q2325 := (Oom.weaken true true (Int.negSucc 4) (Int.negSucc 3) q989 rfl q2296 :); have q2327 := (fun (q2317 : Oom.Holds true q2286) => have q2322 := (Oom.fuse_pos _ _ _ _ _ _ q2321 rfl rfl rfl false _ q2297 q2317 :);
     have q2326 := (Oom.fuse_pos _ _ _ _ _ _ q2324 rfl rfl rfl false _ q2325 q2317 :); (q2287 q2326 q2290 q2322 q2291 q2298 q2299 q2296 :) :); (Oom.pivot _ _ q2316 q2327 :)
   let q2331 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q189
   let q2332 := Oom.dot (Int.ofNat 17) Oom.dotU q2331
   let q2333 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q2283
   let q2334 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q2284
   let q2335 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q990
   have q2346 := Oom.fuse_left _ _ _ _ _ _ q2318 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2347 := Oom.fuse_cancel _ _ _ _ _ _ q2346 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2348 := Oom.fuse_both _ _ _ _ _ _ q2347 Oom.dotU (Int.ofNat 6) (Int.negSucc 19) (Int.negSucc 13) rfl
   have q2350 := Oom.fuse_left _ _ _ _ _ _ q247 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2351 := Oom.fuse_left _ _ _ _ _ _ q2350 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2352 := Oom.fuse_cancel _ _ _ _ _ _ q2351 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2353 := Oom.fuse_both _ _ _ _ _ _ q2352 Oom.dotU (Int.ofNat 6) (Int.negSucc 19) (Int.negSucc 13) rfl
   have q2355 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2356 := Oom.fuse_both _ _ _ _ _ _ q2355 Oom.dotU (Int.negSucc 0) (Int.negSucc 19) (Int.negSucc 0) rfl
   have q2359 := Oom.fuse_cancel _ _ _ _ _ _ q2318 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2360 := Oom.fuse_both _ _ _ _ _ _ q2359 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q2362 := Oom.fuse_cancel _ _ _ _ _ _ q488 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2363 := Oom.fuse_both _ _ _ _ _ _ q2362 Oom.dotU (Int.ofNat 14) (Int.negSucc 19) (Int.negSucc 5) rfl
   have q2365 := Oom.fuse_cancel _ _ _ _ _ _ q494 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2366 := Oom.fuse_both _ _ _ _ _ _ q2365 Oom.dotU (Int.ofNat 16) (Int.negSucc 19) (Int.negSucc 3) rfl
   have q2368 := Oom.fuse_cancel _ _ _ _ _ _ q1061 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2369 := Oom.fuse_both _ _ _ _ _ _ q2368 Oom.dotU (Int.ofNat 16) (Int.negSucc 19) (Int.negSucc 3) rfl
   have q2373 := fun (q2329 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q2330 : (Oom.Miss false q190 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q146 → Oom.Miss true q2332 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q2333) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q2334) → Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU q389) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q392) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q2335) → False :)) (q2336 : Oom.Miss false q190) (q2337 : Oom.Miss false q146) (q2338 : Oom.Miss true
     (Oom.dot (Int.negSucc 13) Oom.dotU q2283)) (q2339 : Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU q2284)) (q2340 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU q303)) (q2341 : Oom.Miss true q2285) (q2342 : Oom.Miss true q2286) =>
     have q2344 := (fun (q2343 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q2329 q2343 :); have q2358 := (Oom.weaken true false (Int.negSucc 2)
     (Int.negSucc 0) q189 rfl q2336 :); have q2372 := (fun (q2345 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => have q2349 := (Oom.fuse_pos _ _ _ _ _ _ q2348
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2338 q2345 :); have q2354 := (Oom.fuse_pos _ _ _ _ _ _ q2353 rfl rfl rfl true _ q2339 q2345 :); have q2357 := (Oom.fuse_pos _ _ _ _ _ _ q2356 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2345 :); have q2361 := (Oom.fuse_pos _ _ _ _ _ _ q2360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2358 q2345 :);
     have q2364 := (Oom.fuse_pos _ _ _ _ _ _ q2363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2340 q2345 :); have q2367 := (Oom.fuse_pos _ _ _ _ _ _ q2366 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2341 q2345 :); have q2370 := (Oom.fuse_pos _ _ _ _ _ _ q2369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2342 q2345 :);
     (q2330 q2336 q2357 q2337 q2361 q2349 q2354 q2364 q2367 q2370 :) :); (Oom.pivot _ _ q2344 q2372 :)
   let q2375 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q382 Oom.dotZ)
   let q2377 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q382 q189)
   let q2378 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q382 q2331)
   let q2379 := Oom.dot (Int.negSucc 0) q382 q2333
   let q2380 := Oom.dot (Int.negSucc 0) q382 q2334
   let q2381 := Oom.dot (Int.negSucc 0) q382 q2335
   have q2394 := Oom.fuse_both _ _ _ _ _ _ q2206 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2396 := Oom.fuse_cancel _ _ _ _ _ _ q2318 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2397 := Oom.fuse_both _ _ _ _ _ _ q2396 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2399 := Oom.fuse_left _ _ _ _ _ _ q2318 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2400 := Oom.fuse_cancel _ _ _ _ _ _ q2399 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2401 := Oom.fuse_both _ _ _ _ _ _ q2400 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q2403 := Oom.fuse_left _ _ _ _ _ _ q2346 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2404 := Oom.fuse_cancel _ _ _ _ _ _ q2403 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2405 := Oom.fuse_both _ _ _ _ _ _ q2404 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q2407 := Oom.fuse_left _ _ _ _ _ _ q2351 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2408 := Oom.fuse_cancel _ _ _ _ _ _ q2407 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2409 := Oom.fuse_both _ _ _ _ _ _ q2408 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q2411 := Oom.fuse_left _ _ _ _ _ _ q1061 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2412 := Oom.fuse_cancel _ _ _ _ _ _ q2411 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2413 := Oom.fuse_both _ _ _ _ _ _ q2412 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q2417 := fun (q2374 : Oom.Miss false q2375 → False) (q2376 : (Oom.Miss false q386 → Oom.Miss false q190 → Oom.Miss false q2377 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q146 → Oom.Miss true q2378 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q2379) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q2380) → Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU q390) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q393) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q2381) → False :)) (q2382 : Oom.Miss false q190) (q2383 : (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q2384 : Oom.Miss false q146) (q2385 : Oom.Miss true q2332) (q2386 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q2333)) (q2387 : Oom.Miss true
     (Oom.dot (Int.ofNat 6) Oom.dotU q2334)) (q2388 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q389)) (q2389 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q392)) (q2390 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q2335)) =>
     have q2392 := (fun (q2391 : Oom.Miss false q2375) => q2374 q2391 :); have q2416 := (fun (q2393 : Oom.Holds false q2375) => have q2395 := (Oom.fuse_pos _ _ _ _ _ _ q2394 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2393 :); have q2398 := (Oom.fuse_pos _ _ _ _ _ _ q2397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2382 q2393 :);
     have q2402 := (Oom.fuse_pos _ _ _ _ _ _ q2401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2385 q2393 :); have q2406 := (Oom.fuse_pos _ _ _ _ _ _ q2405 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2386 q2393 :); have q2410 := (Oom.fuse_pos _ _ _ _ _ _ q2409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2387 q2393 :); have q2414 := (Oom.fuse_pos _ _ _ _ _ _ q2413
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2390 q2393 :); (q2376 q2395 q2382 q2398 q2383 q2384 q2402 q2406 q2410 (@Oom.fuse_pos _ _ _ _ q2375 _ (@Oom.fuse_both _ _ _ q390 _ q389
     (@Oom.fuse_cancel _ _ _ q389 _ q389 q489 q382 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2388 q2393) (@Oom.fuse_pos _ _ _ _ q2375 _ (@Oom.fuse_both _ _ _ q393 _ q392
     (@Oom.fuse_cancel _ _ _ q392 _ q392 q495 q382 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2389 q2393) q2414 :) :); (Oom.pivot _ _ q2392 q2416 :)
   let q2419 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q449 q189)
   have q2435 := Oom.fuse_right _ _ _ _ _ _ q152 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2436 := Oom.fuse_cancel _ _ _ _ _ _ q2435 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2437 := Oom.fuse_both _ _ _ _ _ _ q2436 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2439 := Oom.fuse_left _ _ _ _ _ _ q2435 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2440 := Oom.fuse_cancel _ _ _ _ _ _ q2439 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2441 := Oom.fuse_both _ _ _ _ _ _ q2440 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2443 := Oom.fuse_left _ _ _ _ _ _ q2435 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2444 := Oom.fuse_left _ _ _ _ _ _ q2443 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2445 := Oom.fuse_cancel _ _ _ _ _ _ q2444 q449 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2446 := Oom.fuse_both _ _ _ _ _ _ q2445 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q2448 := Oom.fuse_left _ _ _ _ _ _ q2435 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2449 := Oom.fuse_left _ _ _ _ _ _ q2448 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2450 := Oom.fuse_left _ _ _ _ _ _ q2449 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2451 := Oom.fuse_cancel _ _ _ _ _ _ q2450 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2452 := Oom.fuse_both _ _ _ _ _ _ q2451 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q2454 := Oom.fuse_right _ _ _ _ _ _ q247 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2455 := Oom.fuse_left _ _ _ _ _ _ q2454 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2456 := Oom.fuse_left _ _ _ _ _ _ q2455 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2457 := Oom.fuse_left _ _ _ _ _ _ q2456 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2458 := Oom.fuse_cancel _ _ _ _ _ _ q2457 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2459 := Oom.fuse_both _ _ _ _ _ _ q2458 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q2461 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2462 := Oom.fuse_left _ _ _ _ _ _ q2461 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2463 := Oom.fuse_left _ _ _ _ _ _ q2462 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2464 := Oom.fuse_left _ _ _ _ _ _ q2463 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2465 := Oom.fuse_cancel _ _ _ _ _ _ q2464 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2466 := Oom.fuse_both _ _ _ _ _ _ q2465 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q2468 := Oom.fuse_cancel _ _ _ _ _ _ q247 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2469 := Oom.fuse_left _ _ _ _ _ _ q2468 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2470 := Oom.fuse_left _ _ _ _ _ _ q2469 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2471 := Oom.fuse_left _ _ _ _ _ _ q2470 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2472 := Oom.fuse_cancel _ _ _ _ _ _ q2471 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2473 := Oom.fuse_both _ _ _ _ _ _ q2472 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q2475 := Oom.fuse_left _ _ _ _ _ _ q2461 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2476 := Oom.fuse_left _ _ _ _ _ _ q2475 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2477 := Oom.fuse_left _ _ _ _ _ _ q2476 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2478 := Oom.fuse_left _ _ _ _ _ _ q2477 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2479 := Oom.fuse_cancel _ _ _ _ _ _ q2478 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2480 := Oom.fuse_both _ _ _ _ _ _ q2479 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q2484 := fun (q2418 : Oom.Miss false q2419 → False) (q2420 : (Oom.Miss false q386 → Oom.Miss false q452 → Oom.Miss false q454 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q146 → Oom.Miss true q455 → Oom.Miss true q457 → Oom.Miss true q459 → Oom.Miss true q461 → Oom.Miss true q463 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q464) → False :))
     (q2421 : Oom.Miss false q386) (q2422 : Oom.Miss false q190) (q2423 : Oom.Miss false q2377) (q2424 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :))
     (q2425 : Oom.Miss false q146) (q2426 : Oom.Miss true q2378) (q2427 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q2379)) (q2428 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q2380)) (q2429 : Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU q390)) (q2430 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q393)) (q2431 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q2381)) => have q2433 := (fun (q2432 : Oom.Miss false q2419) => q2418 q2432 :);
     have q2483 := (fun (q2434 : Oom.Holds false q2419) => have q2438 := (Oom.fuse_pos _ _ _ _ _ _ q2437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2422 q2434 :); have q2442 := (Oom.fuse_pos _ _ _ _ _ _ q2441
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2423 q2434 :); have q2447 := (Oom.fuse_pos _ _ _ _ _ _ q2446 rfl rfl rfl true _ q2426 q2434 :);
     have q2453 := (Oom.fuse_pos _ _ _ _ _ _ q2452 rfl rfl rfl true _ q2427 q2434 :); have q2460 := (Oom.fuse_pos _ _ _ _ _ _ q2459 rfl rfl rfl true _ q2428 q2434 :);
     have q2467 := (Oom.fuse_pos _ _ _ _ _ _ q2466 rfl rfl rfl true _ q2429 q2434 :); have q2474 := (Oom.fuse_pos _ _ _ _ _ _ q2473 rfl rfl rfl true _ q2430 q2434 :);
     have q2481 := (Oom.fuse_pos _ _ _ _ _ _ q2480 rfl rfl rfl true _ q2431 q2434 :); (q2420 q2421 q2438 q2442 q2424 q2425 q2447 q2453 q2460 q2467 q2474 q2481 :) :); (Oom.pivot _ _ q2433 q2483 :)
   have q2485 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + w)))
   let q2489 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q2288)
   let q2490 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q193
   let q2491 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q989
   have q2502 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 6)
   have q2503 := Oom.fuse_cancel _ _ _ _ _ _ q2502 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2504 := Oom.fuse_both _ _ _ _ _ _ q2503 Oom.dotU (Int.ofNat 14) (Int.negSucc 19) (Int.negSucc 0) rfl
   have q2507 := Oom.fuse_left _ _ _ _ _ _ q2318 q299 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2508 := Oom.fuse_cancel _ _ _ _ _ _ q2507 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2509 := Oom.fuse_both _ _ _ _ _ _ q2508 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q2512 := Oom.fuse_both _ _ _ _ _ _ q2359 Oom.dotU (Int.ofNat 6) (Int.negSucc 19) (Int.negSucc 13) rfl
   have q2514 := Oom.fuse_cancel _ _ _ _ _ _ q2350 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2515 := Oom.fuse_both _ _ _ _ _ _ q2514 Oom.dotU (Int.ofNat 6) (Int.negSucc 19) (Int.negSucc 13) rfl
   have q2517 := Oom.fuse_cancel _ _ _ _ _ _ q247 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2518 := Oom.fuse_both _ _ _ _ _ _ q2517 Oom.dotU (Int.ofNat 16) (Int.negSucc 19) (Int.negSucc 3) rfl
   have q2520 := Oom.fuse_cancel _ _ _ _ _ _ q1060 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2521 := Oom.fuse_both _ _ _ _ _ _ q2520 Oom.dotU (Int.ofNat 16) (Int.negSucc 19) (Int.negSucc 3) rfl
   have q2525 := fun (q2487 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q2488 : (Oom.Miss false q301 → Oom.Miss false q190 → Oom.Miss false q2289 → Oom.Miss true
     (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q146 → Oom.Miss true q2489 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q2331) → Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU q2490) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q2491) → False :))
     (q2492 : Oom.Miss false q301) (q2493 : Oom.Miss false q190) (q2494 : Oom.Miss false q2289) (q2495 : Oom.Miss false q146) (q2496 : Oom.Miss true q257) (q2497 : Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) (q2498 : Oom.Miss true q2225) => have q2500 := (fun (q2499 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q2487 q2499 :);
     have q2506 := (Oom.weaken true false (Int.negSucc 2) (Int.negSucc 0) q2288 rfl q2494 :); have q2511 := (Oom.weaken true false (Int.negSucc 13) (Int.negSucc 0) q189 rfl q2493 :); have q2524 := (fun (q2501 : (Oom.Holds false (Oom.dot
     (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => have q2505 := (Oom.fuse_pos _ _ _ _ _ _ q2504 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q2501 :); have q2510 := (Oom.fuse_pos _ _ _ _ _ _ q2509 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2506 q2501 :); have q2513 := (Oom.fuse_pos _ _ _ _ _ _ q2512 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2511 q2501 :); have q2516 := (Oom.fuse_pos _ _ _ _ _ _ q2515 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2496 q2501 :);
     have q2519 := (Oom.fuse_pos _ _ _ _ _ _ q2518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2497 q2501 :); have q2522 := (Oom.fuse_pos _ _ _ _ _ _ q2521 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2498 q2501 :); (q2488 q2492 q2493 q2494 q2505 q2495 q2510 q2513 q2516 q2519 q2522 :) :); (Oom.pivot _ _ q2500 q2524 :)
   have q2541 := Oom.fuse_right _ _ _ _ _ _ q2318 q299 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2542 := Oom.fuse_cancel _ _ _ _ _ _ q2541 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2543 := Oom.fuse_both _ _ _ _ _ _ q2542 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2545 := Oom.fuse_left _ _ _ _ _ _ q2541 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2546 := Oom.fuse_cancel _ _ _ _ _ _ q2545 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2547 := Oom.fuse_both _ _ _ _ _ _ q2546 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q2549 := Oom.fuse_cancel _ _ _ _ _ _ q2318 q299 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2550 := Oom.fuse_left _ _ _ _ _ _ q2549 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2551 := Oom.fuse_cancel _ _ _ _ _ _ q2550 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2552 := Oom.fuse_both _ _ _ _ _ _ q2551 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q2554 := Oom.fuse_cancel _ _ _ _ _ _ q2350 q299 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2555 := Oom.fuse_left _ _ _ _ _ _ q2554 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2556 := Oom.fuse_cancel _ _ _ _ _ _ q2555 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2557 := Oom.fuse_both _ _ _ _ _ _ q2556 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q2559 := Oom.fuse_cancel _ _ _ _ _ _ q1060 q299 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2560 := Oom.fuse_left _ _ _ _ _ _ q2559 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2561 := Oom.fuse_cancel _ _ _ _ _ _ q2560 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2562 := Oom.fuse_both _ _ _ _ _ _ q2561 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q2565 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q2567 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q2572 := fun (q2526 : Oom.Miss false q383 → False) (q2527 : (Oom.Miss false q386 → Oom.Miss false q190 → Oom.Miss false q2377 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q146 → Oom.Miss true q2378 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q2379) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q2380) → Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU q390) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q393) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q2381) → False :)) (q2528 : Oom.Miss false q301) (q2529 : Oom.Miss false q190)
     (q2530 : Oom.Miss false q2289) (q2531 : (Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q2532 : Oom.Miss false q146) (q2533 : Oom.Miss true q2489) (q2534 : Oom.Miss true
     (Oom.dot (Int.ofNat 6) Oom.dotU q2331)) (q2535 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q2490)) (q2536 : (Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) :)) (q2537 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q2491)) => have q2564 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 14) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ :) rfl q2531 :);
     have q2570 := (fun (q2539 : Oom.Holds false q383) => have q2540 := (Oom.fuse_pos _ _ _ _ _ _ q415 rfl rfl rfl false _ q2528 q2539 :); have q2544 := (Oom.fuse_pos _ _ _ _ _ _ q2543 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2530 q2539 :); have q2548 := (Oom.fuse_pos _ _ _ _ _ _ q2547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2533 q2539 :);
     have q2553 := (Oom.fuse_pos _ _ _ _ _ _ q2552 rfl rfl rfl true _ q2534 q2539 :); have q2558 := (Oom.fuse_pos _ _ _ _ _ _ q2557 rfl rfl rfl true _ q2535 q2539 :);
     have q2563 := (Oom.fuse_pos _ _ _ _ _ _ q2562 rfl rfl rfl true _ q2537 q2539 :); have q2566 := (Oom.fuse_pos _ _ _ _ _ _ q2565 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2531 q2539 :);
     have q2568 := (Oom.fuse_pos _ _ _ _ _ _ q2567 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2536 q2539 :); (q2527 q2540 q2529 q2544 q2564 q2532 q2548 q2553 q2558 q2566 q2568 q2563 :) :);
     (Oom.pivot _ _ (fun (q2538 : Oom.Miss false q383) => q2526 q2538) q2570 :)
   let q2578 := Oom.dot (Int.negSucc 0) Oom.dotU q2253
   let q2579 := Oom.dot (Int.negSucc 0) Oom.dotU q2249
   have q2587 := Oom.fuse_cancel _ _ _ _ _ _ q2301 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2588 := Oom.fuse_both _ _ _ _ _ _ q2587 Oom.dotU (Int.negSucc 4) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q2594 := Oom.fuse_cancel _ _ _ _ _ _ q243 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2595 := Oom.fuse_both _ _ _ _ _ _ q2594 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q2597 := Oom.fuse_cancel _ _ _ _ _ _ q2350 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2598 := Oom.fuse_both _ _ _ _ _ _ q2597 Oom.dotU (Int.negSucc 9) (Int.negSucc 3) (Int.negSucc 13) rfl
   have q2601 := Oom.fuse_cancel _ _ _ _ _ _ q2318 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2602 := Oom.fuse_both _ _ _ _ _ _ q2601 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 4) rfl
   have q2605 := Oom.fuse_cancel _ _ _ _ _ _ q247 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2606 := Oom.fuse_both _ _ _ _ _ _ q2605 Oom.dotU (Int.ofNat 0) (Int.negSucc 3) (Int.negSucc 3) rfl
   have q2610 := fun (q2576 : Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q185 → Oom.Miss true q187 → Oom.Miss false q190 → Oom.Miss true q230 → Oom.Miss true q2225 → Oom.Miss true q2227 → False)
     (q2577 : Oom.Miss false q190 → Oom.Miss false q2578 → Oom.Miss false q2579 → Oom.Miss false q146 → Oom.Miss true q2252 → Oom.Miss true q2256 → False) (q2580 : Oom.Miss false q146) (q2581 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q2582 : Oom.Miss true q185) (q2583 : Oom.Miss true q187) (q2584 : Oom.Miss false q190) (q2585 : Oom.Miss true q230) => have q2589 := (Oom.weaken true false (Int.negSucc 0)
     (Int.negSucc 0) q189 rfl q2584 :); have q2592 := (fun (q2586 : Oom.Miss true q2225) => have q2590 := (Oom.fuse_neg _ _ _ _ _ _ q2588 rfl rfl rfl true _ q2589 q2586 :); (q2576 q2580 q2581 q2582 q2583 q2584 q2585 q2586 q2590 :) :);
     have q2599 := (Oom.weaken true true (Int.negSucc 13) (Int.negSucc 9) q193 rfl q2585 :); have q2603 := (Oom.weaken true false (Int.negSucc 4) (Int.negSucc 0) q189 rfl q2584 :); have q2607 := (Oom.weaken true true (Int.negSucc 3)
     (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q2581 :); have q2609 := (fun (q2593 : Oom.Holds true q2225) => have q2596 := (Oom.fuse_pos _ _ _ _ _ _ q2595 rfl rfl rfl false _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q2593 :); have q2600 := (Oom.fuse_pos _ _ _ _ _ _ q2598 rfl rfl rfl true _ q2599 q2593 :); have q2604 := (Oom.fuse_pos _ _ _ _ _ _ q2602 rfl rfl rfl false _ q2603 q2593 :);
     have q2608 := (Oom.fuse_pos _ _ _ _ _ _ q2606 rfl rfl rfl true _ q2607 q2593 :); (q2577 q2584 q2596 q2604 q2580 q2600 q2608 :) :); (Oom.pivot _ _ q2592 q2609 :)
   let q2612 := Oom.dot (Int.ofNat 0) Oom.dotU q989
   have q2626 := Oom.fuse_both _ _ _ _ _ _ q2597 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 9) rfl
   have q2628 := Oom.fuse_cancel _ _ _ _ _ _ q218 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2629 := Oom.fuse_both _ _ _ _ _ _ q2628 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2633 := Oom.fuse_both _ _ _ _ _ _ q2601 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 9) rfl
   have q2636 := Oom.fuse_both _ _ _ _ _ _ q2605 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2640 := fun (q2611 : Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q185 → Oom.Miss true q187 → False)
     (q2613 : Oom.Miss false q190 → Oom.Miss false q146 → Oom.Miss true q2250 → Oom.Miss true q2252 → Oom.Miss true q2254 → Oom.Miss true q2256 → Oom.Miss true q2225 → Oom.Miss true q2227 → Oom.Miss true q257 → Oom.Miss true (Oom.dot
     (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q2614 : Oom.Miss false q146) (q2615 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q2616 : Oom.Miss true q185) (q2617 : Oom.Miss true q187) (q2618 : Oom.Miss false q190) (q2619 : Oom.Miss true q230) (q2620 : Oom.Miss true q2225) (q2621 : Oom.Miss true q2227) => have q2623 := (Oom.weaken true true (Int.negSucc 13)
     (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q2615 :); have q2624 := (fun (q2622 : Oom.Miss false q2612) => q2611 q2622 q2614 q2623 q2616 q2617 :); have q2631 := (Oom.weaken true true (Int.negSucc 13)
     (Int.negSucc 9) q193 rfl q2619 :); have q2632 := (Oom.weaken true true (Int.negSucc 3) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q2615 :); have q2634 := (Oom.weaken true false (Int.negSucc 9)
     (Int.negSucc 0) q189 rfl q2618 :); have q2639 := (fun (q2625 : Oom.Holds false q2612) => have q2627 := (Oom.fuse_pos _ _ _ _ _ _ q2626 rfl rfl rfl true _ q2619 q2625 :); have q2630 := (Oom.fuse_pos _ _ _ _ _ _ q2629 rfl rfl rfl true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q2625 :); have q2635 := (Oom.fuse_pos _ _ _ _ _ _ q2633 rfl rfl rfl true _ q2634 q2625 :); have q2637 := (Oom.fuse_pos _ _ _ _ _ _ q2636 rfl rfl rfl true _ q2615 q2625 :);
     (q2613 q2618 q2614 q2635 q2627 q2630 q2637 q2620 q2621 q2631 q2632 :) :); (Oom.pivot _ _ q2624 q2639 :)
   have q2656 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.negSucc 4) (Int.negSucc 0) (Int.negSucc 5) rfl
   have q2660 := fun (q2641 : Oom.Miss false q301 → Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q185 → Oom.Miss true q187 → False)
     (q2642 : Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q304 → Oom.Miss true q306 → Oom.Miss true q308 → Oom.Miss true (Oom.dot (Int.negSucc 4) Oom.dotU q309) → False) (q2643 : Oom.Miss false q2612)
     (q2644 : Oom.Miss false q146) (q2645 : Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q2646 : Oom.Miss true q185) (q2647 : Oom.Miss true q187) => have q2649 := (fun
     (q2648 : Oom.Miss false q301) => q2641 q2648 q2643 q2644 q2645 q2646 q2647 :); have q2652 := (Oom.weaken true true (Int.negSucc 14) (Int.negSucc 13) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q2645 :);
     have q2654 := (Oom.weaken true true (Int.negSucc 6) (Int.negSucc 5) q184 rfl q2646 :); have q2657 := (Oom.weaken true true (Int.negSucc 5) (Int.negSucc 4) q186 rfl q2647 :); have q2659 := (fun (q2650 : Oom.Holds false q301) =>
     have q2651 := (Oom.fuse_pos _ _ _ _ _ _ q320 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2650 :); have q2653 := (Oom.fuse_pos _ _ _ _ _ _ q338 rfl rfl rfl true _ q2652 q2650 :);
     have q2655 := (Oom.fuse_pos _ _ _ _ _ _ q324 rfl rfl rfl true _ q2654 q2650 :); have q2658 := (Oom.fuse_pos _ _ _ _ _ _ q2656 rfl rfl rfl true _ q2657 q2650 :); (q2642 q2643 q2644 q2651 q2653 q2655 q2658 :) :);
     (Oom.pivot _ _ q2649 q2659 :)
   have q2675 := Oom.fuse_both _ _ _ _ _ _ q2517 Oom.dotU (Int.ofNat 6) (Int.negSucc 19) (Int.negSucc 13) rfl
   have q2677 := Oom.fuse_cancel _ _ _ _ _ _ q322 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2678 := Oom.fuse_both _ _ _ _ _ _ q2677 Oom.dotU (Int.ofNat 14) (Int.negSucc 19) (Int.negSucc 5) rfl
   have q2680 := Oom.fuse_cancel _ _ _ _ _ _ q327 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2681 := Oom.fuse_both _ _ _ _ _ _ q2680 Oom.dotU (Int.ofNat 15) (Int.negSucc 19) (Int.negSucc 4) rfl
   have q2685 := fun (q2661 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q2662 : (Oom.Miss false q301 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q345 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true q347 → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q348) → False :)) (q2663 : Oom.Miss false q301) (q2664 : Oom.Miss false q2612) (q2665 : Oom.Miss false q146) (q2666 : Oom.Miss true (Oom.dot
     (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q2667 : Oom.Miss true q185) (q2668 : Oom.Miss true q187) => have q2670 := (fun (q2669 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q2661 q2669 :); have q2673 := (Oom.weaken true false (Int.negSucc 2) (Int.negSucc 0) q300 rfl q2663 :); have q2684 := (fun (q2671 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => have q2672 := (Oom.fuse_pos _ _ _ _ _ _ q362 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2671 :);
     have q2674 := (Oom.fuse_pos _ _ _ _ _ _ q367 rfl rfl rfl true _ q2673 q2671 :); have q2676 := (Oom.fuse_pos _ _ _ _ _ _ q2675 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2666 q2671 :);
     have q2679 := (Oom.fuse_pos _ _ _ _ _ _ q2678 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2667 q2671 :); have q2682 := (Oom.fuse_pos _ _ _ _ _ _ q2681 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2668 q2671 :); (q2662 q2663 q2672 q2664 q2665 q2674 q2676 q2679 q2682 :) :); (Oom.pivot _ _ q2670 q2684 :)
   have q2704 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q2709 := fun (q2686 : Oom.Miss false q383 → False) (q2687 : (Oom.Miss false q386 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q388 → Oom.Miss true q391 → Oom.Miss true q394 → Oom.Miss true q397 → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q399) → False :))
     (q2688 : Oom.Miss false q301) (q2689 : (Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q2690 : Oom.Miss false q2612) (q2691 : Oom.Miss false q146) (q2692 : Oom.Miss true q345)
     (q2693 : (Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) :)) (q2694 : Oom.Miss true q347) (q2695 : Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU q348)) => have q2701 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 6) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ :) rfl q2689 :); have q2707 := (fun (q2697 : Oom.Holds false q383) =>
     have q2698 := (Oom.fuse_pos _ _ _ _ _ _ q415 rfl rfl rfl false _ q2688 q2697 :); have q2699 := (Oom.fuse_pos _ _ _ _ _ _ q419 rfl rfl rfl true _ q2692 q2697 :);
     have q2700 := (Oom.fuse_pos _ _ _ _ _ _ q432 rfl rfl rfl true _ q2694 q2697 :); have q2702 := (Oom.fuse_pos _ _ _ _ _ _ q424 rfl rfl rfl true _ q2689 q2697 :);
     have q2703 := (Oom.fuse_pos _ _ _ _ _ _ q428 rfl rfl rfl true _ q2693 q2697 :); have q2705 := (Oom.fuse_pos _ _ _ _ _ _ q2704 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2695 q2697 :);
     (q2687 q2698 q2701 q2690 q2691 q2699 q2702 q2703 q2700 q2705 :) :); (Oom.pivot _ _ (fun (q2696 : Oom.Miss false q383) => q2686 q2696) q2707 :)
   have q2732 := fun (q2710 : Oom.Miss false q450 → False) (q2711 : (Oom.Miss false q386 → Oom.Miss false q452 → Oom.Miss false q454 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q455 → Oom.Miss true q457 → Oom.Miss true q459 → Oom.Miss true q461 → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q462) → False :))
     (q2712 : Oom.Miss false q386) (q2713 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q2714 : Oom.Miss false q2612) (q2715 : Oom.Miss false q146) (q2716 : Oom.Miss true q388)
     (q2717 : Oom.Miss true q391) (q2718 : Oom.Miss true q394) (q2719 : Oom.Miss true q397) (q2720 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q399)) => have q2730 := (fun (q2722 : Oom.Holds false q450) =>
     have q2723 := (Oom.fuse_pos _ _ _ _ _ _ q477 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2722 :); have q2724 := (Oom.fuse_pos _ _ _ _ _ _ q481 rfl rfl rfl false _ q2712 q2722 :);
     have q2725 := (Oom.fuse_pos _ _ _ _ _ _ q486 rfl rfl rfl true _ q2716 q2722 :); have q2726 := (Oom.fuse_pos _ _ _ _ _ _ q492 rfl rfl rfl true _ q2717 q2722 :);
     have q2727 := (Oom.fuse_pos _ _ _ _ _ _ q498 rfl rfl rfl true _ q2718 q2722 :); have q2728 := (Oom.fuse_pos _ _ _ _ _ _ q504 rfl rfl rfl true _ q2719 q2722 :); (q2711 q2712 q2723 q2724 q2713 q2714 q2715 q2725 q2726 q2727 q2728
     (@Oom.fuse_pos _ _ _ _ q450 _ (@Oom.fuse_both _ _ _ q462 _ q399 q509 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2720 q2722) :) :);
     (Oom.pivot _ _ (fun (q2721 : Oom.Miss false q450) => q2710 q2721) q2730 :)
   have q2756 := fun (q2733 : Oom.Miss false q534 → Oom.Miss false q386 → Oom.Miss false q452 → False) (q2734 : (Oom.Miss false q537 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q539 → Oom.Miss true q541 → Oom.Miss true q543 → Oom.Miss true q545 → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q546) → False :))
     (q2735 : Oom.Miss false q386) (q2736 : Oom.Miss false q452) (q2737 : Oom.Miss false q454) (q2738 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :))
     (q2739 : Oom.Miss false q2612) (q2740 : Oom.Miss false q146) (q2741 : Oom.Miss true q455) (q2742 : Oom.Miss true q457) (q2743 : Oom.Miss true q459) (q2744 : Oom.Miss true q461) (q2745 : Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU q462)) => have q2747 := (fun (q2746 : Oom.Miss false q534) => q2733 q2746 q2735 q2736 :); have q2755 := (fun (q2748 : Oom.Holds false q534) =>
     have q2749 := (Oom.fuse_pos _ _ _ _ _ _ q566 rfl rfl rfl false _ q2737 q2748 :); have q2750 := (Oom.fuse_pos _ _ _ _ _ _ q571 rfl rfl rfl true _ q2741 q2748 :);
     have q2751 := (Oom.fuse_pos _ _ _ _ _ _ q576 rfl rfl rfl true _ q2742 q2748 :); have q2752 := (Oom.fuse_pos _ _ _ _ _ _ q581 rfl rfl rfl true _ q2743 q2748 :);
     have q2753 := (Oom.fuse_pos _ _ _ _ _ _ q586 rfl rfl rfl true _ q2744 q2748 :); (q2734 q2749 q2738 q2739 q2740 q2750 q2751 q2752 q2753 (@Oom.fuse_pos _ _ _ _ q534 _ (@Oom.fuse_both _ _ _ q546 _ q462 q590 _ _ _ _ rfl)
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2745 q2748) :) :); (Oom.pivot _ _ q2747 q2755 :)
   have q2779 := fun (q2757 : Oom.Miss false q608 → False) (q2758 : (Oom.Miss false q537 → Oom.Miss false q610 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q612 → Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q613 → Oom.Miss true q615 → Oom.Miss true q617 → Oom.Miss true q619 → Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU q620) → False :)) (q2759 : Oom.Miss false q537) (q2760 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q2761 : Oom.Miss false q2612)
     (q2762 : Oom.Miss false q146) (q2763 : Oom.Miss true q539) (q2764 : Oom.Miss true q541) (q2765 : Oom.Miss true q543) (q2766 : Oom.Miss true q545) (q2767 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q546)) => have q2777 := (fun
     (q2769 : Oom.Holds false q608) => have q2770 := (Oom.fuse_pos _ _ _ _ _ _ q635 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2769 :); have q2771 := (Oom.fuse_pos _ _ _ _ _ _ q639 rfl rfl rfl false _ q2759 q2769 :);
     have q2772 := (Oom.fuse_pos _ _ _ _ _ _ q643 rfl rfl rfl true _ q2763 q2769 :); have q2773 := (Oom.fuse_pos _ _ _ _ _ _ q647 rfl rfl rfl true _ q2764 q2769 :);
     have q2774 := (Oom.fuse_pos _ _ _ _ _ _ q651 rfl rfl rfl true _ q2765 q2769 :); have q2775 := (Oom.fuse_pos _ _ _ _ _ _ q655 rfl rfl rfl true _ q2766 q2769 :); (q2758 q2759 q2770 q2760 q2771 q2761 q2762 q2772 q2773 q2774 q2775
     (@Oom.fuse_pos _ _ _ _ q608 _ (@Oom.fuse_both _ _ _ q620 _ q546 q658 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2767 q2769) :) :);
     (Oom.pivot _ _ (fun (q2768 : Oom.Miss false q608) => q2757 q2768) q2777 :)
   have q2803 := fun (q2780 : Oom.Miss false q677 → Oom.Miss false q537 → Oom.Miss false q610 → False) (q2781 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q680 → Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q681 → Oom.Miss true q683 → Oom.Miss true q685 → Oom.Miss true q687 → Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU q688) → False :)) (q2782 : Oom.Miss false q537) (q2783 : Oom.Miss false q610) (q2784 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :))
     (q2785 : Oom.Miss false q612) (q2786 : Oom.Miss false q2612) (q2787 : Oom.Miss false q146) (q2788 : Oom.Miss true q613) (q2789 : Oom.Miss true q615) (q2790 : Oom.Miss true q617) (q2791 : Oom.Miss true q619) (q2792 : Oom.Miss true
     (Oom.dot (Int.ofNat 15) Oom.dotU q620)) => have q2794 := (fun (q2793 : Oom.Miss false q677) => q2780 q2793 q2782 q2783 :); have q2802 := (fun (q2795 : Oom.Holds false q677) =>
     have q2796 := (Oom.fuse_pos _ _ _ _ _ _ q708 rfl rfl rfl false _ q2785 q2795 :); have q2797 := (Oom.fuse_pos _ _ _ _ _ _ q713 rfl rfl rfl true _ q2788 q2795 :);
     have q2798 := (Oom.fuse_pos _ _ _ _ _ _ q718 rfl rfl rfl true _ q2789 q2795 :); have q2799 := (Oom.fuse_pos _ _ _ _ _ _ q723 rfl rfl rfl true _ q2790 q2795 :);
     have q2800 := (Oom.fuse_pos _ _ _ _ _ _ q728 rfl rfl rfl true _ q2791 q2795 :); (q2781 q2784 q2796 q2786 q2787 q2797 q2798 q2799 q2800 (@Oom.fuse_pos _ _ _ _ q677 _ (@Oom.fuse_both _ _ _ q688 _ q620 q732 _ _ _ _ rfl)
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2792 q2795) :) :); (Oom.pivot _ _ q2794 q2802 :)
   have q2825 := fun (q2804 : Oom.Miss false q751 → False) (q2805 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q753 → Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q755 → Oom.Miss true q757 → Oom.Miss true q759 → Oom.Miss true q761 → Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU q762) → False :)) (q2806 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q2807 : Oom.Miss false q680) (q2808 : Oom.Miss false q2612)
     (q2809 : Oom.Miss false q146) (q2810 : Oom.Miss true q681) (q2811 : Oom.Miss true q683) (q2812 : Oom.Miss true q685) (q2813 : Oom.Miss true q687) (q2814 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q688)) => have q2823 := (fun
     (q2816 : Oom.Holds false q751) => have q2817 := (Oom.fuse_pos _ _ _ _ _ _ q778 rfl rfl rfl false _ q2807 q2816 :); have q2818 := (Oom.fuse_pos _ _ _ _ _ _ q782 rfl rfl rfl true _ q2810 q2816 :);
     have q2819 := (Oom.fuse_pos _ _ _ _ _ _ q786 rfl rfl rfl true _ q2811 q2816 :); have q2820 := (Oom.fuse_pos _ _ _ _ _ _ q790 rfl rfl rfl true _ q2812 q2816 :);
     have q2821 := (Oom.fuse_pos _ _ _ _ _ _ q794 rfl rfl rfl true _ q2813 q2816 :); (q2805 q2806 q2817 q2808 q2809 q2818 q2819 q2820 q2821 (@Oom.fuse_pos _ _ _ _ q751 _ (@Oom.fuse_both _ _ _ q762 _ q688 q797 _ _ _ _ rfl)
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2814 q2816) :) :); (Oom.pivot _ _ (fun (q2815 : Oom.Miss false q751) => q2804 q2815) q2823 :)
   have q2846 := fun (q2826 : (Oom.Miss false q811 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q753 → False :))
     (q2827 : Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q814 → Oom.Miss true q816 → Oom.Miss true q818 → Oom.Miss true q820 → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q821) → False) (q2828 : (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q2829 : Oom.Miss false q753) (q2830 : Oom.Miss false q2612) (q2831 : Oom.Miss false q146) (q2832 : Oom.Miss true q755) (q2833 : Oom.Miss true q757)
     (q2834 : Oom.Miss true q759) (q2835 : Oom.Miss true q761) (q2836 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q762)) => have q2838 := (fun (q2837 : Oom.Miss false q811) => q2826 q2837 q2828 q2829 :); have q2845 := (fun
     (q2839 : Oom.Holds false q811) => have q2840 := (Oom.fuse_pos _ _ _ _ _ _ q839 rfl rfl rfl true _ q2832 q2839 :); have q2841 := (Oom.fuse_pos _ _ _ _ _ _ q844 rfl rfl rfl true _ q2833 q2839 :);
     have q2842 := (Oom.fuse_pos _ _ _ _ _ _ q849 rfl rfl rfl true _ q2834 q2839 :); have q2843 := (Oom.fuse_pos _ _ _ _ _ _ q854 rfl rfl rfl true _ q2835 q2839 :); (q2827 q2830 q2831 q2840 q2841 q2842 q2843 (@Oom.fuse_pos _ _ _ _ q811 _
     (@Oom.fuse_both _ _ _ q821 _ q762 q858 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2836 q2839) :) :); (Oom.pivot _ _ q2838 q2845 :)
   have q2865 := fun (q2847 : Oom.Miss false q875 → False) (q2848 : Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q880 → Oom.Miss true q882 → Oom.Miss true q884 → Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU q885) → False) (q2849 : Oom.Miss false q2612) (q2850 : Oom.Miss false q146) (q2851 : Oom.Miss true q814) (q2852 : Oom.Miss true q816) (q2853 : Oom.Miss true q818) (q2854 : Oom.Miss true q820)
     (q2855 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q821)) => have q2863 := (fun (q2857 : Oom.Holds false q875) => have q2858 := (Oom.fuse_pos _ _ _ _ _ _ q899 rfl rfl rfl true _ q2851 q2857 :);
     have q2859 := (Oom.fuse_pos _ _ _ _ _ _ q903 rfl rfl rfl true _ q2852 q2857 :); have q2860 := (Oom.fuse_pos _ _ _ _ _ _ q907 rfl rfl rfl true _ q2853 q2857 :);
     have q2861 := (Oom.fuse_pos _ _ _ _ _ _ q911 rfl rfl rfl true _ q2854 q2857 :); (q2848 q2849 q2850 q2858 q2859 q2860 q2861 (@Oom.fuse_pos _ _ _ _ q875 _ (@Oom.fuse_both _ _ _ q885 _ q821 q914 _ _ _ _ rfl) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2855 q2857) :) :); (Oom.pivot _ _ (fun (q2856 : Oom.Miss false q875) => q2847 q2856) q2863 :)
   have q2881 := fun (q2866 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ)) → False)
     (q2867 : Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q935 → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q936) → False)
     (q2868 : Oom.Miss false q2612) (q2869 : Oom.Miss false q146) (q2870 : Oom.Miss true q878) (q2871 : Oom.Miss true q880) (q2872 : Oom.Miss true q882) (q2873 : Oom.Miss true q884) (q2874 : Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU q885)) => have q2876 := (fun (q2875 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) => q2866 q2875 :); have q2878 := (Oom.weaken true true
     (Int.ofNat 3) (Int.ofNat 6) q879 rfl q2871 :); have q2880 := (fun (q2877 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) => q2867 q2868 q2869 q2870 q2878
     (@Oom.fuse_pos _ _ _ q931 _ q880 q952 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2871 q2877) (@Oom.fuse_pos _ _ _ q933 _ q882 q956 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2872 q2877)
     (@Oom.fuse_pos _ _ _ q935 _ q884 q960 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2873 q2877) (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q936 _ q885 q963 _ _ _ _ rfl) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2874 q2877) :); (Oom.pivot _ _ q2876 q2880 :)
   have q2898 := fun (q2882 : Oom.Miss false q983 → False) (q2883 : Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q986 → Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU q987) → False) (q2884 : Oom.Miss false q2612) (q2885 : Oom.Miss false q146) (q2886 : Oom.Miss true q878) (q2887 : Oom.Miss true q929) (q2888 : Oom.Miss true q931) (q2889 : Oom.Miss true q933)
     (q2890 : Oom.Miss true q935) (q2891 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q936)) => have q2896 := (fun (q2893 : Oom.Holds false q983) => have q2894 := (Oom.fuse_pos _ _ _ _ _ _ q1007 rfl rfl rfl true _ q2890 q2893 :);
     (q2883 q2884 q2885 q2886 q2887 q2888 q2889 q2894 (@Oom.fuse_pos _ _ _ _ q983 _ (@Oom.fuse_both _ _ _ q987 _ q936 q1013 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2891 q2893) :) :);
     (Oom.pivot _ _ (fun (q2892 : Oom.Miss false q983) => q2882 q2892) q2896 :)
   have q2916 := fun (q2899 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q2900 : Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1030 → Oom.Miss true q1154 → Oom.Miss true q1034 → False)
     (q2901 : Oom.Miss false q2612) (q2902 : Oom.Miss false q146) (q2903 : Oom.Miss true q878) (q2904 : Oom.Miss true q929) (q2905 : Oom.Miss true q931) (q2906 : Oom.Miss true q933) (q2907 : Oom.Miss true q986) (q2908 : Oom.Miss true
     (Oom.dot (Int.ofNat 14) Oom.dotU q987)) => have q2910 := (fun (q2909 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q2899 q2909 :); have q2912 := (Oom.weaken true true (Int.ofNat 9)
     (Int.ofNat 13) q985 rfl q2907 :); have q2913 := (Oom.weaken true true (Int.ofNat 9) (Int.ofNat 14) q987 rfl q2908 :); have q2915 := (fun (q2911 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 16) Oom.dotZ))) => q2900 q2901 q2902 q2903 q2904 q2905 q2906 q2912 q2913 (@Oom.fuse_pos _ _ _ q1154 _ _ (@Oom.fuse_both _ _ _ q1031 _ q987 q1052 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q2908 q2911) (@Oom.fuse_pos _ _ _ q1034 _ q986 q1058 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2907 q2911) :); (Oom.pivot _ _ q2910 q2915 :)
   have q2934 := fun (q2917 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ)) → False)
     (q2918 : Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1030 → Oom.Miss true q1154 → Oom.Miss true q1075 → False)
     (q2919 : Oom.Miss false q2612) (q2920 : Oom.Miss false q146) (q2921 : Oom.Miss true q878) (q2922 : Oom.Miss true q929) (q2923 : Oom.Miss true q931) (q2924 : Oom.Miss true q933) (q2925 : Oom.Miss true q1029)
     (q2926 : Oom.Miss true q1030) (q2927 : Oom.Miss true q1154) (q2928 : Oom.Miss true q1034) => have q2930 := (fun (q2929 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) =>
     q2917 q2929 :); have q2933 := (fun (q2931 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q2918 q2919 q2920 q2921 q2922 q2923 q2924 q2925 q2926 q2927
     (@Oom.fuse_pos _ _ _ q1075 _ q1034 q1091 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2928 q2931) :); (Oom.pivot _ _ q2930 q2933 :)
   let q2937 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1107 Oom.dotZ)
   have q2951 := Oom.fuse_cancel _ _ _ _ _ _ q1124 q1107 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2952 := Oom.fuse_both _ _ _ _ _ _ q2951 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2956 := fun (q2935 : Oom.Miss false q1108 → False)
     (q2936 : Oom.Miss false q2937 → Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1030 → Oom.Miss true q1154 → Oom.Miss true q1075 → False)
     (q2938 : Oom.Miss false q2612) (q2939 : Oom.Miss false q146) (q2940 : Oom.Miss true q878) (q2941 : Oom.Miss true q929) (q2942 : Oom.Miss true q931) (q2943 : Oom.Miss true q933) (q2944 : Oom.Miss true q1029)
     (q2945 : Oom.Miss true q1030) (q2946 : Oom.Miss true q1154) (q2947 : Oom.Miss true q1075) => have q2949 := (fun (q2948 : Oom.Miss false q1108) => q2935 q2948 :); have q2955 := (fun (q2950 : Oom.Holds false q1108) =>
     have q2953 := (Oom.fuse_pos _ _ _ _ _ _ q2952 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2938 q2950 :); (q2936 q2953 q2939 q2940 q2941 q2942 q2943 q2944 q2945 q2946 q2947 :) :);
     (Oom.pivot _ _ q2949 q2955 :)
   let q2958 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))
   have q2973 := Oom.fuse_left _ _ _ _ _ _ q206 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2974 := Oom.fuse_left _ _ _ _ _ _ q2973 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2975 := Oom.fuse_left _ _ _ _ _ _ q2974 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2976 := Oom.fuse_left _ _ _ _ _ _ q2975 q982 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2977 := Oom.fuse_left _ _ _ _ _ _ q2976 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2978 := Oom.fuse_cancel _ _ _ _ _ _ q2977 q1151 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2979 := Oom.fuse_both _ _ _ _ _ _ q2978 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 10) rfl
   have q2983 := fun (q2957 : Oom.Miss false q2958 → Oom.Miss false q2937 → False)
     (q2959 : Oom.Miss false q146 → Oom.Miss true q878 → Oom.Miss true q929 → Oom.Miss true q931 → Oom.Miss true q933 → Oom.Miss true q1029 → Oom.Miss true q1030 → Oom.Miss true q1153 → Oom.Miss true q1154 → Oom.Miss true q1075 → False)
     (q2960 : Oom.Miss false q2937) (q2961 : Oom.Miss false q146) (q2962 : Oom.Miss true q878) (q2963 : Oom.Miss true q929) (q2964 : Oom.Miss true q931) (q2965 : Oom.Miss true q933) (q2966 : Oom.Miss true q1029)
     (q2967 : Oom.Miss true q1030) (q2968 : Oom.Miss true q1154) (q2969 : Oom.Miss true q1075) => have q2971 := (fun (q2970 : Oom.Miss false q2958) => q2957 q2970 q2960 :); have q2982 := (fun (q2972 : Oom.Holds false q2958) =>
     have q2980 := (Oom.fuse_pos _ _ _ _ _ _ q2979 rfl rfl rfl true _ q2968 q2972 :); (q2959 q2961 q2962 q2963 q2964 q2965 q2966 q2967 q2980 q2968 q2969 :) :); (Oom.pivot _ _ q2971 q2982 :)
   have q2984 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1106 + 1)))
   have q3005 := fun (q2992 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q2993 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q2140 → Oom.Miss true q2141 → Oom.Miss true q2142 → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q398) → False :)) (q2994 : Oom.Miss false q2612)
     (q2995 : Oom.Miss false q146) (q2996 : Oom.Miss true q304) (q2997 : Oom.Miss true q306) (q2998 : Oom.Miss true q308) (q2999 : Oom.Miss true (Oom.dot (Int.negSucc 4) Oom.dotU q309)) => have q3001 := (fun (q3000 : (Oom.Miss false
     (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q2992 q3000 :); have q3004 := (fun (q3002 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (2 ^ 20)) Oom.dotZ)) :)) => q2993 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q268 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 2))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q3002) q2994 q2995 (@Oom.fuse_pos _ _ _ q2140 _ q304 (@Oom.fuse_both _ _ _ q389 _ q303 q2362 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q2996 q3002) (@Oom.fuse_pos _ _ _ q2141 _ q306 (@Oom.fuse_both _ _ _ q392 _ q305 q2365 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2997 q3002)
     (@Oom.fuse_pos _ _ _ q2142 _ q308 (@Oom.fuse_both _ _ _ q395 _ q307 (@Oom.fuse_cancel _ _ _ q307 _ q307 q500 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2998 q3002)
     (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q398 _ q309 (@Oom.fuse_cancel _ _ _ q309 _ q309 q506 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2999 q3002) :);
     (Oom.pivot _ _ q3001 q3004 :)
   have q3024 := Oom.fuse_both _ _ _ _ _ _ q2184 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q3028 := fun (q3006 : Oom.Miss false q2156 → False) (q3007 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q680 → Oom.Miss false q2612 → Oom.Miss false q146 → Oom.Miss true q681 → Oom.Miss true q683 → Oom.Miss true q685 → Oom.Miss true q687 → Oom.Miss true (Oom.dot
     (Int.ofNat 15) Oom.dotU q688) → False :)) (q3008 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q3009 : Oom.Miss false q2612) (q3010 : Oom.Miss false q146)
     (q3011 : Oom.Miss true q2140) (q3012 : Oom.Miss true q2141) (q3013 : Oom.Miss true q2142) (q3014 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q398)) => have q3016 := (fun (q3015 : Oom.Miss false q2156) => q3006 q3015 :);
     have q3022 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 17) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ :) rfl q3008 :); have q3027 := (fun (q3017 : Oom.Holds false q2156) =>
     have q3018 := (Oom.fuse_pos _ _ _ _ _ _ q2169 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q3017 :); have q3019 := (Oom.fuse_pos _ _ _ _ _ _ q2172 rfl rfl rfl true _ q3011 q3017 :);
     have q3020 := (Oom.fuse_pos _ _ _ _ _ _ q2175 rfl rfl rfl true _ q3012 q3017 :); have q3021 := (Oom.fuse_pos _ _ _ _ _ _ q2178 rfl rfl rfl true _ q3013 q3017 :);
     have q3023 := (Oom.fuse_pos _ _ _ _ _ _ q2182 rfl rfl rfl true _ q3008 q3017 :); have q3025 := (Oom.fuse_pos _ _ _ _ _ _ q3024 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3014 q3017 :);
     (q3007 q3022 q3018 q3009 q3010 q3023 q3019 q3020 q3021 q3025 :) :); (Oom.pivot _ _ q3016 q3027 :)
   let q3032 := Oom.dot (Int.ofNat 1) q299 q2249
   let q3033 := Oom.dot (Int.ofNat 1) q299 q2251
   let q3034 := Oom.dot (Int.ofNat 1) q299 q2253
   let q3035 := Oom.dot (Int.ofNat 1) q299 q2255
   let q3036 := Oom.dot (Int.negSucc 3) Oom.dotU q303
   let q3038 := Oom.dot (Int.negSucc 0) q299 q2249
   let q3039 := Oom.dot (Int.negSucc 0) Oom.dotU q3038
   have q3047 := Oom.fuse_left _ _ _ _ _ _ q2301 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3048 := Oom.fuse_cancel _ _ _ _ _ _ q3047 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3049 := Oom.fuse_both _ _ _ _ _ _ q3048 Oom.dotU (Int.negSucc 13) (Int.negSucc 3) (Int.negSucc 9) rfl
   have q3052 := Oom.fuse_left _ _ _ _ _ _ q2306 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3053 := Oom.fuse_cancel _ _ _ _ _ _ q3052 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3054 := Oom.fuse_both _ _ _ _ _ _ q3053 Oom.dotU (Int.negSucc 13) (Int.negSucc 3) (Int.negSucc 9) rfl
   have q3056 := Oom.fuse_left _ _ _ _ _ _ q199 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3057 := Oom.fuse_cancel _ _ _ _ _ _ q3056 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3058 := Oom.fuse_both _ _ _ _ _ _ q3057 Oom.dotU (Int.negSucc 5) (Int.negSucc 3) (Int.negSucc 1) rfl
   have q3061 := Oom.fuse_left _ _ _ _ _ _ q237 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3062 := Oom.fuse_cancel _ _ _ _ _ _ q3061 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3063 := Oom.fuse_both _ _ _ _ _ _ q3062 Oom.dotU (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 0) rfl
   have q3068 := Oom.fuse_cancel _ _ _ _ _ _ q243 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3069 := Oom.fuse_both _ _ _ _ _ _ q3068 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q3071 := Oom.fuse_left _ _ _ _ _ _ q2318 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3072 := Oom.fuse_cancel _ _ _ _ _ _ q3071 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3073 := Oom.fuse_both _ _ _ _ _ _ q3072 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 4) rfl
   have q3079 := Oom.fuse_cancel _ _ _ _ _ _ q2318 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3080 := Oom.fuse_both _ _ _ _ _ _ q3079 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 4) rfl
   have q3085 := fun (q3031 : Oom.Miss false q190 → Oom.Miss false q2578 → Oom.Miss false q2579 → Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU q3032) → Oom.Miss true (Oom.dot
     (Int.negSucc 13) Oom.dotU q3033) → Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU q3034) → Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU q3035) → Oom.Miss true q3036 → False)
     (q3037 : Oom.Miss false q301 → Oom.Miss false q190 → Oom.Miss false q2289 → Oom.Miss false q2578 → Oom.Miss false q3039 → Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU q2249) → Oom.Miss true (Oom.dot
     (Int.negSucc 13) Oom.dotU q2251) → Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU q2255) → False) (q3040 : Oom.Miss false q190) (q3041 : Oom.Miss false q2578) (q3042 : Oom.Miss false q2579) (q3043 : Oom.Miss false q146)
     (q3044 : Oom.Miss true q2252) (q3045 : Oom.Miss true q2256) => have q3050 := (Oom.weaken true false (Int.negSucc 9) (Int.negSucc 0) q2249 rfl q3042 :); have q3059 := (Oom.weaken true false (Int.negSucc 1)
     (Int.negSucc 0) q2253 rfl q3041 :); have q3066 := (fun (q3046 : Oom.Miss true q3036) => have q3051 := (Oom.fuse_neg _ _ _ _ _ _ q3049 rfl rfl rfl true _ q3050 q3046 :);
     have q3055 := (Oom.fuse_neg _ _ _ _ _ _ q3054 rfl rfl rfl true _ q3044 q3046 :); have q3060 := (Oom.fuse_neg _ _ _ _ _ _ q3058 rfl rfl rfl true _ q3059 q3046 :);
     have q3064 := (Oom.fuse_neg _ _ _ _ _ _ q3063 rfl rfl rfl true _ q3045 q3046 :); (q3031 q3040 q3041 q3042 q3043 q3051 q3055 q3060 q3064 q3046 :) :); have q3074 := (Oom.weaken true false (Int.negSucc 4)
     (Int.negSucc 0) q2249 rfl q3042 :); have q3076 := (Oom.weaken true false (Int.negSucc 13) (Int.negSucc 0) q2249 rfl q3042 :); have q3077 := (Oom.weaken true true (Int.negSucc 13) (Int.negSucc 9) q2251 rfl q3044 :);
     have q3078 := (Oom.weaken true true (Int.negSucc 3) (Int.ofNat 0) q2255 rfl q3045 :); have q3081 := (Oom.weaken true false (Int.negSucc 4) (Int.negSucc 0) q189 rfl q3040 :); have q3084 := (fun (q3067 : Oom.Holds true q3036) =>
     have q3070 := (Oom.fuse_pos _ _ _ _ _ _ q3069 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q3067 :); have q3075 := (Oom.fuse_pos _ _ _ _ _ _ q3073 rfl rfl rfl false _ q3074 q3067 :);
     have q3082 := (Oom.fuse_pos _ _ _ _ _ _ q3080 rfl rfl rfl false _ q3081 q3067 :); (q3037 q3070 q3040 q3082 q3041 q3075 q3043 q3076 q3077 q3078 :) :); (Oom.pivot _ _ q3066 q3084 :)
   let q3088 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q2249
   let q3089 := Oom.dot (Int.ofNat 17) Oom.dotU q3088
   let q3090 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q3032
   let q3091 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q3033
   let q3092 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q3034
   let q3093 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q3035
   have q3106 := Oom.fuse_left _ _ _ _ _ _ q3071 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3107 := Oom.fuse_cancel _ _ _ _ _ _ q3106 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3108 := Oom.fuse_both _ _ _ _ _ _ q3107 Oom.dotU (Int.ofNat 6) (Int.negSucc 19) (Int.negSucc 13) rfl
   have q3110 := Oom.fuse_left _ _ _ _ _ _ q2350 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3111 := Oom.fuse_left _ _ _ _ _ _ q3110 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3112 := Oom.fuse_cancel _ _ _ _ _ _ q3111 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3113 := Oom.fuse_both _ _ _ _ _ _ q3112 Oom.dotU (Int.ofNat 6) (Int.negSucc 19) (Int.negSucc 13) rfl
   have q3115 := Oom.fuse_left _ _ _ _ _ _ q1140 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3116 := Oom.fuse_cancel _ _ _ _ _ _ q3115 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3117 := Oom.fuse_both _ _ _ _ _ _ q3116 Oom.dotU (Int.ofNat 14) (Int.negSucc 19) (Int.negSucc 5) rfl
   have q3119 := Oom.fuse_left _ _ _ _ _ _ q247 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3120 := Oom.fuse_left _ _ _ _ _ _ q3119 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3121 := Oom.fuse_cancel _ _ _ _ _ _ q3120 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3122 := Oom.fuse_both _ _ _ _ _ _ q3121 Oom.dotU (Int.ofNat 16) (Int.negSucc 19) (Int.negSucc 3) rfl
   have q3126 := Oom.fuse_cancel _ _ _ _ _ _ q3071 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3127 := Oom.fuse_both _ _ _ _ _ _ q3126 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q3129 := Oom.fuse_both _ _ _ _ _ _ q2362 Oom.dotU (Int.ofNat 16) (Int.negSucc 19) (Int.negSucc 3) rfl
   have q3133 := fun (q3086 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q3087 : (Oom.Miss false q190 → Oom.Miss false q2578 → Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q2579 → Oom.Miss false q146 → Oom.Miss true q3089 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3090) → Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU q3091) → Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q3092) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q3093) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q389) → False :))
     (q3094 : Oom.Miss false q190) (q3095 : Oom.Miss false q2578) (q3096 : Oom.Miss false q2579) (q3097 : Oom.Miss false q146) (q3098 : Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU q3032)) (q3099 : Oom.Miss true (Oom.dot
     (Int.negSucc 13) Oom.dotU q3033)) (q3100 : Oom.Miss true (Oom.dot (Int.negSucc 5) Oom.dotU q3034)) (q3101 : Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU q3035)) (q3102 : Oom.Miss true q3036) => have q3104 := (fun
     (q3103 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q3086 q3103 :); have q3125 := (Oom.weaken true false (Int.negSucc 2) (Int.negSucc 0) q2249 rfl q3096 :);
     have q3132 := (fun (q3105 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => have q3109 := (Oom.fuse_pos _ _ _ _ _ _ q3108 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q3098 q3105 :); have q3114 := (Oom.fuse_pos _ _ _ _ _ _ q3113 rfl rfl rfl true _ q3099 q3105 :); have q3118 := (Oom.fuse_pos _ _ _ _ _ _ q3117 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q3100 q3105 :); have q3123 := (Oom.fuse_pos _ _ _ _ _ _ q3122 rfl rfl rfl true _ q3101 q3105 :); have q3124 := (Oom.fuse_pos _ _ _ _ _ _ q2356 rfl rfl rfl false _ (Oom.miss_neg false
     (Int.negSucc 0) rfl) q3105 :); have q3128 := (Oom.fuse_pos _ _ _ _ _ _ q3127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3125 q3105 :); have q3130 := (Oom.fuse_pos _ _ _ _ _ _ q3129 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3102 q3105 :); (q3087 q3094 q3095 q3124 q3096 q3097 q3128 q3109 q3114 q3118 q3123 q3130 :) :); (Oom.pivot _ _ q3104 q3132 :)
   let q3136 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q382 q2249)
   let q3137 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q382 q3088)
   let q3138 := Oom.dot (Int.negSucc 0) q382 q3090
   let q3139 := Oom.dot (Int.negSucc 0) q382 q3091
   let q3140 := Oom.dot (Int.negSucc 0) q382 q3092
   let q3141 := Oom.dot (Int.negSucc 0) q382 q3093
   have q3158 := Oom.fuse_cancel _ _ _ _ _ _ q3071 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3159 := Oom.fuse_both _ _ _ _ _ _ q3158 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3161 := Oom.fuse_left _ _ _ _ _ _ q3071 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3162 := Oom.fuse_cancel _ _ _ _ _ _ q3161 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3163 := Oom.fuse_both _ _ _ _ _ _ q3162 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q3165 := Oom.fuse_left _ _ _ _ _ _ q3106 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3166 := Oom.fuse_cancel _ _ _ _ _ _ q3165 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3167 := Oom.fuse_both _ _ _ _ _ _ q3166 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q3169 := Oom.fuse_left _ _ _ _ _ _ q3111 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3170 := Oom.fuse_cancel _ _ _ _ _ _ q3169 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3171 := Oom.fuse_both _ _ _ _ _ _ q3170 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q3173 := Oom.fuse_left _ _ _ _ _ _ q3115 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3174 := Oom.fuse_cancel _ _ _ _ _ _ q3173 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3175 := Oom.fuse_both _ _ _ _ _ _ q3174 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q3177 := Oom.fuse_left _ _ _ _ _ _ q3120 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3178 := Oom.fuse_cancel _ _ _ _ _ _ q3177 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3179 := Oom.fuse_both _ _ _ _ _ _ q3178 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q3183 := fun (q3134 : Oom.Miss false q2375 → False) (q3135 : (Oom.Miss false q386 → Oom.Miss false q190 → Oom.Miss false q2377 → Oom.Miss false q2578 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q3136 → Oom.Miss false q146 → Oom.Miss true q3137 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3138) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3139) → Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU q3140) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q3141) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q390) → False :)) (q3142 : Oom.Miss false q190) (q3143 : Oom.Miss false q2578)
     (q3144 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q3145 : Oom.Miss false q2579) (q3146 : Oom.Miss false q146) (q3147 : Oom.Miss true q3089) (q3148 : Oom.Miss true
     (Oom.dot (Int.ofNat 6) Oom.dotU q3090)) (q3149 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3091)) (q3150 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q3092)) (q3151 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q3093))
     (q3152 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q389)) => have q3154 := (fun (q3153 : Oom.Miss false q2375) => q3134 q3153 :); have q3182 := (fun (q3155 : Oom.Holds false q2375) =>
     have q3156 := (Oom.fuse_pos _ _ _ _ _ _ q2394 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q3155 :); have q3157 := (Oom.fuse_pos _ _ _ _ _ _ q2397 rfl rfl rfl false _ q3142 q3155 :);
     have q3160 := (Oom.fuse_pos _ _ _ _ _ _ q3159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3145 q3155 :); have q3164 := (Oom.fuse_pos _ _ _ _ _ _ q3163 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q3147 q3155 :); have q3168 := (Oom.fuse_pos _ _ _ _ _ _ q3167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3148 q3155 :); have q3172 := (Oom.fuse_pos _ _ _ _ _ _ q3171
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3149 q3155 :); have q3176 := (Oom.fuse_pos _ _ _ _ _ _ q3175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3150 q3155 :);
     have q3180 := (Oom.fuse_pos _ _ _ _ _ _ q3179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3151 q3155 :); (q3135 q3156 q3142 q3157 q3143 q3144 q3160 q3146 q3164 q3168 q3172 q3176 q3180
     (@Oom.fuse_pos _ _ _ _ q2375 _ (@Oom.fuse_both _ _ _ q390 _ q389 (@Oom.fuse_cancel _ _ _ q389 _ q389 q489 q382 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q3152 q3155) :) :); (Oom.pivot _ _ q3154 q3182 :)
   let q3186 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q449 (Oom.dot (Int.negSucc 0) q382 q2253))
   let q3187 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q2253
   let q3188 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q449 (Oom.dot (Int.negSucc 0) q382 q3187))
   let q3189 := Oom.dot (Int.negSucc 0) q449 q3140
   let q3190 := Oom.dot (Int.negSucc 0) q449 q3141
   let q3191 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.ofNat 1) q299 q282)
   let q3192 := Oom.dot (Int.negSucc 0) q449 (Oom.dot (Int.negSucc 0) q382 q3191)
   let q3193 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.ofNat 1) q299 (Oom.dot (Int.negSucc 0) q278 q186))
   let q3194 := Oom.dot (Int.negSucc 0) q449 (Oom.dot (Int.negSucc 0) q382 q3193)
   have q3213 := Oom.fuse_left _ _ _ _ _ _ q2435 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3214 := Oom.fuse_left _ _ _ _ _ _ q3213 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3215 := Oom.fuse_cancel _ _ _ _ _ _ q3214 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3216 := Oom.fuse_both _ _ _ _ _ _ q3215 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3218 := Oom.fuse_left _ _ _ _ _ _ q3213 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3219 := Oom.fuse_left _ _ _ _ _ _ q3218 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3220 := Oom.fuse_cancel _ _ _ _ _ _ q3219 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3221 := Oom.fuse_both _ _ _ _ _ _ q3220 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q3223 := Oom.fuse_left _ _ _ _ _ _ q3213 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3224 := Oom.fuse_left _ _ _ _ _ _ q3223 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3225 := Oom.fuse_left _ _ _ _ _ _ q3224 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3226 := Oom.fuse_cancel _ _ _ _ _ _ q3225 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3227 := Oom.fuse_both _ _ _ _ _ _ q3226 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q3229 := Oom.fuse_left _ _ _ _ _ _ q2454 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3230 := Oom.fuse_left _ _ _ _ _ _ q3229 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3231 := Oom.fuse_left _ _ _ _ _ _ q3230 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3232 := Oom.fuse_left _ _ _ _ _ _ q3231 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3233 := Oom.fuse_cancel _ _ _ _ _ _ q3232 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3234 := Oom.fuse_both _ _ _ _ _ _ q3233 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q3236 := Oom.fuse_left _ _ _ _ _ _ q2461 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3237 := Oom.fuse_left _ _ _ _ _ _ q3236 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3238 := Oom.fuse_left _ _ _ _ _ _ q3237 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3239 := Oom.fuse_left _ _ _ _ _ _ q3238 q382 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3240 := Oom.fuse_cancel _ _ _ _ _ _ q3239 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3241 := Oom.fuse_both _ _ _ _ _ _ q3240 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q3243 := Oom.fuse_left _ _ _ _ _ _ q2468 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3244 := Oom.fuse_left _ _ _ _ _ _ q3243 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3245 := Oom.fuse_left _ _ _ _ _ _ q3244 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3246 := Oom.fuse_left _ _ _ _ _ _ q3245 q382 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3247 := Oom.fuse_cancel _ _ _ _ _ _ q3246 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3248 := Oom.fuse_both _ _ _ _ _ _ q3247 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q3252 := fun (q3184 : Oom.Miss false q2419 → False) (q3185 : (Oom.Miss false q386 → Oom.Miss false q452 → Oom.Miss false q454 → Oom.Miss false q2578 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q3186 → Oom.Miss false q146 → Oom.Miss true q3188 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3189) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3190) → Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU q3192) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q3194) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q460) → False :)) (q3195 : Oom.Miss false q386) (q3196 : Oom.Miss false q190)
     (q3197 : Oom.Miss false q2377) (q3198 : Oom.Miss false q2578) (q3199 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q3200 : Oom.Miss false q3136)
     (q3201 : Oom.Miss false q146) (q3202 : Oom.Miss true q3137) (q3203 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3138)) (q3204 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3139)) (q3205 : Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU q3140)) (q3206 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q3141)) (q3207 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q390)) => have q3209 := (fun (q3208 : Oom.Miss false q2419) => q3184 q3208 :);
     have q3251 := (fun (q3210 : Oom.Holds false q2419) => have q3211 := (Oom.fuse_pos _ _ _ _ _ _ q2437 rfl rfl rfl false _ q3196 q3210 :); have q3212 := (Oom.fuse_pos _ _ _ _ _ _ q2441 rfl rfl rfl false _ q3197 q3210 :);
     have q3217 := (Oom.fuse_pos _ _ _ _ _ _ q3216 rfl rfl rfl false _ q3200 q3210 :); have q3222 := (Oom.fuse_pos _ _ _ _ _ _ q3221 rfl rfl rfl true _ q3202 q3210 :);
     have q3228 := (Oom.fuse_pos _ _ _ _ _ _ q3227 rfl rfl rfl true _ q3203 q3210 :); have q3235 := (Oom.fuse_pos _ _ _ _ _ _ q3234 rfl rfl rfl true _ q3204 q3210 :);
     have q3242 := (Oom.fuse_pos _ _ _ _ _ _ q3241 rfl rfl rfl true _ q3205 q3210 :); have q3249 := (Oom.fuse_pos _ _ _ _ _ _ q3248 rfl rfl rfl true _ q3206 q3210 :);
     (q3185 q3195 q3211 q3212 q3198 q3199 q3217 q3201 q3222 q3228 q3235 q3242 q3249 (@Oom.fuse_pos _ _ _ _ q2419 _ (@Oom.fuse_both _ _ _ q460 _ q390 q2465 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q3207 q3210) :) :); (Oom.pivot _ _ q3209 q3251 :)
   let q3255 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q533 q2253)
   let q3256 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q533 q3187)
   let q3257 := Oom.dot (Int.negSucc 0) q533 q3092
   let q3258 := Oom.dot (Int.negSucc 0) q533 q3093
   let q3259 := Oom.dot (Int.negSucc 0) q533 q3191
   let q3260 := Oom.dot (Int.negSucc 0) q533 q3193
   have q3278 := Oom.fuse_right _ _ _ _ _ _ q1140 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3279 := Oom.fuse_right _ _ _ _ _ _ q3278 q449 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3280 := Oom.fuse_cancel _ _ _ _ _ _ q3279 q533 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3281 := Oom.fuse_both _ _ _ _ _ _ q3280 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3283 := Oom.fuse_left _ _ _ _ _ _ q1140 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3284 := Oom.fuse_right _ _ _ _ _ _ q3283 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3285 := Oom.fuse_right _ _ _ _ _ _ q3284 q449 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3286 := Oom.fuse_cancel _ _ _ _ _ _ q3285 q533 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3287 := Oom.fuse_both _ _ _ _ _ _ q3286 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q3289 := Oom.fuse_right _ _ _ _ _ _ q3173 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3290 := Oom.fuse_right _ _ _ _ _ _ q3289 q449 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3291 := Oom.fuse_cancel _ _ _ _ _ _ q3290 q533 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3292 := Oom.fuse_both _ _ _ _ _ _ q3291 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q3294 := Oom.fuse_right _ _ _ _ _ _ q3177 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3295 := Oom.fuse_right _ _ _ _ _ _ q3294 q449 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3296 := Oom.fuse_cancel _ _ _ _ _ _ q3295 q533 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3297 := Oom.fuse_both _ _ _ _ _ _ q3296 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q3299 := Oom.fuse_left _ _ _ _ _ _ q322 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3300 := Oom.fuse_left _ _ _ _ _ _ q3299 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3301 := Oom.fuse_left _ _ _ _ _ _ q3300 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3302 := Oom.fuse_right _ _ _ _ _ _ q3301 q382 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3303 := Oom.fuse_right _ _ _ _ _ _ q3302 q449 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3304 := Oom.fuse_cancel _ _ _ _ _ _ q3303 q533 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3305 := Oom.fuse_both _ _ _ _ _ _ q3304 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q3307 := Oom.fuse_left _ _ _ _ _ _ q327 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3308 := Oom.fuse_left _ _ _ _ _ _ q3307 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3309 := Oom.fuse_left _ _ _ _ _ _ q3308 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3310 := Oom.fuse_right _ _ _ _ _ _ q3309 q382 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3311 := Oom.fuse_right _ _ _ _ _ _ q3310 q449 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3312 := Oom.fuse_cancel _ _ _ _ _ _ q3311 q533 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3313 := Oom.fuse_both _ _ _ _ _ _ q3312 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q3317 := fun (q3253 : Oom.Miss false q534 → Oom.Miss false q386 → Oom.Miss false q452 → False) (q3254 : (Oom.Miss false q537 → Oom.Miss false q2578 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q3255 → Oom.Miss false q146 → Oom.Miss true q3256 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3257) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3258) → Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU q3259) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q3260) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q544) → False :)) (q3261 : Oom.Miss false q386) (q3262 : Oom.Miss false q452)
     (q3263 : Oom.Miss false q454) (q3264 : Oom.Miss false q2578) (q3265 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q3266 : Oom.Miss false q3186)
     (q3267 : Oom.Miss false q146) (q3268 : Oom.Miss true q3188) (q3269 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3189)) (q3270 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3190)) (q3271 : Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU q3192)) (q3272 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q3194)) (q3273 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q460)) => have q3275 := (fun (q3274 : Oom.Miss false q534) =>
     q3253 q3274 q3261 q3262 :); have q3316 := (fun (q3276 : Oom.Holds false q534) => have q3277 := (Oom.fuse_pos _ _ _ _ _ _ q566 rfl rfl rfl false _ q3263 q3276 :);
     have q3282 := (Oom.fuse_pos _ _ _ _ _ _ q3281 rfl rfl rfl false _ q3266 q3276 :); have q3288 := (Oom.fuse_pos _ _ _ _ _ _ q3287 rfl rfl rfl true _ q3268 q3276 :);
     have q3293 := (Oom.fuse_pos _ _ _ _ _ _ q3292 rfl rfl rfl true _ q3269 q3276 :); have q3298 := (Oom.fuse_pos _ _ _ _ _ _ q3297 rfl rfl rfl true _ q3270 q3276 :);
     have q3306 := (Oom.fuse_pos _ _ _ _ _ _ q3305 rfl rfl rfl true _ q3271 q3276 :); have q3314 := (Oom.fuse_pos _ _ _ _ _ _ q3313 rfl rfl rfl true _ q3272 q3276 :); (q3254 q3277 q3264 q3265 q3282 q3267 q3288 q3293 q3298 q3306 q3314
     (@Oom.fuse_pos _ _ _ _ q534 _ (@Oom.fuse_both _ _ _ q544 _ q460 q585 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3273 q3276) :) :); (Oom.pivot _ _ q3275 q3316 :)
   let q3319 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q607 q2253)
   have q3335 := Oom.fuse_right _ _ _ _ _ _ q152 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3336 := Oom.fuse_cancel _ _ _ _ _ _ q3335 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3337 := Oom.fuse_both _ _ _ _ _ _ q3336 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3339 := Oom.fuse_left _ _ _ _ _ _ q3335 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3340 := Oom.fuse_cancel _ _ _ _ _ _ q3339 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3341 := Oom.fuse_both _ _ _ _ _ _ q3340 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3343 := Oom.fuse_left _ _ _ _ _ _ q3335 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3344 := Oom.fuse_left _ _ _ _ _ _ q3343 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3345 := Oom.fuse_cancel _ _ _ _ _ _ q3344 q607 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3346 := Oom.fuse_both _ _ _ _ _ _ q3345 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q3348 := Oom.fuse_left _ _ _ _ _ _ q3335 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3349 := Oom.fuse_left _ _ _ _ _ _ q3348 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3350 := Oom.fuse_left _ _ _ _ _ _ q3349 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3351 := Oom.fuse_cancel _ _ _ _ _ _ q3350 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3352 := Oom.fuse_both _ _ _ _ _ _ q3351 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q3354 := Oom.fuse_right _ _ _ _ _ _ q247 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3355 := Oom.fuse_left _ _ _ _ _ _ q3354 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3356 := Oom.fuse_left _ _ _ _ _ _ q3355 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3357 := Oom.fuse_left _ _ _ _ _ _ q3356 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3358 := Oom.fuse_cancel _ _ _ _ _ _ q3357 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3359 := Oom.fuse_both _ _ _ _ _ _ q3358 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q3361 := Oom.fuse_right _ _ _ _ _ _ q322 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3362 := Oom.fuse_left _ _ _ _ _ _ q3361 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3363 := Oom.fuse_left _ _ _ _ _ _ q3362 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3364 := Oom.fuse_left _ _ _ _ _ _ q3363 q533 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3365 := Oom.fuse_cancel _ _ _ _ _ _ q3364 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3366 := Oom.fuse_both _ _ _ _ _ _ q3365 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q3368 := Oom.fuse_right _ _ _ _ _ _ q327 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3369 := Oom.fuse_left _ _ _ _ _ _ q3368 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3370 := Oom.fuse_left _ _ _ _ _ _ q3369 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3371 := Oom.fuse_left _ _ _ _ _ _ q3370 q533 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3372 := Oom.fuse_cancel _ _ _ _ _ _ q3371 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3373 := Oom.fuse_both _ _ _ _ _ _ q3372 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q3375 := Oom.fuse_cancel _ _ _ _ _ _ q322 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3376 := Oom.fuse_left _ _ _ _ _ _ q3375 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3377 := Oom.fuse_left _ _ _ _ _ _ q3376 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3378 := Oom.fuse_left _ _ _ _ _ _ q3377 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3379 := Oom.fuse_cancel _ _ _ _ _ _ q3378 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3380 := Oom.fuse_both _ _ _ _ _ _ q3379 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q3384 := fun (q3318 : Oom.Miss false q3319 → False) (q3320 : (Oom.Miss false q537 → Oom.Miss false q610 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q612 → Oom.Miss false q146 → Oom.Miss true q613 → Oom.Miss true q615 → Oom.Miss true q617 → Oom.Miss true q619 → Oom.Miss true q621 → Oom.Miss true (Oom.dot
     (Int.ofNat 16) Oom.dotU q622) → False :)) (q3321 : Oom.Miss false q537) (q3322 : Oom.Miss false q2578) (q3323 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :))
     (q3324 : Oom.Miss false q3255) (q3325 : Oom.Miss false q146) (q3326 : Oom.Miss true q3256) (q3327 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3257)) (q3328 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3258))
     (q3329 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q3259)) (q3330 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q3260)) (q3331 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q544)) => have q3333 := (fun
     (q3332 : Oom.Miss false q3319) => q3318 q3332 :); have q3383 := (fun (q3334 : Oom.Holds false q3319) => have q3338 := (Oom.fuse_pos _ _ _ _ _ _ q3337 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q3322 q3334 :); have q3342 := (Oom.fuse_pos _ _ _ _ _ _ q3341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3324 q3334 :);
     have q3347 := (Oom.fuse_pos _ _ _ _ _ _ q3346 rfl rfl rfl true _ q3326 q3334 :); have q3353 := (Oom.fuse_pos _ _ _ _ _ _ q3352 rfl rfl rfl true _ q3327 q3334 :);
     have q3360 := (Oom.fuse_pos _ _ _ _ _ _ q3359 rfl rfl rfl true _ q3328 q3334 :); have q3367 := (Oom.fuse_pos _ _ _ _ _ _ q3366 rfl rfl rfl true _ q3329 q3334 :);
     have q3374 := (Oom.fuse_pos _ _ _ _ _ _ q3373 rfl rfl rfl true _ q3330 q3334 :); have q3381 := (Oom.fuse_pos _ _ _ _ _ _ q3380 rfl rfl rfl true _ q3331 q3334 :);
     (q3320 q3321 q3338 q3323 q3342 q3325 q3347 q3353 q3360 q3367 q3374 q3381 :) :); (Oom.pivot _ _ q3333 q3383 :)
   let q3389 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q3038)
   let q3390 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q2251
   let q3391 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q2255
   have q3404 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
   have q3405 := Oom.fuse_cancel _ _ _ _ _ _ q3404 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3406 := Oom.fuse_both _ _ _ _ _ _ q3405 Oom.dotU (Int.ofNat 16) (Int.negSucc 19) (Int.negSucc 0) rfl
   have q3409 := Oom.fuse_left _ _ _ _ _ _ q3071 q299 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3410 := Oom.fuse_cancel _ _ _ _ _ _ q3409 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3411 := Oom.fuse_both _ _ _ _ _ _ q3410 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q3413 := Oom.fuse_both _ _ _ _ _ _ q3126 Oom.dotU (Int.ofNat 6) (Int.negSucc 19) (Int.negSucc 13) rfl
   have q3415 := Oom.fuse_cancel _ _ _ _ _ _ q3110 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3416 := Oom.fuse_both _ _ _ _ _ _ q3415 Oom.dotU (Int.ofNat 6) (Int.negSucc 19) (Int.negSucc 13) rfl
   have q3419 := Oom.fuse_cancel _ _ _ _ _ _ q1140 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3420 := Oom.fuse_both _ _ _ _ _ _ q3419 Oom.dotU (Int.ofNat 14) (Int.negSucc 19) (Int.negSucc 5) rfl
   have q3422 := Oom.fuse_cancel _ _ _ _ _ _ q3119 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3423 := Oom.fuse_both _ _ _ _ _ _ q3422 Oom.dotU (Int.ofNat 16) (Int.negSucc 19) (Int.negSucc 3) rfl
   have q3427 := fun (q3387 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :))
     (q3388 : (Oom.Miss false q301 → Oom.Miss false q190 → Oom.Miss false q2289 → Oom.Miss false q2578 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q3039 → Oom.Miss false q146 → Oom.Miss true q3389 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3088) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3390) → Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU q3187) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q3391) → False :)) (q3392 : Oom.Miss false q301) (q3393 : Oom.Miss false q190) (q3394 : Oom.Miss false q2289) (q3395 : Oom.Miss false q2578)
     (q3396 : Oom.Miss false q3039) (q3397 : Oom.Miss false q146) (q3398 : Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU q2249)) (q3399 : Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU q2251)) (q3400 : Oom.Miss true (Oom.dot
     (Int.negSucc 3) Oom.dotU q2255)) => have q3402 := (fun (q3401 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q3387 q3401 :); have q3408 := (Oom.weaken true false
     (Int.negSucc 2) (Int.negSucc 0) q3038 rfl q3396 :); have q3418 := (Oom.weaken true false (Int.negSucc 5) (Int.negSucc 0) q2253 rfl q3395 :); have q3426 := (fun (q3403 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => have q3407 := (Oom.fuse_pos _ _ _ _ _ _ q3406 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q3403 :);
     have q3412 := (Oom.fuse_pos _ _ _ _ _ _ q3411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3408 q3403 :); have q3414 := (Oom.fuse_pos _ _ _ _ _ _ q3413 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q3398 q3403 :); have q3417 := (Oom.fuse_pos _ _ _ _ _ _ q3416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3399 q3403 :); have q3421 := (Oom.fuse_pos _ _ _ _ _ _ q3420
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3418 q3403 :); have q3424 := (Oom.fuse_pos _ _ _ _ _ _ q3423 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3400 q3403 :);
     (q3388 q3392 q3393 q3394 q3395 q3407 q3396 q3397 q3412 q3414 q3417 q3421 q3424 :) :); (Oom.pivot _ _ q3402 q3426 :)
   have q3446 := Oom.fuse_right _ _ _ _ _ _ q3071 q299 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3447 := Oom.fuse_cancel _ _ _ _ _ _ q3446 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3448 := Oom.fuse_both _ _ _ _ _ _ q3447 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3450 := Oom.fuse_left _ _ _ _ _ _ q3446 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3451 := Oom.fuse_cancel _ _ _ _ _ _ q3450 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3452 := Oom.fuse_both _ _ _ _ _ _ q3451 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q3454 := Oom.fuse_cancel _ _ _ _ _ _ q3071 q299 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3455 := Oom.fuse_left _ _ _ _ _ _ q3454 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3456 := Oom.fuse_cancel _ _ _ _ _ _ q3455 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3457 := Oom.fuse_both _ _ _ _ _ _ q3456 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q3459 := Oom.fuse_cancel _ _ _ _ _ _ q3110 q299 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3460 := Oom.fuse_left _ _ _ _ _ _ q3459 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3461 := Oom.fuse_cancel _ _ _ _ _ _ q3460 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3462 := Oom.fuse_both _ _ _ _ _ _ q3461 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q3464 := Oom.fuse_cancel _ _ _ _ _ _ q1140 q299 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3465 := Oom.fuse_left _ _ _ _ _ _ q3464 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3466 := Oom.fuse_cancel _ _ _ _ _ _ q3465 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3467 := Oom.fuse_both _ _ _ _ _ _ q3466 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q3469 := Oom.fuse_cancel _ _ _ _ _ _ q3119 q299 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3470 := Oom.fuse_left _ _ _ _ _ _ q3469 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3471 := Oom.fuse_cancel _ _ _ _ _ _ q3470 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3472 := Oom.fuse_both _ _ _ _ _ _ q3471 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q3475 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q3480 := fun (q3428 : Oom.Miss false q383 → False) (q3429 : (Oom.Miss false q386 → Oom.Miss false q190 → Oom.Miss false q2377 → Oom.Miss false q2578 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q3136 → Oom.Miss false q146 → Oom.Miss true q3137 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3138) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3139) → Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU q3140) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q3141) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q390) → False :)) (q3430 : Oom.Miss false q301) (q3431 : Oom.Miss false q190)
     (q3432 : Oom.Miss false q2289) (q3433 : Oom.Miss false q2578) (q3434 : (Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q3435 : Oom.Miss false q3039)
     (q3436 : Oom.Miss false q146) (q3437 : Oom.Miss true q3389) (q3438 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3088)) (q3439 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3390)) (q3440 : Oom.Miss true (Oom.dot
     (Int.ofNat 14) Oom.dotU q3187)) (q3441 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q3391)) => have q3474 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 16) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ :) rfl q3434 :);
     have q3478 := (fun (q3443 : Oom.Holds false q383) => have q3444 := (Oom.fuse_pos _ _ _ _ _ _ q415 rfl rfl rfl false _ q3430 q3443 :); have q3445 := (Oom.fuse_pos _ _ _ _ _ _ q2543 rfl rfl rfl false _ q3432 q3443 :);
     have q3449 := (Oom.fuse_pos _ _ _ _ _ _ q3448 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3435 q3443 :); have q3453 := (Oom.fuse_pos _ _ _ _ _ _ q3452 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q3437 q3443 :); have q3458 := (Oom.fuse_pos _ _ _ _ _ _ q3457 rfl rfl rfl true _ q3438 q3443 :); have q3463 := (Oom.fuse_pos _ _ _ _ _ _ q3462 rfl rfl rfl true _ q3439 q3443 :);
     have q3468 := (Oom.fuse_pos _ _ _ _ _ _ q3467 rfl rfl rfl true _ q3440 q3443 :); have q3473 := (Oom.fuse_pos _ _ _ _ _ _ q3472 rfl rfl rfl true _ q3441 q3443 :); have q3476 := (Oom.fuse_pos _ _ _ _ _ _ q3475 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3434 q3443 :); (q3429 q3444 q3431 q3445 q3433 q3474 q3449 q3436 q3453 q3458 q3463 q3468 q3473 q3476 :) :); (Oom.pivot _ _ (fun (q3442 : Oom.Miss false q383) => q3428 q3442) q3478 :)
   have q3506 := fun (q3485 : Oom.Miss false q190 → Oom.Miss false q146 → Oom.Miss true q192 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q194 → Oom.Miss true q2225 → Oom.Miss true q2227 → False)
     (q3486 : Oom.Miss false q190 → Oom.Miss false q2578 → Oom.Miss false q2579 → Oom.Miss false q146 → Oom.Miss true q2252 → Oom.Miss true q2256 → False) (q3487 : Oom.Miss false q190) (q3488 : Oom.Miss false q146)
     (q3489 : Oom.Miss true q192) (q3490 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q3491 : Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q3492 : Oom.Miss true q194) => have q3494 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q189 rfl q3487 :); have q3497 := (fun (q3493 : Oom.Miss true q2225) =>
     have q3495 := (Oom.fuse_neg _ _ _ _ _ _ q2588 rfl rfl rfl true _ q3494 q3493 :); (q3485 q3487 q3488 q3489 q3490 q3491 q3492 q3493 q3495 :) :); have q3500 := (Oom.weaken true true (Int.negSucc 13) (Int.negSucc 4) q193 rfl q3492 :);
     have q3502 := (Oom.weaken true false (Int.negSucc 4) (Int.negSucc 0) q189 rfl q3487 :); have q3505 := (fun (q3498 : Oom.Holds true q2225) => have q3499 := (Oom.fuse_pos _ _ _ _ _ _ q2595 rfl rfl rfl false _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q3498 :); have q3501 := (Oom.fuse_pos _ _ _ _ _ _ q2598 rfl rfl rfl true _ q3500 q3498 :); have q3503 := (Oom.fuse_pos _ _ _ _ _ _ q2602 rfl rfl rfl false _ q3502 q3498 :);
     have q3504 := (Oom.fuse_pos _ _ _ _ _ _ q2606 rfl rfl rfl true _ q3491 q3498 :); (q3486 q3487 q3499 q3503 q3488 q3501 q3504 :) :); (Oom.pivot _ _ q3497 q3505 :)
   let q3508 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q278 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))
   have q3519 := Oom.fuse_right _ _ _ _ _ _ q199 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3520 := Oom.fuse_cancel _ _ _ _ _ _ q3519 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3521 := Oom.fuse_both _ _ _ _ _ _ q3520 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) rfl
   have q3526 := Oom.fuse_right _ _ _ _ _ _ q152 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3527 := Oom.fuse_left _ _ _ _ _ _ q3526 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3528 := Oom.fuse_cancel _ _ _ _ _ _ q3527 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3529 := Oom.fuse_both _ _ _ _ _ _ q3528 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 9) rfl
   have q3532 := Oom.fuse_left _ _ _ _ _ _ q1464 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3533 := Oom.fuse_cancel _ _ _ _ _ _ q3532 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3534 := Oom.fuse_both _ _ _ _ _ _ q3533 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 9) rfl
   have q3536 := Oom.fuse_cancel _ _ _ _ _ _ q1464 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3537 := Oom.fuse_both _ _ _ _ _ _ q3536 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3542 := fun (q3507 : Oom.Miss false q190 → Oom.Miss false q146 → Oom.Miss true q192 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3508 → Oom.Miss true (Oom.dot
     (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q194 → Oom.Miss true q2225 → False)
     (q3509 : Oom.Miss false q190 → Oom.Miss false q146 → Oom.Miss true q2250 → Oom.Miss true q2252 → Oom.Miss true q2254 → Oom.Miss true q2256 → Oom.Miss true q2225 → Oom.Miss true q2227 → Oom.Miss true q257 → Oom.Miss true (Oom.dot
     (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q3510 : Oom.Miss false q190) (q3511 : Oom.Miss false q146) (q3512 : Oom.Miss true q192) (q3513 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q3514 : Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q3515 : Oom.Miss true q194) (q3516 : Oom.Miss true q2225) (q3517 : Oom.Miss true q2227) =>
     have q3524 := (fun (q3518 : Oom.Miss true q3508) => have q3522 := (Oom.fuse_neg _ _ _ _ _ _ q3521 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3514 q3518 :);
     (q3507 q3510 q3511 q3512 q3513 q3518 q3514 q3515 q3522 :) :); have q3531 := (Oom.weaken true false (Int.negSucc 9) (Int.negSucc 0) q189 rfl q3510 :); have q3539 := (Oom.weaken true true (Int.negSucc 13)
     (Int.negSucc 4) q193 rfl q3515 :); have q3541 := (fun (q3525 : Oom.Holds true q3508) => have q3530 := (Oom.fuse_pos _ _ _ _ _ _ q3529 rfl rfl rfl true _ q3512 q3525 :); have q3535 := (Oom.fuse_pos _ _ _ _ _ _ q3534 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3531 q3525 :); have q3538 := (Oom.fuse_pos _ _ _ _ _ _ q3537 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3525 :); (q3509 q3510 q3511 q3530 q3535
     (@Oom.fuse_pos _ _ _ q2254 q3508 _ (@Oom.fuse_both _ _ _ q2253 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q3526 q278 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q3513 q3525) q3538 q3516 q3517 q3539 q3514 :) :); (Oom.pivot _ _ q3524 q3541 :)
   have q3554 := Oom.fuse_left _ _ _ _ _ _ q200 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3555 := Oom.fuse_cancel _ _ _ _ _ _ q3554 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3556 := Oom.fuse_both _ _ _ _ _ _ q3555 Oom.dotU (Int.negSucc 13) (Int.negSucc 3) (Int.negSucc 9) rfl
   have q3558 := Oom.fuse_cancel _ _ _ _ _ _ q199 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3559 := Oom.fuse_left _ _ _ _ _ _ q3558 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3560 := Oom.fuse_cancel _ _ _ _ _ _ q3559 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3561 := Oom.fuse_both _ _ _ _ _ _ q3560 Oom.dotU (Int.negSucc 13) (Int.negSucc 3) (Int.negSucc 9) rfl
   have q3564 := Oom.fuse_left _ _ _ _ _ _ q200 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3565 := Oom.fuse_cancel _ _ _ _ _ _ q3564 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3566 := Oom.fuse_both _ _ _ _ _ _ q3565 Oom.dotU (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3571 := Oom.fuse_left _ _ _ _ _ _ q206 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3572 := Oom.fuse_cancel _ _ _ _ _ _ q3571 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3573 := Oom.fuse_both _ _ _ _ _ _ q3572 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 4) rfl
   have q3576 := Oom.fuse_cancel _ _ _ _ _ _ q206 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3577 := Oom.fuse_both _ _ _ _ _ _ q3576 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 4) rfl
   have q3581 := fun (q3543 : Oom.Miss false q190 → Oom.Miss false q146 → Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU q2283) → Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU q2284) → Oom.Miss true (Oom.dot
     (Int.negSucc 5) Oom.dotU q303) → Oom.Miss true q2285 → Oom.Miss true q2286 → False) (q3544 : Oom.Miss false q301 → Oom.Miss false q190 → Oom.Miss false q2289 → Oom.Miss false q146 → Oom.Miss true q257 → Oom.Miss true (Oom.dot
     (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q2225 → False) (q3545 : Oom.Miss false q190) (q3546 : Oom.Miss false q146) (q3547 : Oom.Miss true q192) (q3548 : Oom.Miss true (Oom.dot
     (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q3549 : Oom.Miss true q3508) (q3550 : Oom.Miss true (Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q3551 : Oom.Miss true q194)
     (q3552 : Oom.Miss true q2225) => have q3562 := (Oom.weaken true false (Int.negSucc 9) (Int.negSucc 0) q189 rfl q3545 :); have q3569 := (fun (q3553 : Oom.Miss true q2285) =>
     have q3557 := (Oom.fuse_neg _ _ _ _ _ _ q3556 rfl rfl rfl true _ q3547 q3553 :); have q3563 := (Oom.fuse_neg _ _ _ _ _ _ q3561 rfl rfl rfl true _ q3562 q3553 :); have q3567 := (Oom.fuse_neg _ _ _ _ _ _ q3566 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3549 q3553 :); (q3543 q3545 q3546 q3557 q3563 (@Oom.fuse_neg _ _ _ _ q2285 _ (@Oom.fuse_both _ _ _ q303 q305 _ (@Oom.fuse_cancel _ _ _ _ _ _ q200 q299 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3548 q3553) q3553 q3567 :) :); have q3575 := (Oom.weaken true true (Int.negSucc 13) (Int.negSucc 4) q193 rfl q3551 :);
     have q3578 := (Oom.weaken true true (Int.negSucc 4) (Int.negSucc 3) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q3550 :); have q3580 := (fun (q3570 : Oom.Holds true q2285) =>
     have q3574 := (Oom.fuse_pos _ _ _ _ _ _ q3573 rfl rfl rfl false _ q3551 q3570 :); have q3579 := (Oom.fuse_pos _ _ _ _ _ _ q3577 rfl rfl rfl false _ q3578 q3570 :); (q3544 q3579 q3545 q3574 q3546 q3575 q3550 q3552 :) :);
     (Oom.pivot _ _ q3569 q3580 :)
   have q3585 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   let q3588 := Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) q21)
   let q3589 := Oom.dot (Int.negSucc 4) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) (Oom.dot (Int.negSucc 1) (Oom.L k) Oom.dotZ))
   let q3590 := Oom.dot (Int.ofNat 1) (Oom.L 1) q18
   let q3591 := Oom.dot (Int.negSucc 20) Oom.dotU q3590
   let q3592 := Oom.dot (Int.ofNat 2) (Oom.L 1) q18
   let q3593 := Oom.dot (Int.negSucc 24) Oom.dotU q3592
   have q3601 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
   have q3602 := Oom.fuse_left _ _ _ _ _ _ q3601 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3603 := Oom.fuse_cancel _ _ _ _ _ _ q3602 (Oom.L 1) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q3604 := Oom.fuse_both _ _ _ _ _ _ q3603 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) rfl
   have q3607 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3)
   have q3608 := Oom.fuse_cancel _ _ _ _ _ _ q3607 (Oom.L 1) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q3609 := Oom.fuse_both _ _ _ _ _ _ q3608 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3611 := Oom.fuse_left _ _ _ _ _ _ q3601 (Oom.L k) (Int.negSucc 1) (Int.negSucc 1) rfl
   have q3612 := Oom.fuse_cancel _ _ _ _ _ _ q3611 (Oom.L 1) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q3613 := Oom.fuse_both _ _ _ _ _ _ q3612 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) rfl
   have q3615 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3616 := Oom.fuse_cancel _ _ _ _ _ _ q3615 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3617 := Oom.fuse_both _ _ _ _ _ _ q3616 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) rfl
   have q3619 := Oom.fuse_left _ _ _ _ _ _ q3601 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3620 := Oom.fuse_cancel _ _ _ _ _ _ q3619 (Oom.L 1) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q3621 := Oom.fuse_both _ _ _ _ _ _ q3620 Oom.dotU (Int.negSucc 24) (Int.ofNat 0) (Int.negSucc 24) rfl
   have q3626 := fun (q3586 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q3587 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true q124 → Oom.Miss true q107 → Oom.Miss true q3591 → Oom.Miss true q3593 → False) (q3594 : Oom.Miss false q126) (q3595 : Oom.Miss true q23) (q3596 : Oom.Miss true q124)
     (q3597 : Oom.Miss true q107) => have q3599 := (fun (q3598 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q3586 q3598 :); have q3605 := (Oom.weaken true false (Int.negSucc 3)
     (Int.negSucc 0) q21 rfl q3594 :); have q3622 := (Oom.weaken true true (Int.negSucc 24) (Int.negSucc 20) q18 rfl q3597 :); have q3625 := (fun (q3600 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ))) => have q3606 := (Oom.fuse_pos _ _ _ _ _ _ q3604 rfl rfl rfl true _ q3605 q3600 :); have q3610 := (Oom.fuse_pos _ _ _ _ _ _ q3609 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q3600 :);
     have q3614 := (Oom.fuse_pos _ _ _ _ _ _ q3613 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3595 q3600 :); have q3618 := (Oom.fuse_pos _ _ _ _ _ _ q3617 rfl rfl rfl true _ q3597 q3600 :);
     have q3623 := (Oom.fuse_pos _ _ _ _ _ _ q3621 rfl rfl rfl true _ q3622 q3600 :); (q3587 q3594 (@Oom.fuse_pos _ _ _ _ _ _ q1465 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ Oom.miss_zero q3600) q3606 q3610 q3614 q3596 q3597 q3618 q3623 :) :); (Oom.pivot _ _ q3599 q3625 :)
   have q3641 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 23)
   have q3642 := Oom.fuse_cancel _ _ _ _ _ _ q3641 (Oom.L 1) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q3643 := Oom.fuse_both _ _ _ _ _ _ q3642 Oom.dotU (Int.negSucc 22) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3647 := fun (q3627 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q3628 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q124 → Oom.Miss true q107 → Oom.Miss true q3591 → Oom.Miss true q3593 → False)
     (q3629 : Oom.Miss false q126) (q3630 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q3631 : Oom.Miss true q3588) (q3632 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot
     (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q3633 : Oom.Miss true q3589) (q3634 : Oom.Miss true q124) (q3635 : Oom.Miss true q107) (q3636 : Oom.Miss true q3591) (q3637 : Oom.Miss true q3593) => have q3639 := (fun (q3638 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q3627 q3638 :); have q3646 := (fun (q3640 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) =>
     have q3644 := (Oom.fuse_pos _ _ _ _ _ _ q3643 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q3640 :); (q3628 q3629 q3630 (@Oom.fuse_pos _ _ _ _ _ _ q527 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ Oom.miss_zero q3640) q3631 q3632 q3633 q3644 q3634 q3635 q3636 q3637 :) :); (Oom.pivot _ _ q3639 q3646 :)
   let q3649 := Oom.dot (Int.ofNat 1) (Oom.L 1) q21
   let q3650 := Oom.dot (Int.ofNat 1) (Oom.L w) q3649
   let q3651 := Oom.dot (Int.negSucc 4) Oom.dotU q3650
   let q3652 := Oom.dot (Int.negSucc 4) Oom.dotU q184
   let q3654 := Oom.dot (Int.negSucc 0) (Oom.L w) q18
   let q3655 := Oom.dot (Int.negSucc 17) Oom.dotU q3654
   let q3656 := Oom.dot (Int.negSucc 3) Oom.dotU q193
   let q3657 := Oom.dot (Int.negSucc 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L w) q3590)
   have q3670 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3671 := Oom.fuse_cancel _ _ _ _ _ _ q3670 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3672 := Oom.fuse_cancel _ _ _ _ _ _ q3671 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3673 := Oom.fuse_both _ _ _ _ _ _ q3672 Oom.dotU (Int.negSucc 4) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q3676 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.negSucc 4) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q3682 := Oom.fuse_right _ _ _ _ _ _ q3615 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3683 := Oom.fuse_cancel _ _ _ _ _ _ q3682 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3684 := Oom.fuse_both _ _ _ _ _ _ q3683 Oom.dotU (Int.negSucc 17) (Int.negSucc 3) (Int.negSucc 21) rfl
   have q3687 := Oom.fuse_cancel _ _ _ _ _ _ q360 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3688 := Oom.fuse_cancel _ _ _ _ _ _ q3687 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3689 := Oom.fuse_both _ _ _ _ _ _ q3688 Oom.dotU (Int.negSucc 9) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q3693 := Oom.fuse_both _ _ _ _ _ _ q3615 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q3694 := Oom.fuse_cancel _ _ _ _ _ _ q3693 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3695 := Oom.fuse_both _ _ _ _ _ _ q3694 Oom.dotU (Int.negSucc 20) (Int.negSucc 3) (Int.negSucc 24) rfl
   have q3697 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 4) rfl
   have q3700 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.negSucc 3) (Int.negSucc 3) (Int.negSucc 3) rfl
   have q3704 := fun (q3648 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q124 → Oom.Miss true q107 → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true q3652 → Oom.Miss true q3591 → False)
     (q3653 : Oom.Miss false q190 → Oom.Miss true q3655 → Oom.Miss true q192 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3656 → Oom.Miss true q3657 → False) (q3658 : Oom.Miss false q126) (q3659 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q3660 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q3661 : Oom.Miss true q3588) (q3662 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)))
     (q3663 : Oom.Miss true q3589) (q3664 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q3665 : Oom.Miss true q124) (q3666 : Oom.Miss true q107) (q3667 : Oom.Miss true q3591)
     (q3668 : Oom.Miss true q3593) => have q3674 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q21 rfl q3658 :); have q3677 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 0) (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ) rfl q3660 :); have q3680 := (fun (q3669 : Oom.Miss true q228) => have q3675 := (Oom.fuse_neg _ _ _ _ _ _ q3673 rfl rfl rfl true _ q3674 q3669 :);
     have q3678 := (Oom.fuse_neg _ _ _ _ _ _ q3676 rfl rfl rfl true _ q3677 q3669 :); (q3648 q3658 q3659 q3660 q3661 q3662 q3663 q3664 q3665 q3666 q3675 q3669 q3678 q3667 :) :); have q3685 := (Oom.weaken true true (Int.negSucc 21)
     (Int.negSucc 20) q3590 rfl q3667 :); have q3691 := (Oom.weaken true true (Int.negSucc 1) (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q3660 :); have q3692 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0)
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q3659 :); have q3698 := (Oom.weaken true true (Int.negSucc 4) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q3659 :); have q3701 := (Oom.weaken true true (Int.negSucc 3)
     (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q3659 :); have q3703 := (fun (q3681 : Oom.Holds true q228) => have q3686 := (Oom.fuse_pos _ _ _ _ _ _ q3684 rfl rfl rfl true _ q3685 q3681 :);
     have q3690 := (Oom.fuse_pos _ _ _ _ _ _ q3689 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q3681 :); have q3696 := (Oom.fuse_pos _ _ _ _ _ _ q3695 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q3668 q3681 :); have q3699 := (Oom.fuse_pos _ _ _ _ _ _ q3697 rfl rfl rfl false _ q3698 q3681 :); have q3702 := (Oom.fuse_pos _ _ _ _ _ _ q3700 rfl rfl rfl true _ q3701 q3681 :);
     (q3653 q3699 q3686 q3690 q3691 q3692 q3702 q3696 :) :); (Oom.pivot _ _ q3680 q3703 :)
   let q3706 := Oom.dot (Int.negSucc 3) Oom.dotU q3650
   let q3707 := Oom.dot (Int.negSucc 2) Oom.dotU q186
   let q3708 := Oom.dot (Int.negSucc 2) Oom.dotU q184
   let q3710 := Oom.dot (Int.negSucc 8) Oom.dotU q191
   have q3726 := Oom.fuse_both _ _ _ _ _ _ q3672 Oom.dotU (Int.negSucc 3) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q3729 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.negSucc 2) (Int.negSucc 2) (Int.ofNat 0) rfl
   have q3734 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 12)
   have q3735 := Oom.fuse_cancel _ _ _ _ _ _ q3734 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3736 := Oom.fuse_cancel _ _ _ _ _ _ q3735 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3737 := Oom.fuse_both _ _ _ _ _ _ q3736 Oom.dotU (Int.negSucc 8) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q3740 := Oom.fuse_both _ _ _ _ _ _ q3683 Oom.dotU (Int.negSucc 17) (Int.negSucc 2) (Int.negSucc 20) rfl
   have q3742 := Oom.fuse_both _ _ _ _ _ _ q152 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q3743 := Oom.fuse_cancel _ _ _ _ _ _ q3742 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3744 := Oom.fuse_both _ _ _ _ _ _ q3743 Oom.dotU (Int.negSucc 9) (Int.negSucc 2) (Int.negSucc 12) rfl
   have q3747 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 3) rfl
   have q3752 := fun (q3705 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true q3708 → Oom.Miss true q124 → Oom.Miss true q107 → False) (q3709 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q3655 → Oom.Miss true q230 → False) (q3711 : Oom.Miss false q126) (q3712 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q3713 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q3714 : Oom.Miss true q3588) (q3715 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)))
     (q3716 : Oom.Miss true q3589) (q3717 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q3718 : Oom.Miss true q124) (q3719 : Oom.Miss true q107) (q3720 : Oom.Miss true q3651)
     (q3721 : Oom.Miss true q228) (q3722 : Oom.Miss true q3652) (q3723 : Oom.Miss true q3591) => have q3725 := (Oom.weaken true true (Int.negSucc 1) (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q3713 :);
     have q3727 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q21 rfl q3711 :); have q3732 := (fun (q3724 : Oom.Miss true q3707) => have q3728 := (Oom.fuse_neg _ _ _ _ _ _ q3726 rfl rfl rfl true _ q3727 q3724 :);
     have q3730 := (Oom.fuse_neg _ _ _ _ _ _ q3729 rfl rfl rfl true _ q3713 q3724 :); (q3705 q3711 q3712 q3725 q3714 q3715 q3716 q3717 q3728 q3724 q3730 q3718 q3719 :) :); have q3739 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 0)
     (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q3713 :); have q3745 := (Oom.weaken true true (Int.negSucc 12) (Int.negSucc 2) (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ) rfl q3715 :); have q3748 := (Oom.weaken true true
     (Int.negSucc 3) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q3712 :); have q3751 := (fun (q3733 : Oom.Holds true q3707) => have q3738 := (Oom.fuse_pos _ _ _ _ _ _ q3737 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q3733 :); have q3741 := (Oom.fuse_pos _ _ _ _ _ _ q3740 rfl rfl rfl true _ q3723 q3733 :); have q3746 := (Oom.fuse_pos _ _ _ _ _ _ q3744 rfl rfl rfl true _ q3745 q3733 :);
     have q3749 := (Oom.fuse_pos _ _ _ _ _ _ q3747 rfl rfl rfl false _ q3748 q3733 :); (q3709 q3711 q3738 q3749 q3739 q3720 q3721 q3712 q3722 q3741 q3746 :) :); (Oom.pivot _ _ q3732 q3751 :)
   let q3754 := Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L w) q21)
   let q3755 := Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L w) Oom.dotZ)
   let q3757 := Oom.dot (Int.negSucc 12) Oom.dotU q193
   have q3771 := Oom.fuse_nil (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)
   have q3772 := Oom.fuse_left _ _ _ _ _ _ q3771 (Oom.L k) (Int.negSucc 0) (Int.negSucc 1) rfl
   have q3773 := Oom.fuse_left _ _ _ _ _ _ q3772 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q3774 := Oom.fuse_cancel _ _ _ _ _ _ q3773 (Oom.L w) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q3775 := Oom.fuse_both _ _ _ _ _ _ q3774 Oom.dotU (Int.negSucc 3) (Int.negSucc 2) (Int.negSucc 4) rfl
   have q3777 := Oom.fuse_left _ _ _ _ _ _ q3771 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q3778 := Oom.fuse_cancel _ _ _ _ _ _ q3777 (Oom.L w) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q3779 := Oom.fuse_both _ _ _ _ _ _ q3778 Oom.dotU (Int.negSucc 2) (Int.negSucc 2) (Int.negSucc 2) rfl
   have q3781 := Oom.fuse_nil (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 7)
   have q3782 := Oom.fuse_cancel _ _ _ _ _ _ q3781 (Oom.L w) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q3783 := Oom.fuse_both _ _ _ _ _ _ q3782 Oom.dotU (Int.negSucc 4) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q3785 := Oom.fuse_nil (Int.ofNat 2) (Int.negSucc 1) (Int.ofNat 2)
   have q3786 := Oom.fuse_left _ _ _ _ _ _ q3785 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3787 := Oom.fuse_cancel _ _ _ _ _ _ q3786 (Oom.L w) (Int.ofNat 2) (Int.ofNat 2) rfl
   have q3788 := Oom.fuse_both _ _ _ _ _ _ q3787 Oom.dotU (Int.negSucc 3) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q3794 := Oom.fuse_nil (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1)
   have q3795 := Oom.fuse_left _ _ _ _ _ _ q3794 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 1) rfl
   have q3796 := Oom.fuse_cancel _ _ _ _ _ _ q3795 (Oom.L w) (Int.negSucc 0) (Int.ofNat 2) rfl
   have q3797 := Oom.fuse_both _ _ _ _ _ _ q3796 Oom.dotU (Int.negSucc 9) (Int.negSucc 2) (Int.negSucc 22) rfl
   have q3799 := Oom.fuse_nil (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 5)
   have q3800 := Oom.fuse_cancel _ _ _ _ _ _ q3799 (Oom.L w) (Int.negSucc 0) (Int.ofNat 2) rfl
   have q3801 := Oom.fuse_both _ _ _ _ _ _ q3800 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q3804 := Oom.fuse_left _ _ _ _ _ _ q3794 (Oom.L k) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q3805 := Oom.fuse_cancel _ _ _ _ _ _ q3804 (Oom.L w) (Int.negSucc 0) (Int.ofNat 2) rfl
   have q3806 := Oom.fuse_both _ _ _ _ _ _ q3805 Oom.dotU (Int.negSucc 17) (Int.negSucc 2) (Int.negSucc 38) rfl
   have q3808 := Oom.fuse_left _ _ _ _ _ _ q3794 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q3809 := Oom.fuse_cancel _ _ _ _ _ _ q3808 (Oom.L w) (Int.negSucc 0) (Int.ofNat 2) rfl
   have q3810 := Oom.fuse_both _ _ _ _ _ _ q3809 Oom.dotU (Int.negSucc 12) (Int.negSucc 2) (Int.negSucc 28) rfl
   have q3815 := fun (q3753 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true q3652 → Oom.Miss true q3754 → Oom.Miss true q3755 → False) (q3756 : Oom.Miss false q126 → Oom.Miss true q192 → Oom.Miss false q190 → Oom.Miss true
     (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3708 → Oom.Miss true q3655 → Oom.Miss true q107 → Oom.Miss true q3757 → False) (q3758 : Oom.Miss false q126) (q3759 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) (q3760 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q3761 : Oom.Miss true q3588) (q3762 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ))) (q3763 : Oom.Miss true q3589) (q3764 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q3765 : Oom.Miss true q3706) (q3766 : Oom.Miss true q3707)
     (q3767 : Oom.Miss true q3708) (q3768 : Oom.Miss true q124) (q3769 : Oom.Miss true q107) => have q3789 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q21 rfl q3758 :); have q3792 := (fun (q3770 : Oom.Miss true q3755) =>
     have q3776 := (Oom.fuse_neg _ _ _ _ _ _ q3775 rfl rfl rfl true _ q3763 q3770 :); have q3780 := (Oom.fuse_neg _ _ _ _ _ _ q3779 rfl rfl rfl true _ q3762 q3770 :); have q3784 := (Oom.fuse_neg _ _ _ _ _ _ q3783 rfl rfl rfl true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q3770 :); have q3790 := (Oom.fuse_neg _ _ _ _ _ _ q3788 rfl rfl rfl true _ q3789 q3770 :); (q3753 q3758 q3759 q3760 q3761 q3762 q3776 q3780 q3784 q3790 q3770 :) :);
     have q3803 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q3759 :); have q3811 := (Oom.weaken true true (Int.negSucc 28) (Int.negSucc 2) (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ) rfl q3762 :); have q3814 := (fun (q3793 : Oom.Holds true q3755) => have q3798 := (Oom.fuse_pos _ _ _ _ _ _ q3797 rfl rfl rfl true _ q3764 q3793 :); have q3802 := (Oom.fuse_pos _ _ _ _ _ _ q3801 rfl rfl rfl false _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q3793 :); have q3807 := (Oom.fuse_pos _ _ _ _ _ _ q3806 rfl rfl rfl true _ q3768 q3793 :); have q3812 := (Oom.fuse_pos _ _ _ _ _ _ q3810 rfl rfl rfl true _ q3811 q3793 :);
     (q3756 q3758 q3798 q3802 q3760 q3765 q3766 q3803 q3767 q3807 q3769 q3812 :) :); (Oom.pivot _ _ q3792 q3814 :)
   let q3817 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L w) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))
   let q3819 := Oom.dot (Int.negSucc 9) Oom.dotU q189
   have q3831 := Oom.fuse_both _ _ _ _ _ _ q3670 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) rfl
   have q3832 := Oom.fuse_cancel _ _ _ _ _ _ q3831 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3833 := Oom.fuse_both _ _ _ _ _ _ q3832 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q3835 := Oom.fuse_both _ _ _ _ _ _ q199 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2) rfl
   have q3836 := Oom.fuse_cancel _ _ _ _ _ _ q3835 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3837 := Oom.fuse_both _ _ _ _ _ _ q3836 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
   have q3839 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 1) (Int.ofNat 1)
   have q3840 := Oom.fuse_right _ _ _ _ _ _ q3839 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 2) rfl
   have q3841 := Oom.fuse_cancel _ _ _ _ _ _ q3840 (Oom.L w) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q3842 := Oom.fuse_both _ _ _ _ _ _ q3841 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
   have q3845 := Oom.fuse_cancel _ _ _ _ _ _ q3519 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3846 := Oom.fuse_both _ _ _ _ _ _ q3845 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) rfl
   have q3852 := Oom.fuse_both _ _ _ _ _ _ q218 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3853 := Oom.fuse_cancel _ _ _ _ _ _ q3852 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3854 := Oom.fuse_both _ _ _ _ _ _ q3853 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 4) rfl
   have q3858 := Oom.fuse_cancel _ _ _ _ _ _ q3526 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3859 := Oom.fuse_both _ _ _ _ _ _ q3858 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 9) rfl
   have q3863 := fun (q3816 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3817 → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true q3652 → Oom.Miss true q3755 → False) (q3818 : Oom.Miss false q126 → Oom.Miss true q192 → Oom.Miss true q3819 → Oom.Miss true
     (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q3754 → Oom.Miss true q3755 → False) (q3820 : Oom.Miss false q126) (q3821 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q3822 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q3823 : Oom.Miss true q3588) (q3824 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)))
     (q3825 : Oom.Miss true q3706) (q3826 : Oom.Miss true q3707) (q3827 : Oom.Miss true q3652) (q3828 : Oom.Miss true q3754) (q3829 : Oom.Miss true q3755) => have q3844 := (Oom.weaken true true (Int.negSucc 4) (Int.ofNat 0) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q3821 :); have q3849 := (fun (q3830 : Oom.Miss true q3817) => have q3834 := (Oom.fuse_neg _ _ _ _ _ _ q3833 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3823 q3830 :);
     have q3838 := (Oom.fuse_neg _ _ _ _ _ _ q3837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3824 q3830 :); have q3843 := (Oom.fuse_neg _ _ _ _ _ _ q3842 rfl rfl rfl true _ q3824 q3830 :);
     have q3847 := (Oom.fuse_neg _ _ _ _ _ _ q3846 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3844 q3830 :); (q3816 q3820 q3821 q3822 q3830 q3834 q3838 q3847 q3843 :) :); have q3851 := (Oom.weaken true true
     (Int.negSucc 4) (Int.negSucc 1) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q3822 :); have q3856 := (Oom.weaken true true (Int.negSucc 12) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q3821 :);
     have q3857 := (Oom.weaken true true (Int.negSucc 9) (Int.negSucc 1) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q3822 :); have q3862 := (fun (q3850 : Oom.Holds true q3817) => have q3855 := (Oom.fuse_pos _ _ _ _ _ _ q3854
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3851 q3850 :); have q3860 := (Oom.fuse_pos _ _ _ _ _ _ q3859 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3857 q3850 :);
     (q3818 q3820 q3855 q3860 q3822 q3825 q3826 q3856 q3827 q3828 q3829 :) :); (Oom.pivot _ _ q3849 q3862 :)
   let q3865 := Oom.dot (Int.ofNat 0) Oom.dotU q184
   have q3878 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3879 := Oom.fuse_cancel _ _ _ _ _ _ q3878 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3880 := Oom.fuse_both _ _ _ _ _ _ q3879 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 9) rfl
   have q3883 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10)
   have q3884 := Oom.fuse_cancel _ _ _ _ _ _ q3883 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3885 := Oom.fuse_both _ _ _ _ _ _ q3884 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3890 := fun (q3864 : Oom.Miss false q126 → Oom.Miss false q3865 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False)
     (q3866 : Oom.Miss false q126 → Oom.Miss true q192 → Oom.Miss true q3819 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3817 → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q3755 → False)
     (q3867 : Oom.Miss false q126) (q3868 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q3869 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))
     (q3870 : Oom.Miss true q3817) (q3871 : Oom.Miss true q3706) (q3872 : Oom.Miss true q3707) (q3873 : Oom.Miss true q3652) (q3874 : Oom.Miss true q3755) => have q3876 := (fun (q3875 : Oom.Miss false q3865) => q3864 q3867 q3875 q3868 :);
     have q3881 := (Oom.weaken true true (Int.negSucc 9) (Int.negSucc 1) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q3869 :); have q3887 := (Oom.weaken true true (Int.negSucc 12) (Int.ofNat 0) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ) rfl q3868 :); have q3889 := (fun (q3877 : Oom.Holds false q3865) => have q3882 := (Oom.fuse_pos _ _ _ _ _ _ q3880 rfl rfl rfl true _ q3881 q3877 :); have q3886 := (Oom.fuse_pos _ _ _ _ _ _ q3885 rfl rfl rfl true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q3877 :); (q3866 q3867 q3882 q3886 q3869 q3870 q3871 q3872 q3887 q3873 q3874 :) :); (Oom.pivot _ _ q3876 q3889 :)
   let q3892 := Oom.dot (Int.ofNat 1) q299 q21
   let q3893 := Oom.dot (Int.negSucc 13) Oom.dotU q3892
   let q3894 := Oom.dot (Int.ofNat 1) q299 q3649
   let q3896 := Oom.dot (Int.negSucc 0) q299 q18
   let q3897 := Oom.dot (Int.negSucc 17) Oom.dotU q3896
   have q3902 := Oom.fuse_cancel _ _ _ _ _ _ q199 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3903 := Oom.fuse_left _ _ _ _ _ _ q3902 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3904 := Oom.fuse_cancel _ _ _ _ _ _ q3903 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3905 := Oom.fuse_both _ _ _ _ _ _ q3904 Oom.dotU (Int.negSucc 13) (Int.negSucc 13) (Int.ofNat 0) rfl
   have q3909 := Oom.fuse_right _ _ _ _ _ _ q152 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3910 := Oom.fuse_cancel _ _ _ _ _ _ q3909 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3911 := Oom.fuse_both _ _ _ _ _ _ q3910 Oom.dotU (Int.negSucc 0) (Int.negSucc 13) (Int.negSucc 14) rfl
   have q3914 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 32)
   have q3915 := Oom.fuse_cancel _ _ _ _ _ _ q3914 (Oom.L k) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3916 := Oom.fuse_cancel _ _ _ _ _ _ q3915 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3917 := Oom.fuse_both _ _ _ _ _ _ q3916 Oom.dotU (Int.negSucc 17) (Int.negSucc 13) (Int.negSucc 0) rfl
   have q3921 := fun (q3891 : Oom.Miss false q126 → Oom.Miss false q3865 → Oom.Miss true q3893 → Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU q3894) → False)
     (q3895 : Oom.Miss false q301 → Oom.Miss false q3865 → Oom.Miss true q3897 → Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q3898 : Oom.Miss false q126)
     (q3899 : Oom.Miss false q3865) (q3900 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q3907 := (fun (q3901 : Oom.Miss true q3893) =>
     have q3906 := (Oom.fuse_neg _ _ _ _ _ _ q3905 rfl rfl rfl true _ q3900 q3901 :); (q3891 q3898 q3899 q3901 q3906 :) :); have q3912 := (Oom.weaken true false (Int.negSucc 14) (Int.negSucc 0) q21 rfl q3898 :);
     have q3919 := (Oom.weaken true true (Int.negSucc 13) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q3900 :); have q3920 := (fun (q3908 : Oom.Holds true q3893) =>
     have q3913 := (Oom.fuse_pos _ _ _ _ _ _ q3911 rfl rfl rfl false _ q3912 q3908 :); have q3918 := (Oom.fuse_pos _ _ _ _ _ _ q3917 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q3908 :); (q3895 q3913 q3899 q3918 q3919 :) :);
     (Oom.pivot _ _ q3907 q3920 :)
   let q3924 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q21)
   let q3925 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q3892
   let q3926 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q3894
   have q3935 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3936 := Oom.fuse_cancel _ _ _ _ _ _ q3935 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3937 := Oom.fuse_both _ _ _ _ _ _ q3936 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q3939 := Oom.fuse_left _ _ _ _ _ _ q3935 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3940 := Oom.fuse_cancel _ _ _ _ _ _ q3939 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3941 := Oom.fuse_both _ _ _ _ _ _ q3940 Oom.dotU (Int.ofNat 6) (Int.negSucc 19) (Int.negSucc 13) rfl
   have q3943 := Oom.fuse_left _ _ _ _ _ _ q3935 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3944 := Oom.fuse_left _ _ _ _ _ _ q3943 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3945 := Oom.fuse_cancel _ _ _ _ _ _ q3944 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3946 := Oom.fuse_both _ _ _ _ _ _ q3945 Oom.dotU (Int.ofNat 6) (Int.negSucc 19) (Int.negSucc 13) rfl
   have q3950 := fun (q3922 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q3923 : (Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q126 → Oom.Miss false q3865 → Oom.Miss true q3924 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3925) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3926) → False :))
     (q3927 : Oom.Miss false q126) (q3928 : Oom.Miss false q3865) (q3929 : Oom.Miss true q3893) (q3930 : Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU q3894)) => have q3932 := (fun (q3931 : (Oom.Miss false (Oom.dot
     (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q3922 q3931 :); have q3934 := (Oom.weaken true false (Int.negSucc 2) (Int.negSucc 0) q21 rfl q3927 :); have q3949 := (fun (q3933 : (Oom.Holds false
     (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => have q3938 := (Oom.fuse_pos _ _ _ _ _ _ q3937 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3934 q3933 :);
     have q3942 := (Oom.fuse_pos _ _ _ _ _ _ q3941 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3929 q3933 :); have q3947 := (Oom.fuse_pos _ _ _ _ _ _ q3946 rfl rfl rfl true _ q3930 q3933 :); (q3923
     (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q112 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q3933) q3927 q3928 q3938 q3942 q3947 :) :); (Oom.pivot _ _ q3932 q3949 :)
   let q3952 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q750 q21)
   let q3954 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q18
   let q3955 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q750 q3954)
   have q3965 := Oom.fuse_cancel _ _ _ _ _ _ q3909 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3966 := Oom.fuse_both _ _ _ _ _ _ q3965 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3968 := Oom.fuse_left _ _ _ _ _ _ q3909 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3969 := Oom.fuse_cancel _ _ _ _ _ _ q3968 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3970 := Oom.fuse_both _ _ _ _ _ _ q3969 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q3972 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L k) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3973 := Oom.fuse_left _ _ _ _ _ _ q3972 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3974 := Oom.fuse_cancel _ _ _ _ _ _ q3973 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3975 := Oom.fuse_both _ _ _ _ _ _ q3974 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3977 := Oom.fuse_left _ _ _ _ _ _ q3909 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3978 := Oom.fuse_left _ _ _ _ _ _ q3977 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3979 := Oom.fuse_cancel _ _ _ _ _ _ q3978 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3980 := Oom.fuse_both _ _ _ _ _ _ q3979 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q3982 := Oom.fuse_left _ _ _ _ _ _ q3909 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3983 := Oom.fuse_left _ _ _ _ _ _ q3982 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3984 := Oom.fuse_left _ _ _ _ _ _ q3983 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3985 := Oom.fuse_cancel _ _ _ _ _ _ q3984 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3986 := Oom.fuse_both _ _ _ _ _ _ q3985 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q3990 := fun (q3951 : Oom.Miss false q3952 → False) (q3953 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q753 → Oom.Miss false q3865 → Oom.Miss true q755 → Oom.Miss true q3955 → Oom.Miss true q757 → Oom.Miss true q759 → False :)) (q3956 : (Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q3957 : Oom.Miss false q126) (q3958 : Oom.Miss false q3865) (q3959 : Oom.Miss true q3924) (q3960 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q3925)) (q3961 : Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU q3926)) => have q3963 := (fun (q3962 : Oom.Miss false q3952) => q3951 q3962 :); have q3988 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 2) (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ :) rfl q3956 :); have q3989 := (fun (q3964 : Oom.Holds false q3952) => have q3967 := (Oom.fuse_pos _ _ _ _ _ _ q3966 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3957 q3964 :);
     have q3971 := (Oom.fuse_pos _ _ _ _ _ _ q3970 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3959 q3964 :); have q3976 := (Oom.fuse_pos _ _ _ _ _ _ q3975 rfl rfl rfl true _ q3956 q3964 :);
     have q3981 := (Oom.fuse_pos _ _ _ _ _ _ q3980 rfl rfl rfl true _ q3960 q3964 :); have q3987 := (Oom.fuse_pos _ _ _ _ _ _ q3986 rfl rfl rfl true _ q3961 q3964 :); (q3953 q3988 q3967 q3958 q3971 q3976 q3981 q3987 :) :);
     (Oom.pivot _ _ q3963 q3989 :)
   have q3991 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q749))
   let q3994 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q810 q18)
   have q4006 := Oom.fuse_right _ _ _ _ _ _ q3615 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4007 := Oom.fuse_right _ _ _ _ _ _ q4006 q750 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4008 := Oom.fuse_cancel _ _ _ _ _ _ q4007 q810 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4009 := Oom.fuse_both _ _ _ _ _ _ q4008 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4014 := fun (q3992 : (Oom.Miss false q811 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q753 → False :))
     (q3993 : Oom.Miss false q3865 → Oom.Miss true q814 → Oom.Miss true q3994 → Oom.Miss true q816 → Oom.Miss true q818 → False) (q3995 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) :)) (q3996 : Oom.Miss false q753) (q3997 : Oom.Miss false q3865) (q3998 : Oom.Miss true q755) (q3999 : Oom.Miss true q3955) (q4000 : Oom.Miss true q757) (q4001 : Oom.Miss true q759) => have q4003 := (fun
     (q4002 : Oom.Miss false q811) => q3992 q4002 q3995 q3996 :); have q4013 := (fun (q4004 : Oom.Holds false q811) => have q4005 := (Oom.fuse_pos _ _ _ _ _ _ q839 rfl rfl rfl true _ q3998 q4004 :);
     have q4010 := (Oom.fuse_pos _ _ _ _ _ _ q4009 rfl rfl rfl true _ q3999 q4004 :); have q4011 := (Oom.fuse_pos _ _ _ _ _ _ q844 rfl rfl rfl true _ q4000 q4004 :);
     have q4012 := (Oom.fuse_pos _ _ _ _ _ _ q849 rfl rfl rfl true _ q4001 q4004 :); (q3993 q3997 q4005 q4010 q4011 q4012 :) :); (Oom.pivot _ _ q4003 q4013 :)
   let q4017 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q874 q18)
   have q4026 := Oom.fuse_right _ _ _ _ _ _ q3615 q810 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4027 := Oom.fuse_cancel _ _ _ _ _ _ q4026 q874 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4028 := Oom.fuse_both _ _ _ _ _ _ q4027 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4034 := fun (q4015 : Oom.Miss false q875 → False) (q4016 : Oom.Miss false q3865 → Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q880 → Oom.Miss true q882 → False) (q4018 : Oom.Miss false q3865)
     (q4019 : Oom.Miss true q814) (q4020 : Oom.Miss true q3994) (q4021 : Oom.Miss true q816) (q4022 : Oom.Miss true q818) => have q4032 := (fun (q4024 : Oom.Holds false q875) =>
     have q4025 := (Oom.fuse_pos _ _ _ _ _ _ q899 rfl rfl rfl true _ q4019 q4024 :); have q4029 := (Oom.fuse_pos _ _ _ _ _ _ q4028 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4020 q4024 :);
     have q4030 := (Oom.fuse_pos _ _ _ _ _ _ q903 rfl rfl rfl true _ q4021 q4024 :); have q4031 := (Oom.fuse_pos _ _ _ _ _ _ q907 rfl rfl rfl true _ q4022 q4024 :); (q4016 q4018 q4025 q4029 q4030 q4031 :) :);
     (Oom.pivot _ _ (fun (q4023 : Oom.Miss false q875) => q4015 q4023) q4032 :)
   let q4037 := Oom.dot (Int.ofNat 4) Oom.dotU q879
   have q4049 := fun (q4035 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ)) → False)
     (q4036 : Oom.Miss false q3865 → Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q931 → Oom.Miss true q933 → False) (q4038 : Oom.Miss false q3865) (q4039 : Oom.Miss true q878) (q4040 : Oom.Miss true q4017)
     (q4041 : Oom.Miss true q880) (q4042 : Oom.Miss true q882) => have q4044 := (fun (q4043 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) => q4035 q4043 :);
     have q4046 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 6) q879 rfl q4041 :); have q4048 := (fun (q4045 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) =>
     q4036 q4038 q4039 q4040 q4046 (@Oom.fuse_pos _ _ _ q931 _ q880 q952 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4041 q4045) (@Oom.fuse_pos _ _ _ q933 _ q882 q956 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q4042 q4045) :); (Oom.pivot _ _ q4044 q4048 :)
   let q4052 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q982 Oom.dotZ)
   have q4061 := Oom.fuse_cancel _ _ _ _ _ _ q1002 q982 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4062 := Oom.fuse_both _ _ _ _ _ _ q4061 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q4066 := fun (q4050 : Oom.Miss false q983 → False) (q4051 : Oom.Miss false q4052 → Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q931 → Oom.Miss true q933 → False) (q4053 : Oom.Miss false q3865)
     (q4054 : Oom.Miss true q878) (q4055 : Oom.Miss true q4017) (q4056 : Oom.Miss true q4037) (q4057 : Oom.Miss true q931) (q4058 : Oom.Miss true q933) => have q4064 := (fun (q4060 : Oom.Holds false q983) =>
     have q4063 := (Oom.fuse_pos _ _ _ _ _ _ q4062 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4053 q4060 :); (q4051 q4063 q4054 q4055 q4056 q4057 q4058 :) :);
     (Oom.pivot _ _ (fun (q4059 : Oom.Miss false q983) => q4050 q4059) q4064 :)
   have q4080 := fun (q4067 : Oom.Miss false q1549 → Oom.Miss false q4052 → False) (q4068 : Oom.Miss false q4052 → Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU q1577) → Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q931 → Oom.Miss true q933 → False) (q4069 : Oom.Miss false q4052) (q4070 : Oom.Miss true q878) (q4071 : Oom.Miss true q4017)
     (q4072 : Oom.Miss true q4037) (q4073 : Oom.Miss true q931) (q4074 : Oom.Miss true q933) => have q4076 := (fun (q4075 : Oom.Miss false q1549) => q4067 q4075 q4069 :); have q4079 := (fun (q4077 : Oom.Holds false q1549) => q4068 q4069
     (@Oom.fuse_pos _ _ _ _ q1549 _ (@Oom.fuse_both _ _ _ q1577 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q152 q1545 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q4077) q4070 q4071 q4072 q4073 q4074 :); (Oom.pivot _ _ q4076 q4079 :)
   have q4081 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1544))
   let q4083 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1573 q1577)
   have q4095 := Oom.fuse_right _ _ _ _ _ _ q152 q1545 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4096 := Oom.fuse_cancel _ _ _ _ _ _ q4095 q1573 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4097 := Oom.fuse_both _ _ _ _ _ _ q4096 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q4100 := fun (q4082 : Oom.Miss false q4083 → Oom.Miss false q4052 → False) (q4084 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU q1598) → Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q931 → Oom.Miss true q933 → False) (q4085 : Oom.Miss false q4052) (q4086 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU q1577)) (q4087 : Oom.Miss true q878) (q4088 : Oom.Miss true q4017) (q4089 : Oom.Miss true q4037) (q4090 : Oom.Miss true q931) (q4091 : Oom.Miss true q933) => have q4093 := (fun (q4092 : Oom.Miss false q4083) =>
     q4082 q4092 q4085 :); have q4099 := (fun (q4094 : Oom.Holds false q4083) => have q4098 := (Oom.fuse_pos _ _ _ _ _ _ q4097 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4086 q4094 :);
     (q4084 q4098 q4087 q4088 q4089 q4090 q4091 :) :); (Oom.pivot _ _ q4093 q4099 :)
   have q4101 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1572))
   have q4113 := Oom.fuse_right _ _ _ _ _ _ q152 q1573 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4114 := Oom.fuse_cancel _ _ _ _ _ _ q4113 q1597 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4115 := Oom.fuse_both _ _ _ _ _ _ q4114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q4118 := fun (q4102 : Oom.Miss false q1599 → False) (q4103 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1597 Oom.dotZ)) → Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q931 → Oom.Miss true q933 → False) (q4104 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q1598))
     (q4105 : Oom.Miss true q878) (q4106 : Oom.Miss true q4017) (q4107 : Oom.Miss true q4037) (q4108 : Oom.Miss true q931) (q4109 : Oom.Miss true q933) => have q4111 := (fun (q4110 : Oom.Miss false q1599) => q4102 q4110 :);
     have q4117 := (fun (q4112 : Oom.Holds false q1599) => have q4116 := (Oom.fuse_pos _ _ _ _ _ _ q4115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4104 q4112 :);
     (q4103 q4116 q4105 q4106 q4107 q4108 q4109 :) :); (Oom.pivot _ _ q4111 q4117 :)
   let q4120 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1621 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))
   let q4122 := Oom.dot (Int.ofNat 5) Oom.dotU q1622
   have q4132 := Oom.fuse_cancel _ _ _ _ _ _ q2975 q1621 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4133 := Oom.fuse_both _ _ _ _ _ _ q4132 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
   have q4136 := fun (q4119 : Oom.Miss false q4120 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1597 Oom.dotZ)) → False)
     (q4121 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q931 → Oom.Miss true q4122 → False) (q4123 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1597 Oom.dotZ)))
     (q4124 : Oom.Miss true q878) (q4125 : Oom.Miss true q4017) (q4126 : Oom.Miss true q4037) (q4127 : Oom.Miss true q931) (q4128 : Oom.Miss true q933) => have q4130 := (fun (q4129 : Oom.Miss false q4120) => q4119 q4129 q4123 :);
     have q4135 := (fun (q4131 : Oom.Holds false q4120) => have q4134 := (Oom.fuse_pos _ _ _ _ _ _ q4133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4128 q4131 :); (q4121 q4124 q4125 q4126 q4127 q4134 :) :);
     (Oom.pivot _ _ q4130 q4135 :)
   have q4137 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1620))
   let q4139 := Oom.dot (Int.ofNat 5) Oom.dotU q1644
   have q4151 := fun (q4138 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4139 → Oom.Miss true q931 → False) (q4140 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1643 (Oom.dot
     (Int.ofNat 1) q1621 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1643 Oom.dotZ)) → False) (q4141 : Oom.Miss true q878)
     (q4142 : Oom.Miss true q4017) (q4143 : Oom.Miss true q4037) (q4144 : Oom.Miss true q931) (q4145 : Oom.Miss true q4122) => have q4147 := (fun (q4146 : Oom.Miss true q4139) => q4138 q4141 q4142 q4143 q4146 q4144 :); have q4150 := (fun
     (q4148 : Oom.Holds true q4139) => q4140 (@Oom.fuse_pos _ _ _ _ q4139 q4122 (@Oom.fuse_both _ _ _ _ q1644 q1622 q1657 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4145 q4148)
     (@Oom.fuse_pos _ _ _ _ q4139 q4037 (@Oom.fuse_both _ _ _ _ q1644 q879 (@Oom.fuse_cancel _ _ _ _ q879 q879 q1172 q1643 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q4143 q4148) :); (Oom.pivot _ _ q4147 q4150 :)
   let q4153 := Oom.dot (Int.ofNat 4) Oom.dotU q1665
   have q4165 := fun (q4152 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4153 → False) (q4154 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1664 (Oom.dot
     (Int.ofNat 1) q1643 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1664 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))) → False) (q4155 : Oom.Miss true q878)
     (q4156 : Oom.Miss true q4017) (q4157 : Oom.Miss true q4037) (q4158 : Oom.Miss true q4139) (q4159 : Oom.Miss true q931) => have q4161 := (fun (q4160 : Oom.Miss true q4153) => q4152 q4155 q4156 q4157 q4160 :); have q4164 := (fun
     (q4162 : Oom.Holds true q4153) => q4154 (@Oom.fuse_pos _ _ _ _ q4153 q4139 (@Oom.fuse_both _ _ _ _ q1665 q1644 q1677 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4158 q4162)
     (@Oom.fuse_pos _ _ _ _ q4153 q931 (@Oom.fuse_both _ _ _ _ q1665 q930 (@Oom.fuse_cancel _ _ _ _ q879 q930 q1655 q1664 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q4159 q4162) :); (Oom.pivot _ _ q4161 q4164 :)
   have q4177 := fun (q4166 : Oom.Miss false q1686 → False) (q4167 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q1688) → False) (q4168 : Oom.Miss true q878)
     (q4169 : Oom.Miss true q4017) (q4170 : Oom.Miss true q4037) (q4171 : Oom.Miss true q4153) => have q4173 := (fun (q4172 : Oom.Miss false q1686) => q4166 q4172 :); have q4176 := (fun (q4174 : Oom.Holds false q1686) =>
     q4167 q4168 q4169 q4170 (@Oom.fuse_pos _ _ _ _ q1686 q4153 (@Oom.fuse_both _ _ _ q1688 _ q1665 q1697 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4171 q4174) :);
     (Oom.pivot _ _ q4173 q4176 :)
   let q4179 := Oom.dot (Int.ofNat 4) Oom.dotU q1736
   have q4188 := Oom.fuse_both _ _ _ _ _ _ q1748 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) rfl
   have q4191 := Oom.fuse_both _ _ _ _ _ _ q1753 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.ofNat 3) rfl
   have q4194 := fun (q4178 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4179 → Oom.Miss true q4037 → False) (q4180 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1735 (Oom.dot
     (Int.ofNat 1) q1685 q303))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1735 Oom.dotZ)) → False) (q4181 : Oom.Miss true q878) (q4182 : Oom.Miss true q4017) (q4183 : Oom.Miss true q4037)
     (q4184 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q1688)) => have q4186 := (fun (q4185 : Oom.Miss true q4179) => q4178 q4181 q4182 q4185 q4183 :); have q4190 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 17) q877 rfl q4181 :);
     have q4193 := (fun (q4187 : Oom.Holds true q4179) => have q4189 := (Oom.fuse_pos _ _ _ _ _ _ q4188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4184 q4187 :); have q4192 := (Oom.fuse_pos _ _ _ _ _ _ q4191
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4190 q4187 :); (q4180 q4189 q4192 :) :); (Oom.pivot _ _ q4186 q4193 :)
   have q4206 := fun (q4195 : Oom.Miss false q1760 → False) (q4196 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q1762) → Oom.Miss true q4037 → False) (q4197 : Oom.Miss true q878)
     (q4198 : Oom.Miss true q4017) (q4199 : Oom.Miss true q4179) (q4200 : Oom.Miss true q4037) => have q4202 := (fun (q4201 : Oom.Miss false q1760) => q4195 q4201 :); have q4205 := (fun (q4203 : Oom.Holds false q1760) => q4196 q4197 q4198
     (@Oom.fuse_pos _ _ _ _ q1760 q4179 (@Oom.fuse_both _ _ _ q1762 _ q1736 q1772 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4199 q4203) q4200 :); (Oom.pivot _ _ q4202 q4205 :)
   let q4208 := Oom.dot (Int.ofNat 3) Oom.dotU q1791
   have q4219 := fun (q4207 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4208 → False) (q4209 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1790 (Oom.dot
     (Int.ofNat 1) q1759 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1790 q303)) → False) (q4210 : Oom.Miss true q878) (q4211 : Oom.Miss true q4017) (q4212 : Oom.Miss true (Oom.dot
     (Int.ofNat 4) Oom.dotU q1762)) (q4213 : Oom.Miss true q4037) => have q4215 := (fun (q4214 : Oom.Miss true q4208) => q4207 q4210 q4211 q4214 :); have q4218 := (fun (q4216 : Oom.Holds true q4208) => q4209 (@Oom.fuse_pos _ _ _ _ q4208 _
     (@Oom.fuse_both _ _ _ _ q1791 q1762 q1802 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4212 q4216) (@Oom.fuse_pos _ _ _ _ q4208 q4037 (@Oom.fuse_both _ _ _ _ q1791 q879
     (@Oom.fuse_cancel _ _ _ q303 q877 q879 q1746 q1790 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4213 q4216) :); (Oom.pivot _ _ q4215 q4218 :)
   let q4222 := Oom.dot (Int.ofNat 3) Oom.dotU q1812
   have q4229 := Oom.fuse_both _ _ _ _ _ _ q1821 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q4232 := fun (q4220 : Oom.Miss false q1810 → False) (q4221 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4222 → False) (q4223 : Oom.Miss true q878) (q4224 : Oom.Miss true q4017) (q4225 : Oom.Miss true q4208) =>
     have q4227 := (fun (q4226 : Oom.Miss false q1810) => q4220 q4226 :); have q4231 := (fun (q4228 : Oom.Holds false q1810) => have q4230 := (Oom.fuse_pos _ _ _ _ _ _ q4229 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q4225 q4228 :); (q4221 q4223 q4224 q4230 :) :); (Oom.pivot _ _ q4227 q4231 :)
   have q4242 := Oom.fuse_both _ _ _ _ _ _ q1838 Oom.dotU (Int.ofNat 3) (Int.ofNat 3) (Int.ofNat 6) rfl
   have q4245 := fun (q4233 : Oom.Miss false (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) Oom.dotZ)) → False) (q4234 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4222 → Oom.Miss true
     (Oom.dot (Int.ofNat 3) Oom.dotU q1830) → False) (q4235 : Oom.Miss true q878) (q4236 : Oom.Miss true q4017) (q4237 : Oom.Miss true q4222) => have q4239 := (fun (q4238 : Oom.Miss false (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (4 * width SignType)) Oom.dotZ))) => q4233 q4238 :); have q4241 := (Oom.weaken true true (Int.ofNat 6) (Int.ofNat 17) q877 rfl q4235 :); have q4244 := (fun (q4240 : Oom.Holds false (Oom.dot (Int.ofNat 3) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) Oom.dotZ))) => have q4243 := (Oom.fuse_pos _ _ _ _ _ _ q4242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4241 q4240 :);
     (q4234 q4235 q4236 q4237 q4243 :) :); (Oom.pivot _ _ q4239 q4244 :)
   let q4247 := Oom.dot (Int.ofNat 2) Oom.dotU q1870
   have q4258 := fun (q4246 : Oom.Miss true q878 → Oom.Miss true q4247 → Oom.Miss true q4017 → False) (q4248 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1869 (Oom.dot
     (Int.ofNat 1) q1809 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1869 (Oom.dot (Int.ofNat 1) (Oom.L (4 * width SignType)) Oom.dotZ))) → False) (q4249 : Oom.Miss true q878)
     (q4250 : Oom.Miss true q4017) (q4251 : Oom.Miss true q4222) (q4252 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q1830)) => have q4254 := (fun (q4253 : Oom.Miss true q4247) => q4246 q4249 q4253 q4250 :); have q4257 := (fun
     (q4255 : Oom.Holds true q4247) => q4248 (@Oom.fuse_pos _ _ _ _ q4247 q4222 (@Oom.fuse_both _ _ _ _ q1870 q1812 q1881 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4251 q4255)
     (@Oom.fuse_pos _ _ _ _ q4247 _ (@Oom.fuse_both _ _ _ _ q1870 q1830 q1885 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4252 q4255) :); (Oom.pivot _ _ q4254 q4257 :)
   have q4267 := Oom.fuse_left _ _ _ _ _ _ q1900 q874 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4268 := Oom.fuse_cancel _ _ _ _ _ _ q4267 q1891 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4269 := Oom.fuse_both _ _ _ _ _ _ q4268 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4272 := fun (q4259 : Oom.Miss false q1892 → False) (q4260 : Oom.Miss true q878 → Oom.Miss true q4247 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1891 q877)) → False) (q4261 : Oom.Miss true q878)
     (q4262 : Oom.Miss true q4247) (q4263 : Oom.Miss true q4017) => have q4265 := (fun (q4264 : Oom.Miss false q1892) => q4259 q4264 :); have q4271 := (fun (q4266 : Oom.Holds false q1892) => have q4270 := (Oom.fuse_pos _ _ _ _ _ _ q4269
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4263 q4266 :); (q4260 q4261 q4262 q4270 :) :); (Oom.pivot _ _ q4265 q4271 :)
   have q4281 := Oom.fuse_left _ _ _ _ _ _ q1752 q1869 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4282 := Oom.fuse_cancel _ _ _ _ _ _ q4281 q2040 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4283 := Oom.fuse_both _ _ _ _ _ _ q4282 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4285 := Oom.fuse_left _ _ _ _ _ _ q1752 q1891 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4286 := Oom.fuse_cancel _ _ _ _ _ _ q4285 q2040 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4287 := Oom.fuse_both _ _ _ _ _ _ q4286 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4290 := fun (q4273 : Oom.Miss true q2043 → Oom.Miss true q878 → False) (q4274 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2040 (Oom.dot (Int.ofNat 1) q1869 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2040 (Oom.dot (Int.ofNat 1) q1891 Oom.dotZ))) → False) (q4275 : Oom.Miss true q878) (q4276 : Oom.Miss true q4247) (q4277 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1891 q877))) => have q4279 := (fun (q4278 : Oom.Miss true q2043) => q4273 q4278 q4275 :); have q4289 := (fun (q4280 : Oom.Holds true q2043) => have q4284 := (Oom.fuse_pos _ _ _ _ _ _ q4283 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4276 q4280 :); have q4288 := (Oom.fuse_pos _ _ _ _ _ _ q4287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4277 q4280 :); (q4274 q4284 q4288 :) :);
     (Oom.pivot _ _ q4279 q4289 :)
   have q4291 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q15))
   let q4305 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q3896)
   have q4313 := Oom.fuse_left _ _ _ _ _ _ q3615 q299 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4314 := Oom.fuse_cancel _ _ _ _ _ _ q4313 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4315 := Oom.fuse_both _ _ _ _ _ _ q4314 Oom.dotU (Int.ofNat 2) (Int.negSucc 19) (Int.negSucc 17) rfl
   have q4322 := fun (q4303 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q4304 : (Oom.Miss false q301 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q3865 → Oom.Miss true q345 → Oom.Miss true q4305 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False :)) (q4306 : Oom.Miss false q301) (q4307 : Oom.Miss false q3865) (q4308 : Oom.Miss true q3897) (q4309 : Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) =>
     have q4311 := (fun (q4310 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q4303 q4310 :); have q4318 := (Oom.weaken true false (Int.negSucc 2)
     (Int.negSucc 0) q300 rfl q4306 :); have q4321 := (fun (q4312 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => have q4316 := (Oom.fuse_pos _ _ _ _ _ _ q4315
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4308 q4312 :); have q4317 := (Oom.fuse_pos _ _ _ _ _ _ q362 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q4312 :);
     have q4319 := (Oom.fuse_pos _ _ _ _ _ _ q367 rfl rfl rfl true _ q4318 q4312 :); have q4320 := (Oom.fuse_pos _ _ _ _ _ _ q2675 rfl rfl rfl true _ q4309 q4312 :); (q4304 q4306 q4317 q4307 q4319 q4316 q4320 :) :);
     (Oom.pivot _ _ q4311 q4321 :)
   let q4325 := Oom.dot (Int.negSucc 0) q382 q3954
   let q4326 := Oom.dot (Int.ofNat 2) Oom.dotU q4325
   have q4337 := Oom.fuse_right _ _ _ _ _ _ q3615 q299 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4338 := Oom.fuse_left _ _ _ _ _ _ q4337 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4339 := Oom.fuse_cancel _ _ _ _ _ _ q4338 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4340 := Oom.fuse_both _ _ _ _ _ _ q4339 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4347 := fun (q4323 : Oom.Miss false q383 → False) (q4324 : (Oom.Miss false q386 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q3865 → Oom.Miss true q388 → Oom.Miss true q4326 → Oom.Miss true q391 → Oom.Miss true q394 → False :)) (q4327 : Oom.Miss false q301) (q4328 : (Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q4329 : Oom.Miss false q3865) (q4330 : Oom.Miss true q345) (q4331 : Oom.Miss true q4305) (q4332 : (Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20))
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) :)) => have q4342 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 6) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ :) rfl q4328 :); have q4345 := (fun
     (q4334 : Oom.Holds false q383) => have q4335 := (Oom.fuse_pos _ _ _ _ _ _ q415 rfl rfl rfl false _ q4327 q4334 :); have q4336 := (Oom.fuse_pos _ _ _ _ _ _ q419 rfl rfl rfl true _ q4330 q4334 :);
     have q4341 := (Oom.fuse_pos _ _ _ _ _ _ q4340 rfl rfl rfl true _ q4331 q4334 :); have q4343 := (Oom.fuse_pos _ _ _ _ _ _ q424 rfl rfl rfl true _ q4328 q4334 :);
     have q4344 := (Oom.fuse_pos _ _ _ _ _ _ q428 rfl rfl rfl true _ q4332 q4334 :); (q4324 q4335 q4342 q4329 q4336 q4341 q4343 q4344 :) :); (Oom.pivot _ _ (fun (q4333 : Oom.Miss false q383) => q4323 q4333) q4345 :)
   let q4350 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q449 q4325)
   have q4363 := Oom.fuse_left _ _ _ _ _ _ q3615 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4364 := Oom.fuse_left _ _ _ _ _ _ q4363 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4365 := Oom.fuse_cancel _ _ _ _ _ _ q4364 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4366 := Oom.fuse_both _ _ _ _ _ _ q4365 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
   have q4373 := fun (q4348 : Oom.Miss false q450 → False) (q4349 : (Oom.Miss false q386 → Oom.Miss false q452 → Oom.Miss false q454 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q3865 → Oom.Miss true q455 → Oom.Miss true q4350 → Oom.Miss true q457 → Oom.Miss true q459 → False :)) (q4351 : Oom.Miss false q386) (q4352 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q4353 : Oom.Miss false q3865) (q4354 : Oom.Miss true q388) (q4355 : Oom.Miss true q4326) (q4356 : Oom.Miss true q391) (q4357 : Oom.Miss true q394) => have q4371 := (fun
     (q4359 : Oom.Holds false q450) => have q4360 := (Oom.fuse_pos _ _ _ _ _ _ q477 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q4359 :); have q4361 := (Oom.fuse_pos _ _ _ _ _ _ q481 rfl rfl rfl false _ q4351 q4359 :);
     have q4362 := (Oom.fuse_pos _ _ _ _ _ _ q486 rfl rfl rfl true _ q4354 q4359 :); have q4367 := (Oom.fuse_pos _ _ _ _ _ _ q4366 rfl rfl rfl true _ q4355 q4359 :);
     have q4368 := (Oom.fuse_pos _ _ _ _ _ _ q492 rfl rfl rfl true _ q4356 q4359 :); have q4369 := (Oom.fuse_pos _ _ _ _ _ _ q498 rfl rfl rfl true _ q4357 q4359 :); (q4349 q4351 q4360 q4361 q4352 q4353 q4362 q4367 q4368 q4369 :) :);
     (Oom.pivot _ _ (fun (q4358 : Oom.Miss false q450) => q4348 q4358) q4371 :)
   let q4376 := Oom.dot (Int.negSucc 0) q533 q3954
   let q4377 := Oom.dot (Int.ofNat 2) Oom.dotU q4376
   have q4392 := Oom.fuse_right _ _ _ _ _ _ q4363 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4393 := Oom.fuse_right _ _ _ _ _ _ q4392 q449 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4394 := Oom.fuse_cancel _ _ _ _ _ _ q4393 q533 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4395 := Oom.fuse_both _ _ _ _ _ _ q4394 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4400 := fun (q4374 : Oom.Miss false q534 → Oom.Miss false q386 → Oom.Miss false q452 → False) (q4375 : (Oom.Miss false q537 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q3865 → Oom.Miss true q539 → Oom.Miss true q4377 → Oom.Miss true q541 → Oom.Miss true q543 → False :)) (q4378 : Oom.Miss false q386) (q4379 : Oom.Miss false q452) (q4380 : Oom.Miss false q454)
     (q4381 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q4382 : Oom.Miss false q3865) (q4383 : Oom.Miss true q455) (q4384 : Oom.Miss true q4350) (q4385 : Oom.Miss true q457)
     (q4386 : Oom.Miss true q459) => have q4388 := (fun (q4387 : Oom.Miss false q534) => q4374 q4387 q4378 q4379 :); have q4399 := (fun (q4389 : Oom.Holds false q534) =>
     have q4390 := (Oom.fuse_pos _ _ _ _ _ _ q566 rfl rfl rfl false _ q4380 q4389 :); have q4391 := (Oom.fuse_pos _ _ _ _ _ _ q571 rfl rfl rfl true _ q4383 q4389 :);
     have q4396 := (Oom.fuse_pos _ _ _ _ _ _ q4395 rfl rfl rfl true _ q4384 q4389 :); have q4397 := (Oom.fuse_pos _ _ _ _ _ _ q576 rfl rfl rfl true _ q4385 q4389 :);
     have q4398 := (Oom.fuse_pos _ _ _ _ _ _ q581 rfl rfl rfl true _ q4386 q4389 :); (q4375 q4390 q4381 q4382 q4391 q4396 q4397 q4398 :) :); (Oom.pivot _ _ q4388 q4399 :)
   let q4403 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q607 q4376)
   have q4416 := Oom.fuse_left _ _ _ _ _ _ q4363 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4417 := Oom.fuse_cancel _ _ _ _ _ _ q4416 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4418 := Oom.fuse_both _ _ _ _ _ _ q4417 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
   have q4425 := fun (q4401 : Oom.Miss false q608 → False) (q4402 : (Oom.Miss false q537 → Oom.Miss false q610 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q612 → Oom.Miss false q3865 → Oom.Miss true q613 → Oom.Miss true q4403 → Oom.Miss true q615 → Oom.Miss true q617 → False :)) (q4404 : Oom.Miss false q537) (q4405 : (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q4406 : Oom.Miss false q3865) (q4407 : Oom.Miss true q539) (q4408 : Oom.Miss true q4377) (q4409 : Oom.Miss true q541) (q4410 : Oom.Miss true q543) =>
     have q4423 := (fun (q4412 : Oom.Holds false q608) => have q4413 := (Oom.fuse_pos _ _ _ _ _ _ q635 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q4412 :);
     have q4414 := (Oom.fuse_pos _ _ _ _ _ _ q639 rfl rfl rfl false _ q4404 q4412 :); have q4415 := (Oom.fuse_pos _ _ _ _ _ _ q643 rfl rfl rfl true _ q4407 q4412 :); have q4419 := (Oom.fuse_pos _ _ _ _ _ _ q4418 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4408 q4412 :); have q4420 := (Oom.fuse_pos _ _ _ _ _ _ q647 rfl rfl rfl true _ q4409 q4412 :); have q4421 := (Oom.fuse_pos _ _ _ _ _ _ q651 rfl rfl rfl true _ q4410 q4412 :);
     (q4402 q4404 q4413 q4405 q4414 q4406 q4415 q4419 q4420 q4421 :) :); (Oom.pivot _ _ (fun (q4411 : Oom.Miss false q608) => q4401 q4411) q4423 :)
   let q4428 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q676 q3954)
   have q4443 := Oom.fuse_right _ _ _ _ _ _ q4363 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4444 := Oom.fuse_right _ _ _ _ _ _ q4443 q607 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4445 := Oom.fuse_cancel _ _ _ _ _ _ q4444 q676 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4446 := Oom.fuse_both _ _ _ _ _ _ q4445 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4451 := fun (q4426 : Oom.Miss false q677 → Oom.Miss false q537 → Oom.Miss false q610 → False) (q4427 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q680 → Oom.Miss false q3865 → Oom.Miss true q681 → Oom.Miss true q4428 → Oom.Miss true q683 → Oom.Miss true q685 → False :)) (q4429 : Oom.Miss false q537) (q4430 : Oom.Miss false q610)
     (q4431 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q4432 : Oom.Miss false q612) (q4433 : Oom.Miss false q3865) (q4434 : Oom.Miss true q613) (q4435 : Oom.Miss true q4403)
     (q4436 : Oom.Miss true q615) (q4437 : Oom.Miss true q617) => have q4439 := (fun (q4438 : Oom.Miss false q677) => q4426 q4438 q4429 q4430 :); have q4450 := (fun (q4440 : Oom.Holds false q677) =>
     have q4441 := (Oom.fuse_pos _ _ _ _ _ _ q708 rfl rfl rfl false _ q4432 q4440 :); have q4442 := (Oom.fuse_pos _ _ _ _ _ _ q713 rfl rfl rfl true _ q4434 q4440 :);
     have q4447 := (Oom.fuse_pos _ _ _ _ _ _ q4446 rfl rfl rfl true _ q4435 q4440 :); have q4448 := (Oom.fuse_pos _ _ _ _ _ _ q718 rfl rfl rfl true _ q4436 q4440 :);
     have q4449 := (Oom.fuse_pos _ _ _ _ _ _ q723 rfl rfl rfl true _ q4437 q4440 :); (q4427 q4431 q4441 q4433 q4442 q4447 q4448 q4449 :) :); (Oom.pivot _ _ q4439 q4450 :)
   have q4465 := Oom.fuse_right _ _ _ _ _ _ q4363 q676 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4466 := Oom.fuse_cancel _ _ _ _ _ _ q4465 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4467 := Oom.fuse_both _ _ _ _ _ _ q4466 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q4473 := fun (q4452 : Oom.Miss false q751 → False) (q4453 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q753 → Oom.Miss false q3865 → Oom.Miss true q755 → Oom.Miss true q3955 → Oom.Miss true q757 → Oom.Miss true q759 → False :)) (q4454 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q4455 : Oom.Miss false q680) (q4456 : Oom.Miss false q3865) (q4457 : Oom.Miss true q681) (q4458 : Oom.Miss true q4428) (q4459 : Oom.Miss true q683) (q4460 : Oom.Miss true q685) =>
     have q4471 := (fun (q4462 : Oom.Holds false q751) => have q4463 := (Oom.fuse_pos _ _ _ _ _ _ q778 rfl rfl rfl false _ q4455 q4462 :); have q4464 := (Oom.fuse_pos _ _ _ _ _ _ q782 rfl rfl rfl true _ q4457 q4462 :);
     have q4468 := (Oom.fuse_pos _ _ _ _ _ _ q4467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4458 q4462 :); have q4469 := (Oom.fuse_pos _ _ _ _ _ _ q786 rfl rfl rfl true _ q4459 q4462 :);
     have q4470 := (Oom.fuse_pos _ _ _ _ _ _ q790 rfl rfl rfl true _ q4460 q4462 :); (q4453 q4454 q4463 q4456 q4464 q4468 q4469 q4470 :) :); (Oom.pivot _ _ (fun (q4461 : Oom.Miss false q751) => q4452 q4461) q4471 :)
   let q4480 := Oom.dot (Int.negSucc 2) Oom.dotU q279
   have q4493 := Oom.fuse_right _ _ _ _ _ _ q3878 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4494 := Oom.fuse_cancel _ _ _ _ _ _ q4493 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4495 := Oom.fuse_both _ _ _ _ _ _ q4494 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q4497 := Oom.fuse_both _ _ _ _ _ _ q152 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q4498 := Oom.fuse_cancel _ _ _ _ _ _ q4497 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4499 := Oom.fuse_both _ _ _ _ _ _ q4498 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
   have q4504 := fun (q4478 : Oom.Miss false q283 → False) (q4479 : Oom.Miss false q126 → Oom.Miss true q192 → Oom.Miss true q3819 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3508 → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q4480 → False)
     (q4481 : Oom.Miss false q126) (q4482 : Oom.Miss true q192) (q4483 : Oom.Miss true q3819) (q4484 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q4485 : Oom.Miss true q3817)
     (q4486 : Oom.Miss true q3706) (q4487 : Oom.Miss true q3707) (q4488 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q4489 : Oom.Miss true q3652) (q4490 : Oom.Miss true q3755) =>
     have q4502 := (fun (q4492 : Oom.Holds false q283) => have q4496 := (Oom.fuse_pos _ _ _ _ _ _ q4495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4485 q4492 :);
     have q4500 := (Oom.fuse_pos _ _ _ _ _ _ q4499 rfl rfl rfl true _ q4490 q4492 :); (q4479 q4481 q4482 q4483 q4484 q4496 q4486 q4487 q4488 q4489 q4500 :) :); (Oom.pivot _ _ (fun (q4491 : Oom.Miss false q283) => q4478 q4491) q4502 :)
   let q4506 := Oom.dot (Int.negSucc 12) Oom.dotU q3892
   let q4507 := Oom.dot (Int.negSucc 12) Oom.dotU q3894
   let q4508 := Oom.dot (Int.ofNat 1) (Oom.L w) q21
   let q4509 := Oom.dot (Int.ofNat 1) q299 q4508
   let q4510 := Oom.dot (Int.negSucc 4) Oom.dotU q4509
   let q4511 := Oom.dot (Int.ofNat 1) q299 q3650
   let q4512 := Oom.dot (Int.negSucc 2) Oom.dotU q4511
   let q4513 := Oom.dot (Int.ofNat 1) q278 q4508
   let q4514 := Oom.dot (Int.ofNat 1) q299 q4513
   let q4515 := Oom.dot (Int.negSucc 2) Oom.dotU q4514
   have q4528 := Oom.fuse_right _ _ _ _ _ _ q3902 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4529 := Oom.fuse_right _ _ _ _ _ _ q4528 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4530 := Oom.fuse_cancel _ _ _ _ _ _ q4529 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4531 := Oom.fuse_both _ _ _ _ _ _ q4530 Oom.dotU (Int.negSucc 12) (Int.negSucc 2) (Int.negSucc 9) rfl
   have q4533 := Oom.fuse_cancel _ _ _ _ _ _ q3902 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4534 := Oom.fuse_right _ _ _ _ _ _ q4533 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4535 := Oom.fuse_cancel _ _ _ _ _ _ q4534 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4536 := Oom.fuse_both _ _ _ _ _ _ q4535 Oom.dotU (Int.negSucc 12) (Int.negSucc 2) (Int.negSucc 9) rfl
   have q4538 := Oom.fuse_cancel _ _ _ _ _ _ q4528 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4539 := Oom.fuse_cancel _ _ _ _ _ _ q4538 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4540 := Oom.fuse_both _ _ _ _ _ _ q4539 Oom.dotU (Int.negSucc 4) (Int.negSucc 2) (Int.negSucc 1) rfl
   have q4542 := Oom.fuse_left _ _ _ _ _ _ q4538 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4543 := Oom.fuse_cancel _ _ _ _ _ _ q4542 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4544 := Oom.fuse_both _ _ _ _ _ _ q4543 Oom.dotU (Int.negSucc 2) (Int.negSucc 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q4548 := Oom.fuse_right _ _ _ _ _ _ q3909 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4549 := Oom.fuse_right _ _ _ _ _ _ q4548 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4550 := Oom.fuse_cancel _ _ _ _ _ _ q4549 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4551 := Oom.fuse_both _ _ _ _ _ _ q4550 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 3) rfl
   have q4553 := Oom.fuse_right _ _ _ _ _ _ q3972 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4554 := Oom.fuse_right _ _ _ _ _ _ q4553 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4555 := Oom.fuse_cancel _ _ _ _ _ _ q4554 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4556 := Oom.fuse_both _ _ _ _ _ _ q4555 Oom.dotU (Int.negSucc 17) (Int.negSucc 2) (Int.negSucc 20) rfl
   have q4560 := fun (q4505 : Oom.Miss false q126 → Oom.Miss true q4506 → Oom.Miss true q4507 → Oom.Miss true q4510 → Oom.Miss true q4512 → Oom.Miss true q4515 → False) (q4516 : Oom.Miss false q301 → Oom.Miss true q3897 → Oom.Miss true
     (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q3707 → Oom.Miss true q4480 → False) (q4517 : Oom.Miss false q126) (q4518 : Oom.Miss true q192)
     (q4519 : Oom.Miss true q3819) (q4520 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q4521 : Oom.Miss true q3508) (q4522 : Oom.Miss true q3706) (q4523 : Oom.Miss true q3707)
     (q4524 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q4525 : Oom.Miss true q3652) (q4526 : Oom.Miss true q4480) => have q4546 := (fun (q4527 : Oom.Miss true q4512) =>
     have q4532 := (Oom.fuse_neg _ _ _ _ _ _ q4531 rfl rfl rfl true _ q4518 q4527 :); have q4537 := (Oom.fuse_neg _ _ _ _ _ _ q4536 rfl rfl rfl true _ q4519 q4527 :);
     have q4541 := (Oom.fuse_neg _ _ _ _ _ _ q4540 rfl rfl rfl true _ q4520 q4527 :); have q4545 := (Oom.fuse_neg _ _ _ _ _ _ q4544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4521 q4527 :);
     (q4505 q4517 q4532 q4537 q4541 q4527 q4545 :) :); have q4557 := (Oom.weaken true true (Int.negSucc 20) (Int.negSucc 2) q186 rfl q4523 :); have q4559 := (fun (q4547 : Oom.Holds true q4512) =>
     have q4552 := (Oom.fuse_pos _ _ _ _ _ _ q4551 rfl rfl rfl false _ q4522 q4547 :); have q4558 := (Oom.fuse_pos _ _ _ _ _ _ q4556 rfl rfl rfl true _ q4557 q4547 :); (q4516 q4552 q4558 q4524 q4525 q4523 q4526 :) :);
     (Oom.pivot _ _ q4546 q4559 :)
   let q4563 := Oom.dot (Int.ofNat 7) Oom.dotU q3925
   let q4564 := Oom.dot (Int.ofNat 7) Oom.dotU q3926
   let q4565 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q4509)
   let q4566 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q4511
   have q4576 := Oom.fuse_left _ _ _ _ _ _ q3935 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4577 := Oom.fuse_left _ _ _ _ _ _ q4576 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4578 := Oom.fuse_cancel _ _ _ _ _ _ q4577 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4579 := Oom.fuse_both _ _ _ _ _ _ q4578 Oom.dotU (Int.ofNat 15) (Int.negSucc 19) (Int.negSucc 4) rfl
   have q4581 := Oom.fuse_left _ _ _ _ _ _ q3943 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4582 := Oom.fuse_left _ _ _ _ _ _ q4581 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4583 := Oom.fuse_cancel _ _ _ _ _ _ q4582 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4584 := Oom.fuse_both _ _ _ _ _ _ q4583 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q4586 := Oom.fuse_left _ _ _ _ _ _ q4576 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4587 := Oom.fuse_left _ _ _ _ _ _ q4586 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4588 := Oom.fuse_cancel _ _ _ _ _ _ q4587 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4589 := Oom.fuse_both _ _ _ _ _ _ q4588 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q4591 := Oom.fuse_cancel _ _ _ _ _ _ q112 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4592 := Oom.fuse_both _ _ _ _ _ _ q4591 Oom.dotU (Int.ofNat 2) (Int.negSucc 19) (Int.negSucc 0) rfl
   have q4596 := Oom.fuse_both _ _ _ _ _ _ q3940 Oom.dotU (Int.ofNat 7) (Int.negSucc 19) (Int.negSucc 12) rfl
   have q4598 := Oom.fuse_both _ _ _ _ _ _ q3945 Oom.dotU (Int.ofNat 7) (Int.negSucc 19) (Int.negSucc 12) rfl
   have q4602 := fun (q4561 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q4562 : (Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q126 → Oom.Miss true q3924 → Oom.Miss true q4563 → Oom.Miss true q4564 → Oom.Miss true q4565 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q4566) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q4514)) → False :)) (q4567 : Oom.Miss false q126) (q4568 : Oom.Miss true q4506) (q4569 : Oom.Miss true q4507) (q4570 : Oom.Miss true q4510) (q4571 : Oom.Miss true q4512)
     (q4572 : Oom.Miss true q4515) => have q4574 := (fun (q4573 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q4561 q4573 :); have q4594 := (Oom.weaken true false
     (Int.negSucc 2) (Int.negSucc 0) q21 rfl q4567 :); have q4601 := (fun (q4575 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) =>
     have q4580 := (Oom.fuse_pos _ _ _ _ _ _ q4579 rfl rfl rfl true _ q4570 q4575 :); have q4585 := (Oom.fuse_pos _ _ _ _ _ _ q4584 rfl rfl rfl true _ q4571 q4575 :);
     have q4590 := (Oom.fuse_pos _ _ _ _ _ _ q4589 rfl rfl rfl true _ q4572 q4575 :); have q4593 := (Oom.fuse_pos _ _ _ _ _ _ q4592 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q4575 :); have q4595 := (Oom.fuse_pos _ _ _ _ _ _ q3937 rfl rfl rfl true _ q4594 q4575 :); have q4597 := (Oom.fuse_pos _ _ _ _ _ _ q4596 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q4568 q4575 :); have q4599 := (Oom.fuse_pos _ _ _ _ _ _ q4598 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4569 q4575 :);
     (q4562 q4593 q4567 q4595 q4597 q4599 q4580 q4585 q4590 :) :); (Oom.pivot _ _ q4574 q4601 :)
   let q4605 := Oom.dot (Int.ofNat 7) Oom.dotU q756
   let q4606 := Oom.dot (Int.ofNat 7) Oom.dotU q758
   let q4607 := Oom.dot (Int.ofNat 15) Oom.dotU q760
   have q4621 := Oom.fuse_both _ _ _ _ _ _ q3979 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q4623 := Oom.fuse_both _ _ _ _ _ _ q3985 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q4625 := Oom.fuse_left _ _ _ _ _ _ q3909 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4626 := Oom.fuse_left _ _ _ _ _ _ q4625 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4627 := Oom.fuse_left _ _ _ _ _ _ q4626 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4628 := Oom.fuse_cancel _ _ _ _ _ _ q4627 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4629 := Oom.fuse_both _ _ _ _ _ _ q4628 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q4631 := Oom.fuse_left _ _ _ _ _ _ q3982 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4632 := Oom.fuse_left _ _ _ _ _ _ q4631 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4633 := Oom.fuse_left _ _ _ _ _ _ q4632 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4634 := Oom.fuse_cancel _ _ _ _ _ _ q4633 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4635 := Oom.fuse_both _ _ _ _ _ _ q4634 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q4637 := Oom.fuse_left _ _ _ _ _ _ q4625 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4638 := Oom.fuse_left _ _ _ _ _ _ q4637 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4639 := Oom.fuse_left _ _ _ _ _ _ q4638 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4640 := Oom.fuse_cancel _ _ _ _ _ _ q4639 q750 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4641 := Oom.fuse_both _ _ _ _ _ _ q4640 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q4647 := fun (q4603 : Oom.Miss false q3952 → False) (q4604 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q753 → Oom.Miss true q755 → Oom.Miss true q3955 → Oom.Miss true q4605 → Oom.Miss true q4606 → Oom.Miss true q4607 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q762) → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q764) → False :)) (q4608 : (Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q4609 : Oom.Miss false q126) (q4610 : Oom.Miss true q3924)
     (q4611 : Oom.Miss true q4563) (q4612 : Oom.Miss true q4564) (q4613 : Oom.Miss true q4565) (q4614 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q4566)) (q4615 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L (2 ^ 20)) q4514)) :)) => have q4617 := (fun (q4616 : Oom.Miss false q3952) => q4603 q4616 :); have q4643 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 2) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ :) rfl q4608 :);
     have q4646 := (fun (q4618 : Oom.Holds false q3952) => have q4619 := (Oom.fuse_pos _ _ _ _ _ _ q3966 rfl rfl rfl false _ q4609 q4618 :); have q4620 := (Oom.fuse_pos _ _ _ _ _ _ q3970 rfl rfl rfl true _ q4610 q4618 :);
     have q4622 := (Oom.fuse_pos _ _ _ _ _ _ q4621 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4611 q4618 :); have q4624 := (Oom.fuse_pos _ _ _ _ _ _ q4623 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q4612 q4618 :); have q4630 := (Oom.fuse_pos _ _ _ _ _ _ q4629 rfl rfl rfl true _ q4613 q4618 :); have q4636 := (Oom.fuse_pos _ _ _ _ _ _ q4635 rfl rfl rfl true _ q4614 q4618 :);
     have q4642 := (Oom.fuse_pos _ _ _ _ _ _ q4641 rfl rfl rfl true _ q4615 q4618 :); have q4644 := (Oom.fuse_pos _ _ _ _ _ _ q3975 rfl rfl rfl true _ q4608 q4618 :); (q4604 q4643 q4619 q4620 q4644 q4622 q4624 q4630 q4636 q4642 :) :);
     (Oom.pivot _ _ q4617 q4646 :)
   let q4650 := Oom.dot (Int.ofNat 7) Oom.dotU q815
   let q4651 := Oom.dot (Int.ofNat 7) Oom.dotU q817
   let q4652 := Oom.dot (Int.ofNat 15) Oom.dotU q819
   have q4667 := Oom.fuse_both _ _ _ _ _ _ q843 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q4669 := Oom.fuse_both _ _ _ _ _ _ q848 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q4671 := Oom.fuse_both _ _ _ _ _ _ q853 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q4675 := fun (q4648 : (Oom.Miss false q811 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q753 → False :))
     (q4649 : Oom.Miss true q814 → Oom.Miss true q3994 → Oom.Miss true q4650 → Oom.Miss true q4651 → Oom.Miss true q4652 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q821) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q823) → False)
     (q4653 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q4654 : Oom.Miss false q753) (q4655 : Oom.Miss true q755) (q4656 : Oom.Miss true q3955) (q4657 : Oom.Miss true q4605)
     (q4658 : Oom.Miss true q4606) (q4659 : Oom.Miss true q4607) (q4660 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q762)) (q4661 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q764)) => have q4663 := (fun
     (q4662 : Oom.Miss false q811) => q4648 q4662 q4653 q4654 :); have q4674 := (fun (q4664 : Oom.Holds false q811) => have q4665 := (Oom.fuse_pos _ _ _ _ _ _ q839 rfl rfl rfl true _ q4655 q4664 :);
     have q4666 := (Oom.fuse_pos _ _ _ _ _ _ q4009 rfl rfl rfl true _ q4656 q4664 :); have q4668 := (Oom.fuse_pos _ _ _ _ _ _ q4667 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4657 q4664 :);
     have q4670 := (Oom.fuse_pos _ _ _ _ _ _ q4669 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4658 q4664 :); have q4672 := (Oom.fuse_pos _ _ _ _ _ _ q4671 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q4659 q4664 :); (q4649 q4665 q4666 q4668 q4670 q4672 (@Oom.fuse_pos _ _ _ _ q811 _ (@Oom.fuse_both _ _ _ q821 _ q762 q858 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q4660 q4664) (@Oom.fuse_pos _ _ _ _ q811 _ (@Oom.fuse_both _ _ _ q823 _ q764 q863 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4661 q4664) :) :);
     (Oom.pivot _ _ q4663 q4674 :)
   let q4678 := Oom.dot (Int.ofNat 7) Oom.dotU q879
   let q4679 := Oom.dot (Int.ofNat 7) Oom.dotU q881
   let q4680 := Oom.dot (Int.ofNat 15) Oom.dotU q883
   have q4692 := Oom.fuse_both _ _ _ _ _ _ q902 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q4694 := Oom.fuse_both _ _ _ _ _ _ q906 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q4696 := Oom.fuse_both _ _ _ _ _ _ q910 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q4701 := fun (q4676 : Oom.Miss false q875 → False) (q4677 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4678 → Oom.Miss true q4679 → Oom.Miss true q4680 → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q885) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q887) → False) (q4681 : Oom.Miss true q814) (q4682 : Oom.Miss true q3994) (q4683 : Oom.Miss true q4650) (q4684 : Oom.Miss true q4651)
     (q4685 : Oom.Miss true q4652) (q4686 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q821)) (q4687 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q823)) => have q4699 := (fun (q4689 : Oom.Holds false q875) =>
     have q4690 := (Oom.fuse_pos _ _ _ _ _ _ q899 rfl rfl rfl true _ q4681 q4689 :); have q4691 := (Oom.fuse_pos _ _ _ _ _ _ q4028 rfl rfl rfl true _ q4682 q4689 :); have q4693 := (Oom.fuse_pos _ _ _ _ _ _ q4692 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4683 q4689 :); have q4695 := (Oom.fuse_pos _ _ _ _ _ _ q4694 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4684 q4689 :);
     have q4697 := (Oom.fuse_pos _ _ _ _ _ _ q4696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4685 q4689 :); (q4677 q4690 q4691 q4693 q4695 q4697 (@Oom.fuse_pos _ _ _ _ q875 _
     (@Oom.fuse_both _ _ _ q885 _ q821 q914 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4686 q4689) (@Oom.fuse_pos _ _ _ _ q875 _ (@Oom.fuse_both _ _ _ q887 _ q823 q918 _ _ _ _
     (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4687 q4689) :) :); (Oom.pivot _ _ (fun (q4688 : Oom.Miss false q875) => q4676 q4688) q4699 :)
   let q4704 := Oom.dot (Int.ofNat 6) Oom.dotU q930
   let q4705 := Oom.dot (Int.ofNat 6) Oom.dotU q932
   let q4706 := Oom.dot (Int.ofNat 14) Oom.dotU q934
   have q4720 := fun (q4702 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ)) → False)
     (q4703 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4706 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q936) → Oom.Miss true (Oom.dot
     (Int.ofNat 16) Oom.dotU q938) → False) (q4707 : Oom.Miss true q878) (q4708 : Oom.Miss true q4017) (q4709 : Oom.Miss true q4678) (q4710 : Oom.Miss true q4679) (q4711 : Oom.Miss true q4680) (q4712 : Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q885)) (q4713 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q887)) => have q4715 := (fun (q4714 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) =>
     q4702 q4714 :); have q4717 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 7) q879 rfl q4709 :); have q4719 := (fun (q4716 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (Nat.card Bool)) Oom.dotZ))) => q4703 q4707 q4708 q4717 (@Oom.fuse_pos _ _ _ q4704 _ q4678 (@Oom.fuse_both _ _ _ q930 _ q879 q951 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q4709 q4716) (@Oom.fuse_pos _ _ _ q4705 _ q4679 (@Oom.fuse_both _ _ _ q932 _ q881 q955 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4710 q4716)
     (@Oom.fuse_pos _ _ _ q4706 _ q4680 (@Oom.fuse_both _ _ _ q934 _ q883 q959 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4711 q4716) (@Oom.fuse_pos _ _ _ _ _ _
     (@Oom.fuse_both _ _ _ q936 _ q885 q963 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4712 q4716) (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q938 _ q887 q967 _ _ _ _
     (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4713 q4716) :); (Oom.pivot _ _ q4715 q4719 :)
   let q4723 := Oom.dot (Int.ofNat 14) Oom.dotU q985
   have q4734 := Oom.fuse_both _ _ _ _ _ _ q1006 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
   have q4739 := fun (q4721 : Oom.Miss false q983 → False) (q4722 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4723 → Oom.Miss true (Oom.dot
     (Int.ofNat 16) Oom.dotU q987) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q991) → False) (q4724 : Oom.Miss true q878) (q4725 : Oom.Miss true q4017) (q4726 : Oom.Miss true q4037) (q4727 : Oom.Miss true q4704)
     (q4728 : Oom.Miss true q4705) (q4729 : Oom.Miss true q4706) (q4730 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q936)) (q4731 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q938)) => have q4737 := (fun
     (q4733 : Oom.Holds false q983) => have q4735 := (Oom.fuse_pos _ _ _ _ _ _ q4734 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4729 q4733 :); (q4722 q4724 q4725 q4726 q4727 q4728 q4735
     (@Oom.fuse_pos _ _ _ _ q983 _ (@Oom.fuse_both _ _ _ q987 _ q936 q1013 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4730 q4733) (@Oom.fuse_pos _ _ _ _ q983 _
     (@Oom.fuse_both _ _ _ q991 _ q938 q1020 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4731 q4733) :) :); (Oom.pivot _ _ (fun (q4732 : Oom.Miss false q983) => q4721 q4732) q4737 :)
   let q4742 := Oom.dot (Int.ofNat 10) Oom.dotU q985
   let q4743 := Oom.dot (Int.ofNat 10) Oom.dotU q987
   let q4744 := Oom.dot (Int.ofNat 12) Oom.dotU q1031
   let q4745 := Oom.dot (Int.ofNat 10) Oom.dotU q1033
   let q4746 := Oom.dot (Int.ofNat 12) Oom.dotU q1035
   have q4762 := fun (q4740 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q4741 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4743 → Oom.Miss true q4744 → Oom.Miss true q4745 → Oom.Miss true q4746 → False)
     (q4747 : Oom.Miss true q878) (q4748 : Oom.Miss true q4017) (q4749 : Oom.Miss true q4037) (q4750 : Oom.Miss true q4704) (q4751 : Oom.Miss true q4705) (q4752 : Oom.Miss true q4723) (q4753 : Oom.Miss true (Oom.dot
     (Int.ofNat 16) Oom.dotU q987)) (q4754 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q991)) => have q4756 := (fun (q4755 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) =>
     q4740 q4755 :); have q4758 := (Oom.weaken true true (Int.ofNat 10) (Int.ofNat 14) q985 rfl q4752 :); have q4759 := (Oom.weaken true true (Int.ofNat 10) (Int.ofNat 16) q987 rfl q4753 :); have q4761 := (fun (q4757 : Oom.Holds false
     (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q4741 q4747 q4748 q4749 q4750 q4751 q4758 q4759 (@Oom.fuse_pos _ _ _ q4744 _ _ (@Oom.fuse_both _ _ _ q1031 _ q987 q1052 _ _ _ _ rfl)
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4753 q4757) (@Oom.fuse_pos _ _ _ q4745 _ q4723 (@Oom.fuse_both _ _ _ q1033 _ q985 q1057 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q4752 q4757) (@Oom.fuse_pos _ _ _ q4746 _ _ (@Oom.fuse_both _ _ _ q1035 _ q991 q1065 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4754 q4757) :);
     (Oom.pivot _ _ q4756 q4761 :)
   let q4765 := Oom.dot (Int.ofNat 11) Oom.dotU q1074
   have q4781 := fun (q4763 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ)) → False)
     (q4764 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4743 → Oom.Miss true q4744 → Oom.Miss true q4765 → Oom.Miss true q4746 → False)
     (q4766 : Oom.Miss true q878) (q4767 : Oom.Miss true q4017) (q4768 : Oom.Miss true q4037) (q4769 : Oom.Miss true q4704) (q4770 : Oom.Miss true q4705) (q4771 : Oom.Miss true q4742) (q4772 : Oom.Miss true q4743)
     (q4773 : Oom.Miss true q4744) (q4774 : Oom.Miss true q4745) (q4775 : Oom.Miss true q4746) => have q4777 := (fun (q4776 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) =>
     q4763 q4776 :); have q4780 := (fun (q4778 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q4764 q4766 q4767 q4768 q4769 q4770 q4771 q4772 q4773
     (@Oom.fuse_pos _ _ _ q4765 _ q4745 (@Oom.fuse_both _ _ _ q1074 _ q1033 q1090 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 10))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4774 q4778) q4775 :); (Oom.pivot _ _ q4777 q4780 :)
   have q4799 := fun (q4782 : Oom.Miss false q1108 → False)
     (q4783 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4743 → Oom.Miss true q4744 → Oom.Miss true q4765 → Oom.Miss true (Oom.dot
     (Int.ofNat 12) Oom.dotU q1110) → False) (q4784 : Oom.Miss true q878) (q4785 : Oom.Miss true q4017) (q4786 : Oom.Miss true q4037) (q4787 : Oom.Miss true q4704) (q4788 : Oom.Miss true q4705) (q4789 : Oom.Miss true q4742)
     (q4790 : Oom.Miss true q4743) (q4791 : Oom.Miss true q4744) (q4792 : Oom.Miss true q4765) (q4793 : Oom.Miss true q4746) => have q4795 := (fun (q4794 : Oom.Miss false q1108) => q4782 q4794 :); have q4798 := (fun
     (q4796 : Oom.Holds false q1108) => q4783 q4784 q4785 q4786 q4787 q4788 q4789 q4790 q4791 q4792 (@Oom.fuse_pos _ _ _ _ q1108 q4746 (@Oom.fuse_both _ _ _ q1110 _ q1035 q1130 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q4793 q4796) :); (Oom.pivot _ _ q4795 q4798 :)
   let q4801 := Oom.dot (Int.ofNat 11) Oom.dotU q1152
   have q4820 := fun (q4800 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4743 → Oom.Miss true q4801 → Oom.Miss true q1032 → Oom.Miss true q4765 → False)
     (q4802 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 (Oom.dot (Int.ofNat 1) q1107 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q4803 : Oom.Miss true q878) (q4804 : Oom.Miss true q4017) (q4805 : Oom.Miss true q4037) (q4806 : Oom.Miss true q4704) (q4807 : Oom.Miss true q4705) (q4808 : Oom.Miss true q4742)
     (q4809 : Oom.Miss true q4743) (q4810 : Oom.Miss true q4744) (q4811 : Oom.Miss true q4765) (q4812 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU q1110)) => have q4814 := (Oom.weaken true true (Int.ofNat 11)
     (Int.ofNat 12) q1031 rfl q4810 :); have q4816 := (fun (q4813 : Oom.Miss true q4801) => q4800 q4803 q4804 q4805 q4806 q4807 q4808 q4809 q4813 q4814 q4811 :); have q4819 := (fun (q4817 : Oom.Holds true q4801) => q4802
     (@Oom.fuse_pos _ _ _ _ q4801 _ (@Oom.fuse_both _ _ _ _ q1152 q1110 q1177 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4812 q4817) (@Oom.fuse_pos _ _ _ _ q4801 q4744
     (@Oom.fuse_both _ _ _ _ q1152 q1031 q1185 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4810 q4817) :); (Oom.pivot _ _ q4816 q4819 :)
   have q4838 := fun (q4821 : Oom.Miss false q1192 → False) (q4822 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4743 → Oom.Miss true
     (Oom.dot (Int.ofNat 11) Oom.dotU q1194) → Oom.Miss true q1032 → Oom.Miss true q4765 → False) (q4823 : Oom.Miss true q878) (q4824 : Oom.Miss true q4017) (q4825 : Oom.Miss true q4037) (q4826 : Oom.Miss true q4704)
     (q4827 : Oom.Miss true q4705) (q4828 : Oom.Miss true q4742) (q4829 : Oom.Miss true q4743) (q4830 : Oom.Miss true q4801) (q4831 : Oom.Miss true q1032) (q4832 : Oom.Miss true q4765) => have q4834 := (fun (q4833 : Oom.Miss false q1192) =>
     q4821 q4833 :); have q4837 := (fun (q4835 : Oom.Holds false q1192) => q4822 q4823 q4824 q4825 q4826 q4827 q4828 q4829 (@Oom.fuse_pos _ _ _ _ q1192 q4801 (@Oom.fuse_both _ _ _ q1194 _ q1152 q1210 _ _ _ _ rfl) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4830 q4835) q4831 q4832 :); (Oom.pivot _ _ q4834 q4837 :)
   let q4840 := Oom.dot (Int.ofNat 11) Oom.dotU q1219
   have q4859 := fun (q4839 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4743 → Oom.Miss true q1195 → Oom.Miss true q4840 → Oom.Miss true q1032 → False)
     (q4841 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1218) (Oom.dot (Int.ofNat 1) (Oom.L q1191) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1218)
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) → False) (q4842 : Oom.Miss true q878) (q4843 : Oom.Miss true q4017) (q4844 : Oom.Miss true q4037) (q4845 : Oom.Miss true q4704) (q4846 : Oom.Miss true q4705)
     (q4847 : Oom.Miss true q4742) (q4848 : Oom.Miss true q4743) (q4849 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU q1194)) (q4850 : Oom.Miss true q1032) (q4851 : Oom.Miss true q4765) => have q4853 := (Oom.weaken true true
     (Int.ofNat 10) (Int.ofNat 11) q1194 rfl q4849 :); have q4855 := (fun (q4852 : Oom.Miss true q4840) => q4839 q4842 q4843 q4844 q4845 q4846 q4847 q4848 q4853 q4852 q4850 :); have q4858 := (fun (q4856 : Oom.Holds true q4840) => q4841
     (@Oom.fuse_pos _ _ _ _ q4840 _ (@Oom.fuse_both _ _ _ _ q1219 q1194 q1238 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4849 q4856) (@Oom.fuse_pos _ _ _ _ q4840 q4765
     (@Oom.fuse_both _ _ _ _ q1219 q1074 q1242 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4851 q4856) :); (Oom.pivot _ _ q4855 q4858 :)
   let q4861 := Oom.dot (Int.ofNat 10) Oom.dotU q1249
   have q4879 := fun (q4860 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4743 → Oom.Miss true q4861 → Oom.Miss true q1195 → False)
     (q4862 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1248 (Oom.dot (Int.ofNat 1) (Oom.L q1218) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1248 (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q4863 : Oom.Miss true q878) (q4864 : Oom.Miss true q4017) (q4865 : Oom.Miss true q4037) (q4866 : Oom.Miss true q4704) (q4867 : Oom.Miss true q4705) (q4868 : Oom.Miss true q4742)
     (q4869 : Oom.Miss true q4743) (q4870 : Oom.Miss true q1195) (q4871 : Oom.Miss true q4840) (q4872 : Oom.Miss true q1032) => have q4875 := (fun (q4873 : Oom.Miss true q4861) =>
     q4860 q4863 q4864 q4865 q4866 q4867 q4868 q4869 q4873 q4870 :); have q4878 := (fun (q4876 : Oom.Holds true q4861) => q4862 (@Oom.fuse_pos _ _ _ _ q4861 q4840 (@Oom.fuse_both _ _ _ _ q1249 q1219 q1267 _ _ _ _ rfl) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4871 q4876) (@Oom.fuse_pos _ _ _ _ q4861 q1032 (@Oom.fuse_both _ _ _ _ q1249 q1031 (@Oom.fuse_cancel _ _ _ _ q1033 q1031 q1184 q1248 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl)
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4872 q4876) :); (Oom.pivot _ _ q4875 q4878 :)
   have q4896 := fun (q4880 : Oom.Miss false q1276 → False) (q4881 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4743 → Oom.Miss true
     (Oom.dot (Int.ofNat 10) Oom.dotU q1278) → Oom.Miss true q1195 → False) (q4882 : Oom.Miss true q878) (q4883 : Oom.Miss true q4017) (q4884 : Oom.Miss true q4037) (q4885 : Oom.Miss true q4704) (q4886 : Oom.Miss true q4705)
     (q4887 : Oom.Miss true q4742) (q4888 : Oom.Miss true q4743) (q4889 : Oom.Miss true q4861) (q4890 : Oom.Miss true q1195) => have q4892 := (fun (q4891 : Oom.Miss false q1276) => q4880 q4891 :); have q4895 := (fun
     (q4893 : Oom.Holds false q1276) => q4881 q4882 q4883 q4884 q4885 q4886 q4887 q4888 (@Oom.fuse_pos _ _ _ _ q1276 q4861 (@Oom.fuse_both _ _ _ q1278 _ q1249 q1292 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 10))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4889 q4893) q4890 :); (Oom.pivot _ _ q4892 q4895 :)
   let q4898 := Oom.dot (Int.ofNat 10) Oom.dotU q1301
   have q4915 := fun (q4897 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4743 → Oom.Miss true q4898 → False) (q4899 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1300 (Oom.dot (Int.ofNat 1) q1275 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1300 (Oom.dot (Int.ofNat 1)
     (Oom.L q1191) Oom.dotZ))) → False) (q4900 : Oom.Miss true q878) (q4901 : Oom.Miss true q4017) (q4902 : Oom.Miss true q4037) (q4903 : Oom.Miss true q4704) (q4904 : Oom.Miss true q4705) (q4905 : Oom.Miss true q4742)
     (q4906 : Oom.Miss true q4743) (q4907 : Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU q1278)) (q4908 : Oom.Miss true q1195) => have q4911 := (fun (q4909 : Oom.Miss true q4898) =>
     q4897 q4900 q4901 q4902 q4903 q4904 q4905 q4906 q4909 :); have q4914 := (fun (q4912 : Oom.Holds true q4898) => q4899 (@Oom.fuse_pos _ _ _ _ q4898 _ (@Oom.fuse_both _ _ _ _ q1301 q1278 q1318 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 10)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4907 q4912) (@Oom.fuse_pos _ _ _ _ q4898 q1195 (@Oom.fuse_both _ _ _ _ q1301 q1194 (@Oom.fuse_cancel _ _ _ _ q1033 q1194 q1237 q1300 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 10))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4908 q4912) :); (Oom.pivot _ _ q4911 q4914 :)
   let q4917 := Oom.dot (Int.ofNat 10) Oom.dotU q1327
   have q4931 := Oom.fuse_both _ _ _ _ _ _ q1344 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.ofNat 10) rfl
   have q4934 := Oom.fuse_both _ _ _ _ _ _ q1348 Oom.dotU (Int.negSucc 0) (Int.ofNat 10) (Int.ofNat 9) rfl
   have q4937 := fun (q4916 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4743 → Oom.Miss true q4917 → False) (q4918 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1326 (Oom.dot (Int.ofNat 1) q1300 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1326 Oom.dotZ)) → False) (q4919 : Oom.Miss true q878) (q4920 : Oom.Miss true q4017) (q4921 : Oom.Miss true q4037) (q4922 : Oom.Miss true q4704) (q4923 : Oom.Miss true q4705) (q4924 : Oom.Miss true q4742)
     (q4925 : Oom.Miss true q4743) (q4926 : Oom.Miss true q4898) => have q4929 := (fun (q4927 : Oom.Miss true q4917) => q4916 q4919 q4920 q4921 q4922 q4923 q4924 q4925 q4927 :); have q4933 := (Oom.weaken true true (Int.ofNat 9)
     (Int.ofNat 10) q985 rfl q4924 :); have q4936 := (fun (q4930 : Oom.Holds true q4917) => have q4932 := (Oom.fuse_pos _ _ _ _ _ _ q4931 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4926 q4930 :);
     have q4935 := (Oom.fuse_pos _ _ _ _ _ _ q4934 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4933 q4930 :); (q4918 q4932 q4935 :) :); (Oom.pivot _ _ q4929 q4936 :)
   let q4939 := Oom.dot (Int.ofNat 8) Oom.dotU q987
   let q4940 := Oom.dot (Int.ofNat 9) Oom.dotU q1357
   have q4957 := fun (q4938 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4939 → Oom.Miss true q4940 → False) (q4941 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1356 (Oom.dot (Int.ofNat 1) q1326 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1356 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q4942 : Oom.Miss true q878) (q4943 : Oom.Miss true q4017) (q4944 : Oom.Miss true q4037) (q4945 : Oom.Miss true q4704) (q4946 : Oom.Miss true q4705) (q4947 : Oom.Miss true q4742)
     (q4948 : Oom.Miss true q4743) (q4949 : Oom.Miss true q4917) => have q4951 := (Oom.weaken true true (Int.ofNat 8) (Int.ofNat 10) q987 rfl q4948 :); have q4953 := (fun (q4950 : Oom.Miss true q4940) =>
     q4938 q4942 q4943 q4944 q4945 q4946 q4947 q4951 q4950 :); have q4956 := (fun (q4954 : Oom.Holds true q4940) => q4941 (@Oom.fuse_pos _ _ _ _ q4940 q4917 (@Oom.fuse_both _ _ _ _ q1357 q1327 q1374 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 10)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4949 q4954) (@Oom.fuse_pos _ _ _ _ q4940 q4743 (@Oom.fuse_both _ _ _ _ q1357 q987 (@Oom.fuse_cancel _ _ _ _ q985 q987 q1183 q1356 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 10))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4948 q4954) :); (Oom.pivot _ _ q4953 q4956 :)
   let q4960 := Oom.dot (Int.ofNat 9) Oom.dotU q1385
   have q4972 := Oom.fuse_both _ _ _ _ _ _ q1399 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
   have q4976 := fun (q4958 : Oom.Miss false q1383 → False)
     (q4959 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4939 → Oom.Miss true q4960 → False) (q4961 : Oom.Miss true q878)
     (q4962 : Oom.Miss true q4017) (q4963 : Oom.Miss true q4037) (q4964 : Oom.Miss true q4704) (q4965 : Oom.Miss true q4705) (q4966 : Oom.Miss true q4742) (q4967 : Oom.Miss true q4939) (q4968 : Oom.Miss true q4940) => have q4970 := (fun
     (q4969 : Oom.Miss false q1383) => q4958 q4969 :); have q4975 := (fun (q4971 : Oom.Holds false q1383) => have q4973 := (Oom.fuse_pos _ _ _ _ _ _ q4972 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q4968 q4971 :);
     (q4959 q4961 q4962 q4963 q4964 q4965 q4966 q4967 q4973 :) :); (Oom.pivot _ _ q4970 q4975 :)
   let q4979 := Oom.dot (Int.ofNat 7) Oom.dotU q985
   have q4994 := fun (q4977 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 2 * width Bool)) Oom.dotZ)) → False)
     (q4978 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4979 → Oom.Miss true q4939 → Oom.Miss true q4960 → Oom.Miss true (Oom.dot
     (Int.ofNat 9) Oom.dotU q1440) → False) (q4980 : Oom.Miss true q878) (q4981 : Oom.Miss true q4017) (q4982 : Oom.Miss true q4037) (q4983 : Oom.Miss true q4704) (q4984 : Oom.Miss true q4705) (q4985 : Oom.Miss true q4742)
     (q4986 : Oom.Miss true q4939) (q4987 : Oom.Miss true q4960) => have q4989 := (fun (q4988 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 2 * width Bool)) Oom.dotZ))) => q4977 q4988 :);
     have q4991 := (Oom.weaken true true (Int.ofNat 7) (Int.ofNat 10) q985 rfl q4985 :); have q4993 := (fun (q4990 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 2 * width Bool)) Oom.dotZ))) =>
     q4978 q4980 q4981 q4982 q4983 q4984 q4991 q4986 q4987 (@Oom.fuse_pos _ _ _ _ _ q4742 (@Oom.fuse_both _ _ _ q1440 _ q985 (@Oom.fuse_cancel _ _ _ q985 _ q985 q1056 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 10)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q4985 q4990) :); (Oom.pivot _ _ q4989 q4993 :)
   let q4996 := Oom.dot (Int.ofNat 8) Oom.dotU q1492
   have q5013 := fun (q4995 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4979 → Oom.Miss true q4996 → Oom.Miss true q4939 → False) (q4997 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1491) (Oom.dot (Int.ofNat 1) q1382 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1491) (Oom.dot (Int.ofNat 1) (Oom.L
     (0 + 0 + 2 * width Bool)) Oom.dotZ))) → False) (q4998 : Oom.Miss true q878) (q4999 : Oom.Miss true q4017) (q5000 : Oom.Miss true q4037) (q5001 : Oom.Miss true q4704) (q5002 : Oom.Miss true q4705) (q5003 : Oom.Miss true q4979)
     (q5004 : Oom.Miss true q4939) (q5005 : Oom.Miss true q4960) (q5006 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU q1440)) => have q5009 := (fun (q5007 : Oom.Miss true q4996) => q4995 q4998 q4999 q5000 q5001 q5002 q5003 q5007 q5004 :);
     have q5012 := (fun (q5010 : Oom.Holds true q4996) => q4997 (@Oom.fuse_pos _ _ _ _ q4996 q4960 (@Oom.fuse_both _ _ _ _ q1492 q1385 q1509 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 9))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5005 q5010) (@Oom.fuse_pos _ _ _ _ q4996 _ (@Oom.fuse_both _ _ _ _ q1492 q1440 q1513 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 9))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5006 q5010) :);
     (Oom.pivot _ _ q5009 q5012 :)
   let q5015 := Oom.dot (Int.ofNat 7) Oom.dotU q1521
   have q5030 := fun (q5014 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4979 → Oom.Miss true q5015 → False) (q5016 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1520 (Oom.dot (Int.ofNat 1) (Oom.L q1491) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1520 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q5017 : Oom.Miss true q878) (q5018 : Oom.Miss true q4017) (q5019 : Oom.Miss true q4037) (q5020 : Oom.Miss true q4704) (q5021 : Oom.Miss true q4705) (q5022 : Oom.Miss true q4979)
     (q5023 : Oom.Miss true q4996) (q5024 : Oom.Miss true q4939) => have q5026 := (fun (q5025 : Oom.Miss true q5015) => q5014 q5017 q5018 q5019 q5020 q5021 q5022 q5025 :); have q5029 := (fun (q5027 : Oom.Holds true q5015) => q5016
     (@Oom.fuse_pos _ _ _ _ q5015 q4996 (@Oom.fuse_both _ _ _ _ q1521 q1492 q1536 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 8))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5023 q5027) (@Oom.fuse_pos _ _ _ _ q5015 q4939
     (@Oom.fuse_both _ _ _ _ q1521 q987 (@Oom.fuse_cancel _ _ _ _ q985 q987 q1183 q1520 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 8))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5024 q5027) :);
     (Oom.pivot _ _ q5026 q5029 :)
   let q5032 := Oom.dot (Int.ofNat 7) Oom.dotU q1546
   have q5045 := Oom.fuse_both _ _ _ _ _ _ q1566 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.ofNat 6) rfl
   have q5049 := fun (q5031 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q931 → Oom.Miss true q4705 → Oom.Miss true q5032 → Oom.Miss true q4979 → False) (q5033 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1545 (Oom.dot (Int.ofNat 1) q1520 (Oom.dot (Int.ofNat 1) q982 Oom.dotZ)))) → Oom.Miss false q1549 → False) (q5034 : Oom.Miss true q878) (q5035 : Oom.Miss true q4017)
     (q5036 : Oom.Miss true q4037) (q5037 : Oom.Miss true q4704) (q5038 : Oom.Miss true q4705) (q5039 : Oom.Miss true q4979) (q5040 : Oom.Miss true q5015) => have q5042 := (Oom.weaken true true (Int.ofNat 5) (Int.ofNat 6) q930 rfl q5037 :);
     have q5043 := (fun (q5041 : Oom.Miss true q5032) => q5031 q5034 q5035 q5036 q5042 q5038 q5041 q5039 :); have q5048 := (fun (q5044 : Oom.Holds true q5032) => have q5046 := (Oom.fuse_pos _ _ _ _ _ _ q5045 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q5037 q5044 :); (q5033 (@Oom.fuse_pos _ _ _ _ q5032 q5015 (@Oom.fuse_both _ _ _ _ q1546 q1521 q1563 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5040 q5044) q5046 :) :); (Oom.pivot _ _ q5043 q5048 :)
   let q5051 := Oom.dot (Int.ofNat 6) Oom.dotU q1574
   have q5065 := fun (q5050 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q931 → Oom.Miss true q5051 → Oom.Miss true q4705 → False) (q5052 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1573 q1577)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1573 (Oom.dot (Int.ofNat 1) q982 Oom.dotZ))) → False) (q5053 : Oom.Miss true q878) (q5054 : Oom.Miss true q4017)
     (q5055 : Oom.Miss true q4037) (q5056 : Oom.Miss true q931) (q5057 : Oom.Miss true q4705) (q5058 : Oom.Miss true q5032) (q5059 : Oom.Miss true q4979) => have q5061 := (fun (q5060 : Oom.Miss true q5051) =>
     q5050 q5053 q5054 q5055 q5056 q5060 q5057 :); have q5064 := (fun (q5062 : Oom.Holds true q5051) => q5052 (@Oom.fuse_pos _ _ _ _ q5051 q5032 (@Oom.fuse_both _ _ _ _ q1574 q1546 q1589 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5058 q5062) (@Oom.fuse_pos _ _ _ _ q5051 q4979 (@Oom.fuse_both _ _ _ _ q1574 q985 (@Oom.fuse_cancel _ _ _ _ q930 q985 q1561 q1573 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5059 q5062) :); (Oom.pivot _ _ q5061 q5064 :)
   have q5079 := fun (q5066 : Oom.Miss false q1599 → False) (q5067 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q931 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q1601) → Oom.Miss true q4705 → False)
     (q5068 : Oom.Miss true q878) (q5069 : Oom.Miss true q4017) (q5070 : Oom.Miss true q4037) (q5071 : Oom.Miss true q931) (q5072 : Oom.Miss true q5051) (q5073 : Oom.Miss true q4705) => have q5075 := (fun (q5074 : Oom.Miss false q1599) =>
     q5066 q5074 :); have q5078 := (fun (q5076 : Oom.Holds false q1599) => q5067 q5068 q5069 q5070 q5071 (@Oom.fuse_pos _ _ _ _ q1599 q5051 (@Oom.fuse_both _ _ _ q1601 _ q1574 q1612 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 6))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5072 q5076) q5073 :); (Oom.pivot _ _ q5075 q5078 :)
   have q5093 := fun (q5080 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q931 → Oom.Miss true q4122 → False) (q5081 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1621 (Oom.dot
     (Int.ofNat 1) q1597 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1621 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q5082 : Oom.Miss true q878) (q5083 : Oom.Miss true q4017)
     (q5084 : Oom.Miss true q4037) (q5085 : Oom.Miss true q931) (q5086 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q1601)) (q5087 : Oom.Miss true q4705) => have q5089 := (fun (q5088 : Oom.Miss true q4122) =>
     q5080 q5082 q5083 q5084 q5085 q5088 :); have q5092 := (fun (q5090 : Oom.Holds true q4122) => q5081 (@Oom.fuse_pos _ _ _ _ q4122 _ (@Oom.fuse_both _ _ _ _ q1622 q1601 q1635 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 6))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5086 q5090) (@Oom.fuse_pos _ _ _ _ q4122 q4705 (@Oom.fuse_both _ _ _ _ q1622 q932 (@Oom.fuse_cancel _ _ _ _ q930 q932 q1182 q1621 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 6))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5087 q5090) :); (Oom.pivot _ _ q5089 q5092 :)
   let q5110 := Oom.dot (Int.ofNat 15) Oom.dotU q346
   have q5120 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 13)
   have q5121 := Oom.fuse_cancel _ _ _ _ _ _ q5120 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5122 := Oom.fuse_both _ _ _ _ _ _ q5121 Oom.dotU (Int.ofNat 7) (Int.negSucc 19) (Int.negSucc 0) rfl
   have q5127 := Oom.fuse_both _ _ _ _ _ _ q2517 Oom.dotU (Int.ofNat 7) (Int.negSucc 19) (Int.negSucc 12) rfl
   have q5129 := Oom.fuse_both _ _ _ _ _ _ q2677 Oom.dotU (Int.ofNat 15) (Int.negSucc 19) (Int.negSucc 4) rfl
   have q5131 := Oom.fuse_both _ _ _ _ _ _ q2680 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q5133 := Oom.fuse_cancel _ _ _ _ _ _ q332 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5134 := Oom.fuse_both _ _ _ _ _ _ q5133 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q5138 := fun (q5108 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q5109 : (Oom.Miss false q301 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss true q345 → Oom.Miss true q4305 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5110 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q348) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q350) → False :)) (q5111 : Oom.Miss false q301) (q5112 : Oom.Miss true q3897)
     (q5113 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5114 : Oom.Miss true q3652) (q5115 : Oom.Miss true q3707) (q5116 : Oom.Miss true q4480) => have q5118 := (fun
     (q5117 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q5108 q5117 :); have q5124 := (Oom.weaken true false (Int.negSucc 2) (Int.negSucc 0) q300 rfl q5111 :);
     have q5137 := (fun (q5119 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => have q5123 := (Oom.fuse_pos _ _ _ _ _ _ q5122 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q5119 :); have q5125 := (Oom.fuse_pos _ _ _ _ _ _ q367 rfl rfl rfl true _ q5124 q5119 :);
     have q5126 := (Oom.fuse_pos _ _ _ _ _ _ q4315 rfl rfl rfl true _ q5112 q5119 :); have q5128 := (Oom.fuse_pos _ _ _ _ _ _ q5127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5113 q5119 :);
     have q5130 := (Oom.fuse_pos _ _ _ _ _ _ q5129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5114 q5119 :); have q5132 := (Oom.fuse_pos _ _ _ _ _ _ q5131 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q5115 q5119 :); have q5135 := (Oom.fuse_pos _ _ _ _ _ _ q5134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5116 q5119 :);
     (q5109 q5111 q5123 q5125 q5126 q5128 q5130 q5132 q5135 :) :); (Oom.pivot _ _ q5118 q5137 :)
   let q5141 := Oom.dot (Int.ofNat 7) Oom.dotU q390
   let q5142 := Oom.dot (Int.ofNat 7) Oom.dotU q393
   let q5143 := Oom.dot (Int.ofNat 15) Oom.dotU q396
   have q5157 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q5160 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5162 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5164 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q5166 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q5171 := fun (q5139 : Oom.Miss false q383 → False) (q5140 : (Oom.Miss false q386 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss true q388 → Oom.Miss true q4326 → Oom.Miss true q5141 → Oom.Miss true q5142 → Oom.Miss true q5143 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q399) → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q402) → False :)) (q5144 : Oom.Miss false q301) (q5145 : (Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q5146 : Oom.Miss true q345)
     (q5147 : Oom.Miss true q4305) (q5148 : (Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) :)) (q5149 : Oom.Miss true q5110) (q5150 : Oom.Miss true
     (Oom.dot (Int.ofNat 17) Oom.dotU q348)) (q5151 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q350)) => have q5159 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 7) (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ :) rfl q5145 :); have q5169 := (fun (q5153 : Oom.Holds false q383) => have q5154 := (Oom.fuse_pos _ _ _ _ _ _ q415 rfl rfl rfl false _ q5144 q5153 :);
     have q5155 := (Oom.fuse_pos _ _ _ _ _ _ q419 rfl rfl rfl true _ q5146 q5153 :); have q5156 := (Oom.fuse_pos _ _ _ _ _ _ q4340 rfl rfl rfl true _ q5147 q5153 :); have q5158 := (Oom.fuse_pos _ _ _ _ _ _ q5157 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5149 q5153 :); have q5161 := (Oom.fuse_pos _ _ _ _ _ _ q5160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5145 q5153 :);
     have q5163 := (Oom.fuse_pos _ _ _ _ _ _ q5162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5148 q5153 :); have q5165 := (Oom.fuse_pos _ _ _ _ _ _ q5164 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q5150 q5153 :); have q5167 := (Oom.fuse_pos _ _ _ _ _ _ q5166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5151 q5153 :);
     (q5140 q5154 q5159 q5155 q5156 q5161 q5163 q5158 q5165 q5167 :) :); (Oom.pivot _ _ (fun (q5152 : Oom.Miss false q383) => q5139 q5152) q5169 :)
   let q5174 := Oom.dot (Int.ofNat 7) Oom.dotU q456
   let q5175 := Oom.dot (Int.ofNat 7) Oom.dotU q458
   let q5176 := Oom.dot (Int.ofNat 15) Oom.dotU q460
   have q5192 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5194 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5196 := Oom.fuse_both _ _ _ _ _ _ q503 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q5201 := fun (q5172 : Oom.Miss false q450 → False) (q5173 : (Oom.Miss false q386 → Oom.Miss false q452 → Oom.Miss false q454 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss true q455 → Oom.Miss true q4350 → Oom.Miss true q5174 → Oom.Miss true q5175 → Oom.Miss true q5176 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q462) → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q464) → False :)) (q5177 : Oom.Miss false q386) (q5178 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q5179 : Oom.Miss true q388)
     (q5180 : Oom.Miss true q4326) (q5181 : Oom.Miss true q5141) (q5182 : Oom.Miss true q5142) (q5183 : Oom.Miss true q5143) (q5184 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q399)) (q5185 : Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q402)) => have q5199 := (fun (q5187 : Oom.Holds false q450) => have q5188 := (Oom.fuse_pos _ _ _ _ _ _ q477 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5187 :);
     have q5189 := (Oom.fuse_pos _ _ _ _ _ _ q481 rfl rfl rfl false _ q5177 q5187 :); have q5190 := (Oom.fuse_pos _ _ _ _ _ _ q486 rfl rfl rfl true _ q5179 q5187 :);
     have q5191 := (Oom.fuse_pos _ _ _ _ _ _ q4366 rfl rfl rfl true _ q5180 q5187 :); have q5193 := (Oom.fuse_pos _ _ _ _ _ _ q5192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5181 q5187 :);
     have q5195 := (Oom.fuse_pos _ _ _ _ _ _ q5194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5182 q5187 :); have q5197 := (Oom.fuse_pos _ _ _ _ _ _ q5196 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q5183 q5187 :); (q5173 q5177 q5188 q5189 q5178 q5190 q5191 q5193 q5195 q5197 (@Oom.fuse_pos _ _ _ _ q450 _ (@Oom.fuse_both _ _ _ q462 _ q399 q509 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5184 q5187) (@Oom.fuse_pos _ _ _ _ q450 _ (@Oom.fuse_both _ _ _ q464 _ q402 q515 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5185 q5187) :) :); (Oom.pivot _ _ (fun (q5186 : Oom.Miss false q450) => q5172 q5186) q5199 :)
   let q5204 := Oom.dot (Int.ofNat 7) Oom.dotU q540
   let q5205 := Oom.dot (Int.ofNat 7) Oom.dotU q542
   let q5206 := Oom.dot (Int.ofNat 15) Oom.dotU q544
   have q5224 := Oom.fuse_both _ _ _ _ _ _ q575 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5226 := Oom.fuse_both _ _ _ _ _ _ q580 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5228 := Oom.fuse_both _ _ _ _ _ _ q585 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q5232 := fun (q5202 : Oom.Miss false q534 → Oom.Miss false q386 → Oom.Miss false q452 → False) (q5203 : (Oom.Miss false q537 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss true q539 → Oom.Miss true q4377 → Oom.Miss true q5204 → Oom.Miss true q5205 → Oom.Miss true q5206 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q546) → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q548) → False :)) (q5207 : Oom.Miss false q386) (q5208 : Oom.Miss false q452) (q5209 : Oom.Miss false q454) (q5210 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) :)) (q5211 : Oom.Miss true q455) (q5212 : Oom.Miss true q4350) (q5213 : Oom.Miss true q5174) (q5214 : Oom.Miss true q5175) (q5215 : Oom.Miss true q5176) (q5216 : Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q462)) (q5217 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q464)) => have q5219 := (fun (q5218 : Oom.Miss false q534) => q5202 q5218 q5207 q5208 :); have q5231 := (fun (q5220 : Oom.Holds false q534) =>
     have q5221 := (Oom.fuse_pos _ _ _ _ _ _ q566 rfl rfl rfl false _ q5209 q5220 :); have q5222 := (Oom.fuse_pos _ _ _ _ _ _ q571 rfl rfl rfl true _ q5211 q5220 :);
     have q5223 := (Oom.fuse_pos _ _ _ _ _ _ q4395 rfl rfl rfl true _ q5212 q5220 :); have q5225 := (Oom.fuse_pos _ _ _ _ _ _ q5224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5213 q5220 :);
     have q5227 := (Oom.fuse_pos _ _ _ _ _ _ q5226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5214 q5220 :); have q5229 := (Oom.fuse_pos _ _ _ _ _ _ q5228 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q5215 q5220 :); (q5203 q5221 q5210 q5222 q5223 q5225 q5227 q5229 (@Oom.fuse_pos _ _ _ _ q534 _ (@Oom.fuse_both _ _ _ q546 _ q462 q590 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5216 q5220) (@Oom.fuse_pos _ _ _ _ q534 _ (@Oom.fuse_both _ _ _ q548 _ q464 q595 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5217 q5220) :) :); (Oom.pivot _ _ q5219 q5231 :)
   let q5235 := Oom.dot (Int.ofNat 7) Oom.dotU q614
   let q5236 := Oom.dot (Int.ofNat 7) Oom.dotU q616
   let q5237 := Oom.dot (Int.ofNat 15) Oom.dotU q618
   have q5253 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5255 := Oom.fuse_both _ _ _ _ _ _ q650 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5257 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q5262 := fun (q5233 : Oom.Miss false q608 → False) (q5234 : (Oom.Miss false q537 → Oom.Miss false q610 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q612 → Oom.Miss true q613 → Oom.Miss true q4403 → Oom.Miss true q5235 → Oom.Miss true q5236 → Oom.Miss true q5237 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q620) → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q622) → False :)) (q5238 : Oom.Miss false q537) (q5239 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q5240 : Oom.Miss true q539)
     (q5241 : Oom.Miss true q4377) (q5242 : Oom.Miss true q5204) (q5243 : Oom.Miss true q5205) (q5244 : Oom.Miss true q5206) (q5245 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q546)) (q5246 : Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q548)) => have q5260 := (fun (q5248 : Oom.Holds false q608) => have q5249 := (Oom.fuse_pos _ _ _ _ _ _ q635 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5248 :);
     have q5250 := (Oom.fuse_pos _ _ _ _ _ _ q639 rfl rfl rfl false _ q5238 q5248 :); have q5251 := (Oom.fuse_pos _ _ _ _ _ _ q643 rfl rfl rfl true _ q5240 q5248 :);
     have q5252 := (Oom.fuse_pos _ _ _ _ _ _ q4418 rfl rfl rfl true _ q5241 q5248 :); have q5254 := (Oom.fuse_pos _ _ _ _ _ _ q5253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5242 q5248 :);
     have q5256 := (Oom.fuse_pos _ _ _ _ _ _ q5255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5243 q5248 :); have q5258 := (Oom.fuse_pos _ _ _ _ _ _ q5257 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q5244 q5248 :); (q5234 q5238 q5249 q5239 q5250 q5251 q5252 q5254 q5256 q5258 (@Oom.fuse_pos _ _ _ _ q608 _ (@Oom.fuse_both _ _ _ q620 _ q546 q658 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5245 q5248) (@Oom.fuse_pos _ _ _ _ q608 _ (@Oom.fuse_both _ _ _ q622 _ q548 q662 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5246 q5248) :) :); (Oom.pivot _ _ (fun (q5247 : Oom.Miss false q608) => q5233 q5247) q5260 :)
   let q5265 := Oom.dot (Int.ofNat 7) Oom.dotU q682
   let q5266 := Oom.dot (Int.ofNat 7) Oom.dotU q684
   let q5267 := Oom.dot (Int.ofNat 15) Oom.dotU q686
   have q5285 := Oom.fuse_both _ _ _ _ _ _ q717 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5287 := Oom.fuse_both _ _ _ _ _ _ q722 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5289 := Oom.fuse_both _ _ _ _ _ _ q727 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q5293 := fun (q5263 : Oom.Miss false q677 → Oom.Miss false q537 → Oom.Miss false q610 → False) (q5264 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q680 → Oom.Miss true q681 → Oom.Miss true q4428 → Oom.Miss true q5265 → Oom.Miss true q5266 → Oom.Miss true q5267 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q688) → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q690) → False :)) (q5268 : Oom.Miss false q537) (q5269 : Oom.Miss false q610) (q5270 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :))
     (q5271 : Oom.Miss false q612) (q5272 : Oom.Miss true q613) (q5273 : Oom.Miss true q4403) (q5274 : Oom.Miss true q5235) (q5275 : Oom.Miss true q5236) (q5276 : Oom.Miss true q5237) (q5277 : Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q620)) (q5278 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q622)) => have q5280 := (fun (q5279 : Oom.Miss false q677) => q5263 q5279 q5268 q5269 :); have q5292 := (fun (q5281 : Oom.Holds false q677) =>
     have q5282 := (Oom.fuse_pos _ _ _ _ _ _ q708 rfl rfl rfl false _ q5271 q5281 :); have q5283 := (Oom.fuse_pos _ _ _ _ _ _ q713 rfl rfl rfl true _ q5272 q5281 :);
     have q5284 := (Oom.fuse_pos _ _ _ _ _ _ q4446 rfl rfl rfl true _ q5273 q5281 :); have q5286 := (Oom.fuse_pos _ _ _ _ _ _ q5285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5274 q5281 :);
     have q5288 := (Oom.fuse_pos _ _ _ _ _ _ q5287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5275 q5281 :); have q5290 := (Oom.fuse_pos _ _ _ _ _ _ q5289 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q5276 q5281 :); (q5264 q5270 q5282 q5283 q5284 q5286 q5288 q5290 (@Oom.fuse_pos _ _ _ _ q677 _ (@Oom.fuse_both _ _ _ q688 _ q620 q732 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5277 q5281) (@Oom.fuse_pos _ _ _ _ q677 _ (@Oom.fuse_both _ _ _ q690 _ q622 q737 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5278 q5281) :) :); (Oom.pivot _ _ q5280 q5292 :)
   have q5310 := Oom.fuse_both _ _ _ _ _ _ q785 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5312 := Oom.fuse_both _ _ _ _ _ _ q789 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5314 := Oom.fuse_both _ _ _ _ _ _ q793 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q5319 := fun (q5294 : Oom.Miss false q751 → False) (q5295 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q753 → Oom.Miss true q755 → Oom.Miss true q3955 → Oom.Miss true q4605 → Oom.Miss true q4606 → Oom.Miss true q4607 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q762) → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q764) → False :)) (q5296 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q5297 : Oom.Miss false q680) (q5298 : Oom.Miss true q681)
     (q5299 : Oom.Miss true q4428) (q5300 : Oom.Miss true q5265) (q5301 : Oom.Miss true q5266) (q5302 : Oom.Miss true q5267) (q5303 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q688)) (q5304 : Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q690)) => have q5317 := (fun (q5306 : Oom.Holds false q751) => have q5307 := (Oom.fuse_pos _ _ _ _ _ _ q778 rfl rfl rfl false _ q5297 q5306 :);
     have q5308 := (Oom.fuse_pos _ _ _ _ _ _ q782 rfl rfl rfl true _ q5298 q5306 :); have q5309 := (Oom.fuse_pos _ _ _ _ _ _ q4467 rfl rfl rfl true _ q5299 q5306 :); have q5311 := (Oom.fuse_pos _ _ _ _ _ _ q5310 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5300 q5306 :); have q5313 := (Oom.fuse_pos _ _ _ _ _ _ q5312 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5301 q5306 :);
     have q5315 := (Oom.fuse_pos _ _ _ _ _ _ q5314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5302 q5306 :); (q5295 q5296 q5307 q5308 q5309 q5311 q5313 q5315 (@Oom.fuse_pos _ _ _ _ q751 _
     (@Oom.fuse_both _ _ _ q762 _ q688 q797 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5303 q5306) (@Oom.fuse_pos _ _ _ _ q751 _ (@Oom.fuse_both _ _ _ q764 _ q690 q801 _ _ _ _
     (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5304 q5306) :) :); (Oom.pivot _ _ (fun (q5305 : Oom.Miss false q751) => q5294 q5305) q5317 :)
   let q5327 := Oom.dot (Int.negSucc 3) Oom.dotU q4513
   have q5340 := Oom.fuse_both _ _ _ _ _ _ q3935 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q5341 := Oom.fuse_cancel _ _ _ _ _ _ q5340 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5342 := Oom.fuse_both _ _ _ _ _ _ q5341 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q5348 := fun (q5325 : Oom.Miss false q283 → False) (q5326 : Oom.Miss false q126 → Oom.Miss true q192 → Oom.Miss true q3819 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q5327 → Oom.Miss true q4480 → False)
     (q5328 : Oom.Miss false q126) (q5329 : Oom.Miss true q192) (q5330 : Oom.Miss true q3819) (q5331 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q5332 : Oom.Miss true q3706)
     (q5333 : Oom.Miss true q3707) (q5334 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5335 : Oom.Miss true q3652) (q5336 : Oom.Miss true q3754) (q5337 : Oom.Miss true q3755) =>
     have q5346 := (fun (q5339 : Oom.Holds false q283) => have q5343 := (Oom.fuse_pos _ _ _ _ _ _ q5342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5336 q5339 :);
     have q5344 := (Oom.fuse_pos _ _ _ _ _ _ q4499 rfl rfl rfl true _ q5337 q5339 :); (q5326 q5328 q5329 q5330 q5331 q5332 q5333 q5334 q5335 q5343 q5344 :) :); (Oom.pivot _ _ (fun (q5338 : Oom.Miss false q283) => q5325 q5338) q5346 :)
   have q5362 := Oom.fuse_left _ _ _ _ _ _ q3519 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5363 := Oom.fuse_cancel _ _ _ _ _ _ q5362 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5364 := Oom.fuse_both _ _ _ _ _ _ q5363 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
   have q5374 := fun (q5349 : Oom.Miss false q126 → Oom.Miss true q192 → Oom.Miss true q3819 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3508 → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q4480 → False)
     (q5350 : Oom.Miss false q126 → Oom.Miss true q2250 → Oom.Miss true q2252 → Oom.Miss true q2254 → Oom.Miss true q2256 → Oom.Miss true q5327 → Oom.Miss true q4480 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q3707 → False) (q5351 : Oom.Miss false q126) (q5352 : Oom.Miss true q192) (q5353 : Oom.Miss true q3819) (q5354 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q5355 : Oom.Miss true q3706) (q5356 : Oom.Miss true q3707) (q5357 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5358 : Oom.Miss true q3652)
     (q5359 : Oom.Miss true q5327) (q5360 : Oom.Miss true q4480) => have q5367 := (fun (q5361 : Oom.Miss true q3508) => have q5365 := (Oom.fuse_neg _ _ _ _ _ _ q5364 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q5356 q5361 :); (q5349 q5351 q5352 q5353 q5354 q5361 q5355 q5356 q5357 q5358 q5365 :) :); have q5373 := (fun (q5368 : Oom.Holds true q3508) =>
     have q5369 := (Oom.fuse_pos _ _ _ _ _ _ q3529 rfl rfl rfl true _ q5352 q5368 :); have q5370 := (Oom.fuse_pos _ _ _ _ _ _ q3534 rfl rfl rfl true _ q5353 q5368 :);
     have q5371 := (Oom.fuse_pos _ _ _ _ _ _ q3537 rfl rfl rfl true _ Oom.miss_zero q5368 :); (q5350 q5351 q5369 q5370 (@Oom.fuse_pos _ _ _ q2254 q3508 _ (@Oom.fuse_both _ _ _ q2253 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q3526 q278 _ _
     (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5354 q5368) q5371 q5359 q5360 q5357 q5358 q5356 :) :); (Oom.pivot _ _ q5367 q5373 :)
   have q5388 := Oom.fuse_right _ _ _ _ _ _ q3902 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5389 := Oom.fuse_right _ _ _ _ _ _ q5388 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5390 := Oom.fuse_cancel _ _ _ _ _ _ q5389 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5391 := Oom.fuse_both _ _ _ _ _ _ q5390 Oom.dotU (Int.negSucc 12) (Int.negSucc 2) (Int.negSucc 9) rfl
   have q5393 := Oom.fuse_right _ _ _ _ _ _ q3903 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5394 := Oom.fuse_right _ _ _ _ _ _ q5393 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5395 := Oom.fuse_cancel _ _ _ _ _ _ q5394 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5396 := Oom.fuse_both _ _ _ _ _ _ q5395 Oom.dotU (Int.negSucc 12) (Int.negSucc 2) (Int.negSucc 9) rfl
   have q5398 := Oom.fuse_cancel _ _ _ _ _ _ q3902 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5399 := Oom.fuse_right _ _ _ _ _ _ q5398 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5400 := Oom.fuse_cancel _ _ _ _ _ _ q5399 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5401 := Oom.fuse_both _ _ _ _ _ _ q5400 Oom.dotU (Int.negSucc 4) (Int.negSucc 2) (Int.negSucc 1) rfl
   have q5403 := Oom.fuse_cancel _ _ _ _ _ _ q3903 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5404 := Oom.fuse_right _ _ _ _ _ _ q5403 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5405 := Oom.fuse_cancel _ _ _ _ _ _ q5404 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5406 := Oom.fuse_both _ _ _ _ _ _ q5405 Oom.dotU (Int.negSucc 2) (Int.negSucc 2) (Int.ofNat 0) rfl
   have q5410 := Oom.fuse_right _ _ _ _ _ _ q3909 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5411 := Oom.fuse_right _ _ _ _ _ _ q5410 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5412 := Oom.fuse_cancel _ _ _ _ _ _ q5411 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5413 := Oom.fuse_both _ _ _ _ _ _ q5412 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 3) rfl
   have q5415 := Oom.fuse_right _ _ _ _ _ _ q3972 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5416 := Oom.fuse_right _ _ _ _ _ _ q5415 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5417 := Oom.fuse_cancel _ _ _ _ _ _ q5416 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5418 := Oom.fuse_both _ _ _ _ _ _ q5417 Oom.dotU (Int.negSucc 17) (Int.negSucc 2) (Int.negSucc 20) rfl
   have q5422 := fun (q5375 : Oom.Miss false q126 → Oom.Miss true q4506 → Oom.Miss true q4507 → Oom.Miss true q4510 → Oom.Miss true q4512 → Oom.Miss true q4515 → False) (q5376 : Oom.Miss false q301 → Oom.Miss true q3897 → Oom.Miss true
     (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q3707 → Oom.Miss true q4480 → False) (q5377 : Oom.Miss false q126) (q5378 : Oom.Miss true q2250)
     (q5379 : Oom.Miss true q2252) (q5380 : Oom.Miss true q2254) (q5381 : Oom.Miss true q2256) (q5382 : Oom.Miss true q5327) (q5383 : Oom.Miss true q4480) (q5384 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) (q5385 : Oom.Miss true q3652) (q5386 : Oom.Miss true q3707) => have q5408 := (fun (q5387 : Oom.Miss true q4515) => have q5392 := (Oom.fuse_neg _ _ _ _ _ _ q5391 rfl rfl rfl true _ q5378 q5387 :);
     have q5397 := (Oom.fuse_neg _ _ _ _ _ _ q5396 rfl rfl rfl true _ q5379 q5387 :); have q5402 := (Oom.fuse_neg _ _ _ _ _ _ q5401 rfl rfl rfl true _ q5380 q5387 :);
     have q5407 := (Oom.fuse_neg _ _ _ _ _ _ q5406 rfl rfl rfl true _ q5381 q5387 :); (q5375 q5377 q5392 q5397 q5402 q5407 q5387 :) :); have q5419 := (Oom.weaken true true (Int.negSucc 20) (Int.negSucc 2) q279 rfl q5383 :);
     have q5421 := (fun (q5409 : Oom.Holds true q4515) => have q5414 := (Oom.fuse_pos _ _ _ _ _ _ q5413 rfl rfl rfl false _ q5382 q5409 :); have q5420 := (Oom.fuse_pos _ _ _ _ _ _ q5418 rfl rfl rfl true _ q5419 q5409 :);
     (q5376 q5414 q5420 q5384 q5385 q5386 q5383 :) :); (Oom.pivot _ _ q5408 q5421 :)
   let q5428 := Oom.dot (Int.negSucc 2) Oom.dotU q989
   let q5429 := Oom.dot (Int.negSucc 3) Oom.dotU q2226
   let q5430 := Oom.dot (Int.negSucc 20) Oom.dotU (Oom.dot (Int.ofNat 1) q278 q3654)
   have q5445 := Oom.fuse_both _ _ _ _ _ _ q2237 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
   have q5447 := Oom.fuse_cancel _ _ _ _ _ _ q3404 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5448 := Oom.fuse_cancel _ _ _ _ _ _ q5447 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5449 := Oom.fuse_both _ _ _ _ _ _ q5448 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q5451 := Oom.fuse_cancel _ _ _ _ _ _ q3615 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5452 := Oom.fuse_cancel _ _ _ _ _ _ q5451 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q5453 := Oom.fuse_both _ _ _ _ _ _ q5452 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) rfl
   have q5458 := fun (q5426 : Oom.Miss false q283 → False) (q5427 : Oom.Miss false q126 → Oom.Miss true q192 → Oom.Miss false q190 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q3655 → Oom.Miss true q5428 → Oom.Miss true q5429 → Oom.Miss true q5430 → Oom.Miss true q3757 → False) (q5431 : Oom.Miss false q126) (q5432 : Oom.Miss true q192)
     (q5433 : Oom.Miss false q190) (q5434 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q5435 : Oom.Miss true q3706) (q5436 : Oom.Miss true q3707) (q5437 : Oom.Miss true (Oom.dot
     (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5438 : Oom.Miss true q3708) (q5439 : Oom.Miss true q3655) (q5440 : Oom.Miss true q107) (q5441 : Oom.Miss true q3757) => have q5444 := (Oom.weaken true true
     (Int.negSucc 4) (Int.negSucc 2) q184 rfl q5438 :); have q5456 := (fun (q5443 : Oom.Holds false q283) => have q5446 := (Oom.fuse_pos _ _ _ _ _ _ q5445 rfl rfl rfl true _ q5438 q5443 :);
     have q5450 := (Oom.fuse_pos _ _ _ _ _ _ q5449 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q5443 :); have q5454 := (Oom.fuse_pos _ _ _ _ _ _ q5453 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q5440 q5443 :); (q5427 q5431 q5432 q5433 q5434 q5435 q5436 q5437 q5444 q5439 q5446 q5450 q5454 q5441 :) :); (Oom.pivot _ _ (fun (q5442 : Oom.Miss false q283) => q5426 q5442) q5456 :)
   have q5477 := Oom.fuse_cancel _ _ _ _ _ _ q3670 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5478 := Oom.fuse_cancel _ _ _ _ _ _ q5477 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5479 := Oom.fuse_both _ _ _ _ _ _ q5478 Oom.dotU (Int.negSucc 3) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q5485 := Oom.fuse_cancel _ _ _ _ _ _ q5120 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5486 := Oom.fuse_cancel _ _ _ _ _ _ q5485 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5487 := Oom.fuse_both _ _ _ _ _ _ q5486 Oom.dotU (Int.negSucc 9) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q5489 := Oom.fuse_both _ _ _ _ _ _ q2273 Oom.dotU (Int.negSucc 1) (Int.negSucc 2) (Int.negSucc 4) rfl
   have q5491 := Oom.fuse_both _ _ _ _ _ _ q2276 Oom.dotU (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 2) rfl
   have q5495 := fun (q5459 : Oom.Miss false q126 → Oom.Miss true q192 → Oom.Miss true q3819 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q5327 → Oom.Miss true q4480 → False)
     (q5460 : Oom.Miss false q190 → Oom.Miss true q3655 → Oom.Miss true q2250 → Oom.Miss true q2252 → Oom.Miss true q2254 → Oom.Miss true q2256 → Oom.Miss true q5428 → Oom.Miss true q5429 → Oom.Miss true q5430 → Oom.Miss true q3757 → Oom.Miss true
     (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q5461 : Oom.Miss false q126) (q5462 : Oom.Miss true q192) (q5463 : Oom.Miss false q190) (q5464 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q5465 : Oom.Miss true q3706) (q5466 : Oom.Miss true q3707) (q5467 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q5468 : Oom.Miss true q3652) (q5469 : Oom.Miss true q3655) (q5470 : Oom.Miss true q5428) (q5471 : Oom.Miss true q5429) (q5472 : Oom.Miss true q5430) (q5473 : Oom.Miss true q3757) => have q5475 := (Oom.weaken true false (Int.negSucc 9)
     (Int.negSucc 0) q189 rfl q5463 :); have q5476 := (Oom.weaken true true (Int.negSucc 12) (Int.negSucc 2) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q5467 :); have q5480 := (Oom.weaken true false (Int.negSucc 0)
     (Int.negSucc 0) q21 rfl q5461 :); have q5483 := (fun (q5474 : Oom.Miss true q4480) => have q5481 := (Oom.fuse_neg _ _ _ _ _ _ q5479 rfl rfl rfl true _ q5480 q5474 :);
     (q5459 q5461 q5462 q5475 q5464 q5465 q5466 q5476 q5468 q5481 q5474 :) :); have q5494 := (fun (q5484 : Oom.Holds true q4480) => have q5488 := (Oom.fuse_pos _ _ _ _ _ _ q5487 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q5484 :); have q5490 := (Oom.fuse_pos _ _ _ _ _ _ q5489 rfl rfl rfl true _ q5468 q5484 :); have q5492 := (Oom.fuse_pos _ _ _ _ _ _ q5491 rfl rfl rfl true _ q5466 q5484 :); (q5460 q5463 q5469 q5488
     (@Oom.fuse_pos _ _ _ q2252 q4480 _ (@Oom.fuse_both _ _ _ q2251 q279 _ (@Oom.fuse_cancel _ _ _ q193 q184 _ q248 q278 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5476 q5484) q5490 q5492 q5470 q5471 q5472 q5473 q5467 :) :); (Oom.pivot _ _ q5483 q5494 :)
   let q5497 := Oom.dot (Int.negSucc 2) Oom.dotU q305
   let q5498 := Oom.dot (Int.negSucc 2) Oom.dotU q990
   let q5500 := Oom.dot (Int.negSucc 0) q299 q3654
   have q5513 := Oom.fuse_both _ _ _ _ _ _ q2312 Oom.dotU (Int.negSucc 2) (Int.negSucc 2) (Int.ofNat 0) rfl
   have q5518 := Oom.fuse_both _ _ _ _ _ _ q2323 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 3) rfl
   have q5521 := Oom.fuse_both _ _ _ _ _ _ q2320 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 3) rfl
   have q5523 := Oom.fuse_left _ _ _ _ _ _ q3615 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5524 := Oom.fuse_right _ _ _ _ _ _ q5523 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5525 := Oom.fuse_cancel _ _ _ _ _ _ q5524 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5526 := Oom.fuse_both _ _ _ _ _ _ q5525 Oom.dotU (Int.negSucc 17) (Int.negSucc 2) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
   have q5529 := fun (q5496 : Oom.Miss false q190 → Oom.Miss true q3655 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q2283) → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q2284) → Oom.Miss true (Oom.dot
     (Int.negSucc 4) Oom.dotU q303) → Oom.Miss true q5497 → Oom.Miss true q5498 → False) (q5499 : Oom.Miss false q301 → Oom.Miss false q190 → Oom.Miss false q2289 → Oom.Miss true (Oom.dot
     (Int.negSucc 17) Oom.dotU q5500) → Oom.Miss true q3757 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q5428 → False) (q5501 : Oom.Miss false q190)
     (q5502 : Oom.Miss true q3655) (q5503 : Oom.Miss true q2250) (q5504 : Oom.Miss true q2252) (q5505 : Oom.Miss true q2254) (q5506 : Oom.Miss true q2256) (q5507 : Oom.Miss true q5428) (q5508 : Oom.Miss true q5429)
     (q5509 : Oom.Miss true q5430) (q5510 : Oom.Miss true q3757) (q5511 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q5516 := (fun (q5512 : Oom.Miss true q5498) =>
     have q5514 := (Oom.fuse_neg _ _ _ _ _ _ q5513 rfl rfl rfl true _ q5506 q5512 :); (q5496 q5501 q5502 (@Oom.fuse_neg _ _ _ _ q5498 q2250 (@Oom.fuse_both _ _ _ q2283 q990 q2249 q2303 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5503 q5512) (@Oom.fuse_neg _ _ _ _ q5498 q2252 (@Oom.fuse_both _ _ _ q2284 q990 q2251 q2308 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5504 q5512)
     (@Oom.fuse_neg _ _ _ _ q5498 q2254 (@Oom.fuse_both _ _ _ q303 q990 q2253 (@Oom.fuse_cancel _ _ _ _ q989 q2253 q1136 q299 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5505 q5512) q5514 q5512 :) :); have q5519 := (Oom.weaken true true (Int.negSucc 3) (Int.negSucc 2) q989 rfl q5507 :); have q5528 := (fun (q5517 : Oom.Holds true q5498) =>
     have q5520 := (Oom.fuse_pos _ _ _ _ _ _ q5518 rfl rfl rfl false _ q5519 q5517 :); have q5522 := (Oom.fuse_pos _ _ _ _ _ _ q5521 rfl rfl rfl false _ q5508 q5517 :);
     have q5527 := (Oom.fuse_pos _ _ _ _ _ _ q5526 rfl rfl rfl true _ q5509 q5517 :); (q5499 q5520 q5501 q5522 q5527 q5510 q5511 q5507 :) :); (Oom.pivot _ _ q5516 q5528 :)
   let q5532 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q3654
   have q5546 := Oom.fuse_cancel _ _ _ _ _ _ q5523 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5547 := Oom.fuse_both _ _ _ _ _ _ q5546 Oom.dotU (Int.ofNat 2) (Int.negSucc 19) (Int.negSucc 17) rfl
   have q5549 := Oom.fuse_both _ _ _ _ _ _ q2347 Oom.dotU (Int.ofNat 7) (Int.negSucc 19) (Int.negSucc 12) rfl
   have q5551 := Oom.fuse_both _ _ _ _ _ _ q2352 Oom.dotU (Int.ofNat 7) (Int.negSucc 19) (Int.negSucc 12) rfl
   have q5553 := Oom.fuse_both _ _ _ _ _ _ q2362 Oom.dotU (Int.ofNat 15) (Int.negSucc 19) (Int.negSucc 4) rfl
   have q5555 := Oom.fuse_both _ _ _ _ _ _ q2365 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q5557 := Oom.fuse_both _ _ _ _ _ _ q2368 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q5561 := fun (q5530 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q5531 : (Oom.Miss false q190 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss true q2332 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q5532) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q2333) → Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU q2334) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q389) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q392) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2335) → False :))
     (q5533 : Oom.Miss false q190) (q5534 : Oom.Miss true q3655) (q5535 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q2283)) (q5536 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q2284)) (q5537 : Oom.Miss true (Oom.dot
     (Int.negSucc 4) Oom.dotU q303)) (q5538 : Oom.Miss true q5497) (q5539 : Oom.Miss true q5498) => have q5541 := (fun (q5540 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) =>
     q5530 q5540 :); have q5544 := (Oom.weaken true false (Int.negSucc 2) (Int.negSucc 0) q189 rfl q5533 :); have q5560 := (fun (q5542 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (2 ^ 20)) Oom.dotZ)) :)) => have q5543 := (Oom.fuse_pos _ _ _ _ _ _ q2356 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5542 :); have q5545 := (Oom.fuse_pos _ _ _ _ _ _ q2360 rfl rfl rfl true _ q5544 q5542 :);
     have q5548 := (Oom.fuse_pos _ _ _ _ _ _ q5547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5534 q5542 :); have q5550 := (Oom.fuse_pos _ _ _ _ _ _ q5549 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q5535 q5542 :); have q5552 := (Oom.fuse_pos _ _ _ _ _ _ q5551 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5536 q5542 :); have q5554 := (Oom.fuse_pos _ _ _ _ _ _ q5553
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5537 q5542 :); have q5556 := (Oom.fuse_pos _ _ _ _ _ _ q5555 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5538 q5542 :);
     have q5558 := (Oom.fuse_pos _ _ _ _ _ _ q5557 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5539 q5542 :); (q5531 q5533 q5543 q5545 q5548 q5550 q5552 q5554 q5556 q5558 :) :); (Oom.pivot _ _ q5541 q5560 :)
   have q5579 := Oom.fuse_left _ _ _ _ _ _ q5523 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5580 := Oom.fuse_cancel _ _ _ _ _ _ q5579 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5581 := Oom.fuse_both _ _ _ _ _ _ q5580 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
   have q5585 := fun (q5562 : Oom.Miss false q2375 → False) (q5563 : (Oom.Miss false q386 → Oom.Miss false q190 → Oom.Miss false q2377 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss true q2378 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q382 q5532)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q2379) → Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU q2380) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q390) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q393) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2381) → False :))
     (q5564 : Oom.Miss false q190) (q5565 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q5566 : Oom.Miss true q2332) (q5567 : Oom.Miss true (Oom.dot
     (Int.ofNat 2) Oom.dotU q5532)) (q5568 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q2333)) (q5569 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q2334)) (q5570 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q389))
     (q5571 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q392)) (q5572 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2335)) => have q5574 := (fun (q5573 : Oom.Miss false q2375) => q5562 q5573 :); have q5584 := (fun
     (q5575 : Oom.Holds false q2375) => have q5576 := (Oom.fuse_pos _ _ _ _ _ _ q2394 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q5575 :); have q5577 := (Oom.fuse_pos _ _ _ _ _ _ q2397 rfl rfl rfl false _ q5564 q5575 :);
     have q5578 := (Oom.fuse_pos _ _ _ _ _ _ q2401 rfl rfl rfl true _ q5566 q5575 :); have q5582 := (Oom.fuse_pos _ _ _ _ _ _ q5581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5567 q5575 :);
     (q5563 q5576 q5564 q5577 q5565 q5578 q5582 (@Oom.fuse_pos _ _ _ _ q2375 _ (@Oom.fuse_both _ _ _ q2379 _ q2333 q2404 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5568 q5575)
     (@Oom.fuse_pos _ _ _ _ q2375 _ (@Oom.fuse_both _ _ _ q2380 _ q2334 q2408 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5569 q5575) (@Oom.fuse_pos _ _ _ _ q2375 _
     (@Oom.fuse_both _ _ _ q390 _ q389 (@Oom.fuse_cancel _ _ _ q389 _ q389 q489 q382 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5570 q5575) (@Oom.fuse_pos _ _ _ _ q2375 _
     (@Oom.fuse_both _ _ _ q393 _ q392 (@Oom.fuse_cancel _ _ _ q392 _ q392 q495 q382 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5571 q5575)
     (@Oom.fuse_pos _ _ _ _ q2375 _ (@Oom.fuse_both _ _ _ q2381 _ q2335 q2412 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5572 q5575) :) :); (Oom.pivot _ _ q5574 q5584 :)
   have q5605 := Oom.fuse_right _ _ _ _ _ _ q3615 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5606 := Oom.fuse_left _ _ _ _ _ _ q5605 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5607 := Oom.fuse_left _ _ _ _ _ _ q5606 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5608 := Oom.fuse_cancel _ _ _ _ _ _ q5607 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5609 := Oom.fuse_both _ _ _ _ _ _ q5608 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
   have q5611 := Oom.fuse_both _ _ _ _ _ _ q2451 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5613 := Oom.fuse_both _ _ _ _ _ _ q2458 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5615 := Oom.fuse_both _ _ _ _ _ _ q2465 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q5617 := Oom.fuse_both _ _ _ _ _ _ q2472 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q5619 := Oom.fuse_both _ _ _ _ _ _ q2479 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q5623 := fun (q5586 : Oom.Miss false q2419 → False) (q5587 : (Oom.Miss false q386 → Oom.Miss false q452 → Oom.Miss false q454 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss true q455 → Oom.Miss true q4350 → Oom.Miss true q5174 → Oom.Miss true q5175 → Oom.Miss true q5176 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q462) → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q464) → False :)) (q5588 : Oom.Miss false q386) (q5589 : Oom.Miss false q190) (q5590 : Oom.Miss false q2377) (q5591 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) :)) (q5592 : Oom.Miss true q2378) (q5593 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q382 q5532))) (q5594 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q2379)) (q5595 : Oom.Miss true
     (Oom.dot (Int.ofNat 7) Oom.dotU q2380)) (q5596 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q390)) (q5597 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q393)) (q5598 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2381)) =>
     have q5600 := (fun (q5599 : Oom.Miss false q2419) => q5586 q5599 :); have q5622 := (fun (q5601 : Oom.Holds false q2419) => have q5602 := (Oom.fuse_pos _ _ _ _ _ _ q2437 rfl rfl rfl false _ q5589 q5601 :);
     have q5603 := (Oom.fuse_pos _ _ _ _ _ _ q2441 rfl rfl rfl false _ q5590 q5601 :); have q5604 := (Oom.fuse_pos _ _ _ _ _ _ q2446 rfl rfl rfl true _ q5592 q5601 :);
     have q5610 := (Oom.fuse_pos _ _ _ _ _ _ q5609 rfl rfl rfl true _ q5593 q5601 :); have q5612 := (Oom.fuse_pos _ _ _ _ _ _ q5611 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5594 q5601 :);
     have q5614 := (Oom.fuse_pos _ _ _ _ _ _ q5613 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5595 q5601 :); have q5616 := (Oom.fuse_pos _ _ _ _ _ _ q5615 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q5596 q5601 :); have q5618 := (Oom.fuse_pos _ _ _ _ _ _ q5617 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5597 q5601 :); have q5620 := (Oom.fuse_pos _ _ _ _ _ _ q5619
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5598 q5601 :); (q5587 q5588 q5602 q5603 q5591 q5604 q5610 q5612 q5614 q5616 q5618 q5620 :) :); (Oom.pivot _ _ q5600 q5622 :)
   have q5637 := Oom.fuse_left _ _ _ _ _ _ q5523 q299 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5638 := Oom.fuse_cancel _ _ _ _ _ _ q5637 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5639 := Oom.fuse_both _ _ _ _ _ _ q5638 Oom.dotU (Int.ofNat 2) (Int.negSucc 19) (Int.negSucc 17) rfl
   have q5641 := Oom.fuse_cancel _ _ _ _ _ _ q243 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5642 := Oom.fuse_both _ _ _ _ _ _ q5641 Oom.dotU (Int.ofNat 15) (Int.negSucc 19) (Int.negSucc 0) rfl
   have q5647 := Oom.fuse_both _ _ _ _ _ _ q2359 Oom.dotU (Int.ofNat 7) (Int.negSucc 19) (Int.negSucc 12) rfl
   have q5649 := Oom.fuse_both _ _ _ _ _ _ q2514 Oom.dotU (Int.ofNat 7) (Int.negSucc 19) (Int.negSucc 12) rfl
   have q5651 := Oom.fuse_both _ _ _ _ _ _ q2517 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q5653 := Oom.fuse_both _ _ _ _ _ _ q2520 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q5657 := fun (q5625 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q5626 : (Oom.Miss false q301 → Oom.Miss false q190 → Oom.Miss false q2289 → Oom.Miss true
     (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss true q2489 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q5500)) → Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU q2331) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q2490) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2491) → False :)) (q5627 : Oom.Miss false q301) (q5628 : Oom.Miss false q190) (q5629 : Oom.Miss false q2289) (q5630 : Oom.Miss true (Oom.dot
     (Int.negSucc 17) Oom.dotU q5500)) (q5631 : Oom.Miss true q3757) (q5632 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5633 : Oom.Miss true q5428) => have q5635 := (fun
     (q5634 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q5625 q5634 :); have q5644 := (Oom.weaken true false (Int.negSucc 2) (Int.negSucc 0) q2288 rfl q5629 :);
     have q5646 := (Oom.weaken true false (Int.negSucc 12) (Int.negSucc 0) q189 rfl q5628 :); have q5656 := (fun (q5636 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) =>
     have q5640 := (Oom.fuse_pos _ _ _ _ _ _ q5639 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5630 q5636 :); have q5643 := (Oom.fuse_pos _ _ _ _ _ _ q5642 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q5636 :); have q5645 := (Oom.fuse_pos _ _ _ _ _ _ q2509 rfl rfl rfl true _ q5644 q5636 :); have q5648 := (Oom.fuse_pos _ _ _ _ _ _ q5647 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5646 q5636 :); have q5650 := (Oom.fuse_pos _ _ _ _ _ _ q5649 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5631 q5636 :);
     have q5652 := (Oom.fuse_pos _ _ _ _ _ _ q5651 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5632 q5636 :); have q5654 := (Oom.fuse_pos _ _ _ _ _ _ q5653 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q5633 q5636 :); (q5626 q5627 q5628 q5629 q5643 q5645 q5640 q5648 q5650 q5652 q5654 :) :); (Oom.pivot _ _ q5635 q5656 :)
   have q5675 := Oom.fuse_right _ _ _ _ _ _ q5523 q299 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5676 := Oom.fuse_left _ _ _ _ _ _ q5675 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5677 := Oom.fuse_cancel _ _ _ _ _ _ q5676 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5678 := Oom.fuse_both _ _ _ _ _ _ q5677 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q5681 := Oom.fuse_both _ _ _ _ _ _ q2551 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5683 := Oom.fuse_both _ _ _ _ _ _ q2556 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q5685 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q5687 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q5689 := Oom.fuse_both _ _ _ _ _ _ q2561 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q5694 := fun (q5658 : Oom.Miss false q383 → False) (q5659 : (Oom.Miss false q386 → Oom.Miss false q190 → Oom.Miss false q2377 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss true q2378 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q382 q5532)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q2379) → Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU q2380) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q390) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q393) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2381) → False :))
     (q5660 : Oom.Miss false q301) (q5661 : Oom.Miss false q190) (q5662 : Oom.Miss false q2289) (q5663 : (Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q5664 : Oom.Miss true q2489)
     (q5665 : (Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q5500)) :)) (q5666 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q2331)) (q5667 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q2490))
     (q5668 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) :)) (q5669 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q2491)) =>
     have q5680 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 15) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ :) rfl q5663 :); have q5692 := (fun (q5671 : Oom.Holds false q383) =>
     have q5672 := (Oom.fuse_pos _ _ _ _ _ _ q415 rfl rfl rfl false _ q5660 q5671 :); have q5673 := (Oom.fuse_pos _ _ _ _ _ _ q2543 rfl rfl rfl false _ q5662 q5671 :);
     have q5674 := (Oom.fuse_pos _ _ _ _ _ _ q2547 rfl rfl rfl true _ q5664 q5671 :); have q5679 := (Oom.fuse_pos _ _ _ _ _ _ q5678 rfl rfl rfl true _ q5665 q5671 :); have q5682 := (Oom.fuse_pos _ _ _ _ _ _ q5681 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5666 q5671 :); have q5684 := (Oom.fuse_pos _ _ _ _ _ _ q5683 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5667 q5671 :);
     have q5686 := (Oom.fuse_pos _ _ _ _ _ _ q5685 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5663 q5671 :); have q5688 := (Oom.fuse_pos _ _ _ _ _ _ q5687 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q5668 q5671 :); have q5690 := (Oom.fuse_pos _ _ _ _ _ _ q5689 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5669 q5671 :);
     (q5659 q5672 q5661 q5673 q5680 q5674 q5679 q5682 q5684 q5686 q5688 q5690 :) :); (Oom.pivot _ _ (fun (q5670 : Oom.Miss false q383) => q5658 q5670) q5692 :)
   let q5701 := Oom.dot (Int.negSucc 0) q278 q3654
   let q5702 := Oom.dot (Int.negSucc 17) Oom.dotU q5701
   have q5714 := Oom.fuse_both _ _ _ _ _ _ q2587 Oom.dotU (Int.negSucc 3) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q5717 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5718 := Oom.fuse_left _ _ _ _ _ _ q5717 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q5719 := Oom.fuse_cancel _ _ _ _ _ _ q5718 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5720 := Oom.fuse_both _ _ _ _ _ _ q5719 Oom.dotU (Int.negSucc 20) (Int.negSucc 2) (Int.negSucc 17) rfl
   have q5725 := Oom.fuse_cancel _ _ _ _ _ _ q3404 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5726 := Oom.fuse_both _ _ _ _ _ _ q5725 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q5728 := Oom.fuse_both _ _ _ _ _ _ q2597 Oom.dotU (Int.negSucc 9) (Int.negSucc 2) (Int.negSucc 12) rfl
   have q5731 := Oom.fuse_both _ _ _ _ _ _ q2601 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 3) rfl
   have q5734 := Oom.fuse_cancel _ _ _ _ _ _ q5523 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q5735 := Oom.fuse_both _ _ _ _ _ _ q5734 Oom.dotU (Int.negSucc 17) (Int.negSucc 2) (Int.negSucc 20) rfl
   have q5738 := Oom.fuse_both _ _ _ _ _ _ q2605 Oom.dotU (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 2) rfl
   have q5742 := fun (q5699 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q3655 → Oom.Miss true q230 → Oom.Miss true q5428 → Oom.Miss true q5429 → Oom.Miss true q5430 → False)
     (q5700 : Oom.Miss false q190 → Oom.Miss false q2578 → Oom.Miss false q2579 → Oom.Miss true q5702 → Oom.Miss true q2252 → Oom.Miss true q2256 → False) (q5703 : Oom.Miss false q126) (q5704 : Oom.Miss true q3710)
     (q5705 : Oom.Miss false q190) (q5706 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q5707 : Oom.Miss true q3651) (q5708 : Oom.Miss true q228) (q5709 : Oom.Miss true (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5710 : Oom.Miss true q3652) (q5711 : Oom.Miss true q3655) (q5712 : Oom.Miss true q230) => have q5715 := (Oom.weaken true false (Int.negSucc 0)
     (Int.negSucc 0) q189 rfl q5705 :); have q5723 := (fun (q5713 : Oom.Miss true q5428) => have q5716 := (Oom.fuse_neg _ _ _ _ _ _ q5714 rfl rfl rfl true _ q5715 q5713 :);
     have q5721 := (Oom.fuse_neg _ _ _ _ _ _ q5720 rfl rfl rfl true _ q5711 q5713 :); (q5699 q5703 q5704 q5705 q5706 q5707 q5708 q5709 q5710 q5711 q5712 q5713 q5716 q5721 :) :); have q5729 := (Oom.weaken true true (Int.negSucc 12)
     (Int.negSucc 9) q193 rfl q5712 :); have q5732 := (Oom.weaken true false (Int.negSucc 3) (Int.negSucc 0) q189 rfl q5705 :); have q5736 := (Oom.weaken true true (Int.negSucc 20) (Int.negSucc 17) q3654 rfl q5711 :);
     have q5739 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q5709 :); have q5741 := (fun (q5724 : Oom.Holds true q5428) =>
     have q5727 := (Oom.fuse_pos _ _ _ _ _ _ q5726 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q5724 :); have q5730 := (Oom.fuse_pos _ _ _ _ _ _ q5728 rfl rfl rfl true _ q5729 q5724 :);
     have q5733 := (Oom.fuse_pos _ _ _ _ _ _ q5731 rfl rfl rfl false _ q5732 q5724 :); have q5737 := (Oom.fuse_pos _ _ _ _ _ _ q5735 rfl rfl rfl true _ q5736 q5724 :);
     have q5740 := (Oom.fuse_pos _ _ _ _ _ _ q5738 rfl rfl rfl true _ q5739 q5724 :); (q5700 q5705 q5727 q5733 q5737 q5730 q5740 :) :); (Oom.pivot _ _ q5723 q5741 :)
   have q5772 := fun (q5743 : Oom.Miss false q126 → Oom.Miss false q2612 → Oom.Miss true q3710 → Oom.Miss true (Oom.dot (Int.negSucc 8) Oom.dotU q189) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → False)
     (q5744 : Oom.Miss false q190 → Oom.Miss true q3655 → Oom.Miss true q2250 → Oom.Miss true q2252 → Oom.Miss true q2254 → Oom.Miss true q2256 → Oom.Miss true q5428 → Oom.Miss true q5429 → Oom.Miss true q5430 → Oom.Miss true q3757 → Oom.Miss true
     (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q5745 : Oom.Miss false q126) (q5746 : Oom.Miss true q3710) (q5747 : Oom.Miss false q190) (q5748 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q5749 : Oom.Miss true q3651) (q5750 : Oom.Miss true q228) (q5751 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5752 : Oom.Miss true q3652)
     (q5753 : Oom.Miss true q3655) (q5754 : Oom.Miss true q230) (q5755 : Oom.Miss true q5428) (q5756 : Oom.Miss true q5429) (q5757 : Oom.Miss true q5430) => have q5759 := (Oom.weaken true false (Int.negSucc 8)
     (Int.negSucc 0) q189 rfl q5747 :); have q5760 := (Oom.weaken true true (Int.negSucc 12) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q5751 :); have q5762 := (fun (q5758 : Oom.Miss false q2612) =>
     q5743 q5745 q5758 q5746 q5759 q5748 q5749 q5750 q5760 q5752 :); have q5764 := (Oom.weaken true false (Int.negSucc 9) (Int.negSucc 0) q189 rfl q5747 :); have q5768 := (Oom.weaken true true (Int.negSucc 12)
     (Int.negSucc 9) q193 rfl q5754 :); have q5769 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q5751 :); have q5771 := (fun (q5763 : Oom.Holds false q2612) =>
     have q5765 := (Oom.fuse_pos _ _ _ _ _ _ q2633 rfl rfl rfl true _ q5764 q5763 :); have q5766 := (Oom.fuse_pos _ _ _ _ _ _ q2626 rfl rfl rfl true _ q5754 q5763 :); have q5767 := (Oom.fuse_pos _ _ _ _ _ _ q2629 rfl rfl rfl true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q5763 :); (q5744 q5747 q5753 q5765 q5766 q5767 (@Oom.fuse_pos _ _ _ q2256 q2612 _ q2636 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5751 q5763) q5755 q5756 q5757 q5768 q5769 :) :); (Oom.pivot _ _ q5762 q5771 :)
   let q5774 := Oom.dot (Int.negSucc 3) Oom.dotU q4511
   have q5786 := Oom.fuse_both _ _ _ _ _ _ q4530 Oom.dotU (Int.negSucc 12) (Int.negSucc 3) (Int.negSucc 8) rfl
   have q5788 := Oom.fuse_both _ _ _ _ _ _ q4535 Oom.dotU (Int.negSucc 12) (Int.negSucc 3) (Int.negSucc 8) rfl
   have q5790 := Oom.fuse_both _ _ _ _ _ _ q4539 Oom.dotU (Int.negSucc 4) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q5794 := Oom.fuse_both _ _ _ _ _ _ q4550 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 4) rfl
   have q5796 := Oom.fuse_both _ _ _ _ _ _ q4555 Oom.dotU (Int.negSucc 17) (Int.negSucc 3) (Int.negSucc 21) rfl
   have q5800 := fun (q5773 : Oom.Miss false q126 → Oom.Miss false q2612 → Oom.Miss true q4506 → Oom.Miss true q4507 → Oom.Miss true q4510 → Oom.Miss true q5774 → False)
     (q5775 : Oom.Miss false q301 → Oom.Miss false q2612 → Oom.Miss true q3897 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q228 → False)
     (q5776 : Oom.Miss false q126) (q5777 : Oom.Miss false q2612) (q5778 : Oom.Miss true q3710) (q5779 : Oom.Miss true (Oom.dot (Int.negSucc 8) Oom.dotU q189)) (q5780 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q5781 : Oom.Miss true q3651) (q5782 : Oom.Miss true q228) (q5783 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q5784 : Oom.Miss true q3652) =>
     have q5792 := (fun (q5785 : Oom.Miss true q5774) => have q5787 := (Oom.fuse_neg _ _ _ _ _ _ q5786 rfl rfl rfl true _ q5778 q5785 :); have q5789 := (Oom.fuse_neg _ _ _ _ _ _ q5788 rfl rfl rfl true _ q5779 q5785 :);
     have q5791 := (Oom.fuse_neg _ _ _ _ _ _ q5790 rfl rfl rfl true _ q5780 q5785 :); (q5773 q5776 q5777 q5787 q5789 q5791 q5785 :) :); have q5797 := (Oom.weaken true true (Int.negSucc 21) (Int.negSucc 3) q186 rfl q5782 :);
     have q5799 := (fun (q5793 : Oom.Holds true q5774) => have q5795 := (Oom.fuse_pos _ _ _ _ _ _ q5794 rfl rfl rfl false _ q5781 q5793 :); have q5798 := (Oom.fuse_pos _ _ _ _ _ _ q5796 rfl rfl rfl true _ q5797 q5793 :);
     (q5775 q5795 q5777 q5798 q5783 q5784 q5782 :) :); (Oom.pivot _ _ q5792 q5799 :)
   have q5818 := Oom.fuse_both _ _ _ _ _ _ q4583 Oom.dotU (Int.ofNat 16) (Int.negSucc 19) (Int.negSucc 3) rfl
   have q5822 := fun (q5801 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q5802 : (Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q126 → Oom.Miss false q2612 → Oom.Miss true q3924 → Oom.Miss true q4563 → Oom.Miss true q4564 → Oom.Miss true q4565 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q4566) → False :))
     (q5803 : Oom.Miss false q126) (q5804 : Oom.Miss false q2612) (q5805 : Oom.Miss true q4506) (q5806 : Oom.Miss true q4507) (q5807 : Oom.Miss true q4510) (q5808 : Oom.Miss true q5774) => have q5810 := (fun (q5809 : (Oom.Miss false
     (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q5801 q5809 :); have q5813 := (Oom.weaken true false (Int.negSucc 2) (Int.negSucc 0) q21 rfl q5803 :); have q5821 := (fun
     (q5811 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => have q5812 := (Oom.fuse_pos _ _ _ _ _ _ q4592 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q5811 :);
     have q5814 := (Oom.fuse_pos _ _ _ _ _ _ q3937 rfl rfl rfl true _ q5813 q5811 :); have q5815 := (Oom.fuse_pos _ _ _ _ _ _ q4596 rfl rfl rfl true _ q5805 q5811 :);
     have q5816 := (Oom.fuse_pos _ _ _ _ _ _ q4598 rfl rfl rfl true _ q5806 q5811 :); have q5817 := (Oom.fuse_pos _ _ _ _ _ _ q4579 rfl rfl rfl true _ q5807 q5811 :); have q5819 := (Oom.fuse_pos _ _ _ _ _ _ q5818 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5808 q5811 :); (q5802 q5812 q5803 q5804 q5814 q5815 q5816 q5817 q5819 :) :); (Oom.pivot _ _ q5810 q5821 :)
   have q5843 := Oom.fuse_both _ _ _ _ _ _ q4634 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q5847 := fun (q5823 : Oom.Miss false q3952 → False) (q5824 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q753 → Oom.Miss false q2612 → Oom.Miss true q755 → Oom.Miss true q3955 → Oom.Miss true q4605 → Oom.Miss true q4606 → Oom.Miss true q4607 → Oom.Miss true q763 → False :)) (q5825 : (Oom.Miss true
     (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q5826 : Oom.Miss false q126) (q5827 : Oom.Miss false q2612) (q5828 : Oom.Miss true q3924) (q5829 : Oom.Miss true q4563)
     (q5830 : Oom.Miss true q4564) (q5831 : Oom.Miss true q4565) (q5832 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU q4566)) => have q5834 := (fun (q5833 : Oom.Miss false q3952) => q5823 q5833 :); have q5841 := (Oom.weaken false true
     (Int.negSucc 0) (Int.ofNat 2) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ :) rfl q5825 :); have q5846 := (fun (q5835 : Oom.Holds false q3952) => have q5836 := (Oom.fuse_pos _ _ _ _ _ _ q3966 rfl rfl rfl false _ q5826 q5835 :);
     have q5837 := (Oom.fuse_pos _ _ _ _ _ _ q3970 rfl rfl rfl true _ q5828 q5835 :); have q5838 := (Oom.fuse_pos _ _ _ _ _ _ q4621 rfl rfl rfl true _ q5829 q5835 :);
     have q5839 := (Oom.fuse_pos _ _ _ _ _ _ q4623 rfl rfl rfl true _ q5830 q5835 :); have q5840 := (Oom.fuse_pos _ _ _ _ _ _ q4629 rfl rfl rfl true _ q5831 q5835 :);
     have q5842 := (Oom.fuse_pos _ _ _ _ _ _ q3975 rfl rfl rfl true _ q5825 q5835 :); have q5844 := (Oom.fuse_pos _ _ _ _ _ _ q5843 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5832 q5835 :);
     (q5824 q5841 q5836 q5827 q5837 q5842 q5838 q5839 q5840 q5844 :) :); (Oom.pivot _ _ q5834 q5846 :)
   have q5869 := fun (q5848 : (Oom.Miss false q811 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q753 → False :))
     (q5849 : Oom.Miss false q2612 → Oom.Miss true q814 → Oom.Miss true q3994 → Oom.Miss true q4650 → Oom.Miss true q4651 → Oom.Miss true q4652 → Oom.Miss true q822 → False) (q5850 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q5851 : Oom.Miss false q753) (q5852 : Oom.Miss false q2612) (q5853 : Oom.Miss true q755) (q5854 : Oom.Miss true q3955) (q5855 : Oom.Miss true q4605)
     (q5856 : Oom.Miss true q4606) (q5857 : Oom.Miss true q4607) (q5858 : Oom.Miss true q763) => have q5860 := (fun (q5859 : Oom.Miss false q811) => q5848 q5859 q5850 q5851 :); have q5868 := (fun (q5861 : Oom.Holds false q811) =>
     have q5862 := (Oom.fuse_pos _ _ _ _ _ _ q839 rfl rfl rfl true _ q5853 q5861 :); have q5863 := (Oom.fuse_pos _ _ _ _ _ _ q4009 rfl rfl rfl true _ q5854 q5861 :);
     have q5864 := (Oom.fuse_pos _ _ _ _ _ _ q4667 rfl rfl rfl true _ q5855 q5861 :); have q5865 := (Oom.fuse_pos _ _ _ _ _ _ q4669 rfl rfl rfl true _ q5856 q5861 :);
     have q5866 := (Oom.fuse_pos _ _ _ _ _ _ q4671 rfl rfl rfl true _ q5857 q5861 :); have q5867 := (Oom.fuse_pos _ _ _ _ _ _ q859 rfl rfl rfl true _ q5858 q5861 :); (q5849 q5852 q5862 q5863 q5864 q5865 q5866 q5867 :) :);
     (Oom.pivot _ _ q5860 q5868 :)
   have q5889 := fun (q5870 : Oom.Miss false q875 → False) (q5871 : Oom.Miss false q2612 → Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4678 → Oom.Miss true q4679 → Oom.Miss true q4680 → Oom.Miss true q886 → False)
     (q5872 : Oom.Miss false q2612) (q5873 : Oom.Miss true q814) (q5874 : Oom.Miss true q3994) (q5875 : Oom.Miss true q4650) (q5876 : Oom.Miss true q4651) (q5877 : Oom.Miss true q4652) (q5878 : Oom.Miss true q822) => have q5887 := (fun
     (q5880 : Oom.Holds false q875) => have q5881 := (Oom.fuse_pos _ _ _ _ _ _ q899 rfl rfl rfl true _ q5873 q5880 :); have q5882 := (Oom.fuse_pos _ _ _ _ _ _ q4028 rfl rfl rfl true _ q5874 q5880 :);
     have q5883 := (Oom.fuse_pos _ _ _ _ _ _ q4692 rfl rfl rfl true _ q5875 q5880 :); have q5884 := (Oom.fuse_pos _ _ _ _ _ _ q4694 rfl rfl rfl true _ q5876 q5880 :);
     have q5885 := (Oom.fuse_pos _ _ _ _ _ _ q4696 rfl rfl rfl true _ q5877 q5880 :); have q5886 := (Oom.fuse_pos _ _ _ _ _ _ q915 rfl rfl rfl true _ q5878 q5880 :); (q5871 q5872 q5881 q5882 q5883 q5884 q5885 q5886 :) :);
     (Oom.pivot _ _ (fun (q5879 : Oom.Miss false q875) => q5870 q5879) q5887 :)
   have q5905 := fun (q5890 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ)) → False)
     (q5891 : Oom.Miss false q2612 → Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4706 → Oom.Miss true q937 → False) (q5892 : Oom.Miss false q2612)
     (q5893 : Oom.Miss true q878) (q5894 : Oom.Miss true q4017) (q5895 : Oom.Miss true q4678) (q5896 : Oom.Miss true q4679) (q5897 : Oom.Miss true q4680) (q5898 : Oom.Miss true q886) => have q5900 := (fun (q5899 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) => q5890 q5899 :); have q5902 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 7) q879 rfl q5895 :); have q5904 := (fun (q5901 : Oom.Holds false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) => q5891 q5892 q5893 q5894 q5902 (@Oom.fuse_pos _ _ _ q4704 _ q4678 (@Oom.fuse_both _ _ _ q930 _ q879 q951 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5895 q5901) (@Oom.fuse_pos _ _ _ q4705 _ q4679 (@Oom.fuse_both _ _ _ q932 _ q881 q955 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q5896 q5901) (@Oom.fuse_pos _ _ _ q4706 _ q4680 (@Oom.fuse_both _ _ _ q934 _ q883 q959 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5897 q5901)
     (@Oom.fuse_pos _ _ _ q937 _ q886 q964 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5898 q5901) :); (Oom.pivot _ _ q5900 q5904 :)
   have q5923 := fun (q5906 : Oom.Miss false q983 → False)
     (q5907 : Oom.Miss false q2612 → Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4723 → Oom.Miss true q988 → False) (q5908 : Oom.Miss false q2612)
     (q5909 : Oom.Miss true q878) (q5910 : Oom.Miss true q4017) (q5911 : Oom.Miss true q4037) (q5912 : Oom.Miss true q4704) (q5913 : Oom.Miss true q4705) (q5914 : Oom.Miss true q4706) (q5915 : Oom.Miss true q937) => have q5921 := (fun
     (q5917 : Oom.Holds false q983) => have q5918 := (Oom.fuse_pos _ _ _ _ _ _ q4734 rfl rfl rfl true _ q5914 q5917 :); have q5919 := (Oom.fuse_pos _ _ _ _ _ _ q1014 rfl rfl rfl true _ q5915 q5917 :);
     (q5907 q5908 q5909 q5910 q5911 q5912 q5913 q5918 q5919 :) :); (Oom.pivot _ _ (fun (q5916 : Oom.Miss false q983) => q5906 q5916) q5921 :)
   have q5941 := fun (q5924 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q5925 : Oom.Miss false q2612 → Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4743 → Oom.Miss true q1032 → Oom.Miss true q4745 → False)
     (q5926 : Oom.Miss false q2612) (q5927 : Oom.Miss true q878) (q5928 : Oom.Miss true q4017) (q5929 : Oom.Miss true q4037) (q5930 : Oom.Miss true q4704) (q5931 : Oom.Miss true q4705) (q5932 : Oom.Miss true q4723)
     (q5933 : Oom.Miss true q988) => have q5935 := (fun (q5934 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q5924 q5934 :); have q5937 := (Oom.weaken true true (Int.ofNat 10)
     (Int.ofNat 14) q985 rfl q5932 :); have q5938 := (Oom.weaken true true (Int.ofNat 10) (Int.ofNat 15) q987 rfl q5933 :); have q5940 := (fun (q5936 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 16) Oom.dotZ))) => q5925 q5926 q5927 q5928 q5929 q5930 q5931 q5937 q5938 (@Oom.fuse_pos _ _ _ q1032 _ q988 q1053 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5933 q5936) (@Oom.fuse_pos _ _ _ q4745 _ q4723
     (@Oom.fuse_both _ _ _ q1033 _ q985 q1057 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5932 q5936) :); (Oom.pivot _ _ q5935 q5940 :)
   have q5959 := fun (q5942 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ)) → False)
     (q5943 : Oom.Miss false q2612 → Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4743 → Oom.Miss true q1032 → Oom.Miss true q4765 → False)
     (q5944 : Oom.Miss false q2612) (q5945 : Oom.Miss true q878) (q5946 : Oom.Miss true q4017) (q5947 : Oom.Miss true q4037) (q5948 : Oom.Miss true q4704) (q5949 : Oom.Miss true q4705) (q5950 : Oom.Miss true q4742)
     (q5951 : Oom.Miss true q4743) (q5952 : Oom.Miss true q1032) (q5953 : Oom.Miss true q4745) => have q5955 := (fun (q5954 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) =>
     q5942 q5954 :); have q5958 := (fun (q5956 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q5943 q5944 q5945 q5946 q5947 q5948 q5949 q5950 q5951 q5952
     (@Oom.fuse_pos _ _ _ q4765 _ q4745 (@Oom.fuse_both _ _ _ q1074 _ q1033 q1090 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 10))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q5953 q5956) :); (Oom.pivot _ _ q5955 q5958 :)
   have q5978 := fun (q5960 : Oom.Miss false q1108 → False)
     (q5961 : Oom.Miss false q2937 → Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4743 → Oom.Miss true q1032 → Oom.Miss true q4765 → False)
     (q5962 : Oom.Miss false q2612) (q5963 : Oom.Miss true q878) (q5964 : Oom.Miss true q4017) (q5965 : Oom.Miss true q4037) (q5966 : Oom.Miss true q4704) (q5967 : Oom.Miss true q4705) (q5968 : Oom.Miss true q4742)
     (q5969 : Oom.Miss true q4743) (q5970 : Oom.Miss true q1032) (q5971 : Oom.Miss true q4765) => have q5973 := (fun (q5972 : Oom.Miss false q1108) => q5960 q5972 :); have q5977 := (fun (q5974 : Oom.Holds false q1108) =>
     have q5975 := (Oom.fuse_pos _ _ _ _ _ _ q2952 rfl rfl rfl false _ q5962 q5974 :); (q5961 q5975 q5963 q5964 q5965 q5966 q5967 q5968 q5969 q5970 q5971 :) :); (Oom.pivot _ _ q5973 q5977 :)
   have q5994 := Oom.fuse_both _ _ _ _ _ _ q2978 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) rfl
   have q5998 := fun (q5979 : Oom.Miss false q2958 → Oom.Miss false q2937 → False)
     (q5980 : Oom.Miss true q878 → Oom.Miss true q4017 → Oom.Miss true q4037 → Oom.Miss true q4704 → Oom.Miss true q4705 → Oom.Miss true q4742 → Oom.Miss true q4743 → Oom.Miss true q4801 → Oom.Miss true q1032 → Oom.Miss true q4765 → False)
     (q5981 : Oom.Miss false q2937) (q5982 : Oom.Miss true q878) (q5983 : Oom.Miss true q4017) (q5984 : Oom.Miss true q4037) (q5985 : Oom.Miss true q4704) (q5986 : Oom.Miss true q4705) (q5987 : Oom.Miss true q4742)
     (q5988 : Oom.Miss true q4743) (q5989 : Oom.Miss true q1032) (q5990 : Oom.Miss true q4765) => have q5992 := (fun (q5991 : Oom.Miss false q2958) => q5979 q5991 q5981 :); have q5997 := (fun (q5993 : Oom.Holds false q2958) =>
     have q5995 := (Oom.fuse_pos _ _ _ _ _ _ q5994 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q5989 q5993 :); (q5980 q5982 q5983 q5984 q5985 q5986 q5987 q5988 q5995 q5989 q5990 :) :); (Oom.pivot _ _ q5992 q5997 :)
   have q6021 := Oom.fuse_both _ _ _ _ _ _ q2680 Oom.dotU (Int.ofNat 16) (Int.negSucc 19) (Int.negSucc 3) rfl
   have q6025 := fun (q6004 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q6005 : (Oom.Miss false q301 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q2612 → Oom.Miss true q345 → Oom.Miss true q4305 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true q5110 → Oom.Miss true q349 → False :)) (q6006 : Oom.Miss false q301) (q6007 : Oom.Miss false q2612) (q6008 : Oom.Miss true q3897) (q6009 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q6010 : Oom.Miss true q3652) (q6011 : Oom.Miss true q228) => have q6013 := (fun (q6012 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) =>
     q6004 q6012 :); have q6016 := (Oom.weaken true false (Int.negSucc 2) (Int.negSucc 0) q300 rfl q6006 :); have q6024 := (fun (q6014 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (2 ^ 20)) Oom.dotZ)) :)) => have q6015 := (Oom.fuse_pos _ _ _ _ _ _ q5122 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6014 :); have q6017 := (Oom.fuse_pos _ _ _ _ _ _ q367 rfl rfl rfl true _ q6016 q6014 :);
     have q6018 := (Oom.fuse_pos _ _ _ _ _ _ q4315 rfl rfl rfl true _ q6008 q6014 :); have q6019 := (Oom.fuse_pos _ _ _ _ _ _ q5127 rfl rfl rfl true _ q6009 q6014 :);
     have q6020 := (Oom.fuse_pos _ _ _ _ _ _ q5129 rfl rfl rfl true _ q6010 q6014 :); have q6022 := (Oom.fuse_pos _ _ _ _ _ _ q6021 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6011 q6014 :);
     (q6005 q6006 q6015 q6007 q6017 q6018 q6019 q6020 q6022 :) :); (Oom.pivot _ _ q6013 q6024 :)
   have q6049 := fun (q6026 : Oom.Miss false q383 → False) (q6027 : (Oom.Miss false q386 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q2612 → Oom.Miss true q388 → Oom.Miss true q4326 → Oom.Miss true q5141 → Oom.Miss true q5142 → Oom.Miss true q5143 → Oom.Miss true q400 → False :)) (q6028 : Oom.Miss false q301)
     (q6029 : (Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q6030 : Oom.Miss false q2612) (q6031 : Oom.Miss true q345) (q6032 : Oom.Miss true q4305) (q6033 : (Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) :)) (q6034 : Oom.Miss true q5110) (q6035 : Oom.Miss true q349) => have q6043 := (Oom.weaken false true (Int.negSucc 0)
     (Int.ofNat 7) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ :) rfl q6029 :); have q6047 := (fun (q6037 : Oom.Holds false q383) => have q6038 := (Oom.fuse_pos _ _ _ _ _ _ q415 rfl rfl rfl false _ q6028 q6037 :);
     have q6039 := (Oom.fuse_pos _ _ _ _ _ _ q419 rfl rfl rfl true _ q6031 q6037 :); have q6040 := (Oom.fuse_pos _ _ _ _ _ _ q4340 rfl rfl rfl true _ q6032 q6037 :);
     have q6041 := (Oom.fuse_pos _ _ _ _ _ _ q5157 rfl rfl rfl true _ q6034 q6037 :); have q6042 := (Oom.fuse_pos _ _ _ _ _ _ q436 rfl rfl rfl true _ q6035 q6037 :);
     have q6044 := (Oom.fuse_pos _ _ _ _ _ _ q5160 rfl rfl rfl true _ q6029 q6037 :); have q6045 := (Oom.fuse_pos _ _ _ _ _ _ q5162 rfl rfl rfl true _ q6033 q6037 :); (q6027 q6038 q6043 q6030 q6039 q6040 q6044 q6045 q6041 q6042 :) :);
     (Oom.pivot _ _ (fun (q6036 : Oom.Miss false q383) => q6026 q6036) q6047 :)
   have q6074 := fun (q6050 : Oom.Miss false q450 → False) (q6051 : (Oom.Miss false q386 → Oom.Miss false q452 → Oom.Miss false q454 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q2612 → Oom.Miss true q455 → Oom.Miss true q4350 → Oom.Miss true q5174 → Oom.Miss true q5175 → Oom.Miss true q5176 → Oom.Miss true q463 → False :)) (q6052 : Oom.Miss false q386)
     (q6053 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q6054 : Oom.Miss false q2612) (q6055 : Oom.Miss true q388) (q6056 : Oom.Miss true q4326) (q6057 : Oom.Miss true q5141)
     (q6058 : Oom.Miss true q5142) (q6059 : Oom.Miss true q5143) (q6060 : Oom.Miss true q400) => have q6072 := (fun (q6062 : Oom.Holds false q450) => have q6063 := (Oom.fuse_pos _ _ _ _ _ _ q477 rfl rfl rfl false _ (Oom.miss_neg false
     (Int.negSucc 0) rfl) q6062 :); have q6064 := (Oom.fuse_pos _ _ _ _ _ _ q481 rfl rfl rfl false _ q6052 q6062 :); have q6065 := (Oom.fuse_pos _ _ _ _ _ _ q486 rfl rfl rfl true _ q6055 q6062 :);
     have q6066 := (Oom.fuse_pos _ _ _ _ _ _ q4366 rfl rfl rfl true _ q6056 q6062 :); have q6067 := (Oom.fuse_pos _ _ _ _ _ _ q5192 rfl rfl rfl true _ q6057 q6062 :);
     have q6068 := (Oom.fuse_pos _ _ _ _ _ _ q5194 rfl rfl rfl true _ q6058 q6062 :); have q6069 := (Oom.fuse_pos _ _ _ _ _ _ q5196 rfl rfl rfl true _ q6059 q6062 :);
     have q6070 := (Oom.fuse_pos _ _ _ _ _ _ q510 rfl rfl rfl true _ q6060 q6062 :); (q6051 q6052 q6063 q6064 q6053 q6054 q6065 q6066 q6067 q6068 q6069 q6070 :) :); (Oom.pivot _ _ (fun (q6061 : Oom.Miss false q450) => q6050 q6061) q6072 :)
   have q6100 := fun (q6075 : Oom.Miss false q534 → Oom.Miss false q386 → Oom.Miss false q452 → False) (q6076 : (Oom.Miss false q537 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q2612 → Oom.Miss true q539 → Oom.Miss true q4377 → Oom.Miss true q5204 → Oom.Miss true q5205 → Oom.Miss true q5206 → Oom.Miss true q547 → False :)) (q6077 : Oom.Miss false q386)
     (q6078 : Oom.Miss false q452) (q6079 : Oom.Miss false q454) (q6080 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q6081 : Oom.Miss false q2612) (q6082 : Oom.Miss true q455)
     (q6083 : Oom.Miss true q4350) (q6084 : Oom.Miss true q5174) (q6085 : Oom.Miss true q5175) (q6086 : Oom.Miss true q5176) (q6087 : Oom.Miss true q463) => have q6089 := (fun (q6088 : Oom.Miss false q534) => q6075 q6088 q6077 q6078 :);
     have q6099 := (fun (q6090 : Oom.Holds false q534) => have q6091 := (Oom.fuse_pos _ _ _ _ _ _ q566 rfl rfl rfl false _ q6079 q6090 :); have q6092 := (Oom.fuse_pos _ _ _ _ _ _ q571 rfl rfl rfl true _ q6082 q6090 :);
     have q6093 := (Oom.fuse_pos _ _ _ _ _ _ q4395 rfl rfl rfl true _ q6083 q6090 :); have q6094 := (Oom.fuse_pos _ _ _ _ _ _ q5224 rfl rfl rfl true _ q6084 q6090 :);
     have q6095 := (Oom.fuse_pos _ _ _ _ _ _ q5226 rfl rfl rfl true _ q6085 q6090 :); have q6096 := (Oom.fuse_pos _ _ _ _ _ _ q5228 rfl rfl rfl true _ q6086 q6090 :);
     have q6097 := (Oom.fuse_pos _ _ _ _ _ _ q591 rfl rfl rfl true _ q6087 q6090 :); (q6076 q6091 q6080 q6081 q6092 q6093 q6094 q6095 q6096 q6097 :) :); (Oom.pivot _ _ q6089 q6099 :)
   have q6125 := fun (q6101 : Oom.Miss false q608 → False) (q6102 : (Oom.Miss false q537 → Oom.Miss false q610 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q612 → Oom.Miss false q2612 → Oom.Miss true q613 → Oom.Miss true q4403 → Oom.Miss true q5235 → Oom.Miss true q5236 → Oom.Miss true q5237 → Oom.Miss true q621 → False :))
     (q6103 : Oom.Miss false q537) (q6104 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q6105 : Oom.Miss false q2612) (q6106 : Oom.Miss true q539) (q6107 : Oom.Miss true q4377)
     (q6108 : Oom.Miss true q5204) (q6109 : Oom.Miss true q5205) (q6110 : Oom.Miss true q5206) (q6111 : Oom.Miss true q547) => have q6123 := (fun (q6113 : Oom.Holds false q608) =>
     have q6114 := (Oom.fuse_pos _ _ _ _ _ _ q635 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q6113 :); have q6115 := (Oom.fuse_pos _ _ _ _ _ _ q639 rfl rfl rfl false _ q6103 q6113 :);
     have q6116 := (Oom.fuse_pos _ _ _ _ _ _ q643 rfl rfl rfl true _ q6106 q6113 :); have q6117 := (Oom.fuse_pos _ _ _ _ _ _ q4418 rfl rfl rfl true _ q6107 q6113 :);
     have q6118 := (Oom.fuse_pos _ _ _ _ _ _ q5253 rfl rfl rfl true _ q6108 q6113 :); have q6119 := (Oom.fuse_pos _ _ _ _ _ _ q5255 rfl rfl rfl true _ q6109 q6113 :);
     have q6120 := (Oom.fuse_pos _ _ _ _ _ _ q5257 rfl rfl rfl true _ q6110 q6113 :); have q6121 := (Oom.fuse_pos _ _ _ _ _ _ q659 rfl rfl rfl true _ q6111 q6113 :);
     (q6102 q6103 q6114 q6104 q6115 q6105 q6116 q6117 q6118 q6119 q6120 q6121 :) :); (Oom.pivot _ _ (fun (q6112 : Oom.Miss false q608) => q6101 q6112) q6123 :)
   have q6151 := fun (q6126 : Oom.Miss false q677 → Oom.Miss false q537 → Oom.Miss false q610 → False) (q6127 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q680 → Oom.Miss false q2612 → Oom.Miss true q681 → Oom.Miss true q4428 → Oom.Miss true q5265 → Oom.Miss true q5266 → Oom.Miss true q5267 → Oom.Miss true q689 → False :))
     (q6128 : Oom.Miss false q537) (q6129 : Oom.Miss false q610) (q6130 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q6131 : Oom.Miss false q612)
     (q6132 : Oom.Miss false q2612) (q6133 : Oom.Miss true q613) (q6134 : Oom.Miss true q4403) (q6135 : Oom.Miss true q5235) (q6136 : Oom.Miss true q5236) (q6137 : Oom.Miss true q5237) (q6138 : Oom.Miss true q621) => have q6140 := (fun
     (q6139 : Oom.Miss false q677) => q6126 q6139 q6128 q6129 :); have q6150 := (fun (q6141 : Oom.Holds false q677) => have q6142 := (Oom.fuse_pos _ _ _ _ _ _ q708 rfl rfl rfl false _ q6131 q6141 :);
     have q6143 := (Oom.fuse_pos _ _ _ _ _ _ q713 rfl rfl rfl true _ q6133 q6141 :); have q6144 := (Oom.fuse_pos _ _ _ _ _ _ q4446 rfl rfl rfl true _ q6134 q6141 :);
     have q6145 := (Oom.fuse_pos _ _ _ _ _ _ q5285 rfl rfl rfl true _ q6135 q6141 :); have q6146 := (Oom.fuse_pos _ _ _ _ _ _ q5287 rfl rfl rfl true _ q6136 q6141 :);
     have q6147 := (Oom.fuse_pos _ _ _ _ _ _ q5289 rfl rfl rfl true _ q6137 q6141 :); have q6148 := (Oom.fuse_pos _ _ _ _ _ _ q733 rfl rfl rfl true _ q6138 q6141 :); (q6127 q6130 q6142 q6132 q6143 q6144 q6145 q6146 q6147 q6148 :) :);
     (Oom.pivot _ _ q6140 q6150 :)
   have q6175 := fun (q6152 : Oom.Miss false q751 → False) (q6153 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q753 → Oom.Miss false q2612 → Oom.Miss true q755 → Oom.Miss true q3955 → Oom.Miss true q4605 → Oom.Miss true q4606 → Oom.Miss true q4607 → Oom.Miss true q763 → False :)) (q6154 : (Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q6155 : Oom.Miss false q680) (q6156 : Oom.Miss false q2612) (q6157 : Oom.Miss true q681) (q6158 : Oom.Miss true q4428)
     (q6159 : Oom.Miss true q5265) (q6160 : Oom.Miss true q5266) (q6161 : Oom.Miss true q5267) (q6162 : Oom.Miss true q689) => have q6173 := (fun (q6164 : Oom.Holds false q751) =>
     have q6165 := (Oom.fuse_pos _ _ _ _ _ _ q778 rfl rfl rfl false _ q6155 q6164 :); have q6166 := (Oom.fuse_pos _ _ _ _ _ _ q782 rfl rfl rfl true _ q6157 q6164 :);
     have q6167 := (Oom.fuse_pos _ _ _ _ _ _ q4467 rfl rfl rfl true _ q6158 q6164 :); have q6168 := (Oom.fuse_pos _ _ _ _ _ _ q5310 rfl rfl rfl true _ q6159 q6164 :);
     have q6169 := (Oom.fuse_pos _ _ _ _ _ _ q5312 rfl rfl rfl true _ q6160 q6164 :); have q6170 := (Oom.fuse_pos _ _ _ _ _ _ q5314 rfl rfl rfl true _ q6161 q6164 :);
     have q6171 := (Oom.fuse_pos _ _ _ _ _ _ q798 rfl rfl rfl true _ q6162 q6164 :); (q6153 q6154 q6165 q6156 q6166 q6167 q6168 q6169 q6170 q6171 :) :); (Oom.pivot _ _ (fun (q6163 : Oom.Miss false q751) => q6152 q6163) q6173 :)
   let q6181 := Oom.dot (Int.negSucc 2) Oom.dotU q303
   let q6183 := Oom.dot (Int.negSucc 0) q299 q5701
   have q6191 := Oom.fuse_both _ _ _ _ _ _ q3048 Oom.dotU (Int.negSucc 12) (Int.negSucc 2) (Int.negSucc 9) rfl
   have q6194 := Oom.fuse_both _ _ _ _ _ _ q3053 Oom.dotU (Int.negSucc 12) (Int.negSucc 2) (Int.negSucc 9) rfl
   have q6196 := Oom.fuse_both _ _ _ _ _ _ q3057 Oom.dotU (Int.negSucc 4) (Int.negSucc 2) (Int.negSucc 1) rfl
   have q6199 := Oom.fuse_both _ _ _ _ _ _ q3062 Oom.dotU (Int.negSucc 2) (Int.negSucc 2) (Int.ofNat 0) rfl
   have q6204 := Oom.fuse_cancel _ _ _ _ _ _ q3404 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6205 := Oom.fuse_both _ _ _ _ _ _ q6204 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q6207 := Oom.fuse_left _ _ _ _ _ _ q5523 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6208 := Oom.fuse_cancel _ _ _ _ _ _ q6207 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6209 := Oom.fuse_both _ _ _ _ _ _ q6208 Oom.dotU (Int.negSucc 17) (Int.negSucc 2) (Int.negSucc 20) rfl
   have q6215 := Oom.fuse_both _ _ _ _ _ _ q3079 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 3) rfl
   have q6218 := Oom.fuse_both _ _ _ _ _ _ q3072 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 3) rfl
   have q6223 := fun (q6180 : Oom.Miss false q190 → Oom.Miss false q2578 → Oom.Miss false q2579 → Oom.Miss true q5702 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q3032) → Oom.Miss true (Oom.dot
     (Int.negSucc 12) Oom.dotU q3033) → Oom.Miss true (Oom.dot (Int.negSucc 4) Oom.dotU q3034) → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU q3035) → Oom.Miss true q6181 → False)
     (q6182 : Oom.Miss false q301 → Oom.Miss false q190 → Oom.Miss false q2289 → Oom.Miss false q2578 → Oom.Miss false q3039 → Oom.Miss true (Oom.dot (Int.negSucc 17) Oom.dotU q6183) → Oom.Miss true (Oom.dot
     (Int.negSucc 12) Oom.dotU q2249) → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q2251) → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU q2255) → False) (q6184 : Oom.Miss false q190) (q6185 : Oom.Miss false q2578)
     (q6186 : Oom.Miss false q2579) (q6187 : Oom.Miss true q5702) (q6188 : Oom.Miss true q2252) (q6189 : Oom.Miss true q2256) => have q6192 := (Oom.weaken true false (Int.negSucc 9) (Int.negSucc 0) q2249 rfl q6186 :);
     have q6197 := (Oom.weaken true false (Int.negSucc 1) (Int.negSucc 0) q2253 rfl q6185 :); have q6202 := (fun (q6190 : Oom.Miss true q6181) => have q6193 := (Oom.fuse_neg _ _ _ _ _ _ q6191 rfl rfl rfl true _ q6192 q6190 :);
     have q6195 := (Oom.fuse_neg _ _ _ _ _ _ q6194 rfl rfl rfl true _ q6188 q6190 :); have q6198 := (Oom.fuse_neg _ _ _ _ _ _ q6196 rfl rfl rfl true _ q6197 q6190 :);
     have q6200 := (Oom.fuse_neg _ _ _ _ _ _ q6199 rfl rfl rfl true _ q6189 q6190 :); (q6180 q6184 q6185 q6186 q6187 q6193 q6195 q6198 q6200 q6190 :) :); have q6210 := (Oom.weaken true true (Int.negSucc 20)
     (Int.negSucc 17) q5701 rfl q6187 :); have q6212 := (Oom.weaken true false (Int.negSucc 12) (Int.negSucc 0) q2249 rfl q6186 :); have q6213 := (Oom.weaken true true (Int.negSucc 12) (Int.negSucc 9) q2251 rfl q6188 :);
     have q6214 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) q2255 rfl q6189 :); have q6216 := (Oom.weaken true false (Int.negSucc 3) (Int.negSucc 0) q189 rfl q6184 :); have q6219 := (Oom.weaken true false (Int.negSucc 3)
     (Int.negSucc 0) q2249 rfl q6186 :); have q6222 := (fun (q6203 : Oom.Holds true q6181) => have q6206 := (Oom.fuse_pos _ _ _ _ _ _ q6205 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6203 :);
     have q6211 := (Oom.fuse_pos _ _ _ _ _ _ q6209 rfl rfl rfl true _ q6210 q6203 :); have q6217 := (Oom.fuse_pos _ _ _ _ _ _ q6215 rfl rfl rfl false _ q6216 q6203 :);
     have q6220 := (Oom.fuse_pos _ _ _ _ _ _ q6218 rfl rfl rfl false _ q6219 q6203 :); (q6182 q6206 q6184 q6217 q6185 q6220 q6211 q6212 q6213 q6214 :) :); (Oom.pivot _ _ q6202 q6222 :)
   let q6226 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q5701
   have q6242 := Oom.fuse_cancel _ _ _ _ _ _ q6207 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6243 := Oom.fuse_both _ _ _ _ _ _ q6242 Oom.dotU (Int.ofNat 2) (Int.negSucc 19) (Int.negSucc 17) rfl
   have q6245 := Oom.fuse_both _ _ _ _ _ _ q3107 Oom.dotU (Int.ofNat 7) (Int.negSucc 19) (Int.negSucc 12) rfl
   have q6247 := Oom.fuse_both _ _ _ _ _ _ q3112 Oom.dotU (Int.ofNat 7) (Int.negSucc 19) (Int.negSucc 12) rfl
   have q6249 := Oom.fuse_both _ _ _ _ _ _ q3116 Oom.dotU (Int.ofNat 15) (Int.negSucc 19) (Int.negSucc 4) rfl
   have q6251 := Oom.fuse_both _ _ _ _ _ _ q3121 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q6253 := Oom.fuse_both _ _ _ _ _ _ q2362 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q6257 := fun (q6224 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :)) (q6225 : (Oom.Miss false q190 → Oom.Miss false q2578 → Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q2579 → Oom.Miss true q3089 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q6226) → Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU q3090) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q3091) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q3092) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q3093) → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q389) → False :)) (q6227 : Oom.Miss false q190) (q6228 : Oom.Miss false q2578) (q6229 : Oom.Miss false q2579) (q6230 : Oom.Miss true q5702) (q6231 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q3032))
     (q6232 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q3033)) (q6233 : Oom.Miss true (Oom.dot (Int.negSucc 4) Oom.dotU q3034)) (q6234 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU q3035)) (q6235 : Oom.Miss true q6181) =>
     have q6237 := (fun (q6236 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q6224 q6236 :); have q6240 := (Oom.weaken true false (Int.negSucc 2)
     (Int.negSucc 0) q2249 rfl q6229 :); have q6256 := (fun (q6238 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) =>
     have q6239 := (Oom.fuse_pos _ _ _ _ _ _ q2356 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q6238 :); have q6241 := (Oom.fuse_pos _ _ _ _ _ _ q3127 rfl rfl rfl true _ q6240 q6238 :);
     have q6244 := (Oom.fuse_pos _ _ _ _ _ _ q6243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6230 q6238 :); have q6246 := (Oom.fuse_pos _ _ _ _ _ _ q6245 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q6231 q6238 :); have q6248 := (Oom.fuse_pos _ _ _ _ _ _ q6247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6232 q6238 :); have q6250 := (Oom.fuse_pos _ _ _ _ _ _ q6249
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6233 q6238 :); have q6252 := (Oom.fuse_pos _ _ _ _ _ _ q6251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6234 q6238 :);
     have q6254 := (Oom.fuse_pos _ _ _ _ _ _ q6253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6235 q6238 :); (q6225 q6227 q6228 q6239 q6229 q6241 q6244 q6246 q6248 q6250 q6252 q6254 :) :);
     (Oom.pivot _ _ q6237 q6256 :)
   have q6278 := Oom.fuse_left _ _ _ _ _ _ q6207 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6279 := Oom.fuse_cancel _ _ _ _ _ _ q6278 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6280 := Oom.fuse_both _ _ _ _ _ _ q6279 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
   have q6284 := fun (q6258 : Oom.Miss false q2375 → False) (q6259 : (Oom.Miss false q386 → Oom.Miss false q190 → Oom.Miss false q2377 → Oom.Miss false q2578 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q3136 → Oom.Miss true q3137 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q382 q6226)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q3138) → Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU q3139) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q3140) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q3141) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q390) → False :))
     (q6260 : Oom.Miss false q190) (q6261 : Oom.Miss false q2578) (q6262 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q6263 : Oom.Miss false q2579)
     (q6264 : Oom.Miss true q3089) (q6265 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q6226)) (q6266 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q3090)) (q6267 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q3091))
     (q6268 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q3092)) (q6269 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q3093)) (q6270 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q389)) => have q6272 := (fun
     (q6271 : Oom.Miss false q2375) => q6258 q6271 :); have q6283 := (fun (q6273 : Oom.Holds false q2375) => have q6274 := (Oom.fuse_pos _ _ _ _ _ _ q2394 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q6273 :);
     have q6275 := (Oom.fuse_pos _ _ _ _ _ _ q2397 rfl rfl rfl false _ q6260 q6273 :); have q6276 := (Oom.fuse_pos _ _ _ _ _ _ q3159 rfl rfl rfl false _ q6263 q6273 :);
     have q6277 := (Oom.fuse_pos _ _ _ _ _ _ q3163 rfl rfl rfl true _ q6264 q6273 :); have q6281 := (Oom.fuse_pos _ _ _ _ _ _ q6280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6265 q6273 :);
     (q6259 q6274 q6260 q6275 q6261 q6262 q6276 q6277 q6281 (@Oom.fuse_pos _ _ _ _ q2375 _ (@Oom.fuse_both _ _ _ q3138 _ q3090 q3166 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q6266 q6273) (@Oom.fuse_pos _ _ _ _ q2375 _ (@Oom.fuse_both _ _ _ q3139 _ q3091 q3170 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6267 q6273)
     (@Oom.fuse_pos _ _ _ _ q2375 _ (@Oom.fuse_both _ _ _ q3140 _ q3092 q3174 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6268 q6273) (@Oom.fuse_pos _ _ _ _ q2375 _
     (@Oom.fuse_both _ _ _ q3141 _ q3093 q3178 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6269 q6273) (@Oom.fuse_pos _ _ _ _ q2375 _ (@Oom.fuse_both _ _ _ q390 _ q389
     (@Oom.fuse_cancel _ _ _ q389 _ q389 q489 q382 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6270 q6273) :) :); (Oom.pivot _ _ q6272 q6283 :)
   let q6287 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) (Oom.dot (Int.negSucc 0) q278 q18)
   have q6308 := Oom.fuse_left _ _ _ _ _ _ q5605 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6309 := Oom.fuse_left _ _ _ _ _ _ q6308 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6310 := Oom.fuse_left _ _ _ _ _ _ q6309 q382 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q6311 := Oom.fuse_cancel _ _ _ _ _ _ q6310 q449 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6312 := Oom.fuse_both _ _ _ _ _ _ q6311 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
   have q6316 := fun (q6285 : Oom.Miss false q2419 → False) (q6286 : (Oom.Miss false q386 → Oom.Miss false q452 → Oom.Miss false q454 → Oom.Miss false q2578 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q3186 → Oom.Miss true q3188 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q449 (Oom.dot (Int.negSucc 0) q382 q6287))) → Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU q3189) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q3190) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q3192) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q3194) → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q460) → False :)) (q6288 : Oom.Miss false q386) (q6289 : Oom.Miss false q190) (q6290 : Oom.Miss false q2377) (q6291 : Oom.Miss false q2578) (q6292 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) (q6293 : Oom.Miss false q3136) (q6294 : Oom.Miss true q3137) (q6295 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q382 q6226))) (q6296 : Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU q3138)) (q6297 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q3139)) (q6298 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q3140)) (q6299 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q3141))
     (q6300 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q390)) => have q6302 := (fun (q6301 : Oom.Miss false q2419) => q6285 q6301 :); have q6315 := (fun (q6303 : Oom.Holds false q2419) =>
     have q6304 := (Oom.fuse_pos _ _ _ _ _ _ q2437 rfl rfl rfl false _ q6289 q6303 :); have q6305 := (Oom.fuse_pos _ _ _ _ _ _ q2441 rfl rfl rfl false _ q6290 q6303 :);
     have q6306 := (Oom.fuse_pos _ _ _ _ _ _ q3216 rfl rfl rfl false _ q6293 q6303 :); have q6307 := (Oom.fuse_pos _ _ _ _ _ _ q3221 rfl rfl rfl true _ q6294 q6303 :);
     have q6313 := (Oom.fuse_pos _ _ _ _ _ _ q6312 rfl rfl rfl true _ q6295 q6303 :); (q6286 q6288 q6304 q6305 q6291 q6292 q6306 q6307 q6313 (@Oom.fuse_pos _ _ _ _ q2419 _ (@Oom.fuse_both _ _ _ q3189 _ q3138 q3226 _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6296 q6303) (@Oom.fuse_pos _ _ _ _ q2419 _ (@Oom.fuse_both _ _ _ q3190 _ q3139 q3233 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6297 q6303) (@Oom.fuse_pos _ _ _ _ q2419 _ (@Oom.fuse_both _ _ _ q3192 _ q3140 q3240 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6298 q6303)
     (@Oom.fuse_pos _ _ _ _ q2419 _ (@Oom.fuse_both _ _ _ q3194 _ q3141 q3247 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6299 q6303) (@Oom.fuse_pos _ _ _ _ q2419 _
     (@Oom.fuse_both _ _ _ q460 _ q390 q2465 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6300 q6303) :) :); (Oom.pivot _ _ q6302 q6315 :)
   have q6338 := Oom.fuse_left _ _ _ _ _ _ q3615 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6339 := Oom.fuse_left _ _ _ _ _ _ q6338 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6340 := Oom.fuse_right _ _ _ _ _ _ q6339 q382 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q6341 := Oom.fuse_right _ _ _ _ _ _ q6340 q449 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6342 := Oom.fuse_cancel _ _ _ _ _ _ q6341 q533 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6343 := Oom.fuse_both _ _ _ _ _ _ q6342 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
   have q6347 := fun (q6317 : Oom.Miss false q534 → Oom.Miss false q386 → Oom.Miss false q452 → False) (q6318 : (Oom.Miss false q537 → Oom.Miss false q2578 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q3255 → Oom.Miss true q3256 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q533 q6287)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q3257) → Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU q3258) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q3259) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q3260) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q544) → False :))
     (q6319 : Oom.Miss false q386) (q6320 : Oom.Miss false q452) (q6321 : Oom.Miss false q454) (q6322 : Oom.Miss false q2578) (q6323 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) :)) (q6324 : Oom.Miss false q3186) (q6325 : Oom.Miss true q3188) (q6326 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q449 (Oom.dot (Int.negSucc 0) q382 q6287)))) (q6327 : Oom.Miss true
     (Oom.dot (Int.ofNat 7) Oom.dotU q3189)) (q6328 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q3190)) (q6329 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q3192)) (q6330 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q3194))
     (q6331 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q460)) => have q6333 := (fun (q6332 : Oom.Miss false q534) => q6317 q6332 q6319 q6320 :); have q6346 := (fun (q6334 : Oom.Holds false q534) =>
     have q6335 := (Oom.fuse_pos _ _ _ _ _ _ q566 rfl rfl rfl false _ q6321 q6334 :); have q6336 := (Oom.fuse_pos _ _ _ _ _ _ q3281 rfl rfl rfl false _ q6324 q6334 :);
     have q6337 := (Oom.fuse_pos _ _ _ _ _ _ q3287 rfl rfl rfl true _ q6325 q6334 :); have q6344 := (Oom.fuse_pos _ _ _ _ _ _ q6343 rfl rfl rfl true _ q6326 q6334 :); (q6318 q6335 q6322 q6323 q6336 q6337 q6344 (@Oom.fuse_pos _ _ _ _ q534 _
     (@Oom.fuse_both _ _ _ q3257 _ q3189 q3291 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6327 q6334) (@Oom.fuse_pos _ _ _ _ q534 _
     (@Oom.fuse_both _ _ _ q3258 _ q3190 q3296 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6328 q6334) (@Oom.fuse_pos _ _ _ _ q534 _
     (@Oom.fuse_both _ _ _ q3259 _ q3192 q3304 _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6329 q6334) (@Oom.fuse_pos _ _ _ _ q534 _ (@Oom.fuse_both _ _ _ q3260 _ q3194 q3312 _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 17))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6330 q6334) (@Oom.fuse_pos _ _ _ _ q534 _ (@Oom.fuse_both _ _ _ q544 _ q460 q585 _ _ _ _ (@Eq.refl ℤ (Int.ofNat 17))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6331 q6334) :) :); (Oom.pivot _ _ q6333 q6346 :)
   have q6367 := Oom.fuse_right _ _ _ _ _ _ q3615 q278 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6368 := Oom.fuse_left _ _ _ _ _ _ q6367 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6369 := Oom.fuse_left _ _ _ _ _ _ q6368 q533 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q6370 := Oom.fuse_cancel _ _ _ _ _ _ q6369 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6371 := Oom.fuse_both _ _ _ _ _ _ q6370 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
   have q6373 := Oom.fuse_both _ _ _ _ _ _ q3351 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q6375 := Oom.fuse_both _ _ _ _ _ _ q3358 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q6377 := Oom.fuse_both _ _ _ _ _ _ q3365 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q6379 := Oom.fuse_both _ _ _ _ _ _ q3372 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q6381 := Oom.fuse_both _ _ _ _ _ _ q3379 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q6385 := fun (q6348 : Oom.Miss false q3319 → False) (q6349 : (Oom.Miss false q537 → Oom.Miss false q610 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q612 → Oom.Miss true q613 → Oom.Miss true q4403 → Oom.Miss true q5235 → Oom.Miss true q5236 → Oom.Miss true q5237 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q620) → Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q622) → False :)) (q6350 : Oom.Miss false q537) (q6351 : Oom.Miss false q2578) (q6352 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :))
     (q6353 : Oom.Miss false q3255) (q6354 : Oom.Miss true q3256) (q6355 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q533 q6287))) (q6356 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q3257))
     (q6357 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q3258)) (q6358 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q3259)) (q6359 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q3260)) (q6360 : Oom.Miss true (Oom.dot
     (Int.ofNat 17) Oom.dotU q544)) => have q6362 := (fun (q6361 : Oom.Miss false q3319) => q6348 q6361 :); have q6384 := (fun (q6363 : Oom.Holds false q3319) =>
     have q6364 := (Oom.fuse_pos _ _ _ _ _ _ q3337 rfl rfl rfl false _ q6351 q6363 :); have q6365 := (Oom.fuse_pos _ _ _ _ _ _ q3341 rfl rfl rfl false _ q6353 q6363 :);
     have q6366 := (Oom.fuse_pos _ _ _ _ _ _ q3346 rfl rfl rfl true _ q6354 q6363 :); have q6372 := (Oom.fuse_pos _ _ _ _ _ _ q6371 rfl rfl rfl true _ q6355 q6363 :); have q6374 := (Oom.fuse_pos _ _ _ _ _ _ q6373 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6356 q6363 :); have q6376 := (Oom.fuse_pos _ _ _ _ _ _ q6375 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6357 q6363 :);
     have q6378 := (Oom.fuse_pos _ _ _ _ _ _ q6377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6358 q6363 :); have q6380 := (Oom.fuse_pos _ _ _ _ _ _ q6379 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q6359 q6363 :); have q6382 := (Oom.fuse_pos _ _ _ _ _ _ q6381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6360 q6363 :);
     (q6349 q6350 q6364 q6352 q6365 q6366 q6372 q6374 q6376 q6378 q6380 q6382 :) :); (Oom.pivot _ _ q6362 q6384 :)
   have q6402 := Oom.fuse_left _ _ _ _ _ _ q6207 q299 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6403 := Oom.fuse_cancel _ _ _ _ _ _ q6402 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6404 := Oom.fuse_both _ _ _ _ _ _ q6403 Oom.dotU (Int.ofNat 2) (Int.negSucc 19) (Int.negSucc 17) rfl
   have q6406 := Oom.fuse_cancel _ _ _ _ _ _ q268 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6407 := Oom.fuse_both _ _ _ _ _ _ q6406 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 0) rfl
   have q6411 := Oom.fuse_both _ _ _ _ _ _ q3126 Oom.dotU (Int.ofNat 7) (Int.negSucc 19) (Int.negSucc 12) rfl
   have q6413 := Oom.fuse_both _ _ _ _ _ _ q3415 Oom.dotU (Int.ofNat 7) (Int.negSucc 19) (Int.negSucc 12) rfl
   have q6416 := Oom.fuse_both _ _ _ _ _ _ q3419 Oom.dotU (Int.ofNat 15) (Int.negSucc 19) (Int.negSucc 4) rfl
   have q6418 := Oom.fuse_both _ _ _ _ _ _ q3422 Oom.dotU (Int.ofNat 17) (Int.negSucc 19) (Int.negSucc 2) rfl
   have q6422 := fun (q6388 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) → False :))
     (q6389 : (Oom.Miss false q301 → Oom.Miss false q190 → Oom.Miss false q2289 → Oom.Miss false q2578 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q3039 → Oom.Miss true q3389 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q6183)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q3088) → Oom.Miss true
     (Oom.dot (Int.ofNat 7) Oom.dotU q3390) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q3187) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q3391) → False :)) (q6390 : Oom.Miss false q301) (q6391 : Oom.Miss false q190)
     (q6392 : Oom.Miss false q2289) (q6393 : Oom.Miss false q2578) (q6394 : Oom.Miss false q3039) (q6395 : Oom.Miss true (Oom.dot (Int.negSucc 17) Oom.dotU q6183)) (q6396 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q2249))
     (q6397 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q2251)) (q6398 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU q2255)) => have q6400 := (fun (q6399 : (Oom.Miss false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => q6388 q6399 :); have q6409 := (Oom.weaken true false (Int.negSucc 2) (Int.negSucc 0) q3038 rfl q6394 :); have q6415 := (Oom.weaken true false (Int.negSucc 4) (Int.negSucc 0) q2253 rfl q6393 :);
     have q6421 := (fun (q6401 : (Oom.Holds false (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 20)) Oom.dotZ)) :)) => have q6405 := (Oom.fuse_pos _ _ _ _ _ _ q6404 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q6395 q6401 :); have q6408 := (Oom.fuse_pos _ _ _ _ _ _ q6407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6401 :);
     have q6410 := (Oom.fuse_pos _ _ _ _ _ _ q3411 rfl rfl rfl true _ q6409 q6401 :); have q6412 := (Oom.fuse_pos _ _ _ _ _ _ q6411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6396 q6401 :);
     have q6414 := (Oom.fuse_pos _ _ _ _ _ _ q6413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6397 q6401 :); have q6417 := (Oom.fuse_pos _ _ _ _ _ _ q6416 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q6415 q6401 :); have q6419 := (Oom.fuse_pos _ _ _ _ _ _ q6418 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6398 q6401 :);
     (q6389 q6390 q6391 q6392 q6393 q6408 q6394 q6410 q6405 q6412 q6414 q6417 q6419 :) :); (Oom.pivot _ _ q6400 q6421 :)
   have q6443 := Oom.fuse_right _ _ _ _ _ _ q6207 q299 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6444 := Oom.fuse_left _ _ _ _ _ _ q6443 (Oom.L (2 ^ 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6445 := Oom.fuse_cancel _ _ _ _ _ _ q6444 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6446 := Oom.fuse_both _ _ _ _ _ _ q6445 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q6449 := Oom.fuse_both _ _ _ _ _ _ q3456 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q6451 := Oom.fuse_both _ _ _ _ _ _ q3461 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q6453 := Oom.fuse_both _ _ _ _ _ _ q3466 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) rfl
   have q6455 := Oom.fuse_both _ _ _ _ _ _ q3471 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q6457 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
   have q6462 := fun (q6423 : Oom.Miss false q383 → False) (q6424 : (Oom.Miss false q386 → Oom.Miss false q190 → Oom.Miss false q2377 → Oom.Miss false q2578 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 20)) Oom.dotZ)) → Oom.Miss false q3136 → Oom.Miss true q3137 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q382 q6226)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q3138) → Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU q3139) → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q3140) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q3141) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q390) → False :))
     (q6425 : Oom.Miss false q301) (q6426 : Oom.Miss false q190) (q6427 : Oom.Miss false q2289) (q6428 : Oom.Miss false q2578) (q6429 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ)) :))
     (q6430 : Oom.Miss false q3039) (q6431 : Oom.Miss true q3389) (q6432 : (Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) q6183)) :)) (q6433 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q3088))
     (q6434 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q3390)) (q6435 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU q3187)) (q6436 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q3391)) => have q6448 := (Oom.weaken false true
     (Int.negSucc 0) (Int.ofNat 17) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 20)) Oom.dotZ :) rfl q6429 :); have q6460 := (fun (q6438 : Oom.Holds false q383) => have q6439 := (Oom.fuse_pos _ _ _ _ _ _ q415 rfl rfl rfl false _ q6425 q6438 :);
     have q6440 := (Oom.fuse_pos _ _ _ _ _ _ q2543 rfl rfl rfl false _ q6427 q6438 :); have q6441 := (Oom.fuse_pos _ _ _ _ _ _ q3448 rfl rfl rfl false _ q6430 q6438 :);
     have q6442 := (Oom.fuse_pos _ _ _ _ _ _ q3452 rfl rfl rfl true _ q6431 q6438 :); have q6447 := (Oom.fuse_pos _ _ _ _ _ _ q6446 rfl rfl rfl true _ q6432 q6438 :); have q6450 := (Oom.fuse_pos _ _ _ _ _ _ q6449 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6433 q6438 :); have q6452 := (Oom.fuse_pos _ _ _ _ _ _ q6451 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6434 q6438 :);
     have q6454 := (Oom.fuse_pos _ _ _ _ _ _ q6453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6435 q6438 :); have q6456 := (Oom.fuse_pos _ _ _ _ _ _ q6455 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q6436 q6438 :); have q6458 := (Oom.fuse_pos _ _ _ _ _ _ q6457 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6429 q6438 :);
     (q6424 q6439 q6426 q6440 q6428 q6448 q6441 q6442 q6447 q6450 q6452 q6454 q6456 q6458 :) :); (Oom.pivot _ _ (fun (q6437 : Oom.Miss false q383) => q6423 q6437) q6460 :)
   have q6492 := fun (q6467 : Oom.Miss false q190 → Oom.Miss true q3655 → Oom.Miss true q192 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3656 → Oom.Miss true q3657 → Oom.Miss true q5428 → Oom.Miss true q5429 → Oom.Miss true q5430 → False)
     (q6468 : Oom.Miss false q190 → Oom.Miss false q2578 → Oom.Miss false q2579 → Oom.Miss true q5702 → Oom.Miss true q2252 → Oom.Miss true q2256 → False) (q6469 : Oom.Miss false q190) (q6470 : Oom.Miss true q3655)
     (q6471 : Oom.Miss true q192) (q6472 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q6473 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q6474 : Oom.Miss true q3656) (q6475 : Oom.Miss true q3657) => have q6477 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q189 rfl q6469 :); have q6481 := (fun (q6476 : Oom.Miss true q5428) =>
     have q6478 := (Oom.fuse_neg _ _ _ _ _ _ q5714 rfl rfl rfl true _ q6477 q6476 :); have q6479 := (Oom.fuse_neg _ _ _ _ _ _ q5720 rfl rfl rfl true _ q6470 q6476 :); (q6467 q6469 q6470 q6471 q6472 q6473 q6474 q6475 q6476 q6478 q6479 :) :);
     have q6484 := (Oom.weaken true true (Int.negSucc 12) (Int.negSucc 3) q193 rfl q6474 :); have q6486 := (Oom.weaken true false (Int.negSucc 3) (Int.negSucc 0) q189 rfl q6469 :); have q6488 := (Oom.weaken true true (Int.negSucc 20)
     (Int.negSucc 17) q3654 rfl q6470 :); have q6491 := (fun (q6482 : Oom.Holds true q5428) => have q6483 := (Oom.fuse_pos _ _ _ _ _ _ q5726 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6482 :);
     have q6485 := (Oom.fuse_pos _ _ _ _ _ _ q5728 rfl rfl rfl true _ q6484 q6482 :); have q6487 := (Oom.fuse_pos _ _ _ _ _ _ q5731 rfl rfl rfl false _ q6486 q6482 :);
     have q6489 := (Oom.fuse_pos _ _ _ _ _ _ q5735 rfl rfl rfl true _ q6488 q6482 :); have q6490 := (Oom.fuse_pos _ _ _ _ _ _ q5738 rfl rfl rfl true _ q6473 q6482 :); (q6468 q6469 q6483 q6487 q6489 q6485 q6490 :) :);
     (Oom.pivot _ _ q6481 q6491 :)
   have q6506 := Oom.fuse_both _ _ _ _ _ _ q3520 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
   have q6518 := fun (q6493 : Oom.Miss false q190 → Oom.Miss true q3655 → Oom.Miss true q192 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3508 → Oom.Miss true (Oom.dot
     (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3656 → Oom.Miss true q3657 → Oom.Miss true q5428 → False)
     (q6494 : Oom.Miss false q190 → Oom.Miss true q3655 → Oom.Miss true q2250 → Oom.Miss true q2252 → Oom.Miss true q2254 → Oom.Miss true q2256 → Oom.Miss true q5428 → Oom.Miss true q5429 → Oom.Miss true q5430 → Oom.Miss true q3757 → Oom.Miss true
     (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q6495 : Oom.Miss false q190) (q6496 : Oom.Miss true q3655) (q6497 : Oom.Miss true q192) (q6498 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q6499 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q6500 : Oom.Miss true q3656) (q6501 : Oom.Miss true q3657)
     (q6502 : Oom.Miss true q5428) (q6503 : Oom.Miss true q5429) (q6504 : Oom.Miss true q5430) => have q6509 := (fun (q6505 : Oom.Miss true q3508) => have q6507 := (Oom.fuse_neg _ _ _ _ _ _ q6506 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q6499 q6505 :); (q6493 q6495 q6496 q6497 q6498 q6505 q6499 q6500 q6501 q6507 :) :); have q6512 := (Oom.weaken true false (Int.negSucc 9) (Int.negSucc 0) q189 rfl q6495 :); have q6515 := (Oom.weaken true true
     (Int.negSucc 12) (Int.negSucc 3) q193 rfl q6500 :); have q6517 := (fun (q6510 : Oom.Holds true q3508) => have q6511 := (Oom.fuse_pos _ _ _ _ _ _ q3529 rfl rfl rfl true _ q6497 q6510 :);
     have q6513 := (Oom.fuse_pos _ _ _ _ _ _ q3534 rfl rfl rfl true _ q6512 q6510 :); have q6514 := (Oom.fuse_pos _ _ _ _ _ _ q3537 rfl rfl rfl true _ Oom.miss_zero q6510 :); (q6494 q6495 q6496 q6511 q6513 (@Oom.fuse_pos _ _ _ q2254 q3508 _
     (@Oom.fuse_both _ _ _ q2253 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q3526 q278 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q6498 q6510) q6514 q6502 q6503 q6504 q6515 q6499 :) :); (Oom.pivot _ _ q6509 q6517 :)
   have q6531 := Oom.fuse_both _ _ _ _ _ _ q3565 Oom.dotU (Int.negSucc 2) (Int.negSucc 2) (Int.ofNat 0) rfl
   have q6533 := Oom.fuse_both _ _ _ _ _ _ q3555 Oom.dotU (Int.negSucc 12) (Int.negSucc 2) (Int.negSucc 9) rfl
   have q6535 := Oom.fuse_both _ _ _ _ _ _ q3560 Oom.dotU (Int.negSucc 12) (Int.negSucc 2) (Int.negSucc 9) rfl
   have q6538 := Oom.fuse_cancel _ _ _ _ _ _ q200 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q6539 := Oom.fuse_both _ _ _ _ _ _ q6538 Oom.dotU (Int.negSucc 4) (Int.negSucc 2) (Int.negSucc 1) rfl
   have q6543 := Oom.fuse_both _ _ _ _ _ _ q3572 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 3) rfl
   have q6545 := Oom.fuse_left _ _ _ _ _ _ q3682 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6546 := Oom.fuse_cancel _ _ _ _ _ _ q6545 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6547 := Oom.fuse_both _ _ _ _ _ _ q6546 Oom.dotU (Int.negSucc 17) (Int.negSucc 2) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
   have q6550 := Oom.fuse_both _ _ _ _ _ _ q3576 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 3) rfl
   have q6554 := fun (q6519 : Oom.Miss false q190 → Oom.Miss true q3655 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q2283) → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q2284) → Oom.Miss true (Oom.dot
     (Int.negSucc 4) Oom.dotU q303) → Oom.Miss true q5497 → Oom.Miss true q5498 → False) (q6520 : Oom.Miss false q301 → Oom.Miss false q190 → Oom.Miss false q2289 → Oom.Miss true (Oom.dot
     (Int.negSucc 17) Oom.dotU q5500) → Oom.Miss true q3757 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q5428 → False) (q6521 : Oom.Miss false q190)
     (q6522 : Oom.Miss true q3655) (q6523 : Oom.Miss true q192) (q6524 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q6525 : Oom.Miss true q3508) (q6526 : Oom.Miss true (Oom.dot
     (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q6527 : Oom.Miss true q3656) (q6528 : Oom.Miss true q3657) (q6529 : Oom.Miss true q5428) => have q6536 := (Oom.weaken true false (Int.negSucc 9)
     (Int.negSucc 0) q189 rfl q6521 :); have q6541 := (fun (q6530 : Oom.Miss true q5497) => have q6532 := (Oom.fuse_neg _ _ _ _ _ _ q6531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6525 q6530 :);
     have q6534 := (Oom.fuse_neg _ _ _ _ _ _ q6533 rfl rfl rfl true _ q6523 q6530 :); have q6537 := (Oom.fuse_neg _ _ _ _ _ _ q6535 rfl rfl rfl true _ q6536 q6530 :);
     have q6540 := (Oom.fuse_neg _ _ _ _ _ _ q6539 rfl rfl rfl true _ q6524 q6530 :); (q6519 q6521 q6522 q6534 q6537 q6540 q6530 q6532 :) :); have q6549 := (Oom.weaken true true (Int.negSucc 12) (Int.negSucc 3) q193 rfl q6527 :);
     have q6551 := (Oom.weaken true true (Int.negSucc 3) (Int.negSucc 2) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q6526 :); have q6553 := (fun (q6542 : Oom.Holds true q5497) =>
     have q6544 := (Oom.fuse_pos _ _ _ _ _ _ q6543 rfl rfl rfl false _ q6527 q6542 :); have q6548 := (Oom.fuse_pos _ _ _ _ _ _ q6547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6528 q6542 :);
     have q6552 := (Oom.fuse_pos _ _ _ _ _ _ q6550 rfl rfl rfl false _ q6551 q6542 :); (q6520 q6552 q6521 q6544 q6548 q6549 q6526 q6529 :) :); (Oom.pivot _ _ q6541 q6553 :)
   have q6577 := fun (q6559 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q6560 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true q107 → Oom.Miss true q3591 → Oom.Miss true q3593 → False)
     (q6561 : Oom.Miss false q126) (q6562 : Oom.Miss true q23) (q6563 : Oom.Miss true q107) => have q6565 := (fun (q6564 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q6559 q6564 :);
     have q6568 := (Oom.weaken true false (Int.negSucc 3) (Int.negSucc 0) q21 rfl q6561 :); have q6573 := (Oom.weaken true true (Int.negSucc 24) (Int.negSucc 20) q18 rfl q6563 :); have q6576 := (fun (q6566 : Oom.Holds false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q6567 := (Oom.fuse_pos _ _ _ _ _ _ q1465 rfl rfl rfl true _ Oom.miss_zero q6566 :);
     have q6569 := (Oom.fuse_pos _ _ _ _ _ _ q3604 rfl rfl rfl true _ q6568 q6566 :); have q6570 := (Oom.fuse_pos _ _ _ _ _ _ q3609 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6566 :);
     have q6571 := (Oom.fuse_pos _ _ _ _ _ _ q3613 rfl rfl rfl true _ q6562 q6566 :); have q6572 := (Oom.fuse_pos _ _ _ _ _ _ q3617 rfl rfl rfl true _ q6563 q6566 :);
     have q6574 := (Oom.fuse_pos _ _ _ _ _ _ q3621 rfl rfl rfl true _ q6573 q6566 :); (q6560 q6561 q6567 q6569 q6570 q6571 q6563 q6572 q6574 :) :); (Oom.pivot _ _ q6565 q6576 :)
   have q6593 := fun (q6578 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q6579 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q107 → Oom.Miss true q3591 → Oom.Miss true q3593 → False)
     (q6580 : Oom.Miss false q126) (q6581 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q6582 : Oom.Miss true q3588) (q6583 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot
     (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q6584 : Oom.Miss true q3589) (q6585 : Oom.Miss true q107) (q6586 : Oom.Miss true q3591) (q6587 : Oom.Miss true q3593) => have q6589 := (fun (q6588 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q6578 q6588 :); have q6592 := (fun (q6590 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q6579 q6580 q6581 (@Oom.fuse_pos _ _ _ _ _ _
     (@Oom.fuse_both _ _ _ _ _ _ q526 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6590) q6582 q6583 q6584 (@Oom.fuse_pos _ _ _ _ _ _ q3643
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6590) q6585 q6586 q6587 :); (Oom.pivot _ _ q6589 q6592 :)
   have q6623 := fun (q6594 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q107 → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true q3652 → Oom.Miss true q3591 → False) (q6595 : Oom.Miss false q190 → Oom.Miss true q3655 → Oom.Miss true q192 → Oom.Miss true (Oom.dot
     (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3656 → Oom.Miss true q3657 → False)
     (q6596 : Oom.Miss false q126) (q6597 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q6598 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))
     (q6599 : Oom.Miss true q3588) (q6600 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q6601 : Oom.Miss true q3589) (q6602 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot
     (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q6603 : Oom.Miss true q107) (q6604 : Oom.Miss true q3591) (q6605 : Oom.Miss true q3593) => have q6607 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q21 rfl q6596 :); have q6610 := (fun
     (q6606 : Oom.Miss true q228) => have q6608 := (Oom.fuse_neg _ _ _ _ _ _ q3673 rfl rfl rfl true _ q6607 q6606 :); (q6594 q6596 q6597 q6598 q6599 q6600 q6601 q6602 q6603 q6608 q6606 (@Oom.fuse_neg _ _ _ q3652 q228 _ q3676
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6598 q6606) q6604 :) :); have q6613 := (Oom.weaken true true (Int.negSucc 1) (Int.negSucc 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q6598 :);
     have q6614 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q6597 :); have q6616 := (Oom.weaken true true (Int.negSucc 4) (Int.ofNat 0) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ) rfl q6597 :); have q6618 := (Oom.weaken true true (Int.negSucc 21) (Int.negSucc 20) q3590 rfl q6604 :); have q6620 := (Oom.weaken true true (Int.negSucc 3) (Int.ofNat 0) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ) rfl q6597 :); have q6622 := (fun (q6611 : Oom.Holds true q228) => have q6612 := (Oom.fuse_pos _ _ _ _ _ _ q3689 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6611 :);
     have q6615 := (Oom.fuse_pos _ _ _ _ _ _ q3695 rfl rfl rfl true _ q6605 q6611 :); have q6617 := (Oom.fuse_pos _ _ _ _ _ _ q3697 rfl rfl rfl false _ q6616 q6611 :);
     have q6619 := (Oom.fuse_pos _ _ _ _ _ _ q3684 rfl rfl rfl true _ q6618 q6611 :); have q6621 := (Oom.fuse_pos _ _ _ _ _ _ q3700 rfl rfl rfl true _ q6620 q6611 :); (q6595 q6617 q6619 q6612 q6613 q6614 q6621 q6615 :) :);
     (Oom.pivot _ _ q6610 q6622 :)
   have q6642 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.negSucc 3) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q6655 := fun (q6624 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true q227 → Oom.Miss true q107 → False) (q6625 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q3655 → Oom.Miss true q230 → False) (q6626 : Oom.Miss false q126) (q6627 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q6628 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q6629 : Oom.Miss true q3588) (q6630 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)))
     (q6631 : Oom.Miss true q3589) (q6632 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q6633 : Oom.Miss true q107) (q6634 : Oom.Miss true q3651) (q6635 : Oom.Miss true q228)
     (q6636 : Oom.Miss true q3652) (q6637 : Oom.Miss true q3591) => have q6639 := (Oom.weaken true true (Int.negSucc 1) (Int.negSucc 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q6628 :); have q6640 := (Oom.weaken true false
     (Int.negSucc 0) (Int.negSucc 0) q21 rfl q6626 :); have q6645 := (fun (q6638 : Oom.Miss true q3707) => have q6641 := (Oom.fuse_neg _ _ _ _ _ _ q3726 rfl rfl rfl true _ q6640 q6638 :);
     have q6643 := (Oom.fuse_neg _ _ _ _ _ _ q6642 rfl rfl rfl true _ q6628 q6638 :); (q6624 q6626 q6627 q6639 q6629 q6630 q6631 q6632 q6641 q6638 q6643 q6633 :) :); have q6649 := (Oom.weaken true true (Int.negSucc 3) (Int.ofNat 0) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q6627 :); have q6651 := (Oom.weaken true true (Int.negSucc 12) (Int.negSucc 2) (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ) rfl q6630 :); have q6654 := (fun (q6646 : Oom.Holds true q3707) =>
     have q6647 := (Oom.fuse_pos _ _ _ _ _ _ q3737 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6646 :); have q6648 := (Oom.fuse_pos _ _ _ _ _ _ q3740 rfl rfl rfl true _ q6637 q6646 :);
     have q6650 := (Oom.fuse_pos _ _ _ _ _ _ q3747 rfl rfl rfl false _ q6649 q6646 :); have q6652 := (Oom.fuse_pos _ _ _ _ _ _ q3744 rfl rfl rfl true _ q6651 q6646 :);
     (q6625 q6626 q6647 q6650 q6628 q6634 q6635 q6627 q6636 q6648 q6652 :) :); (Oom.pivot _ _ q6645 q6654 :)
   have q6681 := fun (q6656 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true q3652 → Oom.Miss true q3754 → Oom.Miss true q3755 → False) (q6657 : Oom.Miss false q126 → Oom.Miss true q192 → Oom.Miss false q190 → Oom.Miss true
     (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q227 → Oom.Miss true q107 → False) (q6658 : Oom.Miss false q126) (q6659 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q6660 : Oom.Miss true (Oom.dot
     (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q6661 : Oom.Miss true q3588) (q6662 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q6663 : Oom.Miss true q3589)
     (q6664 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q6665 : Oom.Miss true q3706) (q6666 : Oom.Miss true q3707) (q6667 : Oom.Miss true q227) (q6668 : Oom.Miss true q107) =>
     have q6672 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q21 rfl q6658 :); have q6675 := (fun (q6669 : Oom.Miss true q3755) => have q6670 := (Oom.fuse_neg _ _ _ _ _ _ q3775 rfl rfl rfl true _ q6663 q6669 :);
     have q6671 := (Oom.fuse_neg _ _ _ _ _ _ q3783 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6669 :); have q6673 := (Oom.fuse_neg _ _ _ _ _ _ q3788 rfl rfl rfl true _ q6672 q6669 :);
     (q6656 q6658 q6659 q6660 q6661 q6662 q6670 (@Oom.fuse_neg _ _ _ q3707 q3755 _ q3779 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6662 q6669) q6671 q6673 q6669 :) :); have q6678 := (Oom.weaken true true
     (Int.negSucc 12) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q6659 :); have q6680 := (fun (q6676 : Oom.Holds true q3755) => have q6677 := (Oom.fuse_pos _ _ _ _ _ _ q3801 rfl rfl rfl false _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q6676 :); (q6657 q6658 (@Oom.fuse_pos _ _ _ q192 q3755 _ q3797 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6664 q6676) q6677 q6660 q6665 q6666 q6678 q6667 q6668 :) :);
     (Oom.pivot _ _ q6675 q6680 :)
   have q6701 := Oom.fuse_both _ _ _ _ _ _ q2273 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 3) rfl
   have q6703 := Oom.fuse_cancel _ _ _ _ _ _ q5447 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6704 := Oom.fuse_both _ _ _ _ _ _ q6703 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q6706 := Oom.fuse_cancel _ _ _ _ _ _ q5451 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6707 := Oom.fuse_both _ _ _ _ _ _ q6706 Oom.dotU (Int.negSucc 17) (Int.negSucc 2) (Int.negSucc 20) rfl
   have q6712 := fun (q6682 : Oom.Miss false q126 → Oom.Miss true q192 → Oom.Miss true q3819 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q5327 → Oom.Miss true q4480 → False)
     (q6683 : Oom.Miss false q190 → Oom.Miss false q2578 → Oom.Miss false q2579 → Oom.Miss true q5702 → Oom.Miss true q2252 → Oom.Miss true q2256 → False) (q6684 : Oom.Miss false q126) (q6685 : Oom.Miss true q192)
     (q6686 : Oom.Miss false q190) (q6687 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q6688 : Oom.Miss true q3706) (q6689 : Oom.Miss true q3707) (q6690 : Oom.Miss true (Oom.dot
     (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q6691 : Oom.Miss true q227) (q6692 : Oom.Miss true q107) => have q6694 := (Oom.weaken true false (Int.negSucc 9) (Int.negSucc 0) q189 rfl q6686 :);
     have q6695 := (Oom.weaken true true (Int.negSucc 4) (Int.negSucc 3) q184 rfl q6691 :); have q6696 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q21 rfl q6684 :); have q6699 := (fun (q6693 : Oom.Miss true q4480) =>
     have q6697 := (Oom.fuse_neg _ _ _ _ _ _ q5479 rfl rfl rfl true _ q6696 q6693 :); (q6682 q6684 q6685 q6694 q6687 q6688 q6689 q6690 q6695 q6697 q6693 :) :); have q6711 := (fun (q6700 : Oom.Holds true q4480) =>
     have q6702 := (Oom.fuse_pos _ _ _ _ _ _ q6701 rfl rfl rfl false _ q6691 q6700 :); have q6705 := (Oom.fuse_pos _ _ _ _ _ _ q6704 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6700 :);
     have q6708 := (Oom.fuse_pos _ _ _ _ _ _ q6707 rfl rfl rfl true _ q6692 q6700 :); have q6709 := (Oom.fuse_pos _ _ _ _ _ _ q5491 rfl rfl rfl true _ q6689 q6700 :); (q6683 q6686 q6702 q6705 q6708 (@Oom.fuse_pos _ _ _ q2252 q4480 _
     (@Oom.fuse_both _ _ _ q2251 q279 _ (@Oom.fuse_cancel _ _ _ q193 q184 _ q248 q278 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q6690 q6700) q6709 :) :);
     (Oom.pivot _ _ q6699 q6711 :)
   let q6719 := Oom.dot (Int.negSucc 21) Oom.dotU q3590
   have q6731 := Oom.fuse_both _ _ _ _ _ _ q3616 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) rfl
   have q6736 := fun (q6717 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q6718 : Oom.Miss true q91 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true q6719 → Oom.Miss true q3593 → False)
     (q6720 : Oom.Miss true q91) (q6721 : Oom.Miss true q23) (q6722 : Oom.Miss true q89) => have q6724 := (fun (q6723 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q6717 q6723 :);
     have q6727 := (Oom.weaken true true (Int.negSucc 3) (Int.ofNat 3) q21 rfl q6720 :); have q6733 := (Oom.weaken true true (Int.negSucc 24) (Int.negSucc 21) q18 rfl q6722 :); have q6735 := (fun (q6725 : Oom.Holds false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q6726 := (Oom.fuse_pos _ _ _ _ _ _ q1465 rfl rfl rfl true _ Oom.miss_zero q6725 :);
     have q6728 := (Oom.fuse_pos _ _ _ _ _ _ q3604 rfl rfl rfl true _ q6727 q6725 :); have q6729 := (Oom.fuse_pos _ _ _ _ _ _ q3609 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6725 :);
     have q6730 := (Oom.fuse_pos _ _ _ _ _ _ q3613 rfl rfl rfl true _ q6721 q6725 :); have q6732 := (Oom.fuse_pos _ _ _ _ _ _ q6731 rfl rfl rfl true _ q6722 q6725 :);
     have q6734 := (Oom.fuse_pos _ _ _ _ _ _ q3621 rfl rfl rfl true _ q6733 q6725 :); (q6718 q6720 q6726 q6728 q6729 q6730 q6732 q6734 :) :); (Oom.pivot _ _ q6724 q6735 :)
   let q6739 := Oom.dot (Int.negSucc 1) (Oom.L 1) q21
   let q6740 := Oom.dot (Int.ofNat 2) Oom.dotU q6739
   let q6741 := Oom.dot (Int.negSucc 0) (Oom.L 1) q21
   let q6742 := Oom.dot (Int.ofNat 3) Oom.dotU q6741
   have q6756 := Oom.fuse_cancel _ _ _ _ _ _ q3602 (Oom.L 1) (Int.negSucc 1) (Int.ofNat 1) rfl
   have q6757 := Oom.fuse_both _ _ _ _ _ _ q6756 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
   have q6760 := Oom.fuse_cancel _ _ _ _ _ _ q3935 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6761 := Oom.fuse_both _ _ _ _ _ _ q6760 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q6765 := fun (q6737 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q6738 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q6740 → Oom.Miss true q6742 → Oom.Miss true q6719 → Oom.Miss true q3593 → False) (q6743 : Oom.Miss true q91) (q6744 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) (q6745 : Oom.Miss true q3588) (q6746 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q6747 : Oom.Miss true q3589) (q6748 : Oom.Miss true q6719)
     (q6749 : Oom.Miss true q3593) => have q6751 := (fun (q6750 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q6737 q6750 :); have q6753 := (Oom.weaken false true (Int.negSucc 0)
     (Int.ofNat 3) q21 rfl q6743 :); have q6758 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 3) q21 rfl q6743 :); have q6764 := (fun (q6752 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) => have q6754 := (Oom.fuse_pos _ _ _ _ _ _ q527 rfl rfl rfl true _ Oom.miss_zero q6752 :); have q6755 := (Oom.fuse_pos _ _ _ _ _ _ q3643 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6752 :);
     have q6759 := (Oom.fuse_pos _ _ _ _ _ _ q6757 rfl rfl rfl true _ q6758 q6752 :); have q6762 := (Oom.fuse_pos _ _ _ _ _ _ q6761 rfl rfl rfl true _ q6743 q6752 :);
     (q6738 q6753 q6744 q6754 q6745 q6746 q6747 q6755 q6759 q6762 q6748 q6749 :) :); (Oom.pivot _ _ q6751 q6764 :)
   let q6767 := Oom.dot (Int.negSucc 0) Oom.dotU q6741
   let q6768 := Oom.dot (Int.negSucc 0) Oom.dotU q4508
   let q6769 := Oom.dot (Int.negSucc 23) Oom.dotU q3590
   have q6786 := Oom.fuse_right _ _ _ _ _ _ q3670 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q6787 := Oom.fuse_cancel _ _ _ _ _ _ q6786 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q6788 := Oom.fuse_both _ _ _ _ _ _ q6787 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.ofNat 3) rfl
   have q6806 := fun (q6766 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q6740 → Oom.Miss true q6767 → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true q3652 → Oom.Miss true q6768 → Oom.Miss true q6769 → False)
     (q6770 : Oom.Miss false q190 → Oom.Miss true q3655 → Oom.Miss true q192 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3656 → Oom.Miss true q3657 → False) (q6771 : Oom.Miss false q126) (q6772 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q6773 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q6774 : Oom.Miss true q3588) (q6775 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)))
     (q6776 : Oom.Miss true q3589) (q6777 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q6778 : Oom.Miss true q6740) (q6779 : Oom.Miss true q6742) (q6780 : Oom.Miss true q6719)
     (q6781 : Oom.Miss true q3593) => have q6783 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 3) q6741 rfl q6779 :); have q6784 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q21 rfl q6771 :);
     have q6790 := (Oom.weaken true true (Int.negSucc 23) (Int.negSucc 21) q3590 rfl q6780 :); have q6791 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q6773 :); have q6794 := (fun
     (q6782 : Oom.Miss true q228) => have q6785 := (Oom.fuse_neg _ _ _ _ _ _ q3673 rfl rfl rfl true _ q6784 q6782 :); have q6789 := (Oom.fuse_neg _ _ _ _ _ _ q6788 rfl rfl rfl true _ q6779 q6782 :);
     have q6792 := (Oom.fuse_neg _ _ _ _ _ _ q3676 rfl rfl rfl true _ q6791 q6782 :); (q6766 q6771 q6772 q6773 q6774 q6775 q6776 q6777 q6778 q6783 q6785 q6782 q6792 q6789 q6790 :) :); have q6798 := (Oom.weaken true true (Int.negSucc 1)
     (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q6773 :); have q6799 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q6772 :); have q6801 := (Oom.weaken true true
     (Int.negSucc 4) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q6772 :); have q6803 := (Oom.weaken true true (Int.negSucc 3) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q6772 :); have q6805 := (fun
     (q6795 : Oom.Holds true q228) => have q6796 := (Oom.fuse_pos _ _ _ _ _ _ q3684 rfl rfl rfl true _ q6780 q6795 :); have q6797 := (Oom.fuse_pos _ _ _ _ _ _ q3689 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6795 :);
     have q6800 := (Oom.fuse_pos _ _ _ _ _ _ q3695 rfl rfl rfl true _ q6781 q6795 :); have q6802 := (Oom.fuse_pos _ _ _ _ _ _ q3697 rfl rfl rfl false _ q6801 q6795 :);
     have q6804 := (Oom.fuse_pos _ _ _ _ _ _ q3700 rfl rfl rfl true _ q6803 q6795 :); (q6770 q6802 q6796 q6797 q6798 q6799 q6804 q6800 :) :); (Oom.pivot _ _ q6794 q6805 :)
   let q6808 := Oom.dot (Int.negSucc 3) Oom.dotU q4508
   let q6810 := Oom.dot (Int.negSucc 20) Oom.dotU q3654
   have q6829 := Oom.fuse_left _ _ _ _ _ _ q3839 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6830 := Oom.fuse_right _ _ _ _ _ _ q6829 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q6831 := Oom.fuse_cancel _ _ _ _ _ _ q6830 (Oom.L w) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q6832 := Oom.fuse_both _ _ _ _ _ _ q6831 Oom.dotU (Int.negSucc 3) (Int.negSucc 2) (Int.ofNat 2) rfl
   have q6834 := Oom.fuse_both _ _ _ _ _ _ q6787 Oom.dotU (Int.negSucc 3) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q6841 := Oom.fuse_both _ _ _ _ _ _ q3683 Oom.dotU (Int.negSucc 20) (Int.negSucc 2) (Int.negSucc 23) rfl
   have q6849 := fun (q6807 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true q3708 → Oom.Miss true q3754 → Oom.Miss true q6808 → False) (q6809 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q230 → Oom.Miss true q6768 → Oom.Miss true q6810 → False) (q6811 : Oom.Miss false q126) (q6812 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) (q6813 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q6814 : Oom.Miss true q3588) (q6815 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ))) (q6816 : Oom.Miss true q3589) (q6817 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q6818 : Oom.Miss true q6740) (q6819 : Oom.Miss true q6767)
     (q6820 : Oom.Miss true q3651) (q6821 : Oom.Miss true q228) (q6822 : Oom.Miss true q3652) (q6823 : Oom.Miss true q6768) (q6824 : Oom.Miss true q6769) => have q6826 := (Oom.weaken true true (Int.negSucc 1) (Int.ofNat 0) (Oom.dot
     (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q6813 :); have q6827 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q21 rfl q6811 :); have q6837 := (fun (q6825 : Oom.Miss true q3707) =>
     have q6828 := (Oom.fuse_neg _ _ _ _ _ _ q3726 rfl rfl rfl true _ q6827 q6825 :); have q6833 := (Oom.fuse_neg _ _ _ _ _ _ q6832 rfl rfl rfl true _ q6818 q6825 :);
     have q6835 := (Oom.fuse_neg _ _ _ _ _ _ q6834 rfl rfl rfl true _ q6819 q6825 :); (q6807 q6811 q6812 q6826 q6814 q6815 q6816 q6817 q6828 q6825 (@Oom.fuse_neg _ _ _ q3708 q3707 _ q3729 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q6813 q6825) q6833 q6835 :) :); have q6840 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q6813 :); have q6843 := (Oom.weaken true true (Int.negSucc 3)
     (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q6812 :); have q6845 := (Oom.weaken true true (Int.negSucc 12) (Int.negSucc 2) (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ) rfl q6815 :); have q6848 := (fun
     (q6838 : Oom.Holds true q3707) => have q6839 := (Oom.fuse_pos _ _ _ _ _ _ q3737 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6838 :); have q6842 := (Oom.fuse_pos _ _ _ _ _ _ q6841 rfl rfl rfl true _ q6824 q6838 :);
     have q6844 := (Oom.fuse_pos _ _ _ _ _ _ q3747 rfl rfl rfl false _ q6843 q6838 :); have q6846 := (Oom.fuse_pos _ _ _ _ _ _ q3744 rfl rfl rfl true _ q6845 q6838 :);
     (q6809 q6811 q6839 q6844 q6840 q6820 q6821 q6812 q6822 q6846 q6823 q6842 :) :); (Oom.pivot _ _ q6837 q6848 :)
   have q6879 := fun (q6850 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true q3652 → Oom.Miss true q3754 → Oom.Miss true q3755 → False) (q6851 : Oom.Miss false q126 → Oom.Miss true q192 → Oom.Miss false q190 → Oom.Miss true
     (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3708 → Oom.Miss true q3754 → Oom.Miss true q6808 → Oom.Miss true q3757 → False) (q6852 : Oom.Miss false q126) (q6853 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) (q6854 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q6855 : Oom.Miss true q3588) (q6856 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ))) (q6857 : Oom.Miss true q3589) (q6858 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q6859 : Oom.Miss true q3706) (q6860 : Oom.Miss true q3707)
     (q6861 : Oom.Miss true q3708) (q6862 : Oom.Miss true q3754) (q6863 : Oom.Miss true q6808) => have q6867 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q21 rfl q6852 :); have q6870 := (fun (q6864 : Oom.Miss true q3755) =>
     have q6865 := (Oom.fuse_neg _ _ _ _ _ _ q3775 rfl rfl rfl true _ q6857 q6864 :); have q6866 := (Oom.fuse_neg _ _ _ _ _ _ q3783 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6864 :);
     have q6868 := (Oom.fuse_neg _ _ _ _ _ _ q3788 rfl rfl rfl true _ q6867 q6864 :); (q6850 q6852 q6853 q6854 q6855 q6856 q6865 (@Oom.fuse_neg _ _ _ q3707 q3755 _ q3779 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q6856 q6864) q6866 q6868 q6864 :) :); have q6873 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q6853 :); have q6875 := (Oom.weaken true true
     (Int.negSucc 28) (Int.negSucc 2) (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ) rfl q6856 :); have q6878 := (fun (q6871 : Oom.Holds true q3755) => have q6872 := (Oom.fuse_pos _ _ _ _ _ _ q3801 rfl rfl rfl false _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q6871 :); have q6874 := (Oom.fuse_pos _ _ _ _ _ _ q3797 rfl rfl rfl true _ q6858 q6871 :); have q6876 := (Oom.fuse_pos _ _ _ _ _ _ q3810 rfl rfl rfl true _ q6875 q6871 :);
     (q6851 q6852 q6874 q6872 q6854 q6859 q6860 q6873 q6861 q6862 q6863 q6876 :) :); (Oom.pivot _ _ q6870 q6878 :)
   let q6882 := Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) q278 q21)
   have q6898 := Oom.fuse_right _ _ _ _ _ _ q3935 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q6899 := Oom.fuse_cancel _ _ _ _ _ _ q6898 q278 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q6900 := Oom.fuse_both _ _ _ _ _ _ q6899 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) rfl
   have q6906 := fun (q6880 : Oom.Miss false q283 → False) (q6881 : Oom.Miss false q126 → Oom.Miss true q192 → Oom.Miss false q190 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q5327 → Oom.Miss true q6882 → Oom.Miss true q5428 → Oom.Miss true q3757 → False) (q6883 : Oom.Miss false q126) (q6884 : Oom.Miss true q192) (q6885 : Oom.Miss false q190)
     (q6886 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q6887 : Oom.Miss true q3706) (q6888 : Oom.Miss true q3707) (q6889 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q6890 : Oom.Miss true q3708) (q6891 : Oom.Miss true q3754) (q6892 : Oom.Miss true q6808) (q6893 : Oom.Miss true q3757) => have q6896 := (Oom.weaken true true (Int.negSucc 4)
     (Int.negSucc 2) q184 rfl q6890 :); have q6904 := (fun (q6895 : Oom.Holds false q283) => have q6897 := (Oom.fuse_pos _ _ _ _ _ _ q5342 rfl rfl rfl true _ q6891 q6895 :); have q6901 := (Oom.fuse_pos _ _ _ _ _ _ q6900 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6892 q6895 :); have q6902 := (Oom.fuse_pos _ _ _ _ _ _ q5445 rfl rfl rfl true _ q6890 q6895 :); (q6881 q6883 q6884 q6885 q6886 q6887 q6888 q6889 q6896 q6897 q6901 q6902 q6893 :) :);
     (Oom.pivot _ _ (fun (q6894 : Oom.Miss false q283) => q6880 q6894) q6904 :)
   have q6934 := fun (q6907 : Oom.Miss false q126 → Oom.Miss true q192 → Oom.Miss true q3819 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q5327 → Oom.Miss true q4480 → False)
     (q6908 : Oom.Miss false q126 → Oom.Miss true q2250 → Oom.Miss true q2252 → Oom.Miss true q2254 → Oom.Miss true q2256 → Oom.Miss true q5327 → Oom.Miss false q190 → Oom.Miss true q6882 → Oom.Miss true q5428 → Oom.Miss true q3757 → Oom.Miss true
     (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q6909 : Oom.Miss false q126) (q6910 : Oom.Miss true q192) (q6911 : Oom.Miss false q190) (q6912 : Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q6913 : Oom.Miss true q3706) (q6914 : Oom.Miss true q3707) (q6915 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q6916 : Oom.Miss true q3652) (q6917 : Oom.Miss true q5327) (q6918 : Oom.Miss true q6882) (q6919 : Oom.Miss true q5428) (q6920 : Oom.Miss true q3757) => have q6922 := (Oom.weaken true false (Int.negSucc 9)
     (Int.negSucc 0) q189 rfl q6911 :); have q6923 := (Oom.weaken true true (Int.negSucc 12) (Int.negSucc 2) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q6915 :); have q6924 := (Oom.weaken true false (Int.negSucc 0)
     (Int.negSucc 0) q21 rfl q6909 :); have q6927 := (fun (q6921 : Oom.Miss true q4480) => have q6925 := (Oom.fuse_neg _ _ _ _ _ _ q5479 rfl rfl rfl true _ q6924 q6921 :);
     (q6907 q6909 q6910 q6922 q6912 q6913 q6914 q6923 q6916 q6925 q6921 :) :); have q6933 := (fun (q6928 : Oom.Holds true q4480) => have q6929 := (Oom.fuse_pos _ _ _ _ _ _ q5487 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q6928 :); have q6930 := (Oom.fuse_pos _ _ _ _ _ _ q5489 rfl rfl rfl true _ q6916 q6928 :); have q6931 := (Oom.fuse_pos _ _ _ _ _ _ q5491 rfl rfl rfl true _ q6914 q6928 :); (q6908 q6909 q6929
     (@Oom.fuse_pos _ _ _ q2252 q4480 _ (@Oom.fuse_both _ _ _ q2251 q279 _ (@Oom.fuse_cancel _ _ _ q193 q184 _ q248 q278 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q6923 q6928) q6930 q6931 q6917 q6911 q6918 q6919 q6920 q6915 :) :); (Oom.pivot _ _ q6927 q6933 :)
   have q6956 := Oom.fuse_cancel _ _ _ _ _ _ q3909 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6957 := Oom.fuse_right _ _ _ _ _ _ q6956 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q6958 := Oom.fuse_cancel _ _ _ _ _ _ q6957 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6959 := Oom.fuse_both _ _ _ _ _ _ q6958 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q6961 := Oom.fuse_cancel _ _ _ _ _ _ q3972 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6962 := Oom.fuse_right _ _ _ _ _ _ q6961 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q6963 := Oom.fuse_cancel _ _ _ _ _ _ q6962 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q6964 := Oom.fuse_both _ _ _ _ _ _ q6963 Oom.dotU (Int.negSucc 17) (Int.negSucc 2) (Int.negSucc 20) rfl
   have q6968 := fun (q6935 : Oom.Miss false q126 → Oom.Miss true q4506 → Oom.Miss true q4507 → Oom.Miss true q4510 → Oom.Miss true q4512 → Oom.Miss true q4515 → False)
     (q6936 : Oom.Miss false q301 → Oom.Miss false q190 → Oom.Miss false q2289 → Oom.Miss true (Oom.dot (Int.negSucc 17) Oom.dotU q5500) → Oom.Miss true q3757 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q5428 → False) (q6937 : Oom.Miss false q126) (q6938 : Oom.Miss true q2250) (q6939 : Oom.Miss true q2252) (q6940 : Oom.Miss true q2254) (q6941 : Oom.Miss true q2256) (q6942 : Oom.Miss true q5327)
     (q6943 : Oom.Miss false q190) (q6944 : Oom.Miss true q6882) (q6945 : Oom.Miss true q5428) (q6946 : Oom.Miss true q3757) (q6947 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) =>
     have q6953 := (fun (q6948 : Oom.Miss true q4515) => have q6949 := (Oom.fuse_neg _ _ _ _ _ _ q5391 rfl rfl rfl true _ q6938 q6948 :); have q6950 := (Oom.fuse_neg _ _ _ _ _ _ q5396 rfl rfl rfl true _ q6939 q6948 :);
     have q6951 := (Oom.fuse_neg _ _ _ _ _ _ q5401 rfl rfl rfl true _ q6940 q6948 :); have q6952 := (Oom.fuse_neg _ _ _ _ _ _ q5406 rfl rfl rfl true _ q6941 q6948 :); (q6935 q6937 q6949 q6950 q6951 q6952 q6948 :) :);
     have q6965 := (Oom.weaken true true (Int.negSucc 20) (Int.negSucc 2) q989 rfl q6945 :); have q6967 := (fun (q6954 : Oom.Holds true q4515) => have q6955 := (Oom.fuse_pos _ _ _ _ _ _ q5413 rfl rfl rfl false _ q6942 q6954 :);
     have q6960 := (Oom.fuse_pos _ _ _ _ _ _ q6959 rfl rfl rfl false _ q6944 q6954 :); have q6966 := (Oom.fuse_pos _ _ _ _ _ _ q6964 rfl rfl rfl true _ q6965 q6954 :); (q6936 q6955 q6943 q6960 q6966 q6946 q6947 q6945 :) :);
     (Oom.pivot _ _ q6953 q6967 :)
   have q6986 := Oom.fuse_left _ _ _ _ _ _ q3670 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q6987 := Oom.fuse_cancel _ _ _ _ _ _ q6986 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q6988 := Oom.fuse_both _ _ _ _ _ _ q6987 Oom.dotU (Int.negSucc 3) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q6991 := Oom.fuse_cancel _ _ _ _ _ _ q3670 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q6992 := Oom.fuse_both _ _ _ _ _ _ q6991 Oom.dotU (Int.negSucc 3) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q7006 := fun (q6972 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q230 → Oom.Miss true q5327 → Oom.Miss true q6882 → Oom.Miss true q5428 → False)
     (q6973 : Oom.Miss false q190 → Oom.Miss false q2578 → Oom.Miss false q2579 → Oom.Miss true q5702 → Oom.Miss true q2252 → Oom.Miss true q2256 → False) (q6974 : Oom.Miss false q126) (q6975 : Oom.Miss true q3710)
     (q6976 : Oom.Miss false q190) (q6977 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q6978 : Oom.Miss true q3651) (q6979 : Oom.Miss true q228) (q6980 : Oom.Miss true (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q6981 : Oom.Miss true q3652) (q6982 : Oom.Miss true q230) (q6983 : Oom.Miss true q6768) (q6984 : Oom.Miss true q6810) => have q6990 := (Oom.weaken true false
     (Int.negSucc 0) (Int.negSucc 0) q21 rfl q6974 :); have q6995 := (fun (q6985 : Oom.Miss true q5428) => have q6989 := (Oom.fuse_neg _ _ _ _ _ _ q6988 rfl rfl rfl true _ q6983 q6985 :); have q6993 := (Oom.fuse_neg _ _ _ _ _ _ q6992
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q6990 q6985 :); (q6972 q6974 q6975 q6976 q6977 q6978 q6979 q6980 q6981 q6982 q6989 q6993 q6985 :) :); have q6999 := (Oom.weaken true true (Int.negSucc 12)
     (Int.negSucc 9) q193 rfl q6982 :); have q7001 := (Oom.weaken true false (Int.negSucc 3) (Int.negSucc 0) q189 rfl q6976 :); have q7003 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ) rfl q6980 :); have q7005 := (fun (q6996 : Oom.Holds true q5428) => have q6997 := (Oom.fuse_pos _ _ _ _ _ _ q5726 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q6996 :);
     have q6998 := (Oom.fuse_pos _ _ _ _ _ _ q5735 rfl rfl rfl true _ q6984 q6996 :); have q7000 := (Oom.fuse_pos _ _ _ _ _ _ q5728 rfl rfl rfl true _ q6999 q6996 :);
     have q7002 := (Oom.fuse_pos _ _ _ _ _ _ q5731 rfl rfl rfl false _ q7001 q6996 :); have q7004 := (Oom.fuse_pos _ _ _ _ _ _ q5738 rfl rfl rfl true _ q7003 q6996 :); (q6973 q6976 q6997 q7002 q6998 q7000 q7004 :) :);
     (Oom.pivot _ _ q6995 q7005 :)
   have q7035 := fun (q7007 : Oom.Miss false q126 → Oom.Miss false q2612 → Oom.Miss true q3710 → Oom.Miss true (Oom.dot (Int.negSucc 8) Oom.dotU q189) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → False)
     (q7008 : Oom.Miss false q126 → Oom.Miss true q2250 → Oom.Miss true q2252 → Oom.Miss true q2254 → Oom.Miss true q2256 → Oom.Miss true q5327 → Oom.Miss false q190 → Oom.Miss true q6882 → Oom.Miss true q5428 → Oom.Miss true q3757 → Oom.Miss true
     (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q7009 : Oom.Miss false q126) (q7010 : Oom.Miss true q3710) (q7011 : Oom.Miss false q190) (q7012 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7013 : Oom.Miss true q3651) (q7014 : Oom.Miss true q228) (q7015 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7016 : Oom.Miss true q3652)
     (q7017 : Oom.Miss true q230) (q7018 : Oom.Miss true q5327) (q7019 : Oom.Miss true q6882) (q7020 : Oom.Miss true q5428) => have q7022 := (Oom.weaken true false (Int.negSucc 8) (Int.negSucc 0) q189 rfl q7011 :);
     have q7023 := (Oom.weaken true true (Int.negSucc 12) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7015 :); have q7025 := (fun (q7021 : Oom.Miss false q2612) =>
     q7007 q7009 q7021 q7010 q7022 q7012 q7013 q7014 q7023 q7016 :); have q7027 := (Oom.weaken true false (Int.negSucc 9) (Int.negSucc 0) q189 rfl q7011 :); have q7031 := (Oom.weaken true true (Int.negSucc 12)
     (Int.negSucc 9) q193 rfl q7017 :); have q7032 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7015 :); have q7034 := (fun (q7026 : Oom.Holds false q2612) =>
     have q7028 := (Oom.fuse_pos _ _ _ _ _ _ q2633 rfl rfl rfl true _ q7027 q7026 :); have q7029 := (Oom.fuse_pos _ _ _ _ _ _ q2626 rfl rfl rfl true _ q7017 q7026 :); have q7030 := (Oom.fuse_pos _ _ _ _ _ _ q2629 rfl rfl rfl true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q7026 :); (q7008 q7009 q7028 q7029 q7030 (@Oom.fuse_pos _ _ _ q2256 q2612 _ q2636 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q7015 q7026) q7018 q7011 q7019 q7020 q7031 q7032 :) :); (Oom.pivot _ _ q7025 q7034 :)
   let q7042 := Oom.dot (Int.negSucc 4) Oom.dotU q3649
   have q7054 := Oom.fuse_both _ _ _ _ _ _ q3616 Oom.dotU (Int.negSucc 23) (Int.ofNat 0) (Int.negSucc 23) rfl
   have q7056 := Oom.fuse_cancel _ _ _ _ _ _ q3935 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q7057 := Oom.fuse_both _ _ _ _ _ _ q7056 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) rfl
   have q7061 := fun (q7040 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q7041 : Oom.Miss true q91 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true q6769 → Oom.Miss true q7042 → False)
     (q7043 : Oom.Miss true q91) (q7044 : Oom.Miss true q23) (q7045 : Oom.Miss true q72) => have q7047 := (fun (q7046 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q7040 q7046 :);
     have q7050 := (Oom.weaken true true (Int.negSucc 3) (Int.ofNat 3) q21 rfl q7043 :); have q7058 := (Oom.weaken true true (Int.negSucc 4) (Int.ofNat 3) q21 rfl q7043 :); have q7060 := (fun (q7048 : Oom.Holds false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q7049 := (Oom.fuse_pos _ _ _ _ _ _ q1465 rfl rfl rfl true _ Oom.miss_zero q7048 :);
     have q7051 := (Oom.fuse_pos _ _ _ _ _ _ q3604 rfl rfl rfl true _ q7050 q7048 :); have q7052 := (Oom.fuse_pos _ _ _ _ _ _ q3609 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7048 :);
     have q7053 := (Oom.fuse_pos _ _ _ _ _ _ q3613 rfl rfl rfl true _ q7044 q7048 :); have q7055 := (Oom.fuse_pos _ _ _ _ _ _ q7054 rfl rfl rfl true _ q7045 q7048 :);
     have q7059 := (Oom.fuse_pos _ _ _ _ _ _ q7057 rfl rfl rfl true _ q7058 q7048 :); (q7041 q7043 q7049 q7051 q7052 q7053 q7055 q7059 :) :); (Oom.pivot _ _ q7047 q7060 :)
   have q7082 := fun (q7062 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q7063 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q6740 → Oom.Miss true q6742 → Oom.Miss true q6769 → Oom.Miss true q7042 → False) (q7064 : Oom.Miss true q91) (q7065 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) (q7066 : Oom.Miss true q3588) (q7067 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q7068 : Oom.Miss true q3589) (q7069 : Oom.Miss true q6769)
     (q7070 : Oom.Miss true q7042) => have q7072 := (fun (q7071 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q7062 q7071 :); have q7074 := (Oom.weaken false true (Int.negSucc 0)
     (Int.ofNat 3) q21 rfl q7064 :); have q7077 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 3) q21 rfl q7064 :); have q7081 := (fun (q7073 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) => have q7075 := (Oom.fuse_pos _ _ _ _ _ _ q527 rfl rfl rfl true _ Oom.miss_zero q7073 :); have q7076 := (Oom.fuse_pos _ _ _ _ _ _ q3643 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7073 :);
     have q7078 := (Oom.fuse_pos _ _ _ _ _ _ q6757 rfl rfl rfl true _ q7077 q7073 :); have q7079 := (Oom.fuse_pos _ _ _ _ _ _ q6761 rfl rfl rfl true _ q7064 q7073 :);
     (q7063 q7074 q7065 q7075 q7066 q7067 q7068 q7076 q7078 q7079 q7069 q7070 :) :); (Oom.pivot _ _ q7072 q7081 :)
   have q7097 := Oom.fuse_both _ _ _ _ _ _ q5403 Oom.dotU (Int.negSucc 4) (Int.negSucc 0) (Int.negSucc 3) rfl
   have q7103 := Oom.fuse_cancel _ _ _ _ _ _ q95 (Oom.L k) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q7104 := Oom.fuse_cancel _ _ _ _ _ _ q7103 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7105 := Oom.fuse_both _ _ _ _ _ _ q7104 Oom.dotU (Int.negSucc 17) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7107 := Oom.fuse_left _ _ _ _ _ _ q3909 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7108 := Oom.fuse_cancel _ _ _ _ _ _ q7107 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7109 := Oom.fuse_both _ _ _ _ _ _ q7108 Oom.dotU (Int.negSucc 9) (Int.negSucc 0) (Int.negSucc 10) rfl
   have q7114 := Oom.fuse_cancel _ _ _ _ _ _ q3982 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7115 := Oom.fuse_both _ _ _ _ _ _ q7114 Oom.dotU (Int.negSucc 3) (Int.negSucc 0) (Int.negSucc 4) rfl
   have q7118 := Oom.fuse_left _ _ _ _ _ _ q3972 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q7119 := Oom.fuse_cancel _ _ _ _ _ _ q7118 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7120 := Oom.fuse_both _ _ _ _ _ _ q7119 Oom.dotU (Int.negSucc 20) (Int.negSucc 0) (Int.negSucc 21) rfl
   have q7122 := Oom.fuse_both _ _ _ _ _ _ q6956 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
   have q7126 := fun (q7083 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q6740 → Oom.Miss true q6742 → Oom.Miss true q6769 → Oom.Miss true q3651 → Oom.Miss true q7042 → Oom.Miss true q6768 → False)
     (q7084 : Oom.Miss false q190 → Oom.Miss true q3655 → Oom.Miss true q192 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3656 → Oom.Miss true q3657 → False) (q7085 : Oom.Miss false q126) (q7086 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q7087 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7088 : Oom.Miss true q3588) (q7089 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)))
     (q7090 : Oom.Miss true q3589) (q7091 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q7092 : Oom.Miss true q6740) (q7093 : Oom.Miss true q6742) (q7094 : Oom.Miss true q6769)
     (q7095 : Oom.Miss true q7042) => have q7098 := (Oom.weaken true true (Int.negSucc 3) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7086 :); have q7101 := (fun (q7096 : Oom.Miss true q6768) =>
     have q7099 := (Oom.fuse_neg _ _ _ _ _ _ q7097 rfl rfl rfl true _ q7098 q7096 :); (q7083 q7085 q7086 q7087 q7088 q7089 q7090 q7091 q7092 q7093 q7094 q7099 q7095 q7096 :) :); have q7110 := (Oom.weaken true true (Int.negSucc 10)
     (Int.ofNat 3) q6741 rfl q7093 :); have q7112 := (Oom.weaken true true (Int.negSucc 1) (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q7087 :); have q7113 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7086 :); have q7117 := (Oom.weaken true true (Int.negSucc 21) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7086 :); have q7123 := (Oom.weaken true false (Int.negSucc 1)
     (Int.negSucc 0) q21 rfl q7085 :); have q7125 := (fun (q7102 : Oom.Holds true q6768) => have q7106 := (Oom.fuse_pos _ _ _ _ _ _ q7105 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7102 :);
     have q7111 := (Oom.fuse_pos _ _ _ _ _ _ q7109 rfl rfl rfl true _ q7110 q7102 :); have q7116 := (Oom.fuse_pos _ _ _ _ _ _ q7115 rfl rfl rfl true _ q7095 q7102 :); have q7121 := (Oom.fuse_pos _ _ _ _ _ _ q7120 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7117 q7102 :); have q7124 := (Oom.fuse_pos _ _ _ _ _ _ q7122 rfl rfl rfl false _ q7123 q7102 :); (q7084 q7124 q7106 q7111 q7112 q7113 q7116 q7121 :) :); (Oom.pivot _ _ q7101 q7125 :)
   have q7152 := Oom.fuse_cancel _ _ _ _ _ _ q5120 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7153 := Oom.fuse_cancel _ _ _ _ _ _ q7152 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7154 := Oom.fuse_both _ _ _ _ _ _ q7153 Oom.dotU (Int.negSucc 8) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q7158 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.negSucc 9) (Int.negSucc 3) (Int.negSucc 6) rfl
   have q7161 := Oom.fuse_both _ _ _ _ _ _ q3683 Oom.dotU (Int.negSucc 20) (Int.negSucc 3) (Int.negSucc 24) rfl
   have q7166 := fun (q7127 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q6740 → Oom.Miss true q6767 → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true q3652 → Oom.Miss true q6768 → Oom.Miss true q6769 → False)
     (q7128 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q7042 → Oom.Miss true
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q230 → Oom.Miss true q6768 → Oom.Miss true q6810 → False) (q7129 : Oom.Miss false q126) (q7130 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7131 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7132 : Oom.Miss true q3588) (q7133 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU
     (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q7134 : Oom.Miss true q3589) (q7135 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q7136 : Oom.Miss true q6740)
     (q7137 : Oom.Miss true q6742) (q7138 : Oom.Miss true q6769) (q7139 : Oom.Miss true q3651) (q7140 : Oom.Miss true q7042) (q7141 : Oom.Miss true q6768) => have q7143 := (Oom.weaken true true (Int.negSucc 0)
     (Int.ofNat 3) q6741 rfl q7137 :); have q7144 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q21 rfl q7129 :); have q7147 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 0) (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ) rfl q7131 :); have q7150 := (fun (q7142 : Oom.Miss true q228) => have q7145 := (Oom.fuse_neg _ _ _ _ _ _ q3673 rfl rfl rfl true _ q7144 q7142 :);
     have q7146 := (Oom.fuse_neg _ _ _ _ _ _ q6788 rfl rfl rfl true _ q7137 q7142 :); have q7148 := (Oom.fuse_neg _ _ _ _ _ _ q3676 rfl rfl rfl true _ q7147 q7142 :);
     (q7127 q7129 q7130 q7131 q7132 q7133 q7134 q7135 q7136 q7143 q7145 q7142 q7148 q7146 q7138 :) :); have q7156 := (Oom.weaken true true (Int.negSucc 4) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7130 :);
     have q7159 := (Oom.weaken true true (Int.negSucc 6) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7130 :); have q7162 := (Oom.weaken true true (Int.negSucc 24) (Int.negSucc 23) q3590 rfl q7138 :); have q7165 := (fun
     (q7151 : Oom.Holds true q228) => have q7155 := (Oom.fuse_pos _ _ _ _ _ _ q7154 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7151 :); have q7157 := (Oom.fuse_pos _ _ _ _ _ _ q3697 rfl rfl rfl false _ q7156 q7151 :);
     have q7160 := (Oom.fuse_pos _ _ _ _ _ _ q7158 rfl rfl rfl true _ q7159 q7151 :); have q7163 := (Oom.fuse_pos _ _ _ _ _ _ q7161 rfl rfl rfl true _ q7162 q7151 :); (q7128 q7129 q7155 q7157 q7147 q7139 q7140 q7130 q7160 q7141 q7163 :) :);
     (Oom.pivot _ _ q7150 q7165 :)
   have q7195 := fun (q7167 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q7042 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q230 → Oom.Miss true q5327 → Oom.Miss true q6882 → Oom.Miss true q5428 → False)
     (q7168 : Oom.Miss false q190 → Oom.Miss false q2578 → Oom.Miss false q2579 → Oom.Miss true q5702 → Oom.Miss true q2252 → Oom.Miss true q2256 → False) (q7169 : Oom.Miss false q126) (q7170 : Oom.Miss true q3710)
     (q7171 : Oom.Miss false q190) (q7172 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7173 : Oom.Miss true q3651) (q7174 : Oom.Miss true q7042) (q7175 : Oom.Miss true (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7176 : Oom.Miss true q230) (q7177 : Oom.Miss true q6768) (q7178 : Oom.Miss true q6810) => have q7181 := (Oom.weaken true false (Int.negSucc 0)
     (Int.negSucc 0) q21 rfl q7169 :); have q7184 := (fun (q7179 : Oom.Miss true q5428) => have q7180 := (Oom.fuse_neg _ _ _ _ _ _ q6988 rfl rfl rfl true _ q7177 q7179 :);
     have q7182 := (Oom.fuse_neg _ _ _ _ _ _ q6992 rfl rfl rfl true _ q7181 q7179 :); (q7167 q7169 q7170 q7171 q7172 q7173 q7174 q7175 q7176 q7180 q7182 q7179 :) :); have q7188 := (Oom.weaken true true (Int.negSucc 12)
     (Int.negSucc 9) q193 rfl q7176 :); have q7190 := (Oom.weaken true false (Int.negSucc 3) (Int.negSucc 0) q189 rfl q7171 :); have q7192 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ) rfl q7175 :); have q7194 := (fun (q7185 : Oom.Holds true q5428) => have q7186 := (Oom.fuse_pos _ _ _ _ _ _ q5726 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7185 :);
     have q7187 := (Oom.fuse_pos _ _ _ _ _ _ q5735 rfl rfl rfl true _ q7178 q7185 :); have q7189 := (Oom.fuse_pos _ _ _ _ _ _ q5728 rfl rfl rfl true _ q7188 q7185 :);
     have q7191 := (Oom.fuse_pos _ _ _ _ _ _ q5731 rfl rfl rfl false _ q7190 q7185 :); have q7193 := (Oom.fuse_pos _ _ _ _ _ _ q5738 rfl rfl rfl true _ q7192 q7185 :); (q7168 q7171 q7186 q7191 q7187 q7189 q7193 :) :);
     (Oom.pivot _ _ q7184 q7194 :)
   have q7221 := fun (q7196 : Oom.Miss false q126 → Oom.Miss false q2612 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q7042 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3757 → False)
     (q7197 : Oom.Miss false q126 → Oom.Miss true q2250 → Oom.Miss true q2252 → Oom.Miss true q2254 → Oom.Miss true q2256 → Oom.Miss true q5327 → Oom.Miss false q190 → Oom.Miss true q6882 → Oom.Miss true q5428 → Oom.Miss true q3757 → Oom.Miss true
     (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q7198 : Oom.Miss false q126) (q7199 : Oom.Miss true q3710) (q7200 : Oom.Miss false q190) (q7201 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7202 : Oom.Miss true q3651) (q7203 : Oom.Miss true q7042) (q7204 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7205 : Oom.Miss true q230)
     (q7206 : Oom.Miss true q5327) (q7207 : Oom.Miss true q6882) (q7208 : Oom.Miss true q5428) => have q7210 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7204 :);
     have q7211 := (Oom.weaken true true (Int.negSucc 12) (Int.negSucc 9) q193 rfl q7205 :); have q7213 := (fun (q7209 : Oom.Miss false q2612) => q7196 q7198 q7209 q7199 q7200 q7201 q7202 q7203 q7210 q7211 :);
     have q7215 := (Oom.weaken true false (Int.negSucc 9) (Int.negSucc 0) q189 rfl q7200 :); have q7220 := (fun (q7214 : Oom.Holds false q2612) => have q7216 := (Oom.fuse_pos _ _ _ _ _ _ q2633 rfl rfl rfl true _ q7215 q7214 :);
     have q7217 := (Oom.fuse_pos _ _ _ _ _ _ q2626 rfl rfl rfl true _ q7205 q7214 :); have q7218 := (Oom.fuse_pos _ _ _ _ _ _ q2629 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7214 :); (q7197 q7198 q7216 q7217 q7218
     (@Oom.fuse_pos _ _ _ q2256 q2612 _ q2636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q7204 q7214) q7206 q7200 q7207 q7208 q7211 q7210 :) :); (Oom.pivot _ _ q7213 q7220 :)
   have q7241 := Oom.fuse_cancel _ _ _ _ _ _ q4548 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7242 := Oom.fuse_cancel _ _ _ _ _ _ q7241 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7243 := Oom.fuse_both _ _ _ _ _ _ q7242 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 4) rfl
   have q7245 := Oom.fuse_cancel _ _ _ _ _ _ q4553 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7246 := Oom.fuse_cancel _ _ _ _ _ _ q7245 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7247 := Oom.fuse_both _ _ _ _ _ _ q7246 Oom.dotU (Int.negSucc 17) (Int.negSucc 3) (Int.negSucc 21) rfl
   have q7252 := fun (q7222 : Oom.Miss false q126 → Oom.Miss false q2612 → Oom.Miss true q4506 → Oom.Miss true q4507 → Oom.Miss true q4510 → Oom.Miss true q5774 → False)
     (q7223 : Oom.Miss false q301 → Oom.Miss false q190 → Oom.Miss false q2289 → Oom.Miss true (Oom.dot (Int.negSucc 17) Oom.dotU q5500) → Oom.Miss true q3757 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q5428 → False) (q7224 : Oom.Miss false q126) (q7225 : Oom.Miss false q2612) (q7226 : Oom.Miss true q3710) (q7227 : Oom.Miss false q190) (q7228 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7229 : Oom.Miss true q3651) (q7230 : Oom.Miss true q7042) (q7231 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q7232 : Oom.Miss true q3757) => have q7235 := (Oom.weaken true false (Int.negSucc 8) (Int.negSucc 0) q189 rfl q7227 :); have q7238 := (fun (q7233 : Oom.Miss true q5774) =>
     have q7234 := (Oom.fuse_neg _ _ _ _ _ _ q5786 rfl rfl rfl true _ q7226 q7233 :); have q7236 := (Oom.fuse_neg _ _ _ _ _ _ q5788 rfl rfl rfl true _ q7235 q7233 :);
     have q7237 := (Oom.fuse_neg _ _ _ _ _ _ q5790 rfl rfl rfl true _ q7228 q7233 :); (q7222 q7224 q7225 q7234 q7236 q7237 q7233 :) :); have q7248 := (Oom.weaken true true (Int.negSucc 21) (Int.negSucc 2) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ) rfl q7231 :); have q7250 := (Oom.weaken true false (Int.negSucc 2) (Int.ofNat 0) q989 rfl q7225 :); have q7251 := (fun (q7239 : Oom.Holds true q5774) =>
     have q7240 := (Oom.fuse_pos _ _ _ _ _ _ q5794 rfl rfl rfl false _ q7229 q7239 :); have q7244 := (Oom.fuse_pos _ _ _ _ _ _ q7243 rfl rfl rfl false _ q7230 q7239 :);
     have q7249 := (Oom.fuse_pos _ _ _ _ _ _ q7247 rfl rfl rfl true _ q7248 q7239 :); (q7223 q7240 q7227 q7244 q7249 q7232 q7231 q7250 :) :); (Oom.pivot _ _ q7238 q7251 :)
   let q7259 := Oom.dot (Int.negSucc 24) Oom.dotU q3590
   have q7273 := Oom.fuse_both _ _ _ _ _ _ q3616 Oom.dotU (Int.negSucc 24) (Int.ofNat 0) (Int.negSucc 24) rfl
   have q7276 := fun (q7257 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q7258 : Oom.Miss true q22 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true q7042 → Oom.Miss true q7259 → False)
     (q7260 : Oom.Miss true q22) (q7261 : Oom.Miss true q23) (q7262 : Oom.Miss true q55) => have q7264 := (fun (q7263 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q7257 q7263 :);
     have q7267 := (Oom.weaken true true (Int.negSucc 3) (Int.ofNat 4) q21 rfl q7260 :); have q7271 := (Oom.weaken true true (Int.negSucc 4) (Int.ofNat 4) q21 rfl q7260 :); have q7275 := (fun (q7265 : Oom.Holds false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q7266 := (Oom.fuse_pos _ _ _ _ _ _ q1465 rfl rfl rfl true _ Oom.miss_zero q7265 :);
     have q7268 := (Oom.fuse_pos _ _ _ _ _ _ q3604 rfl rfl rfl true _ q7267 q7265 :); have q7269 := (Oom.fuse_pos _ _ _ _ _ _ q3609 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7265 :);
     have q7270 := (Oom.fuse_pos _ _ _ _ _ _ q3613 rfl rfl rfl true _ q7261 q7265 :); have q7272 := (Oom.fuse_pos _ _ _ _ _ _ q7057 rfl rfl rfl true _ q7271 q7265 :);
     have q7274 := (Oom.fuse_pos _ _ _ _ _ _ q7273 rfl rfl rfl true _ q7262 q7265 :); (q7258 q7260 q7266 q7268 q7269 q7270 q7272 q7274 :) :); (Oom.pivot _ _ q7264 q7275 :)
   let q7279 := Oom.dot (Int.ofNat 4) Oom.dotU q6739
   have q7293 := Oom.fuse_both _ _ _ _ _ _ q6756 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q7299 := fun (q7277 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q7278 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q7279 → Oom.Miss true q6742 → Oom.Miss true q7042 → Oom.Miss true q7259 → False) (q7280 : Oom.Miss true q22) (q7281 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) (q7282 : Oom.Miss true q3588) (q7283 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q7284 : Oom.Miss true q3589) (q7285 : Oom.Miss true q7042)
     (q7286 : Oom.Miss true q7259) => have q7288 := (fun (q7287 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q7277 q7287 :); have q7290 := (Oom.weaken false true (Int.negSucc 0)
     (Int.ofNat 4) q21 rfl q7280 :); have q7295 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 4) q21 rfl q7280 :); have q7298 := (fun (q7289 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) => have q7291 := (Oom.fuse_pos _ _ _ _ _ _ q527 rfl rfl rfl true _ Oom.miss_zero q7289 :); have q7292 := (Oom.fuse_pos _ _ _ _ _ _ q3643 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7289 :);
     have q7294 := (Oom.fuse_pos _ _ _ _ _ _ q7293 rfl rfl rfl true _ q7280 q7289 :); have q7296 := (Oom.fuse_pos _ _ _ _ _ _ q6761 rfl rfl rfl true _ q7295 q7289 :);
     (q7278 q7290 q7281 q7291 q7282 q7283 q7284 q7292 q7294 q7296 q7285 q7286 :) :); (Oom.pivot _ _ q7288 q7298 :)
   have q7330 := fun (q7300 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q7279 → Oom.Miss true q6742 → Oom.Miss true q3651 → Oom.Miss true q7042 → Oom.Miss true q6768 → Oom.Miss true q7259 → False)
     (q7301 : Oom.Miss false q190 → Oom.Miss true q3655 → Oom.Miss true q192 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3656 → Oom.Miss true q3657 → False) (q7302 : Oom.Miss false q126) (q7303 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q7304 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7305 : Oom.Miss true q3588) (q7306 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)))
     (q7307 : Oom.Miss true q3589) (q7308 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q7309 : Oom.Miss true q7279) (q7310 : Oom.Miss true q6742) (q7311 : Oom.Miss true q7042)
     (q7312 : Oom.Miss true q7259) => have q7314 := (Oom.weaken true true (Int.negSucc 3) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7303 :); have q7317 := (fun (q7313 : Oom.Miss true q6768) =>
     have q7315 := (Oom.fuse_neg _ _ _ _ _ _ q7097 rfl rfl rfl true _ q7314 q7313 :); (q7300 q7302 q7303 q7304 q7305 q7306 q7307 q7308 q7309 q7310 q7315 q7311 q7313 q7312 :) :); have q7320 := (Oom.weaken true true (Int.negSucc 1)
     (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q7304 :); have q7321 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7303 :); have q7323 := (Oom.weaken true false
     (Int.negSucc 1) (Int.negSucc 0) q21 rfl q7302 :); have q7325 := (Oom.weaken true true (Int.negSucc 10) (Int.ofNat 3) q6741 rfl q7310 :); have q7327 := (Oom.weaken true true (Int.negSucc 21) (Int.ofNat 0) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ) rfl q7303 :); have q7329 := (fun (q7318 : Oom.Holds true q6768) => have q7319 := (Oom.fuse_pos _ _ _ _ _ _ q7105 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7318 :);
     have q7322 := (Oom.fuse_pos _ _ _ _ _ _ q7115 rfl rfl rfl true _ q7311 q7318 :); have q7324 := (Oom.fuse_pos _ _ _ _ _ _ q7122 rfl rfl rfl false _ q7323 q7318 :);
     have q7326 := (Oom.fuse_pos _ _ _ _ _ _ q7109 rfl rfl rfl true _ q7325 q7318 :); have q7328 := (Oom.fuse_pos _ _ _ _ _ _ q7120 rfl rfl rfl true _ q7327 q7318 :); (q7301 q7324 q7319 q7326 q7320 q7321 q7322 q7328 :) :);
     (Oom.pivot _ _ q7317 q7329 :)
   have q7352 := Oom.fuse_both _ _ _ _ _ _ q6831 Oom.dotU (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 4) rfl
   have q7367 := fun (q7331 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q6740 → Oom.Miss true q6767 → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true q3652 → Oom.Miss true q6768 → Oom.Miss true q3754 → False)
     (q7332 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q7042 → Oom.Miss true
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q230 → Oom.Miss true q6768 → Oom.Miss true q6810 → False) (q7333 : Oom.Miss false q126) (q7334 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7335 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7336 : Oom.Miss true q3588) (q7337 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU
     (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q7338 : Oom.Miss true q3589) (q7339 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q7340 : Oom.Miss true q7279)
     (q7341 : Oom.Miss true q6742) (q7342 : Oom.Miss true q3651) (q7343 : Oom.Miss true q7042) (q7344 : Oom.Miss true q6768) (q7345 : Oom.Miss true q7259) => have q7347 := (Oom.weaken true true (Int.ofNat 2)
     (Int.ofNat 4) q6739 rfl q7340 :); have q7348 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 3) q6741 rfl q7341 :); have q7349 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q21 rfl q7333 :);
     have q7354 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q7335 :); have q7357 := (fun (q7346 : Oom.Miss true q228) =>
     have q7350 := (Oom.fuse_neg _ _ _ _ _ _ q3673 rfl rfl rfl true _ q7349 q7346 :); have q7351 := (Oom.fuse_neg _ _ _ _ _ _ q6788 rfl rfl rfl true _ q7341 q7346 :); have q7353 := (Oom.fuse_neg _ _ _ _ _ _ q7352 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7340 q7346 :); have q7355 := (Oom.fuse_neg _ _ _ _ _ _ q3676 rfl rfl rfl true _ q7354 q7346 :);
     (q7331 q7333 q7334 q7335 q7336 q7337 q7338 q7339 q7347 q7348 q7350 q7346 q7355 q7351 q7353 :) :); have q7361 := (Oom.weaken true true (Int.negSucc 4) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7334 :);
     have q7363 := (Oom.weaken true true (Int.negSucc 6) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7334 :); have q7366 := (fun (q7358 : Oom.Holds true q228) =>
     have q7359 := (Oom.fuse_pos _ _ _ _ _ _ q7154 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7358 :); have q7360 := (Oom.fuse_pos _ _ _ _ _ _ q7161 rfl rfl rfl true _ q7345 q7358 :);
     have q7362 := (Oom.fuse_pos _ _ _ _ _ _ q3697 rfl rfl rfl false _ q7361 q7358 :); have q7364 := (Oom.fuse_pos _ _ _ _ _ _ q7158 rfl rfl rfl true _ q7363 q7358 :);
     (q7332 q7333 q7359 q7362 q7354 q7342 q7343 q7334 q7364 q7344 q7360 :) :); (Oom.pivot _ _ q7357 q7366 :)
   have q7401 := fun (q7368 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q3707 → Oom.Miss true q3708 → Oom.Miss true q3754 → Oom.Miss true q6808 → False) (q7369 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q230 → Oom.Miss true q6768 → Oom.Miss true q3754 → False) (q7370 : Oom.Miss false q126) (q7371 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) (q7372 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7373 : Oom.Miss true q3588) (q7374 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ))) (q7375 : Oom.Miss true q3589) (q7376 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q7377 : Oom.Miss true q6740) (q7378 : Oom.Miss true q6767)
     (q7379 : Oom.Miss true q3651) (q7380 : Oom.Miss true q228) (q7381 : Oom.Miss true q3652) (q7382 : Oom.Miss true q6768) (q7383 : Oom.Miss true q3754) => have q7385 := (Oom.weaken true true (Int.negSucc 1) (Int.ofNat 0) (Oom.dot
     (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q7372 :); have q7386 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q21 rfl q7370 :); have q7391 := (fun (q7384 : Oom.Miss true q3707) =>
     have q7387 := (Oom.fuse_neg _ _ _ _ _ _ q3726 rfl rfl rfl true _ q7386 q7384 :); have q7388 := (Oom.fuse_neg _ _ _ _ _ _ q6832 rfl rfl rfl true _ q7377 q7384 :);
     have q7389 := (Oom.fuse_neg _ _ _ _ _ _ q6834 rfl rfl rfl true _ q7378 q7384 :); (q7368 q7370 q7371 q7385 q7373 q7374 q7375 q7376 q7387 q7384 (@Oom.fuse_neg _ _ _ q3708 q3707 _ q3729 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q7372 q7384) q7388 q7389 :) :); have q7394 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q7372 :); have q7395 := (Oom.weaken true true (Int.negSucc 3)
     (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7371 :); have q7397 := (Oom.weaken true true (Int.negSucc 12) (Int.negSucc 2) (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ) rfl q7374 :); have q7400 := (fun
     (q7392 : Oom.Holds true q3707) => have q7393 := (Oom.fuse_pos _ _ _ _ _ _ q3737 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7392 :); have q7396 := (Oom.fuse_pos _ _ _ _ _ _ q3747 rfl rfl rfl false _ q7395 q7392 :);
     have q7398 := (Oom.fuse_pos _ _ _ _ _ _ q3744 rfl rfl rfl true _ q7397 q7392 :); (q7369 q7370 q7393 q7396 q7394 q7379 q7380 q7371 q7381 q7398 q7382 q7383 :) :); (Oom.pivot _ _ q7391 q7400 :)
   have q7423 := fun (q7402 : Oom.Miss false q283 → False) (q7403 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q230 → Oom.Miss true q6768 → Oom.Miss true q5327 → Oom.Miss true q6882 → False) (q7404 : Oom.Miss false q126) (q7405 : Oom.Miss true q3710) (q7406 : Oom.Miss false q190)
     (q7407 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7408 : Oom.Miss true q3651) (q7409 : Oom.Miss true q228) (q7410 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7411 : Oom.Miss true q3652) (q7412 : Oom.Miss true q230) (q7413 : Oom.Miss true q6768) (q7414 : Oom.Miss true q3754) => have q7418 := (Oom.weaken true true (Int.negSucc 3)
     (Int.negSucc 0) q4508 rfl q7413 :); have q7421 := (fun (q7416 : Oom.Holds false q283) => have q7417 := (Oom.fuse_pos _ _ _ _ _ _ q5342 rfl rfl rfl true _ q7414 q7416 :);
     have q7419 := (Oom.fuse_pos _ _ _ _ _ _ q6900 rfl rfl rfl true _ q7418 q7416 :); (q7403 q7404 q7405 q7406 q7407 q7408 q7409 q7410 q7411 q7412 q7413 q7417 q7419 :) :);
     (Oom.pivot _ _ (fun (q7415 : Oom.Miss false q283) => q7402 q7415) q7421 :)
   have q7448 := Oom.fuse_both _ _ _ _ _ _ q2601 Oom.dotU (Int.negSucc 9) (Int.negSucc 2) (Int.negSucc 12) rfl
   have q7455 := fun (q7424 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3652 → Oom.Miss true q230 → Oom.Miss true q5327 → Oom.Miss true q6882 → Oom.Miss true q5428 → False)
     (q7425 : Oom.Miss false q126 → Oom.Miss true q2250 → Oom.Miss true q2252 → Oom.Miss false q2578 → Oom.Miss true q2256 → Oom.Miss true q5327 → Oom.Miss false q190 → Oom.Miss true q6882 → False) (q7426 : Oom.Miss false q126)
     (q7427 : Oom.Miss true q3710) (q7428 : Oom.Miss false q190) (q7429 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7430 : Oom.Miss true q3651) (q7431 : Oom.Miss true q228)
     (q7432 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7433 : Oom.Miss true q3652) (q7434 : Oom.Miss true q230) (q7435 : Oom.Miss true q6768) (q7436 : Oom.Miss true q5327)
     (q7437 : Oom.Miss true q6882) => have q7440 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q21 rfl q7426 :); have q7443 := (fun (q7438 : Oom.Miss true q5428) =>
     have q7439 := (Oom.fuse_neg _ _ _ _ _ _ q6988 rfl rfl rfl true _ q7435 q7438 :); have q7441 := (Oom.fuse_neg _ _ _ _ _ _ q6992 rfl rfl rfl true _ q7440 q7438 :);
     (q7424 q7426 q7427 q7428 q7429 q7430 q7431 q7432 q7433 q7434 q7439 q7441 q7438 :) :); have q7445 := (Oom.weaken true true (Int.negSucc 12) (Int.negSucc 9) q193 rfl q7434 :); have q7449 := (Oom.weaken true false (Int.negSucc 12)
     (Int.negSucc 0) q189 rfl q7428 :); have q7451 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7432 :); have q7454 := (fun (q7444 : Oom.Holds true q5428) =>
     have q7446 := (Oom.fuse_pos _ _ _ _ _ _ q5728 rfl rfl rfl true _ q7445 q7444 :); have q7447 := (Oom.fuse_pos _ _ _ _ _ _ q5726 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7444 :);
     have q7450 := (Oom.fuse_pos _ _ _ _ _ _ q7448 rfl rfl rfl true _ q7449 q7444 :); have q7452 := (Oom.fuse_pos _ _ _ _ _ _ q5738 rfl rfl rfl true _ q7451 q7444 :); (q7425 q7426 q7450 q7446 q7447 q7452 q7436 q7428 q7437 :) :);
     (Oom.pivot _ _ q7443 q7454 :)
   have q7476 := Oom.fuse_cancel _ _ _ _ _ _ q6956 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7477 := Oom.fuse_cancel _ _ _ _ _ _ q7476 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7478 := Oom.fuse_both _ _ _ _ _ _ q7477 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 3) rfl
   have q7481 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L k) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q7482 := Oom.fuse_cancel _ _ _ _ _ _ q7481 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7483 := Oom.fuse_cancel _ _ _ _ _ _ q7482 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7484 := Oom.fuse_cancel _ _ _ _ _ _ q7483 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7485 := Oom.fuse_both _ _ _ _ _ _ q7484 Oom.dotU (Int.negSucc 17) (Int.negSucc 2) (Int.negSucc 0) rfl
   have q7492 := fun (q7456 : Oom.Miss false q126 → Oom.Miss true q4506 → Oom.Miss true q4507 → Oom.Miss true q4510 → Oom.Miss true q4512 → Oom.Miss true q4515 → False)
     (q7457 : Oom.Miss false q301 → Oom.Miss false q190 → Oom.Miss false q2289 → Oom.Miss false q2578 → Oom.Miss false q3039 → Oom.Miss true (Oom.dot (Int.negSucc 17) Oom.dotU q6183) → Oom.Miss true (Oom.dot
     (Int.negSucc 12) Oom.dotU q2249) → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q2251) → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU q2255) → False) (q7458 : Oom.Miss false q126) (q7459 : Oom.Miss true q2250)
     (q7460 : Oom.Miss true q2252) (q7461 : Oom.Miss false q2578) (q7462 : Oom.Miss true q2256) (q7463 : Oom.Miss true q5327) (q7464 : Oom.Miss false q190) (q7465 : Oom.Miss true q6882) => have q7469 := (Oom.weaken true false
     (Int.negSucc 1) (Int.negSucc 0) q2253 rfl q7461 :); have q7472 := (fun (q7466 : Oom.Miss true q4515) => have q7467 := (Oom.fuse_neg _ _ _ _ _ _ q5391 rfl rfl rfl true _ q7459 q7466 :);
     have q7468 := (Oom.fuse_neg _ _ _ _ _ _ q5396 rfl rfl rfl true _ q7460 q7466 :); have q7470 := (Oom.fuse_neg _ _ _ _ _ _ q5401 rfl rfl rfl true _ q7469 q7466 :);
     have q7471 := (Oom.fuse_neg _ _ _ _ _ _ q5406 rfl rfl rfl true _ q7462 q7466 :); (q7456 q7458 q7467 q7468 q7470 q7471 q7466 :) :); have q7479 := (Oom.weaken true false (Int.negSucc 3) (Int.negSucc 0) q21 rfl q7458 :);
     have q7487 := (Oom.weaken true true (Int.negSucc 12) (Int.negSucc 9) q2249 rfl q7459 :); have q7488 := (Oom.weaken true true (Int.negSucc 12) (Int.negSucc 9) q2251 rfl q7460 :); have q7489 := (Oom.weaken true true (Int.negSucc 2)
     (Int.ofNat 0) q2255 rfl q7462 :); have q7491 := (fun (q7473 : Oom.Holds true q4515) => have q7474 := (Oom.fuse_pos _ _ _ _ _ _ q5413 rfl rfl rfl false _ q7463 q7473 :);
     have q7475 := (Oom.fuse_pos _ _ _ _ _ _ q6959 rfl rfl rfl false _ q7465 q7473 :); have q7480 := (Oom.fuse_pos _ _ _ _ _ _ q7478 rfl rfl rfl false _ q7479 q7473 :); have q7486 := (Oom.fuse_pos _ _ _ _ _ _ q7485 rfl rfl rfl true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q7473 :); (q7457 q7474 q7464 q7475 q7461 q7480 q7486 q7487 q7488 q7489 :) :); (Oom.pivot _ _ q7472 q7491 :)
   let q7502 := Oom.dot (Int.negSucc 45) Oom.dotU q3592
   have q7516 := Oom.fuse_both _ _ _ _ _ _ q3620 Oom.dotU (Int.negSucc 45) (Int.ofNat 0) (Int.negSucc 45) rfl
   have q7521 := fun (q7500 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q7501 : Oom.Miss true q22 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true q7042 → Oom.Miss true q38 → Oom.Miss true q7502 → False)
     (q7503 : Oom.Miss true q22) (q7504 : Oom.Miss true q23) (q7505 : Oom.Miss true q38) => have q7507 := (fun (q7506 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q7500 q7506 :);
     have q7510 := (Oom.weaken true true (Int.negSucc 3) (Int.ofNat 4) q21 rfl q7503 :); have q7514 := (Oom.weaken true true (Int.negSucc 4) (Int.ofNat 4) q21 rfl q7503 :); have q7517 := (Oom.weaken true true (Int.negSucc 45)
     (Int.negSucc 39) q18 rfl q7505 :); have q7520 := (fun (q7508 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) =>
     have q7509 := (Oom.fuse_pos _ _ _ _ _ _ q1465 rfl rfl rfl true _ Oom.miss_zero q7508 :); have q7511 := (Oom.fuse_pos _ _ _ _ _ _ q3604 rfl rfl rfl true _ q7510 q7508 :); have q7512 := (Oom.fuse_pos _ _ _ _ _ _ q3609 rfl rfl rfl true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q7508 :); have q7513 := (Oom.fuse_pos _ _ _ _ _ _ q3613 rfl rfl rfl true _ q7504 q7508 :); have q7515 := (Oom.fuse_pos _ _ _ _ _ _ q7057 rfl rfl rfl true _ q7514 q7508 :);
     have q7518 := (Oom.fuse_pos _ _ _ _ _ _ q7516 rfl rfl rfl true _ q7517 q7508 :); (q7501 q7503 q7509 q7511 q7512 q7513 q7515 q7505 q7518 :) :); (Oom.pivot _ _ q7507 q7520 :)
   let q7524 := Oom.dot (Int.ofNat 2) Oom.dotU q21
   have q7544 := fun (q7522 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q7523 : Oom.Miss true q7524 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q7279 → Oom.Miss true q6742 → Oom.Miss true q7042 → Oom.Miss true q38 → Oom.Miss true q7502 → False) (q7525 : Oom.Miss true q22) (q7526 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7527 : Oom.Miss true q3588) (q7528 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q7529 : Oom.Miss true q3589) (q7530 : Oom.Miss true q7042)
     (q7531 : Oom.Miss true q38) (q7532 : Oom.Miss true q7502) => have q7534 := (fun (q7533 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q7522 q7533 :); have q7536 := (Oom.weaken true true
     (Int.ofNat 2) (Int.ofNat 4) q21 rfl q7525 :); have q7540 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 4) q21 rfl q7525 :); have q7543 := (fun (q7535 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) => have q7537 := (Oom.fuse_pos _ _ _ _ _ _ q527 rfl rfl rfl true _ Oom.miss_zero q7535 :); have q7538 := (Oom.fuse_pos _ _ _ _ _ _ q3643 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7535 :);
     have q7539 := (Oom.fuse_pos _ _ _ _ _ _ q7293 rfl rfl rfl true _ q7525 q7535 :); have q7541 := (Oom.fuse_pos _ _ _ _ _ _ q6761 rfl rfl rfl true _ q7540 q7535 :);
     (q7523 q7536 q7526 q7537 q7527 q7528 q7529 q7538 q7539 q7541 q7530 q7531 q7532 :) :); (Oom.pivot _ _ q7534 q7543 :)
   have q7561 := Oom.fuse_both _ _ _ _ _ _ q3771 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7562 := Oom.fuse_left _ _ _ _ _ _ q7561 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q7563 := Oom.fuse_cancel _ _ _ _ _ _ q7562 (Oom.L w) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q7564 := Oom.fuse_both _ _ _ _ _ _ q7563 Oom.dotU (Int.negSucc 4) (Int.negSucc 3) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
   have q7567 := Oom.fuse_cancel _ _ _ _ _ _ q7561 (Oom.L w) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q7568 := Oom.fuse_both _ _ _ _ _ _ q7567 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.ofNat 2) rfl
   have q7574 := Oom.fuse_right _ _ _ _ _ _ q3794 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q7575 := Oom.fuse_cancel _ _ _ _ _ _ q7574 (Oom.L w) (Int.negSucc 0) (Int.ofNat 2) rfl
   have q7576 := Oom.fuse_both _ _ _ _ _ _ q7575 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 5) rfl
   have q7578 := Oom.fuse_both _ _ _ _ _ _ q3794 (Oom.L k) (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7579 := Oom.fuse_cancel _ _ _ _ _ _ q7578 (Oom.L w) (Int.negSucc 0) (Int.ofNat 2) rfl
   have q7580 := Oom.fuse_both _ _ _ _ _ _ q7579 Oom.dotU (Int.negSucc 17) (Int.negSucc 3) (Int.negSucc 39) rfl
   have q7583 := Oom.fuse_left _ _ _ _ _ _ q7574 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 1) rfl
   have q7584 := Oom.fuse_cancel _ _ _ _ _ _ q7583 (Oom.L w) (Int.negSucc 0) (Int.ofNat 2) rfl
   have q7585 := Oom.fuse_both _ _ _ _ _ _ q7584 Oom.dotU (Int.negSucc 9) (Int.negSucc 3) (Int.negSucc 23) rfl
   have q7589 := Oom.fuse_left _ _ _ _ _ _ q7574 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q7590 := Oom.fuse_cancel _ _ _ _ _ _ q7589 (Oom.L w) (Int.negSucc 0) (Int.ofNat 2) rfl
   have q7591 := Oom.fuse_both _ _ _ _ _ _ q7590 Oom.dotU (Int.negSucc 3) (Int.negSucc 3) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
   have q7594 := Oom.fuse_left _ _ _ _ _ _ q7578 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q7595 := Oom.fuse_cancel _ _ _ _ _ _ q7594 (Oom.L w) (Int.negSucc 0) (Int.ofNat 2) rfl
   have q7596 := Oom.fuse_both _ _ _ _ _ _ q7595 Oom.dotU (Int.negSucc 20) (Int.negSucc 3) (Int.negSucc 45) rfl
   have q7599 := fun (q7545 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q7279 → Oom.Miss true q6742 → Oom.Miss true q3651 → Oom.Miss true q7042 → Oom.Miss true q6768 → Oom.Miss true q3754 → False)
     (q7546 : Oom.Miss false q190 → Oom.Miss true q3655 → Oom.Miss true q192 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3656 → Oom.Miss true q3657 → False) (q7547 : Oom.Miss true q7524) (q7548 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q7549 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7550 : Oom.Miss true q3588) (q7551 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)))
     (q7552 : Oom.Miss true q3589) (q7553 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q7554 : Oom.Miss true q7279) (q7555 : Oom.Miss true q6742) (q7556 : Oom.Miss true q7042)
     (q7557 : Oom.Miss true q38) (q7558 : Oom.Miss true q7502) => have q7560 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 2) q21 rfl q7547 :); have q7565 := (Oom.weaken true true (Int.negSucc 5) (Int.negSucc 3) (Oom.dot
     (Int.ofNat 2) (Oom.L 1) q21) rfl q7550 :); have q7571 := (fun (q7559 : Oom.Miss true q3754) => have q7566 := (Oom.fuse_neg _ _ _ _ _ _ q7564 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7565 q7559 :);
     have q7569 := (Oom.fuse_neg _ _ _ _ _ _ q7568 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7547 q7559 :); (q7545 q7560 q7548 q7549 q7550 q7551 q7552 q7553 q7554 q7555 q7566 q7556 q7569 q7559 :) :);
     have q7573 := (Oom.weaken true true (Int.negSucc 5) (Int.ofNat 2) q21 rfl q7547 :); have q7582 := (Oom.weaken true true (Int.negSucc 23) (Int.ofNat 4) q6739 rfl q7554 :); have q7587 := (Oom.weaken true true (Int.negSucc 1)
     (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q7549 :); have q7588 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7548 :); have q7592 := (Oom.weaken true true
     (Int.negSucc 11) (Int.negSucc 3) (Oom.dot (Int.ofNat 2) (Oom.L 1) q21) rfl q7550 :); have q7598 := (fun (q7572 : Oom.Holds true q3754) => have q7577 := (Oom.fuse_pos _ _ _ _ _ _ q7576 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q7573 q7572 :); have q7581 := (Oom.fuse_pos _ _ _ _ _ _ q7580 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7557 q7572 :); have q7586 := (Oom.fuse_pos _ _ _ _ _ _ q7585
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7582 q7572 :); have q7593 := (Oom.fuse_pos _ _ _ _ _ _ q7591 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7592 q7572 :);
     have q7597 := (Oom.fuse_pos _ _ _ _ _ _ q7596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7558 q7572 :); (q7546 q7577 q7581 q7586 q7587 q7588 q7593 q7597 :) :); (Oom.pivot _ _ q7571 q7598 :)
   have q7634 := fun (q7600 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q6740 → Oom.Miss true q6767 → Oom.Miss true q3651 → Oom.Miss true q228 → Oom.Miss true q3652 → Oom.Miss true q6768 → Oom.Miss true q3754 → False)
     (q7601 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q7042 → Oom.Miss true
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q230 → Oom.Miss true q6768 → Oom.Miss true q3754 → False) (q7602 : Oom.Miss false q126) (q7603 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7604 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7605 : Oom.Miss true q3588) (q7606 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU
     (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q7607 : Oom.Miss true q3589) (q7608 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q7609 : Oom.Miss true q7279)
     (q7610 : Oom.Miss true q6742) (q7611 : Oom.Miss true q3651) (q7612 : Oom.Miss true q7042) (q7613 : Oom.Miss true q6768) (q7614 : Oom.Miss true q3754) => have q7616 := (Oom.weaken true true (Int.ofNat 2)
     (Int.ofNat 4) q6739 rfl q7609 :); have q7617 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 3) q6741 rfl q7610 :); have q7618 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q21 rfl q7602 :);
     have q7622 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q7604 :); have q7625 := (fun (q7615 : Oom.Miss true q228) =>
     have q7619 := (Oom.fuse_neg _ _ _ _ _ _ q3673 rfl rfl rfl true _ q7618 q7615 :); have q7620 := (Oom.fuse_neg _ _ _ _ _ _ q6788 rfl rfl rfl true _ q7610 q7615 :);
     have q7621 := (Oom.fuse_neg _ _ _ _ _ _ q7352 rfl rfl rfl true _ q7609 q7615 :); have q7623 := (Oom.fuse_neg _ _ _ _ _ _ q3676 rfl rfl rfl true _ q7622 q7615 :);
     (q7600 q7602 q7603 q7604 q7605 q7606 q7607 q7608 q7616 q7617 q7619 q7615 q7623 q7620 q7621 :) :); have q7628 := (Oom.weaken true true (Int.negSucc 4) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7603 :);
     have q7630 := (Oom.weaken true true (Int.negSucc 6) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7603 :); have q7633 := (fun (q7626 : Oom.Holds true q228) =>
     have q7627 := (Oom.fuse_pos _ _ _ _ _ _ q7154 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7626 :); have q7629 := (Oom.fuse_pos _ _ _ _ _ _ q3697 rfl rfl rfl false _ q7628 q7626 :);
     have q7631 := (Oom.fuse_pos _ _ _ _ _ _ q7158 rfl rfl rfl true _ q7630 q7626 :); (q7601 q7602 q7627 q7629 q7622 q7611 q7612 q7603 q7631 q7613 q7614 :) :); (Oom.pivot _ _ q7625 q7633 :)
   have q7655 := fun (q7635 : Oom.Miss false q283 → False) (q7636 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q7042 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q230 → Oom.Miss true q6768 → Oom.Miss true q5327 → Oom.Miss true q6882 → False) (q7637 : Oom.Miss false q126) (q7638 : Oom.Miss true q3710) (q7639 : Oom.Miss false q190) (q7640 : Oom.Miss true
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7641 : Oom.Miss true q3651) (q7642 : Oom.Miss true q7042) (q7643 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) (q7644 : Oom.Miss true q230) (q7645 : Oom.Miss true q6768) (q7646 : Oom.Miss true q3754) => have q7650 := (Oom.weaken true true (Int.negSucc 3) (Int.negSucc 0) q4508 rfl q7645 :); have q7653 := (fun
     (q7648 : Oom.Holds false q283) => have q7649 := (Oom.fuse_pos _ _ _ _ _ _ q5342 rfl rfl rfl true _ q7646 q7648 :); have q7651 := (Oom.fuse_pos _ _ _ _ _ _ q6900 rfl rfl rfl true _ q7650 q7648 :);
     (q7636 q7637 q7638 q7639 q7640 q7641 q7642 q7643 q7644 q7645 q7649 q7651 :) :); (Oom.pivot _ _ (fun (q7647 : Oom.Miss false q283) => q7635 q7647) q7653 :)
   have q7685 := fun (q7656 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q7042 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q230 → Oom.Miss true q5327 → Oom.Miss true q6882 → Oom.Miss true q5428 → False)
     (q7657 : Oom.Miss false q126 → Oom.Miss true q2250 → Oom.Miss true q2252 → Oom.Miss false q2578 → Oom.Miss true q2256 → Oom.Miss true q5327 → Oom.Miss false q190 → Oom.Miss true q6882 → False) (q7658 : Oom.Miss false q126)
     (q7659 : Oom.Miss true q3710) (q7660 : Oom.Miss false q190) (q7661 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7662 : Oom.Miss true q3651) (q7663 : Oom.Miss true q7042)
     (q7664 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7665 : Oom.Miss true q230) (q7666 : Oom.Miss true q6768) (q7667 : Oom.Miss true q5327) (q7668 : Oom.Miss true q6882) =>
     have q7671 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q21 rfl q7658 :); have q7674 := (fun (q7669 : Oom.Miss true q5428) => have q7670 := (Oom.fuse_neg _ _ _ _ _ _ q6988 rfl rfl rfl true _ q7666 q7669 :);
     have q7672 := (Oom.fuse_neg _ _ _ _ _ _ q6992 rfl rfl rfl true _ q7671 q7669 :); (q7656 q7658 q7659 q7660 q7661 q7662 q7663 q7664 q7665 q7670 q7672 q7669 :) :); have q7676 := (Oom.weaken true true (Int.negSucc 12)
     (Int.negSucc 9) q193 rfl q7665 :); have q7679 := (Oom.weaken true false (Int.negSucc 12) (Int.negSucc 0) q189 rfl q7660 :); have q7681 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ) rfl q7664 :); have q7684 := (fun (q7675 : Oom.Holds true q5428) => have q7677 := (Oom.fuse_pos _ _ _ _ _ _ q5728 rfl rfl rfl true _ q7676 q7675 :); have q7678 := (Oom.fuse_pos _ _ _ _ _ _ q5726 rfl rfl rfl false _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q7675 :); have q7680 := (Oom.fuse_pos _ _ _ _ _ _ q7448 rfl rfl rfl true _ q7679 q7675 :); have q7682 := (Oom.fuse_pos _ _ _ _ _ _ q5738 rfl rfl rfl true _ q7681 q7675 :);
     (q7657 q7658 q7680 q7677 q7678 q7682 q7667 q7660 q7668 :) :); (Oom.pivot _ _ q7674 q7684 :)
   have q7706 := fun (q7690 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q7691 : Oom.Miss true q22 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true q7042 → Oom.Miss true q19 → False)
     (q7692 : Oom.Miss true q22) (q7693 : Oom.Miss true q23) (q7694 : Oom.Miss true q19) => have q7696 := (fun (q7695 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q7690 q7695 :);
     have q7699 := (Oom.weaken true true (Int.negSucc 3) (Int.ofNat 4) q21 rfl q7692 :); have q7703 := (Oom.weaken true true (Int.negSucc 4) (Int.ofNat 4) q21 rfl q7692 :); have q7705 := (fun (q7697 : Oom.Holds false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q7698 := (Oom.fuse_pos _ _ _ _ _ _ q1465 rfl rfl rfl true _ Oom.miss_zero q7697 :);
     have q7700 := (Oom.fuse_pos _ _ _ _ _ _ q3604 rfl rfl rfl true _ q7699 q7697 :); have q7701 := (Oom.fuse_pos _ _ _ _ _ _ q3609 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7697 :);
     have q7702 := (Oom.fuse_pos _ _ _ _ _ _ q3613 rfl rfl rfl true _ q7693 q7697 :); have q7704 := (Oom.fuse_pos _ _ _ _ _ _ q7057 rfl rfl rfl true _ q7703 q7697 :); (q7691 q7692 q7698 q7700 q7701 q7702 q7704 q7694 :) :);
     (Oom.pivot _ _ q7696 q7705 :)
   have q7727 := fun (q7707 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q7708 : Oom.Miss true q7524 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q7279 → Oom.Miss true q6742 → Oom.Miss true q7042 → Oom.Miss true q19 → False)
     (q7709 : Oom.Miss true q22) (q7710 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7711 : Oom.Miss true q3588) (q7712 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot
     (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q7713 : Oom.Miss true q3589) (q7714 : Oom.Miss true q7042) (q7715 : Oom.Miss true q19) => have q7717 := (fun (q7716 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) => q7707 q7716 :); have q7719 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 4) q21 rfl q7709 :); have q7723 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 4) q21 rfl q7709 :); have q7726 := (fun
     (q7718 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q7720 := (Oom.fuse_pos _ _ _ _ _ _ q527 rfl rfl rfl true _ Oom.miss_zero q7718 :);
     have q7721 := (Oom.fuse_pos _ _ _ _ _ _ q3643 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7718 :); have q7722 := (Oom.fuse_pos _ _ _ _ _ _ q7293 rfl rfl rfl true _ q7709 q7718 :);
     have q7724 := (Oom.fuse_pos _ _ _ _ _ _ q6761 rfl rfl rfl true _ q7723 q7718 :); (q7708 q7719 q7710 q7720 q7711 q7712 q7713 q7721 q7722 q7724 q7714 q7715 :) :); (Oom.pivot _ _ q7717 q7726 :)
   have q7758 := fun (q7728 : Oom.Miss true q7524 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q7279 → Oom.Miss true q6742 → Oom.Miss true q7042 → Oom.Miss true q3651 → Oom.Miss true q6768 → Oom.Miss true q19 → False)
     (q7729 : Oom.Miss false q190 → Oom.Miss true q3655 → Oom.Miss true q192 → Oom.Miss true (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3656 → Oom.Miss true q3657 → False) (q7730 : Oom.Miss true q7524) (q7731 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q7732 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7733 : Oom.Miss true q3588) (q7734 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)))
     (q7735 : Oom.Miss true q3589) (q7736 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q7737 : Oom.Miss true q7279) (q7738 : Oom.Miss true q6742) (q7739 : Oom.Miss true q7042)
     (q7740 : Oom.Miss true q19) => have q7742 := (Oom.weaken true true (Int.negSucc 3) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7731 :); have q7745 := (fun (q7741 : Oom.Miss true q6768) =>
     have q7743 := (Oom.fuse_neg _ _ _ _ _ _ q7097 rfl rfl rfl true _ q7742 q7741 :); (q7728 q7730 q7731 q7732 q7733 q7734 q7735 q7736 q7737 q7738 q7739 q7743 q7741 q7740 :) :); have q7748 := (Oom.weaken true true (Int.negSucc 1)
     (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q7732 :); have q7749 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7731 :); have q7751 := (Oom.weaken true true
     (Int.negSucc 1) (Int.ofNat 2) q21 rfl q7730 :); have q7753 := (Oom.weaken true true (Int.negSucc 10) (Int.ofNat 3) q6741 rfl q7738 :); have q7755 := (Oom.weaken true true (Int.negSucc 21) (Int.ofNat 0) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ) rfl q7731 :); have q7757 := (fun (q7746 : Oom.Holds true q6768) => have q7747 := (Oom.fuse_pos _ _ _ _ _ _ q7105 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7746 :);
     have q7750 := (Oom.fuse_pos _ _ _ _ _ _ q7115 rfl rfl rfl true _ q7739 q7746 :); have q7752 := (Oom.fuse_pos _ _ _ _ _ _ q7122 rfl rfl rfl false _ q7751 q7746 :);
     have q7754 := (Oom.fuse_pos _ _ _ _ _ _ q7109 rfl rfl rfl true _ q7753 q7746 :); have q7756 := (Oom.fuse_pos _ _ _ _ _ _ q7120 rfl rfl rfl true _ q7755 q7746 :); (q7729 q7752 q7747 q7754 q7748 q7749 q7750 q7756 :) :);
     (Oom.pivot _ _ q7745 q7757 :)
   have q7783 := Oom.fuse_both _ _ _ _ _ _ q7579 Oom.dotU (Int.negSucc 20) (Int.negSucc 3) (Int.negSucc 45) rfl
   have q7786 := Oom.fuse_both _ _ _ _ _ _ q7584 Oom.dotU (Int.negSucc 8) (Int.negSucc 3) (Int.negSucc 21) rfl
   have q7790 := Oom.fuse_both _ _ _ _ _ _ q7590 Oom.dotU (Int.negSucc 9) (Int.negSucc 3) (Int.negSucc 23) rfl
   have q7795 := fun (q7759 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q7279 → Oom.Miss true q6742 → Oom.Miss true q3651 → Oom.Miss true q7042 → Oom.Miss true q6768 → Oom.Miss true q3754 → False)
     (q7760 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q7042 → Oom.Miss true
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q230 → Oom.Miss true q6768 → Oom.Miss true q6810 → False) (q7761 : Oom.Miss true q7524) (q7762 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7763 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7764 : Oom.Miss true q3588) (q7765 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU
     (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q7766 : Oom.Miss true q3589) (q7767 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q7768 : Oom.Miss true q7279)
     (q7769 : Oom.Miss true q6742) (q7770 : Oom.Miss true q7042) (q7771 : Oom.Miss true q3651) (q7772 : Oom.Miss true q6768) (q7773 : Oom.Miss true q19) => have q7775 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 2) q21 rfl q7761 :);
     have q7777 := (Oom.weaken true true (Int.negSucc 5) (Int.negSucc 3) (Oom.dot (Int.ofNat 2) (Oom.L 1) q21) rfl q7764 :); have q7780 := (fun (q7774 : Oom.Miss true q3754) =>
     have q7776 := (Oom.fuse_neg _ _ _ _ _ _ q7568 rfl rfl rfl true _ q7761 q7774 :); have q7778 := (Oom.fuse_neg _ _ _ _ _ _ q7564 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7777 q7774 :);
     (q7759 q7775 q7762 q7763 q7764 q7765 q7766 q7767 q7768 q7769 q7778 q7770 q7776 q7774 :) :); have q7782 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q7763 :);
     have q7785 := (Oom.weaken true true (Int.negSucc 21) (Int.ofNat 4) q6739 rfl q7768 :); have q7788 := (Oom.weaken true true (Int.negSucc 5) (Int.ofNat 2) q21 rfl q7761 :); have q7791 := (Oom.weaken true true (Int.negSucc 23)
     (Int.negSucc 3) (Oom.dot (Int.ofNat 2) (Oom.L 1) q21) rfl q7764 :); have q7794 := (fun (q7781 : Oom.Holds true q3754) => have q7784 := (Oom.fuse_pos _ _ _ _ _ _ q7783 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q7773 q7781 :); have q7787 := (Oom.fuse_pos _ _ _ _ _ _ q7786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7785 q7781 :);
     have q7789 := (Oom.fuse_pos _ _ _ _ _ _ q7576 rfl rfl rfl false _ q7788 q7781 :); have q7792 := (Oom.fuse_pos _ _ _ _ _ _ q7790 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7791 q7781 :);
     (q7760 q7775 q7787 q7789 q7782 q7771 q7770 q7762 q7792 q7772 q7784 :) :); (Oom.pivot _ _ q7780 q7794 :)
   have q7814 := fun (q7799 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q7800 : Oom.Miss true q22 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true q7042 → False) (q7801 : Oom.Miss true q22)
     (q7802 : Oom.Miss true q23) => have q7804 := (fun (q7803 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q7799 q7803 :); have q7807 := (Oom.weaken true true (Int.negSucc 3)
     (Int.ofNat 4) q21 rfl q7801 :); have q7811 := (Oom.weaken true true (Int.negSucc 4) (Int.ofNat 4) q21 rfl q7801 :); have q7813 := (fun (q7805 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ))) => have q7806 := (Oom.fuse_pos _ _ _ _ _ _ q1465 rfl rfl rfl true _ Oom.miss_zero q7805 :); have q7808 := (Oom.fuse_pos _ _ _ _ _ _ q3604 rfl rfl rfl true _ q7807 q7805 :);
     have q7809 := (Oom.fuse_pos _ _ _ _ _ _ q3609 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7805 :); have q7810 := (Oom.fuse_pos _ _ _ _ _ _ q3613 rfl rfl rfl true _ q7802 q7805 :);
     have q7812 := (Oom.fuse_pos _ _ _ _ _ _ q7057 rfl rfl rfl true _ q7811 q7805 :); (q7800 q7801 q7806 q7808 q7809 q7810 q7812 :) :); (Oom.pivot _ _ q7804 q7813 :)
   have q7834 := fun (q7815 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q7816 : Oom.Miss true q7524 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q7279 → Oom.Miss true q6742 → Oom.Miss true q7042 → False)
     (q7817 : Oom.Miss true q22) (q7818 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7819 : Oom.Miss true q3588) (q7820 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot
     (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q7821 : Oom.Miss true q3589) (q7822 : Oom.Miss true q7042) => have q7824 := (fun (q7823 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) =>
     q7815 q7823 :); have q7826 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 4) q21 rfl q7817 :); have q7830 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 4) q21 rfl q7817 :); have q7833 := (fun (q7825 : Oom.Holds false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q7827 := (Oom.fuse_pos _ _ _ _ _ _ q527 rfl rfl rfl true _ Oom.miss_zero q7825 :); have q7828 := (Oom.fuse_pos _ _ _ _ _ _ q3643 rfl rfl rfl true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q7825 :); have q7829 := (Oom.fuse_pos _ _ _ _ _ _ q7293 rfl rfl rfl true _ q7817 q7825 :); have q7831 := (Oom.fuse_pos _ _ _ _ _ _ q6761 rfl rfl rfl true _ q7830 q7825 :);
     (q7816 q7826 q7818 q7827 q7819 q7820 q7821 q7828 q7829 q7831 q7822 :) :); (Oom.pivot _ _ q7824 q7833 :)
   have q7848 := Oom.fuse_both _ _ _ _ _ _ q5403 Oom.dotU (Int.negSucc 3) (Int.negSucc 0) (Int.negSucc 2) rfl
   have q7864 := fun (q7835 : Oom.Miss true q7524 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q7279 → Oom.Miss true q6742 → Oom.Miss true q7042 → Oom.Miss true q3706 → Oom.Miss true q6768 → False) (q7836 : Oom.Miss false q190 → Oom.Miss true q3655 → Oom.Miss true q192 → Oom.Miss true
     (Oom.dot (Int.negSucc 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3656 → Oom.Miss true q3657 → False)
     (q7837 : Oom.Miss true q7524) (q7838 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7839 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))
     (q7840 : Oom.Miss true q3588) (q7841 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ))) (q7842 : Oom.Miss true q3589) (q7843 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot
     (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q7844 : Oom.Miss true q7279) (q7845 : Oom.Miss true q6742) (q7846 : Oom.Miss true q7042) => have q7849 := (Oom.weaken true true (Int.negSucc 2) (Int.ofNat 0) (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ) rfl q7838 :); have q7852 := (fun (q7847 : Oom.Miss true q6768) => have q7850 := (Oom.fuse_neg _ _ _ _ _ _ q7848 rfl rfl rfl true _ q7849 q7847 :);
     (q7835 q7837 q7838 q7839 q7840 q7841 q7842 q7843 q7844 q7845 q7846 q7850 q7847 :) :); have q7855 := (Oom.weaken true true (Int.negSucc 1) (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q7839 :);
     have q7857 := (Oom.weaken true true (Int.negSucc 1) (Int.ofNat 2) q21 rfl q7837 :); have q7859 := (Oom.weaken true true (Int.negSucc 10) (Int.ofNat 3) q6741 rfl q7845 :); have q7861 := (Oom.weaken true true (Int.negSucc 21)
     (Int.ofNat 0) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q7838 :); have q7863 := (fun (q7853 : Oom.Holds true q6768) => have q7854 := (Oom.fuse_pos _ _ _ _ _ _ q7105 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q7853 :); have q7856 := (Oom.fuse_pos _ _ _ _ _ _ q7115 rfl rfl rfl true _ q7846 q7853 :); have q7858 := (Oom.fuse_pos _ _ _ _ _ _ q7122 rfl rfl rfl false _ q7857 q7853 :);
     have q7860 := (Oom.fuse_pos _ _ _ _ _ _ q7109 rfl rfl rfl true _ q7859 q7853 :); have q7862 := (Oom.fuse_pos _ _ _ _ _ _ q7120 rfl rfl rfl true _ q7861 q7853 :); (q7836 q7858 q7854 q7860 q7855 q7849 q7856 q7862 :) :);
     (Oom.pivot _ _ q7852 q7863 :)
   have q7891 := Oom.fuse_both _ _ _ _ _ _ q7575 Oom.dotU (Int.ofNat 0) (Int.negSucc 3) (Int.negSucc 3) rfl
   have q7897 := fun (q7865 : Oom.Miss false q126 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3588 → Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3589 → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q7279 → Oom.Miss true q6742 → Oom.Miss true q3651 → Oom.Miss true q7042 → Oom.Miss true q6768 → Oom.Miss true q3754 → False) (q7866 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss true
     (Oom.dot (Int.ofNat 0) Oom.dotU q189) → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3706 → Oom.Miss true q7042 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q230 → Oom.Miss true q6768 → False) (q7867 : Oom.Miss true q7524) (q7868 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
     (q7869 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7870 : Oom.Miss true q3588) (q7871 : Oom.Miss true (Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 2) (Oom.L 1) Oom.dotZ)))
     (q7872 : Oom.Miss true q3589) (q7873 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.negSucc 1) (Oom.L 1) Oom.dotZ))) (q7874 : Oom.Miss true q7279) (q7875 : Oom.Miss true q6742) (q7876 : Oom.Miss true q7042)
     (q7877 : Oom.Miss true q3706) (q7878 : Oom.Miss true q6768) => have q7880 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 2) q21 rfl q7867 :); have q7882 := (Oom.weaken true true (Int.negSucc 5) (Int.negSucc 3) (Oom.dot
     (Int.ofNat 2) (Oom.L 1) q21) rfl q7870 :); have q7885 := (fun (q7879 : Oom.Miss true q3754) => have q7881 := (Oom.fuse_neg _ _ _ _ _ _ q7568 rfl rfl rfl true _ q7867 q7879 :); have q7883 := (Oom.fuse_neg _ _ _ _ _ _ q7564
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7882 q7879 :); (q7865 q7880 q7868 q7869 q7870 q7871 q7872 q7873 q7874 q7875 q7883 q7876 q7881 q7879 :) :); have q7887 := (Oom.weaken true true (Int.negSucc 0)
     (Int.ofNat 0) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ) rfl q7869 :); have q7888 := (Oom.weaken true true (Int.negSucc 21) (Int.ofNat 4) q6739 rfl q7874 :); have q7890 := (Oom.weaken true true (Int.negSucc 3)
     (Int.ofNat 2) q21 rfl q7867 :); have q7893 := (Oom.weaken true true (Int.negSucc 23) (Int.negSucc 3) (Oom.dot (Int.ofNat 2) (Oom.L 1) q21) rfl q7870 :); have q7896 := (fun (q7886 : Oom.Holds true q3754) =>
     have q7889 := (Oom.fuse_pos _ _ _ _ _ _ q7786 rfl rfl rfl true _ q7888 q7886 :); have q7892 := (Oom.fuse_pos _ _ _ _ _ _ q7891 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7890 q7886 :);
     have q7894 := (Oom.fuse_pos _ _ _ _ _ _ q7790 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q7893 q7886 :); (q7866 q7880 q7889 q7892 q7887 q7877 q7876 q7868 q7894 q7878 :) :); (Oom.pivot _ _ q7885 q7896 :)
   have q7912 := Oom.fuse_cancel _ _ _ _ _ _ q5388 q278 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q7913 := Oom.fuse_both _ _ _ _ _ _ q7912 Oom.dotU (Int.negSucc 3) (Int.negSucc 3) (Int.ofNat 0) rfl
   have q7918 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 22)
   have q7919 := Oom.fuse_cancel _ _ _ _ _ _ q7918 (Oom.L k) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q7920 := Oom.fuse_cancel _ _ _ _ _ _ q7919 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7921 := Oom.fuse_cancel _ _ _ _ _ _ q7920 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7922 := Oom.fuse_both _ _ _ _ _ _ q7921 Oom.dotU (Int.negSucc 17) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q7924 := Oom.fuse_right _ _ _ _ _ _ q3982 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q7925 := Oom.fuse_cancel _ _ _ _ _ _ q7924 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7926 := Oom.fuse_both _ _ _ _ _ _ q7925 Oom.dotU (Int.ofNat 0) (Int.negSucc 3) (Int.negSucc 3) rfl
   have q7928 := Oom.fuse_cancel _ _ _ _ _ _ q5410 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7929 := Oom.fuse_both _ _ _ _ _ _ q7928 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 4) rfl
   have q7932 := Oom.fuse_both _ _ _ _ _ _ q7476 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 4) rfl
   have q7935 := Oom.fuse_cancel _ _ _ _ _ _ q7114 q278 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7936 := Oom.fuse_both _ _ _ _ _ _ q7935 Oom.dotU (Int.negSucc 9) (Int.negSucc 3) (Int.negSucc 13) rfl
   have q7940 := fun (q7898 : Oom.Miss false q126 → Oom.Miss true q3710 → Oom.Miss false q190 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q3651 → Oom.Miss true q7042 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ)) → Oom.Miss true q230 → Oom.Miss true q6768 → Oom.Miss true q5327 → Oom.Miss true q6882 → False)
     (q7899 : Oom.Miss false q190 → Oom.Miss false q2578 → Oom.Miss false q2579 → Oom.Miss true q5702 → Oom.Miss true q2252 → Oom.Miss true q2256 → False) (q7900 : Oom.Miss false q126) (q7901 : Oom.Miss true q3710) (q7902 : Oom.Miss true
     (Oom.dot (Int.ofNat 0) Oom.dotU q189)) (q7903 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) (q7904 : Oom.Miss true q3706) (q7905 : Oom.Miss true q7042) (q7906 : Oom.Miss true (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q7907 : Oom.Miss true q230) (q7908 : Oom.Miss true q6768) => have q7910 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 0) q189 rfl q7902 :);
     have q7911 := (Oom.weaken true true (Int.negSucc 4) (Int.negSucc 3) q3650 rfl q7904 :); have q7916 := (fun (q7909 : Oom.Miss true q5327) => have q7914 := (Oom.fuse_neg _ _ _ _ _ _ q7913 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q7902 q7909 :); (q7898 q7900 q7901 q7910 q7903 q7911 q7905 q7906 q7907 q7908 q7909 q7914 :) :); have q7930 := (Oom.weaken true true (Int.negSucc 4) (Int.negSucc 0) q4508 rfl q7908 :);
     have q7933 := (Oom.weaken true false (Int.negSucc 4) (Int.negSucc 0) q21 rfl q7900 :); have q7937 := (Oom.weaken true true (Int.negSucc 13) (Int.negSucc 4) q3649 rfl q7905 :); have q7939 := (fun (q7917 : Oom.Holds true q5327) =>
     have q7923 := (Oom.fuse_pos _ _ _ _ _ _ q7922 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7917 :); have q7927 := (Oom.fuse_pos _ _ _ _ _ _ q7926 rfl rfl rfl true _ q7904 q7917 :);
     have q7931 := (Oom.fuse_pos _ _ _ _ _ _ q7929 rfl rfl rfl false _ q7930 q7917 :); have q7934 := (Oom.fuse_pos _ _ _ _ _ _ q7932 rfl rfl rfl false _ q7933 q7917 :);
     have q7938 := (Oom.fuse_pos _ _ _ _ _ _ q7936 rfl rfl rfl true _ q7937 q7917 :); (q7899 q7910 q7931 q7934 q7923 q7938 q7927 :) :); (Oom.pivot _ _ q7916 q7939 :)
   have q7944 := fun (q1 : Nat.lt (signetCost M w k) q16) => have q2088 := (fun (q2086 : Oom.Miss true q2069) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q874 _ _ q877 rfl) q2086) :);
     have q2090 := (Oom.combine _ _ _ q2066 q2067 (Oom.combine _ _ _ q2085 q2088 q2089) :); have q2091 := (Oom.combine _ _ _ q1905 q2038 (Oom.combine _ _ _ q2055 (And.left q2056) q2090) :); have q2093 := (Oom.combine _ _ _ q1842
     (Oom.FM.Forward.lift2 _ _ _ q1847 q1863 q1867) (Oom.combine _ _ _ q1889 q2091 q2092) :); have q2095 := (Oom.combine _ _ _ q1807 (Oom.combine _ _ _ q1825 q1827 q2093) q2094 :); have q2100 := (Oom.combine _ _ _ q1757
     (Oom.combine _ _ _ q1776 q1788 q2095) q2099 :); have q2101 := (Oom.combine _ _ _ q1701 (Oom.Laws.L_leRow _ _ (peak_le q1733)) q2100 :); have q2107 := (Oom.combine _ _ _ q1662 (Oom.combine _ _ _ q1682 q2101 (And.left q2102)) q2106 :);
     have q2109 := (Oom.combine _ _ _ q1616 q1618 (Oom.combine _ _ _ q1640 q2107 q2108) :); have q2115 := (Oom.combine _ _ _ q1570 (Oom.combine _ _ _ q1594 q2109 q2110) q2114 :); have q2117 := (Oom.combine _ _ _ q1517
     (Oom.combine _ _ _ q1541 q2115 q2116) (And.left (@Oom.Laws.L_add_up q1381 _ q1491 rfl)) :); have q2118 := (Oom.combine _ _ _ q1404 q1436 (Oom.combine _ _ _ q1455 q1489 q2117) :); have q2124 := (Oom.combine _ _ _ q1352
     (Oom.combine _ _ _ q1379 q2118 q2119) q2123 :); have q2125 := (Oom.combine _ _ _ q1323 q2124 (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1299)) :); have q2126 := (Oom.combine _ _ _ q1297 (@Oom.Laws.L_leRow q1274 _
     (@Oom.C.add q4 _)) q2125 :); have q2128 := (Oom.combine _ _ _ q1246 (Oom.combine _ _ _ q1272 q2126 q2127) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1218)) :); have q2129 := (Oom.combine _ _ _ q1215 (@Oom.Laws.L_leRow q1191 _
     (@Oom.C.add w _)) q2128 :); have q2131 := (Oom.combine _ _ _ q1135 q1149 (Oom.combine _ _ _ q1189 q2129 q2130) :); have q2132 := (Oom.combine _ _ _ q1070 q1071 (Oom.combine _ _ _ q1095 q1104 q2131) :);
     have q2133 := (Oom.combine _ _ _ q971 q980 (Oom.combine _ _ _ q1025 q1026 q2132) :); have q2134 := (Oom.combine _ _ _ q867 q872 (Oom.combine _ _ _ q923 q926 q2133) :); have q2135 := (Oom.combine _ _ _ q742 q747
     (Oom.combine _ _ _ q807 q808 q2134) :); have q2136 := (Oom.combine _ _ _ q600 q605 (Oom.combine _ _ _ q668 q673 q2135) :); have q2137 := (Oom.combine _ _ _ q446 q447 (Oom.combine _ _ _ q521 q530 q2136) :);
     have q2220 := (Oom.combine _ _ _ q2192 q2219 (Oom.combine _ _ _ q807 q808 q2134) :); have q2221 := (Oom.combine _ _ _ q342 (Oom.combine _ _ _ q371 q380 q2137) (Oom.combine _ _ _ q2154 q380 q2220) :);
     have q2222 := (Oom.combine _ _ _ q297 q2221 (Oom.Laws.L_leRow _ _ (Oom.C.self w)) :); have q2486 := (Oom.combine _ _ _ q2417 q2205 (Oom.combine _ _ _ q2484 q2485 q2136) :); have q2573 := (Oom.combine _ _ _ q2572 q447
     (Oom.combine _ _ _ q2484 q2485 q2136) :); have q2574 := (Oom.combine _ _ _ q2328 (Oom.combine _ _ _ q2373 q380 q2486) (Oom.combine _ _ _ q2525 q380 q2573) :); have q2575 := (Oom.combine _ _ _ q2246 (Oom.Laws.L_leRow _ _ (Oom.C.self w))
     (Oom.combine _ _ _ q2281 q2221 q2574) :); have q2985 := (Oom.combine _ _ _ q2956 q1149 (Oom.combine _ _ _ q2983 (And.right q2984) q2129) :); have q2986 := (Oom.combine _ _ _ q2916 q1071 (Oom.combine _ _ _ q2934 q1104 q2985) :);
     have q2987 := (Oom.combine _ _ _ q2881 q980 (Oom.combine _ _ _ q2898 q1026 q2986) :); have q2988 := (Oom.combine _ _ _ q2846 q872 (Oom.combine _ _ _ q2865 q926 q2987) :); have q2989 := (Oom.combine _ _ _ q2803 q747
     (Oom.combine _ _ _ q2825 q808 q2988) :); have q2990 := (Oom.combine _ _ _ q2756 q605 (Oom.combine _ _ _ q2779 q673 q2989) :); have q2991 := (Oom.combine _ _ _ q2709 q447 (Oom.combine _ _ _ q2732 q530 q2990) :);
     have q3029 := (Oom.combine _ _ _ q3028 q2219 (Oom.combine _ _ _ q2825 q808 q2988) :); have q3030 := (Oom.combine _ _ _ q2660 (Oom.combine _ _ _ q2685 q380 q2991) (Oom.combine _ _ _ q3005 q380 q3029) :);
     have q3385 := (Oom.combine _ _ _ q3317 q605 (Oom.combine _ _ _ q3384 (And.right q669) q2135) :); have q3386 := (Oom.combine _ _ _ q3183 q2205 (Oom.combine _ _ _ q3252 q2485 q3385) :); have q3481 := (Oom.combine _ _ _ q3480 q447
     (Oom.combine _ _ _ q3252 q2485 q3385) :); have q3482 := (Oom.combine _ _ _ q3085 (Oom.combine _ _ _ q3133 q380 q3386) (Oom.combine _ _ _ q3427 q380 q3481) :); have q3483 := (Oom.combine _ _ _ q2610
     (Oom.combine _ _ _ q2640 q3030 q2574) q3482 :); have q3484 := (Oom.combine _ _ _ q253 (Oom.combine _ _ _ q276 q2222 q2575) q3483 :); have q3582 := (Oom.combine _ _ _ q3581 (Oom.combine _ _ _ q2373 q380 q2486)
     (Oom.combine _ _ _ q2525 q380 q2573) :); have q3583 := (Oom.combine _ _ _ q3506 (Oom.combine _ _ _ q3542 q3582 q2574) q3482 :); have q3584 := (Oom.combine _ _ _ q181 q182 (Oom.combine _ _ _ q225 q3484 q3583) :);
     have q4292 := (Oom.combine _ _ _ q4272 q2038 (Oom.combine _ _ _ q4290 q2090 q4291) :); have q4293 := (Oom.combine _ _ _ q4245 (Oom.FM.Forward.lift2 _ _ _ q1847 q1863 q1867) (Oom.combine _ _ _ q4258 q4292 q2092) :);
     have q4294 := (Oom.combine _ _ _ q4219 (Oom.combine _ _ _ q4232 q1827 q4293) q2094 :); have q4295 := (Oom.combine _ _ _ q4194 (Oom.combine _ _ _ q4206 q1788 q4294) q2099 :); have q4296 := (Oom.combine _ _ _ q4177 (Oom.Laws.L_leRow _ _
     (peak_le q1733)) q4295 :); have q4297 := (Oom.combine _ _ _ q4151 (Oom.combine _ _ _ q4165 q4296 (And.left q2102)) q2106 :); have q4298 := (Oom.combine _ _ _ q4118 q1618 (Oom.combine _ _ _ q4136 (And.right q4137) q4297) :);
     have q4299 := (Oom.combine _ _ _ q4080 (And.left q4081) (Oom.combine _ _ _ q4100 (And.left q4101) q4298) :); have q4300 := (Oom.combine _ _ _ q4049 q980 (Oom.combine _ _ _ q4066 q1026 q4299) :);
     have q4301 := (Oom.combine _ _ _ q4014 q872 (Oom.combine _ _ _ q4034 q926 q4300) :); have q4302 := (Oom.combine _ _ _ q3950 q380 (Oom.combine _ _ _ q3990 q3991 q4301) :); have q4474 := (Oom.combine _ _ _ q4451 q747
     (Oom.combine _ _ _ q4473 q808 q4301) :); have q4475 := (Oom.combine _ _ _ q4400 q605 (Oom.combine _ _ _ q4425 q673 q4474) :); have q4476 := (Oom.combine _ _ _ q4347 q447 (Oom.combine _ _ _ q4373 q530 q4475) :);
     have q4477 := (Oom.combine _ _ _ q3921 q4302 (Oom.combine _ _ _ q4322 q380 q4476) :); have q5094 := (Oom.combine _ _ _ q5079 q1618 (Oom.combine _ _ _ q5093 q4297 q2108) :); have q5095 := (Oom.combine _ _ _ q5049
     (Oom.combine _ _ _ q5065 q5094 q2110) q2114 :); have q5096 := (Oom.combine _ _ _ q5013 (Oom.combine _ _ _ q5030 q5095 q2116) (And.left (@Oom.Laws.L_add_up q1381 _ q1491 rfl)) :); have q5097 := (Oom.combine _ _ _ q4976 q1436
     (Oom.combine _ _ _ q4994 q1489 q5096) :); have q5098 := (Oom.combine _ _ _ q4937 (Oom.combine _ _ _ q4957 q5097 q2119) q2123 :); have q5099 := (Oom.combine _ _ _ q4915 q5098 (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1299)) :);
     have q5100 := (Oom.combine _ _ _ q4896 (@Oom.Laws.L_leRow q1274 _ (@Oom.C.add q4 _)) q5099 :); have q5101 := (Oom.combine _ _ _ q4859 (Oom.combine _ _ _ q4879 q5100 q2127) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1218)) :);
     have q5102 := (Oom.combine _ _ _ q4838 (@Oom.Laws.L_leRow q1191 _ (@Oom.C.add w _)) q5101 :); have q5103 := (Oom.combine _ _ _ q4799 q1149 (Oom.combine _ _ _ q4820 q5102 q2130) :); have q5104 := (Oom.combine _ _ _ q4762 q1071
     (Oom.combine _ _ _ q4781 q1104 q5103) :); have q5105 := (Oom.combine _ _ _ q4720 q980 (Oom.combine _ _ _ q4739 q1026 q5104) :); have q5106 := (Oom.combine _ _ _ q4675 q872 (Oom.combine _ _ _ q4701 q926 q5105) :);
     have q5107 := (Oom.combine _ _ _ q4602 q380 (Oom.combine _ _ _ q4647 q3991 q5106) :); have q5320 := (Oom.combine _ _ _ q5293 q747 (Oom.combine _ _ _ q5319 q808 q5106) :); have q5321 := (Oom.combine _ _ _ q5232 q605
     (Oom.combine _ _ _ q5262 q673 q5320) :); have q5322 := (Oom.combine _ _ _ q5171 q447 (Oom.combine _ _ _ q5201 q530 q5321) :); have q5323 := (Oom.combine _ _ _ q4560 q5107 (Oom.combine _ _ _ q5138 q380 q5322) :);
     have q5324 := (Oom.combine _ _ _ q4504 (Oom.Laws.L_leRow _ _ (Oom.C.self w)) q5323 :); have q5423 := (Oom.combine _ _ _ q5422 q5107 (Oom.combine _ _ _ q5138 q380 q5322) :); have q5424 := (Oom.combine _ _ _ q5348 (Oom.Laws.L_leRow _ _
     (Oom.C.self w)) (Oom.combine _ _ _ q5374 q5323 q5423) :); have q5425 := (Oom.combine _ _ _ q3863 (Oom.combine _ _ _ q3890 q4477 q5324) q5424 :); have q5624 := (Oom.combine _ _ _ q5585 q2205 (Oom.combine _ _ _ q5623 q2485 q5321) :);
     have q5695 := (Oom.combine _ _ _ q5694 q447 (Oom.combine _ _ _ q5623 q2485 q5321) :); have q5696 := (Oom.combine _ _ _ q5529 (Oom.combine _ _ _ q5561 q380 q5624) (Oom.combine _ _ _ q5657 q380 q5695) :);
     have q5697 := (Oom.combine _ _ _ q5495 (Oom.combine _ _ _ q5374 q5323 q5423) q5696 :); have q5698 := (Oom.combine _ _ _ q5458 (Oom.Laws.L_leRow _ _ (Oom.C.self w)) q5697 :); have q5999 := (Oom.combine _ _ _ q5978 q1149
     (Oom.combine _ _ _ q5998 (And.right q2984) q5102) :); have q6000 := (Oom.combine _ _ _ q5941 q1071 (Oom.combine _ _ _ q5959 q1104 q5999) :); have q6001 := (Oom.combine _ _ _ q5905 q980 (Oom.combine _ _ _ q5923 q1026 q6000) :);
     have q6002 := (Oom.combine _ _ _ q5869 q872 (Oom.combine _ _ _ q5889 q926 q6001) :); have q6003 := (Oom.combine _ _ _ q5822 q380 (Oom.combine _ _ _ q5847 q3991 q6002) :); have q6176 := (Oom.combine _ _ _ q6151 q747
     (Oom.combine _ _ _ q6175 q808 q6002) :); have q6177 := (Oom.combine _ _ _ q6100 q605 (Oom.combine _ _ _ q6125 q673 q6176) :); have q6178 := (Oom.combine _ _ _ q6049 q447 (Oom.combine _ _ _ q6074 q530 q6177) :);
     have q6179 := (Oom.combine _ _ _ q5800 q6003 (Oom.combine _ _ _ q6025 q380 q6178) :); have q6386 := (Oom.combine _ _ _ q6347 q605 (Oom.combine _ _ _ q6385 (And.right q669) q5320) :); have q6387 := (Oom.combine _ _ _ q6284 q2205
     (Oom.combine _ _ _ q6316 q2485 q6386) :); have q6463 := (Oom.combine _ _ _ q6462 q447 (Oom.combine _ _ _ q6316 q2485 q6386) :); have q6464 := (Oom.combine _ _ _ q6223 (Oom.combine _ _ _ q6257 q380 q6387)
     (Oom.combine _ _ _ q6422 q380 q6463) :); have q6465 := (Oom.combine _ _ _ q5742 (Oom.combine _ _ _ q5772 q6179 q5696) q6464 :); have q6466 := (Oom.combine _ _ _ q3752 (Oom.combine _ _ _ q3815 q5425 q5698) q6465 :);
     have q6555 := (Oom.combine _ _ _ q6554 (Oom.combine _ _ _ q5561 q380 q5624) (Oom.combine _ _ _ q5657 q380 q5695) :); have q6556 := (Oom.combine _ _ _ q6492 (Oom.combine _ _ _ q6518 q6555 q5696) q6464 :);
     have q6557 := (Oom.combine _ _ _ q3647 q182 (Oom.combine _ _ _ q3704 q6466 q6556) :); have q6558 := (Oom.combine _ _ _ q162 (Oom.combine _ _ _ q171 q3584 q3585) (Oom.combine _ _ _ q3626 q3585 q6557) :);
     have q6713 := (Oom.combine _ _ _ q6712 (Oom.combine _ _ _ q5374 q5323 q5423) q6464 :); have q6714 := (Oom.combine _ _ _ q6655 (Oom.combine _ _ _ q6681 q5425 q6713) q6465 :); have q6715 := (Oom.combine _ _ _ q6593 q182
     (Oom.combine _ _ _ q6623 q6714 q6556) :); have q6716 := (Oom.combine _ _ _ q144 q6558 (Oom.combine _ _ _ q6577 q3585 q6715) :); have q6969 := (Oom.combine _ _ _ q6968 q5107 (Oom.combine _ _ _ q5657 q380 q5695) :);
     have q6970 := (Oom.combine _ _ _ q6934 (Oom.combine _ _ _ q5374 q5323 q5423) q6969 :); have q6971 := (Oom.combine _ _ _ q6906 (Oom.Laws.L_leRow _ _ (Oom.C.self w)) q6970 :); have q7036 := (Oom.combine _ _ _ q7006
     (Oom.combine _ _ _ q7035 q6179 q6969) q6464 :); have q7037 := (Oom.combine _ _ _ q6849 (Oom.combine _ _ _ q6879 q5425 q6971) q7036 :); have q7038 := (Oom.combine _ _ _ q6765 q182 (Oom.combine _ _ _ q6806 q7037 q6556) :);
     have q7039 := (Oom.combine _ _ _ q122 q6716 (Oom.combine _ _ _ q6736 q3585 q7038) :); have q7253 := (Oom.combine _ _ _ q7252 q6003 (Oom.combine _ _ _ q5657 q380 q5695) :); have q7254 := (Oom.combine _ _ _ q7195
     (Oom.combine _ _ _ q7221 q7253 q6969) q6464 :); have q7255 := (Oom.combine _ _ _ q7126 (Oom.combine _ _ _ q7166 q7037 q7254) q6556 :); have q7256 := (Oom.combine _ _ _ q7061 q3585 (Oom.combine _ _ _ q7082 q182 q7255) :);
     have q7493 := (Oom.combine _ _ _ q7492 q5107 (Oom.combine _ _ _ q6422 q380 q6463) :); have q7494 := (Oom.combine _ _ _ q7455 (Oom.combine _ _ _ q7035 q6179 q6969) q7493 :); have q7495 := (Oom.combine _ _ _ q7423 (Oom.Laws.L_leRow _ _
     (Oom.C.self w)) q7494 :); have q7496 := (Oom.combine _ _ _ q7401 (Oom.combine _ _ _ q6879 q5425 q6971) q7495 :); have q7497 := (Oom.combine _ _ _ q7330 (Oom.combine _ _ _ q7367 q7496 q7254) q6556 :);
     have q7498 := (Oom.combine _ _ _ q7276 q3585 (Oom.combine _ _ _ q7299 q182 q7497) :); have q7499 := (Oom.combine _ _ _ q87 (Oom.combine _ _ _ q105 q7039 q7256) q7498 :); have q7686 := (Oom.combine _ _ _ q7685
     (Oom.combine _ _ _ q7221 q7253 q6969) q7493 :); have q7687 := (Oom.combine _ _ _ q7655 (Oom.Laws.L_leRow _ _ (Oom.C.self w)) q7686 :); have q7688 := (Oom.combine _ _ _ q7599 (Oom.combine _ _ _ q7634 q7496 q7687) q6556 :);
     have q7689 := (Oom.combine _ _ _ q7521 q3585 (Oom.combine _ _ _ q7544 q182 q7688) :); have q7796 := (Oom.combine _ _ _ q7795 (Oom.combine _ _ _ q7634 q7496 q7687) q7254 :); have q7797 := (Oom.combine _ _ _ q7727 q182
     (Oom.combine _ _ _ q7758 q7796 q6556) :); have q7798 := (Oom.combine _ _ _ q53 (Oom.combine _ _ _ q70 q7499 q7689) (Oom.combine _ _ _ q7706 q3585 q7797) :); have q7941 := (Oom.combine _ _ _ q7897 (Oom.combine _ _ _ q7634 q7496 q7687)
     (Oom.combine _ _ _ q7940 q7686 q6464) :); have q7942 := (Oom.combine _ _ _ q7834 q182 (Oom.combine _ _ _ q7864 q7941 q6556) :); (Oom.combine _ _ _ q36 q7798 (Oom.combine _ _ _ q7814 q3585 q7942) :)
   exact Nat.le_of_not_gt q7944)

/-- Validity and signets. -/
def bare (K : Key M.A w b) (x : Pins r.width) (Y : Stack M.A w) :=
  check (F.valid K) * ∏ s, signet M r F s K x Y

/-- Close it up with ties. -/
def shut (K : Key M.A w b) (x : Pins r.width) (Y : Stack M.A w) :=
  bare M r F K x Y * check (∀ a, Tied K Y a)

def collect (x : Pins r.width) (K : Key M.A w b) : ℚ :=
  2 ^ K.exponent.val * ∑ Y, (shut M r F K x Y : ℚ)

variable [Fintype D] {N L H B : ℕ}
  (sound : Sound M r N L H B F)
include sound

lemma signet_double (s : M.S) {K} (v : F.valid K) (x : Pins r.width) (y : Load K) :
    signet M r F s K x (double y) = F.digit K x y s := by
  rw [signet, check_yes (trim_double M y s), one_mul]
  let z : Load K := fun a => if ∃ t, M.edge a t = s then y a else fun _ => false
  have feed_eq : (fun a => feed M s (double y) a) = pad z := by
    funext a i
    by_cases h : M.edge a false = s <;> by_cases j : M.edge a true = s <;>
      simp [feed, h, j, double, pad, z]
  rw [feed_eq]
  apply sound.locality s K v (demandAt M r s x) x z y
  · intro i t h; exact if_pos h
  · intro a t h; exact if_pos ⟨t, h⟩

/-- Nonzero contributions come only from doubled supplies.
There, signets recover site digits via stamp locality. -/
lemma collect_valid (x : Pins r.width) (K) (v : F.valid K) :
    collect M r F x K = F.ticket K x := by
  symm
  unfold Form.ticket collect
  congr 1
  apply Fintype.sum_of_injective double (double_inj K)
  · intro Y out
    suffices shut M r F K x Y = 0 by simp [this]
    by_contra nz
    simp only [shut, bare, signet, mul_ne_zero_iff, check_ne, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_true_left] at nz
    exact out (trim_range M K Y (fun s => (nz.1.2 s).1) nz.2)
  · intro y
    have tie : ∀ a, Tied K (double y) a := fun _ _ _ => rfl
    simp [shut, bare, check_yes tie, check_yes v,
      fun s => signet_double M r F sound s v x y, cast_sign_prod]

lemma collect_tests (x : Pins r.width) (t : Key M.A w b → ℚ) :
    ∑ K, collect M r F x K * t K = ∑ K : F.Choice, F.ticket K.val x * t K.val := by
  symm
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro K out
    have inv : ¬ F.valid K := fun h => out ⟨⟨K, h⟩, rfl⟩
    simp [collect, shut, bare, check_no inv]
  · intro K
    rw [collect_valid M r F sound x _ K.property]

lemma collect_total (x : Pins r.width) : ∑ K, collect M r F x K = ask x := by
  simpa [sound.total] using collect_tests M r F sound x (fun _ => 1)

lemma collect_balance (x : Pins r.width) :
    Balance L H (N * r.mass) (fun K => K.lo.val) (fun K => K.hi.val)
      (collect M r F x) :=
  (sound.balance x).transfer fun t =>
    collect_tests M r F sound x (fun K => t K.lo.val K.hi.val)

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
