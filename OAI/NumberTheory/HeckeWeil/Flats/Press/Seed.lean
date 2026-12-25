-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Block

/-! Prepared rows after lane bundling.

For each `j` (prepared exponent index) multiply together all gates of a block, `L` positions
varying in block index. Thus save in position count; one `L`-bit cable instead of `L` wires.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

namespace Seed

open scoped Classical
open Scale (Dir)

variable {D : Type}

/-- Prepared sign table type. -/
abbrev Truth :=
  (Dir → Bool) → (Dir → Bool) → Bool → ZMod 2 → Bool → SignType

/-- Fixed gate parameters: truth table, block shifts along incoming directions, lane bit
index. -/
abbrev Params (c : Scale) := Truth × (Dir → Block c) × Fin c.dH

variable {c : Scale} (e : Dir ↪ D) (g : c.Prepared)

/-- Parameters by base. -/
def params (v : Fin g.n) : Params c :=
  (g.sign v, fun d => (split c (g.shift d ((g.step d).symm v))).2, g.coord v)

/-- Cable width (zero padded). -/
def size (c : Scale) (d : D) := if d ∈ Set.range e then L c else 0

/-- Gate also uses the one flag bit depending on `j`, and new lane. -/
def gate (p : Params c) (flag : Bool) (y : First c) : Gate D Unit where
  w a := size e c a.1
  sign u x :=
    ∏ b : Block c, (p.1 (fun d => bit c (x (e d, true)) (b + p.2.1 d))
      (fun d => bit c (x (e d, false)) b) (bit c (u ()) b)
      ((split c).symm (y, b) p.2.2) flag : ℤ)

/-- Prepared direction (arbitrary on padding). -/
def dir (d : D) : Dir := Function.invFun e d

/-- Forget block shifts (handled by gate); pad to direction set `D` with unused directions,
width zero. -/
def graph : Frame D (Fin g.n) (First c) where
  dart v a :=
    let d := dir e a.1
    if a.2 then
      let u := (g.step d).symm v
      (u, (split c (g.shift d u)).1)
    else (g.step d v, (split c (g.shift d v)).1)

variable (j : c.GraphIndex)

/-- Starting row at exponent. -/
def row : Row D (Fin g.n) (First c) Unit where
  graph := graph e g
  gate z := gate e (params g z.1) (g.flag z.1 j) z.2

lemma good : (row e g j).web.Good := by
  refine ⟨?_, fun z a => rfl⟩
  change (graph e g).Good
  rintro ⟨d, _ | _⟩ z <;> simp [Frame.send, rev, graph, ← add_assoc, lane_sq]

lemma small : (row e g j).Small := by
  intro z u x
  dsimp only [row, gate]
  rw [abs_prod]
  refine prod_le_one (fun _ _ => abs_nonneg _) fun b _ => ?_
  exact (show ∀ s : SignType, |(s : ℤ)| ≤ 1 by intro s; cases s <;> decide) _

/-- Unpack cables to prepared assignment. -/
def bits (x : Cable D (Fin g.n) (First c) → ℕ) : g.Cables :=
  fun v l d => bit c (x ((v, (split c l).1), e d)) (split c l).2

lemma inc (x z b d) :
    g.incoming (bits e g x) z.1 ((split c).symm (z.2, b)) d =
      bit c ((graph e g).feed x z (e d, true)) (b + (params g z.1).2.1 d) := by
  have h : dir e (e d) = d := Function.leftInverse_invFun e.injective d
  simp [Scale.Prepared.incoming, bits, Frame.feed, Frame.send, graph, h, params, add_comm z.2]

/-- Product over block indeed realized. -/
lemma at_block (airdata x z) :
    (((row e g j).gate z).sign ((lines g).ext (air airdata) z) ((row e g j).graph.feed x z) : ℚ) =
      ∏ b, (g.atCell (unlane c) airdata j (bits e g x) z.1 ((split c).symm (z.2, b)) : ℚ) := by
  dsimp only [row, gate]
  push_cast
  refine prod_congr rfl fun b _ => ?_
  rw [input, Scale.Prepared.atCell, funext (inc e g x z b)]
  have out : bits e g x z.1 ((split c).symm (z.2, b)) = fun d =>
      bit c ((graph e g).feed x z (e d, false)) b := by
    funext d; simp [bits, Frame.feed]
  rw [out]
  rfl

variable [Fintype D]

lemma sum_size (c : Scale) : ∑ d, size e c d = 6 * L c := calc
  _ = ∑ d ∈ univ.map e, size e c d := by
    symm
    refine sum_subset (subset_univ _) fun d _ h => ?_
    rw [size, if_neg]
    simpa using h
  _ = _ := by
    rw [sum_map]
    simp [size, Dir]

lemma load (z) : (row e g j).web.load z = 12 * L c := by
  rw [Fabric.load, sum_port]
  dsimp only [Row.web, row, gate]
  rw [sum_size]
  omega

lemma W : (row e g j).web.W = g.n * (Fintype.card (First c) * (6 * L c)) := by
  simp [Fabric.W, row, Row.web, gate, sum_size, mul_assoc]

lemma reindex : Reindex (row e g j).input univ (bits e g) where
  maps _ _ := mem_univ _
  inj x hx y hy eq := by
    funext ⟨z, d⟩
    have hx' := mem_page.mp hx (z, d)
    have hy' := mem_page.mp hy (z, d)
    dsimp only [Row.width, row, Row.web, gate, size] at hx' hy'
    by_cases h : d ∈ Set.range e
    · rw [if_pos h] at hx' hy'
      obtain ⟨d, rfl⟩ := h
      have hbits : bit c (x (z, e d)) = bit c (y (z, e d)) := by
        funext b
        simpa [bits] using congrFun (congrFun (congrFun eq z.1) ((split c).symm (z.2, b))) d
      rw [← bit_ok c hx', ← bit_ok c hy', hbits]
    · rw [if_neg h, pow_zero] at hx' hy'
      omega
  card := by
    rw [Row.card_input, W, card_univ,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_congr (split c).toEquiv]
    rw [← pow_mul, ← pow_mul]
    simp [Block, L, Dir, mul_comm, mul_left_comm, mul_assoc]

/-- Row value equals prepared coefficient by reindexing. -/
theorem eval (x) :
    ((row e g j).eval ((lines g).ext (air x)) : ℚ) = g.coeff (unlane c) x j := by
  rw [Row.eval, Scale.Prepared.coeff]
  push_cast
  apply (reindex e g j).sum
  intro w _
  simp_rw [at_block]
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun v _ => ?_
  have t := Equiv.prod_comp (split c).symm.toEquiv
    (fun l => (g.atCell (unlane c) x j (bits e g w) v l : ℚ))
  rw [Fintype.prod_prod_type] at t
  exact t

lemma card_truth : Nat.card Truth ≤ 2 ^ ⌜65536⌝ := by
  unfold Truth Dir
  simp only [Nat.card_fun, Nat.card_fin, card_sign]
  simp only [Nat.card_eq_fintype_card, ZMod.card,
    Fintype.card_bool]
  rw [show (2 : ℕ) ^ 6 = 64 by decide]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 64)
   have q3 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.L ((((3 ^ 2) ^ 2) ^ 2) ^ 64)) (Int.ofNat 64) (Int.ofNat 1) rfl
   have q4 := Oom.fuse_cancel _ _ _ _ _ _ q3 (Oom.L (((((3 ^ 2) ^ 2) ^ 2) ^ 64) ^ 64)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q5 := Oom.fuse_both _ _ _ _ _ _ q4 Oom.dotU (Int.ofNat 0) (Int.ofNat 65536) (Int.negSucc 1023) (@Eq.refl ℤ (Int.negSucc 65535))
   have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
   have q7 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L ((3 ^ 2) ^ 2)) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q8 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L (((3 ^ 2) ^ 2) ^ 2)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 15))
   have q10 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (3 ^ 2)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
   have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 3) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q14 := Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 3 rfl 2 (@Eq.refl Bool true)))
   have q15 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 3) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (3 ^ 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 1) rfl
   have q18 := Oom.fuse_neg _ _ _ _ _ _ q17 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q14
   have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 5)
   have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (3 ^ 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 0) rfl
   have q22 := Oom.fuse_neg _ _ _ _ _ _ q21 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q23 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (3 ^ 2)) (Oom.dot (Int.ofNat 2) (Oom.L 3) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (3 ^ 2)) Oom.dotZ))) _ q10 q18 q22
   have q24 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (3 ^ 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
   have q26 := Oom.fuse_pos _ _ _ _ _ _ q25 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q23)
   have q27 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (3 ^ 2)) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L ((3 ^ 2) ^ 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 7))
   have q30 := Oom.fuse_neg _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q26
   have q31 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 9)
   have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 (Oom.L ((3 ^ 2) ^ 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.negSucc 0) (Int.ofNat 8) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 8))
   have q34 := Oom.fuse_neg _ _ _ _ _ _ q33 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q35 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L ((3 ^ 2) ^ 2)) (Oom.dot (Int.ofNat 2) (Oom.L (3 ^ 2)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) (Oom.L ((3 ^ 2) ^ 2)) Oom.dotZ))) _ (@Oom.Laws.L_powRow_up _ _ _ rfl 2 rfl rfl) q30 q34
   have q36 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L ((3 ^ 2) ^ 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.negSucc 7) (Int.ofNat 8) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q38 := Oom.fuse_pos _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q35)
   have q39 := Oom.fuse_neg _ _ _ _ _ _ q9 rfl rfl rfl false false q38
   have q40 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 17)
   have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L (((3 ^ 2) ^ 2) ^ 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.negSucc 0) (Int.ofNat 16) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 16))
   have q43 := Oom.fuse_neg _ _ _ _ _ _ q42 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q44 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (((3 ^ 2) ^ 2) ^ 2)) (Oom.dot (Int.ofNat 2) (Oom.L ((3 ^ 2) ^ 2)) Oom.dotZ)))) (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (((3 ^ 2) ^ 2) ^ 2)) Oom.dotZ))) _ (@Oom.Laws.L_powRow_up _ _ _ rfl 2 rfl rfl) q39 q43
   have q45 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (((3 ^ 2) ^ 2) ^ 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.negSucc 15) (Int.ofNat 16) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q47 := Oom.fuse_pos _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q44)
   have q48 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.L (((3 ^ 2) ^ 2) ^ 2)) (Int.ofNat 64) (Int.ofNat 1) rfl
   have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.L ((((3 ^ 2) ^ 2) ^ 2) ^ 64)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 1024) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 1023))
   have q51 := Oom.fuse_neg _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q47
   have q52 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1025)
   have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L ((((3 ^ 2) ^ 2) ^ 2) ^ 64)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.negSucc 0) (Int.ofNat 1024) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1024))
   have q55 := Oom.fuse_neg _ _ _ _ _ _ q54 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q56 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L ((((3 ^ 2) ^ 2) ^ 2) ^ 64)) (Oom.dot (Int.ofNat 64) (Oom.L (((3 ^ 2) ^ 2) ^ 2)) Oom.dotZ)))) (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L ((((3 ^ 2) ^ 2) ^ 2) ^ 64)) Oom.dotZ))) _ (@Oom.Laws.L_powRow_up _ _ _ rfl 64 rfl rfl) q51 q55
   have q57 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L ((((3 ^ 2) ^ 2) ^ 2) ^ 64)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.negSucc 1023) (Int.ofNat 1024) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q59 := Oom.fuse_pos _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q56)
   have q60 := Oom.fuse_neg _ _ _ _ _ _ q5 rfl rfl rfl false false q59
   have q61 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 65537)
   have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 (Oom.L (((((3 ^ 2) ^ 2) ^ 2) ^ 64) ^ 64)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.negSucc 0) (Int.ofNat 65536) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 65536))
   have q64 := Oom.fuse_neg _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   have q68 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q69 := Oom.fuse_left _ _ _ _ _ _ q68 (Oom.L (2 ^ shield 65536)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L (((((3 ^ 2) ^ 2) ^ 2) ^ 64) ^ 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.negSucc 65535) (Int.ofNat 65536) (@Eq.refl ℤ (Int.ofNat 65536))
   have q72 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 65536))
   have q73 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 65535) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 65536)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 65536)))
   have q74 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V (shield 65536)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 65536) (Int.negSucc 65535) (Int.ofNat 0) rfl
   have q76 := Oom.fuse_pos _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q73
   have q77 := Oom.fuse_left _ _ _ _ _ _ q68 (Oom.V (shield 65536)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 (Oom.L (2 ^ shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.negSucc 65535) (Int.ofNat 65536) (@Eq.refl ℤ (Int.ofNat 65536))
   have q80 := Oom.fuse_neg _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q76
   have q81 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 65536)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 65536)) Oom.dotZ)))) _ q72 q80
   have q82 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (2 ^ shield 65536)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 65536) (Int.negSucc 65535) (Int.ofNat 0) rfl
   have q84 := Oom.fuse_pos _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q81)
   have q85 := Oom.fuse_neg _ _ _ _ _ _ q71 rfl rfl rfl true true q84
   have q87 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (((((3 ^ 2) ^ 2) ^ 2) ^ 64) ^ 64)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 65536) (Int.negSucc 65535) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q91 := fun (q1 : Nat.lt (2 ^ shield 65536) (((((3 ^ 2) ^ 2) ^ 2) ^ 64) ^ 64)) => have q67 := (fun (q65 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (((((3 ^ 2) ^ 2) ^ 2) ^ 64) ^ 64)) (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ shield 65536)) Oom.dotZ)))) => And.left (@Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q65) :); have q86 := (Oom.FM.Forward.toHolds _ _
     (Oom.FM.Forward.lift1 _ _ q67 q85) :); have q89 := (Oom.fuse_pos _ _ _ _ _ _ q88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero q86 :);
     (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (((((3 ^ 2) ^ 2) ^ 2) ^ 64) ^ 64)) (Oom.dot (Int.ofNat 64) (Oom.L ((((3 ^ 2) ^ 2) ^ 2) ^ 64)) Oom.dotZ)))) (Oom.Miss false (Oom.dot
        (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (((((3 ^ 2) ^ 2) ^ 2) ^ 64) ^ 64)) Oom.dotZ))) _ (@Oom.Laws.L_powRow_up _ _ _ rfl 64 rfl rfl) q60 q64 q89 :)
   exact Nat.le_of_not_gt q91)

end OAI.NumberTheory.HeckeWeil.Flats.Press.Seed
