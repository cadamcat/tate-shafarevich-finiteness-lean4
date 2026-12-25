-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# A little (strict) linear arithmetic engine

For the cost/exponent bookkeeping in our proof of the Euclidean flats theorem.
Cylindrical search with resolution/FM conflict learning.
Proof-producing, no reliance on solver correctness/completeness. Proofs are
resolution-style:

* A literal expresses an affine form being nonnegative or positive; a clause is
  a disjunction.
* Learn a clause using a "pivot" literal q of our choice. In the left parent, transform
  literals by adding an appropriate multiple of ¬q, and in the right by q.
  Then take union. The result holds whichever way the pivot goes.

More specifically, working along an order of the variables:

* Bucket clauses by their top variable x (highest index occurring with nonzero
  coefficient).
* Seek a solution: trail assigning the variables in order. At x, try to choose it
  maximizing (or minimizing, symmetrically) among values satisfying the bucket:
  + Tentative value from just those clauses imposing an upper bound
    (up to open/closed semantics, allowing unbounded).
  + If this works, assign x and continue.
  + Otherwise there's a clause giving the upper bound, and another clause there
    whose lower direction literals conflict with the bound. From these learn
    either a stricter upper bound (conditional on the trail so far) or a clause
    in strictly earlier variables violated along the trail (backtrack).

Think of this also as doing complete projection (like Fourier–Motzkin) lazily:
starting at the last variable one could project, bucket by bucket, through
conflicts of this form.

See also Forward for a significant simplification heuristic.
-/

namespace OAI.NumberTheory.HeckeWeil.Flats.Oom

noncomputable section

public def dotZ : ℝ := 0
public def dotU : ℝ := 1
public def dot (k : Int) (x y : ℝ) : ℝ := k * x + y

public def Holds (strict : Bool) (p : ℝ) : Prop :=
  if strict then p > 0 else p ≥ 0

public theorem dot_eq (k : Int) (x y : ℝ) : dot k x y = k * x + y := by
  unfold dot; rfl
public theorem dotZ_eq : dotZ = 0 := by
  unfold dotZ; rfl
public theorem dotU_eq : dotU = 1 := by
  unfold dotU; rfl

public def Miss (s : Bool) (p : ℝ) : Prop := ¬Holds s p

public theorem miss_false (p : ℝ) : Miss false p ↔ p < 0 := by simp [Miss, Holds]
public theorem miss_true (p : ℝ) : Miss true p ↔ p ≤ 0 := by simp [Miss, Holds]

public def Fuse (a b c : Int) (p q r : ℝ) : Prop :=
  a * p + b * q = c * r

public theorem fuse_nil (a b c : Int) : Fuse a b c dotZ dotZ dotZ := by
  simp [Fuse, dotZ]

public theorem fuse_both (a b c : Int) (p q r : ℝ) (hf : Fuse a b c p q r)
    (x : ℝ) (k l m : Int) (he : a * k + b * l = c * m) :
    Fuse a b c (dot k x p) (dot l x q) (dot m x r) := by
  have h : (a : ℝ) * k + (b : ℝ) * l = (c : ℝ) * m := by exact_mod_cast he
  unfold Fuse at *
  unfold dot
  linear_combination hf + x * h

public theorem fuse_cancel (a b c : Int) (p q r : ℝ) (hf : Fuse a b c p q r)
    (x : ℝ) (k l : Int) (he : a * k + b * l = 0) :
    Fuse a b c (dot k x p) (dot l x q) r := by
  simpa [dot] using fuse_both a b c p q r hf x k l 0 (by simpa using he)

public theorem fuse_left (a b c : Int) (p q r : ℝ) (hf : Fuse a b c p q r)
    (x : ℝ) (k m : Int) (he : a * k = c * m) :
    Fuse a b c (dot k x p) q (dot m x r) := by
  simpa [dot] using fuse_both a b c p q r hf x k 0 m (by simpa using he)

public theorem fuse_right (a b c : Int) (p q r : ℝ) (hf : Fuse a b c p q r)
    (x : ℝ) (l m : Int) (he : b * l = c * m) :
    Fuse a b c p (dot l x q) (dot m x r) := by
  simpa [dot] using fuse_both a b c p q r hf x 0 l m (by simpa using he)

public theorem holds_mul (s : Bool) (p : ℝ) {a : ℝ} (ha : 0 < a) : Holds s (a * p) ↔ Holds s p := by
  cases s <;> simp [Holds, mul_pos_iff_of_pos_left ha, mul_nonneg_iff_of_pos_left ha]

private theorem holds_add {s t : Bool} {p q : ℝ} (h : Holds s p) (k : Holds t q) :
    Holds (s || t) (p + q) := by
  cases s <;> cases t <;> simp_all [Holds] <;> linarith

private theorem pos {n : Int} (h : decide (0 < n) = true) : (0 : ℝ) < n := by
  exact_mod_cast of_decide_eq_true h

public theorem fuse_pos (a b c : Int) (p q r : ℝ) (hf : Fuse a b c p q r)
    (ha : decide (0 < a) = true) (hc : decide (0 < c) = true)
    (hb : decide (0 < b) = true) (s t : Bool)
    (hr : Miss (s || t) r) (hq : Holds t q) : Miss s p := by
  intro hp
  apply hr
  rw [← holds_mul _ _ (pos hc), ← hf]
  exact holds_add ((holds_mul _ _ (pos ha)).2 hp) ((holds_mul _ _ (pos hb)).2 hq)

public theorem fuse_neg (a b c : Int) (p q r : ℝ) (hf : Fuse a b c p q r)
    (ha : decide (0 < a) = true) (hc : decide (0 < c) = true)
    (hb : decide (0 < -b) = true) (s t : Bool)
    (hr : Miss (s || !t) r) (hq : Miss t q) : Miss s p := by
  intro hp
  apply hr
  have h : Holds (!t) (-q) := by cases t <;> simpa [Holds, Miss] using hq
  have h' := (holds_mul _ _ (pos hb)).2 h
  rw [Int.cast_neg, neg_mul_neg] at h'
  rw [← holds_mul _ _ (pos hc), ← hf]
  exact holds_add ((holds_mul _ _ (pos ha)).2 hp) h'

public theorem miss_zero : Miss true (dot 0 dotU dotZ) := by simp [Miss, Holds, dot, dotZ]
public theorem miss_neg (s : Bool) (k : Int) (hk : decide (k < 0) = true) :
    Miss s (dot k dotU dotZ) := by
  have := of_decide_eq_true hk
  cases s <;> simp [Miss, Holds, dot, dotU, dotZ, this, this.le]

public theorem pivot (s : Bool) (p : ℝ)
    (left : Miss s p → False) (right : Holds s p → False) : False := left right

end

public theorem weaken (s t : Bool) (a b : Int) (x : ℝ)
    (h : decide (if !s && t then a < b else a ≤ b) = true)
    (k : Miss t (dot b dotU x)) : Miss s (dot a dotU x) := by
  intro e; apply k
  have le : dot a dotU x ≤ dot b dotU x := by
    simpa [dot, dotU] using show a ≤ b from by
      have hh := of_decide_eq_true h
      split at hh <;> omega
  cases s <;> cases t
  · exact le_trans e le
  · have lt : dot a dotU x < dot b dotU x := by simpa [dot, dotU] using h
    exact lt_of_le_of_lt e lt
  · exact (lt_of_lt_of_le e le).le
  · exact lt_of_lt_of_le e le


-- Helps share proof subterms: pass parent proofs as arguments instead of
-- inserting them under all the binders in a step.
public theorem combine (a b c : Prop) (f : a → b → c) (x : a) (y : b) : c := f x y

namespace FM







-- For equal linear part: p dominates in disjunction.



























-- Cancel the top variable if possible with ¬q or q, as appropriate for the side.




-- Cuts partition a copy of ℚ oriented in the preferred-maximizing direction
-- (so we aim for the positive-most solution).
-- A cut (v,incl) denotes x≤v ("incl"), x<v if not.


-- or right of this











end FM
end OAI.NumberTheory.HeckeWeil.Flats.Oom
