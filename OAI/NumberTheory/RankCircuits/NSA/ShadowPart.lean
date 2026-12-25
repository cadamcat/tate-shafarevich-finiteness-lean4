-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.StdPart

public section
namespace OAI.NumberTheory.RankCircuits.NSA

namespace ShadowPart

open EmbedStd (up)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
variable {x y : K} {a b : ℝ}

/-- Relation using an exact representative. -/
@[expose] def Sharp (x : K) (a : ℝ) : Prop := x = up a

namespace Sharp

lemma weaken (h : Sharp x a) : HasSt x a := by
  rw [h]
  exact HasSt.of_up a

lemma std_atom (a : ℝ) : Sharp (std a) a := rfl
lemma residue_atom (g : Scale) (a : ℝ) : Sharp (g.ofReal a) a := rfl

variable (K) in
lemma atom (a : ℝ) : Sharp (up a : K) a := rfl

-- True parameter to enable instance inference through the last explicit argument
variable (K) in
lemma zero (_ : True) : Sharp (0 : K) (0) := by
  rw [Sharp, EmbedStd.zero]
variable (K) in
lemma one (_ : True) : Sharp (1 : K) (1) := by
  rw [Sharp, EmbedStd.one]
variable (K) in
lemma ofNat (n : ℕ) [n.AtLeastTwo] (_ : True) : Sharp (ofNat(n) : K) (ofNat(n)) := by
  rw [Sharp, EmbedStd.ofNat]
variable (K) in
lemma natCast (n : ℕ) : Sharp (↑n : K) (↑n) := by
  rw [Sharp, EmbedStd.natCast]
variable (K) in
lemma intCast (n : ℤ) : Sharp (↑n : K) (↑n) := by
  rw [Sharp, EmbedStd.intCast]
variable (K) in
lemma ratCast (n : ℚ) : Sharp (↑n : K) (↑n) := by
  rw [Sharp, EmbedStd.ratCast]
lemma neg (h : Sharp x a) : Sharp (-x) (-a) := by
  rw [Sharp, EmbedStd.neg, h]
lemma inv (h : Sharp x a) : Sharp (x⁻¹) (a⁻¹) := by
  rw [Sharp, EmbedStd.inv, h]
lemma abs (h : Sharp x a) : Sharp (|x|) (|a|) := by
  rw [Sharp, EmbedStd.abs, h]
lemma add (h : Sharp x a) (k : Sharp y b) : Sharp (x+y) (a+b) := by
  rw [Sharp, EmbedStd.add, h, k]
lemma mul (h : Sharp x a) (k : Sharp y b) : Sharp (x*y) (a*b) := by
  rw [Sharp, EmbedStd.mul, h, k]
lemma sub (h : Sharp x a) (k : Sharp y b) : Sharp (x-y) (a-b) := by
  rw [Sharp, EmbedStd.sub, h, k]
lemma div (h : Sharp x a) (k : Sharp y b) : Sharp (x/y) (a/b) := by
  rw [Sharp, EmbedStd.div, h, k]
lemma pow (h : Sharp x a) (n : ℕ) : Sharp (x^n) (a^n) := by
  rw [Sharp, EmbedStd.pow, h]
lemma min (h : Sharp x a) (k : Sharp y b) : Sharp (min x y) (min a b) := by
  rw [Sharp, EmbedStd.min, h, k]
lemma max (h : Sharp x a) (k : Sharp y b) : Sharp (max x y) (max a b) := by
  rw [Sharp, EmbedStd.max, h, k]

lemma eq (h : Sharp x a) (k : Sharp y b) : a = b ↔ x = y := by rw [h,k,EmbedStd.eq]
lemma le (h : Sharp x a) (k : Sharp y b) : a ≤ b ↔ x ≤ y := by rw [h,k,EmbedStd.le]
lemma lt (h : Sharp x a) (k : Sharp y b) : a < b ↔ x < y := by rw [h,k,EmbedStd.lt]

end Sharp


lemma div (h : HasSt x a) (k : Sharp y b) : HasSt (x/y) (a/b) := by
  simp_rw [div_eq_mul_inv]
  exact h.mul k.inv.weaken

lemma imp {p p' q q' : Prop} (h : p ↔ p') (k : q ↔ q') : (p → q) ↔ (p' → q') :=
  imp_congr h k

end ShadowPart
























end OAI.NumberTheory.RankCircuits.NSA
