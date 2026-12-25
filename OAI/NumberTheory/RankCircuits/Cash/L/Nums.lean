-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Cash.L.Law
import OAI.NumberTheory.RankCircuits.Cash.Field

/-! Numerical lemmas for log bounds and rational multiplicative dependencies. -/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Cash.L

open Proof

attribute [local instance] Setup.f Setup.o

universe u

variable {K : Type u} [Setup K]
local instance : IsStrictOrderedRing K := Setup.h

variable [Law K]
open Law (log)

theorem assemble (x y t l m n : K)
    (a : Link x l) (b : Link y m)
    (px : Holds .gt x) (py : Holds .gt y)
    (h : MulOK x y t) (g : AddOK l m n) :
    Link t n := by
  unfold MulOK at h
  unfold Link at *
  subst t
  rw [Law.prod x y (ne_of_gt px) (ne_of_gt py), a, b, g]

theorem ratio (x y t l m n : K)
    (a : Link x l) (b : Link y m)
    (pt : Holds .gt t) (py : Holds .gt y)
    (h : MulOK t y x) (g : Diff l m n) :
    Link t n := by
  unfold MulOK at h
  unfold Link at *
  subst x
  rw [diffEq g, ← a, Law.prod t y (ne_of_gt pt) (ne_of_gt py), b, add_sub_cancel_right]

noncomputable def cn (n : Nat) : K := leaf ⟨n,0,0⟩ eps
noncomputable def boundQ (p d : Nat) : K := leaf ⟨p,0,d⟩ eps

theorem log2Upper (m d : K) (h : Link (cn 2) m)
    (g : Diff (boundQ 69314719 99999999) m d) :
    Holds .gt d := by
  unfold Link at h
  rw [diffEq g, ← h, cn, ← normNat]
  apply sub_pos.mpr
  simp [boundQ, leaf, val, eps]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 69314717)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99999997)
   have q5 := @instIsStrictOrderedRing_oAI_2 K qi1
   have q6 := @normAtom K ({ f := Setup.f, o := Setup.o, h := q5 }) (log 2)
   have q7 := @Rules.div_rule K ({ f := Setup.f, o := Setup.o, h := q5 }) 69314719 (99999999 + 1)
   have q8 := @normNat K ({ f := Setup.f, o := Setup.o, h := q5 }) 69314719
   have q9 := @normNat K ({ f := Setup.f, o := Setup.o, h := q5 }) 99999999
   have q10 := @normOne K ({ f := Setup.f, o := Setup.o, h := q5 })
   have q11 := @aLeaf K ({ f := Setup.f, o := Setup.o, h := q5 }) eps (⟨99999999, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) rfl
   have q12 := @epsL K ({ f := Setup.f, o := Setup.o, h := q5 }) eps
   have q13 := mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨1, 0, 99999999⟩) (⟨1, 0, 0⟩) q12 rfl
   have q14 := invConst _ _ _ (normAdd _ _ _ _ _ q9 q10 q11) q13
   have q15 := mLeaf _ _ _ (⟨69314719, 0, 0⟩) (⟨1, 0, 99999999⟩) (⟨69314719, 0, 99999999⟩) q12 rfl
   have q16 := @cLeaf K ({ f := Setup.f, o := Setup.o, h := q5 }) eps (⟨69314719, 0, 99999999⟩) (⟨0, 69314719, 99999999⟩) rfl
   have q17 := normNeg _ _ _ (Eq.trans q7 (normMul _ _ _ _ _ q8 q14 q15)) q16
   have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99999998)
   have q20 := @Rules.div_rule K ({ f := Setup.f, o := Setup.o, h := q5 }) 69314719 100000000
   have q21 := @normNat K ({ f := Setup.f, o := Setup.o, h := q5 }) 100000000
   have q22 := normMul _ _ _ _ _ q8 (invConst _ _ _ q21 q13) q15
   have q23 := @cLeaf K ({ f := Setup.f, o := Setup.o, h := q5 }) (pre (log 2) 1 eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := @aj K ({ f := Setup.f, o := Setup.o, h := q5 }) (leaf ⟨69314719, 0, 99999999⟩ eps) (leaf ⟨0, 1, 0⟩ (pre (log 2) 1 eps))
   have q25 := normSub _ _ _ _ _ (Eq.trans q20 q22) (normNeg _ _ _ q6 q23) q24
   have q26 := certify Kind.gt _ _ _ q25 (And.right (@Law.two K Setup.f Setup.o qi2))
   have q28 := fun (q1 : @Not (@LT.lt K _ (log 2) (69314719 / (99999999 + 1)))) => have q18 := (certify Kind.ge _ _ _ (normSub _ _ _ _ _ q6 q17 (@ajs K _ _ _)) (@negLT K _ _ _ q1) :); have q27 := (hadd _ _ _ _ _ q18 q26
     (@both K _ _ _ _ _ _ _ _ (@cLeaf K _ _ _ _ rfl) q23 (@azl K _ _)) :); (hfalse q27 :)
   exact Classical.byContradiction q28)

theorem log2Lower (m d : K) (h : Link (cn 2) m)
    (g : Diff m (boundQ 34657359 49999999) d) :
    Holds .gt d := by
  unfold Link at h
  rw [diffEq g, ← h, cn, ← normNat]
  apply sub_pos.mpr
  simp [boundQ, leaf, val, eps]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 34657357)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 49999997)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q5 := @instIsStrictOrderedRing_oAI_2 K qi1
   have q6 := @Rules.div_rule K ({ f := Setup.f, o := Setup.o, h := q5 }) 34657359 (49999999 + 1)
   have q7 := @normNat K ({ f := Setup.f, o := Setup.o, h := q5 }) 34657359
   have q8 := @normNat K ({ f := Setup.f, o := Setup.o, h := q5 }) 49999999
   have q9 := @normOne K ({ f := Setup.f, o := Setup.o, h := q5 })
   have q10 := @aLeaf K ({ f := Setup.f, o := Setup.o, h := q5 }) eps (⟨49999999, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50000000, 0, 0⟩) rfl
   have q11 := @epsL K ({ f := Setup.f, o := Setup.o, h := q5 }) eps
   have q12 := mLeaf _ _ _ (⟨50000000, 0, 0⟩) (⟨1, 0, 49999999⟩) (⟨1, 0, 0⟩) q11 rfl
   have q13 := mLeaf _ _ _ (⟨34657359, 0, 0⟩) (⟨1, 0, 49999999⟩) (⟨34657359, 0, 49999999⟩) q11 rfl
   have q14 := normMul _ _ _ _ _ q7 (invConst _ _ _ (normAdd _ _ _ _ _ q8 q9 q10) q12) q13
   have q15 := @normAtom K ({ f := Setup.f, o := Setup.o, h := q5 }) (log 2)
   have q16 := @cLeaf K ({ f := Setup.f, o := Setup.o, h := q5 }) (pre (log 2) 1 eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := @aj K ({ f := Setup.f, o := Setup.o, h := q5 }) (leaf ⟨34657359, 0, 49999999⟩ eps) (leaf ⟨0, 1, 0⟩ (pre (log 2) 1 eps))
   have q18 := normSub _ _ _ _ _ (Eq.trans q6 q14) (normNeg _ _ _ q15 q16) q17
   have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 69314716)
   have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99999998)
   have q21 := @Rules.div_rule K ({ f := Setup.f, o := Setup.o, h := q5 }) 69314718 100000000
   have q22 := @normNat K ({ f := Setup.f, o := Setup.o, h := q5 }) 69314718
   have q23 := @normNat K ({ f := Setup.f, o := Setup.o, h := q5 }) 100000000
   have q24 := mLeaf _ _ _ (⟨100000000, 0, 0⟩) (⟨1, 0, 99999999⟩) (⟨1, 0, 0⟩) q11 rfl
   have q25 := mLeaf _ _ _ (⟨69314718, 0, 0⟩) (⟨1, 0, 99999999⟩) (⟨34657359, 0, 49999999⟩) q11 rfl
   have q26 := normMul _ _ _ _ _ q22 (invConst _ _ _ q23 q24) q25
   have q27 := @cLeaf K ({ f := Setup.f, o := Setup.o, h := q5 }) eps (⟨34657359, 0, 49999999⟩) (⟨0, 34657359, 49999999⟩) rfl
   have q28 := normSub _ _ _ _ _ q15 (normNeg _ _ _ (Eq.trans q21 q26) q27) (@ajs K _ _ _)
   have q29 := certify Kind.gt _ _ _ q28 (And.left (@Law.two K Setup.f Setup.o qi2))
   have q31 := fun (q1 : @Not (@LT.lt K _ (34657359 / (49999999 + 1)) (log 2))) => have q30 := (hadd _ _ _ _ _ (certify Kind.ge _ _ _ q18 (@negLT K _ _ _ q1)) q29 (@both K _ _ _ _ _ _ _ _ q27 (@cLeaf K _ _ _ _ rfl) (@azl K _ _)) :);
     (hfalse q30 :)
   exact Classical.byContradiction q31)

def pow3 (x n : Nat) : Nat :=
  ((x^(n/4096))^64 * x^(n/64%64))^64 * x^(n%64)

theorem pow3_eq (x n : Nat) : pow3 x n = x^n := by
  unfold pow3
  rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
  congr 1
  omega

theorem log_pow (x : K) (hx : 0 < x) (n : Nat) :
    log (x^n) = n * log x := by
  induction n with
  | zero => rw [pow_zero, Law.one, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, Law.prod _ _ (pow_pos hx n).ne' hx.ne', ih, Nat.cast_succ, add_mul, one_mul]

theorem numCmp (x y a b : Nat) (l m s t d : K)
    (hx : Link (cn x) l) (hy : Link (cn y) m)
    (px : Holds .gt (cn x : K)) (py : Holds .gt (cn y : K))
    (hs : MulOK (cn a) l s) (ht : MulOK (cn b) m t)
    (e : Diff t s d)
    (k : Nat.ble (pow3 x a + 1) (pow3 y b)) :
    Holds .gt d := by
  have f (n : Nat) : (cn n : K) = n := (normNat n).symm
  simp only [Link, f, MulOK, Holds] at *
  rw [diffEq e, ← hs, ← ht, ← hx, ← hy, ← log_pow _ px, ← log_pow _ py]
  apply sub_pos.mpr
  apply Law.strict _ _ (pow_pos px _)
  rw [pow3_eq, pow3_eq] at k
  have z : ((x^a : Nat) : K) < ((y^b : Nat) : K) := Nat.cast_lt.mpr (Nat.le_of_ble_eq_true k)
  simpa using z
