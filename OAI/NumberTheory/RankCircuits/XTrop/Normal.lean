-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Trop.Operations
public import OAI.NumberTheory.RankCircuits.Cash.Lemmas
public import OAI.NumberTheory.RankCircuits.Trop.Dag
public import OAI.NumberTheory.RankCircuits.Cash.Build
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Realize variables of a Trop problem as sparse polynomials.
The linear-image argument needs no monomial indexing proof:
use Cash's Vec polynomial representation and cached addition and
multiplication certifiers on the actual expressions.
-/

set_option autoImplicit true

namespace OAI.NumberTheory.RankCircuits.Tropic.X

@[expose] public section

namespace NF

open Cash.Proof

variable (k : Kit)

abbrev setup : Setup k.K := ⟨k.field, k.order, k.strict⟩

attribute [local instance] setup

theorem one : (1:k.K) = leaf ⟨1,0,0⟩ eps := by simp [leaf,val,eps]

theorem atom (x : k.K) : x = leaf ⟨1,0,0⟩ (pre x 1 eps) := by simp [leaf,val,pre,eps]

theorem add (x y z a b c : k.K)
    (eq : x+y=z) (hx : x=a) (hy : y=b) (h : AddOK a b c) : z=c := by
  rw [← eq,hx,hy]; exact h

theorem sub (x y z a b c : k.K)
    (eq : z+y=x) (hx : x=a) (hy : y=b) (h : AddOK c b a) : z=c := by
  apply add_right_cancel (b:=y)
  rw [eq,hx,hy]; exact Eq.symm h

theorem mul (x y z a b c : k.K)
    (eq : x*y=z) (hx : x=a) (hy : y=b) (h : MulOK a b c) : z=c := by
  rw [← eq,hx,hy]; exact h

theorem scale (x y a b : k.K) (n m i j : Nat)
    (check : ((n+1)*(i+1) == m*(j+1)) = true)
    (eq : (n+1) • y = m • x) (hx : x = a)
    (h : MulOK (leaf ⟨i+1,0,j⟩ eps) a b) : y=b := by
  have c := congrArg (fun z : Nat => (z:k.K)) (eq_of_beq check)
  simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one,hx] at eq
  push_cast at c
  simp [MulOK,leaf,val,eps] at h
  rw [← h]
  apply mul_left_cancel₀ (show (n:k.K) + 1 ≠ 0 from (add_pos_of_nonneg_of_pos
      (Nat.cast_nonneg _) one_pos).ne')
  rw [eq,← mul_assoc,← mul_div_assoc,c,mul_div_cancel_right₀]
  exact (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos).ne'

theorem scaleZero (x y : k.K) (n : Nat)
    (eq : (n+1) • y = (0:Nat) • x) : y = 0 := by
  simp only [nsmul_eq_mul,Nat.cast_zero,zero_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

theorem powFirst (x : k.K) : x^(1:Nat)=x := pow_one _

theorem powDouble (x : k.K) (n : Nat) (u v : k.K)
    (e : x^n = u) (h : MulOK u u v) : x^(n+n)=v := by
  rw [pow_add,e]; exact h

theorem powStep (x : k.K) (n : Nat) (u v : k.K)
    (e : x^n = u) (h : MulOK u x v) : x^(n+1)=v := by
  rw [pow_succ,e]; exact h

theorem powEnd (x y : k.K) (n : Nat) (a b : k.K)
    (h : x^n = y) (hx : x = a) (p : a^n = b) : y = b := by rw [← h,hx,p]

end NF
end




























end OAI.NumberTheory.RankCircuits.Tropic.X
