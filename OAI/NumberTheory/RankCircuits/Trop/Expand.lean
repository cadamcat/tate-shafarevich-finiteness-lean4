-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Trop.Operations
public import OAI.NumberTheory.RankCircuits.Trop.Dag

/-!
Optional expression expansion. We generate sparse linear relations among
terms and auxiliary monomials in terms. These relations are meant to let
the linear solver see ring identities. This isn't saturation under
multiplication; users can add term hints when they want, for example, to
transport an equality along a product.
-/

set_option autoImplicit true

namespace OAI.NumberTheory.RankCircuits.Tropic.Expand

public section

variable (k : Kit) (x y z t r v : k.K)

theorem insOne : 1*x = x := one_mul _
theorem insNil : x*1 = x := mul_one _
theorem insSwap (h : x*t = v) : x*(y*t) = y*v := by rw [← h, mul_left_comm]
theorem insComm : x*y = y*x := mul_comm _ _

theorem root (h : x*y = z) (g : x*y = v) : z = v := h.symm.trans g

theorem add (h : x+y = z) (hx : x*t = r) (hy : y*t = v) :
    r+v = z*t := by rw [← hx, ← hy, ← h, add_mul]

theorem sub (h : z+y = x) (hx : x*t = r) (hy : y*t = v) :
    z*t+v = r := by rw [← hx, ← hy, ← h, add_mul]

theorem mul (h : x*y = z) (hy : y*t = r) (hx : x*r = v) :
    z*t = v := by rw [← h, mul_assoc, hy, hx]

theorem scale (n m : Nat) (h : n • z = m • x) (hx : x*t = v) :
    n • (z*t) = m • v := by
  simp only [nsmul_eq_mul] at *
  rw [← mul_assoc, h, mul_assoc, hx]

end




















end OAI.NumberTheory.RankCircuits.Tropic.Expand
