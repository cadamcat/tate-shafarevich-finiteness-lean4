-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Trop.Operations
public import OAI.NumberTheory.RankCircuits.XTrop.Normal

/-!
Support for pair generation. Add variables for products of existing
variables ("factors"), with both polynomial representations and
multiplicative constraints.

If there is a lot of noise it can be important to pick these carefully!

We take one representative up to scaling. We can also augment
with a few new factors such as x-y for x²-y², or a product of
denominators.
-/

namespace OAI.NumberTheory.RankCircuits.Tropic.X

public theorem clearEq (k : Kit) (x y z : k.K) (h : x⁻¹=y)
    (n : ¬ Good k false false x) : Good k false false ((x*y-1)*z) :=
  show (x*y-1)*z = 0 from by rw [← h, mul_inv_cancel₀ n, sub_self, zero_mul]































end OAI.NumberTheory.RankCircuits.Tropic.X
