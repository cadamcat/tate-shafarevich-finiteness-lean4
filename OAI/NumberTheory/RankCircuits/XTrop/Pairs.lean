-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.XTrop.Augment

/-!
Select products of factors to use, based on monomials touched.

Imagine seeking a certificate by summing signed multiples of products
with known signs or sufficiently small magnitude. A cancelling sum.
We'll roughly try to make products available if needed to cancel some
monomial in their expansion...

Start with monomials occurring in the input. If a pair's product expansion
touches one of them at full degree (or at lower degree, at higher settings)
we may add it, and then any of its monomials.

Also, to help with inverses:
* If a factor touches a denominator, we may suggest multiplying by it,
  and some other heuristics (see Augment).
* Given the inverse u of a polynomial p, activated on p nonzero we can
  reduce moments containing LM(p)*u. We follow (some) such reductions
  while exploring monomials.
-/























