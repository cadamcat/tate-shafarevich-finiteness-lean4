-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Money.Bridge

/-!
# Bags

The idea of a bag is a (signed, scaled) sum of terms with a (possibly
conditional) nonnegativity constraint from value-space linear reasoning.
If this constraint applies, positive contributions (credits) must
compensate for negative contributions (debts).

Bags are just a heuristic for finding relevant bridge violations.
For instance if, in such a bag, log prices say that a single debt
dwarfs all the credits, look for a violated bridge comparing this debt
to one of the credits. Bags are computed by approximate projection: we
allow combinations even of conditionally active rows, and retain only
approximate coefficients; not checking the constraint itself, just using
bag structure to guide violation search.
-/





















-- relaxed bag-guided comparisons as fallback

