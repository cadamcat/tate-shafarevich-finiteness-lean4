-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Money.Parse

/-!
# Data structures for theory instantiation

First take a small closure of the input terms, in particular introducing
`y * log x` for variable exponents. We also assign a log node (possibly already present)
to some terms, the "ports". Proof search is via an LP combining linear facts
with facts linear in the logs of these ports.
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Money

theorem absurdLe (a b : ℝ) : a ≤ b → b < a → False := fun h => not_lt.mpr h
theorem absurdLt (a b : ℝ) : a < b → b ≤ a → False := fun h => not_le.mpr h




























end OAI.NumberTheory.HeckeWeil.Money
