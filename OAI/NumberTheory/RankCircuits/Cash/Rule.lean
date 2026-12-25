-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Cash.Build

/-!
The simple `cash_rule` attribute for extending the tactic.

Keys are syntactic: head symbol of the left hand side, plus optionally
head symbol of its last argument. Matching itself is by unification at
`.instances` transparency. In particular this intentionally does not
have `simp`'s handling of definitional variants.
-/
















