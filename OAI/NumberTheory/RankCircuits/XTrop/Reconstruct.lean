-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Trop.Cdcl

/-!
Proof reconstruction from CDCL, based on `Tropic.Cdcl`, with extra
abstraction for term sharing. Aim that a recursively reused subproof
isn't nested under lambdas in the caller. That way, after abstracting
more variables (like theorem arguments), the subproof has the same
offset at all uses.
-/


















