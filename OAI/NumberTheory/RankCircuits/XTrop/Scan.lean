-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Trop.Parse
public import OAI.NumberTheory.RankCircuits.Cash.Frontend
public import OAI.NumberTheory.RankCircuits.XTrop.Adapter
public import OAI.NumberTheory.RankCircuits.XTrop.Label

/-!
Expression parser for xtrop; here, basic operations.

Parts of the parser are unchanged from Trop/Parse. This choice is to
let us have an extended parser for combining with Cash, without
perturbing a stable tactic high in the dependency graph.
-/





























