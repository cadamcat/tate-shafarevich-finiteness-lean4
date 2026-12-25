-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Trop.Builder


/-!
A small incremental CDCL core for `trop`.
Theory plugins add certified clauses and suggest splits.
Proof reconstruction traverses the used portion of the learned-clause DAG.
-/























-- Call only between saturation phases.




















