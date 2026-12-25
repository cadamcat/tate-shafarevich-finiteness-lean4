-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Money.Parse

/-!
# Scope selection heuristic

Model inputs as hyperedges on term nodes. Try to use a small subproblem
near the focus (the goal and any explicit arguments). Prefer facts
connecting already relevant atoms, and extend through low-degree nodes.
-/

















