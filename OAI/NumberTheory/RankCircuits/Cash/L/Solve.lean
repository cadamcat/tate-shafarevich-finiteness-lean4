-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Cash.L.Box

/-!
Finite-domain CDCL solver.

At a trail node:
* Propagate finite relations on current domains (union-of-boxes constraints).
* Communicate results (excluding disequalities) to LP. Restore feasibility,
  probe for LP consequences. Only weak propagation needed; we have clause
  learning.
* Check for sign model (evaluate in LP solution; a very weak heuristic).
* Split to address violations. Also keep activity per variable.
* On conflict, derive learned conflict clause (using first UIP),
  analyze backtrack level.

We use the LP to help propagation, for conflict reasons and for an actual
model. This is *not* assigning all signs and checking against LP at the end.
-/








































