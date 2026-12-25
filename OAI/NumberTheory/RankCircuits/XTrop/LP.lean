-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Trop.Tableau

/-!
Sparse incremental simplex.

Variables obey homogeneous linear equations over ℚ. A typical solve requests
each variable zero or lying in the positive or negative halfline
(strict or not), or free. We return a solution or a witnessing linear
dependence.

We generalize to a finite lexicographic hierarchy. At each level the
requests have the same format, and bounds can only *weaken* on subsequent
levels (ignoring the strict bit). The strict bit shifts the origin to ±1
(at that level). Any variable, if it differs from its origin, has to
differ the right way (or be free) at the first level where they differ.
If a variable has sign requested at a level, all more significant
requests on it are of that sign or stricter (equality request), so
this behaves like a lex sign request truncated to that level.
A conflict witnesses infeasibility already in a single level's requests.
See Lex and Logs.

Tableau rows (indexed by their basic variables) are equations ∑ cᵢxᵢ=0
with integer coefficients. We keep sign and incidence masks.
Nonbasic variables sit at the origin. Like dual simplex: try to fix
a basic variable violating its bound by pivoting; find eligible pivots
from coefficient signs and request data at the violating level
(no ratio test).
-/











































