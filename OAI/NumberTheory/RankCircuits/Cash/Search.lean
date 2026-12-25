-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Cash.LP

/-!
Heuristic proof search.

Main idea: pick a finite list of "factors", mainly subexpressions
in the problem. Saturate signs of these factors w.r.t. linear reasoning + rules:
square ≥ 0; can multiply two proven signed factors; can multiply a proven zero
factor by any factor. Often restrict to selected pairs of factors: important
heuristic that uses the monomial supports. There are also binary clauses (e.g.
for max). Use for propagation, also split with dependency backtracking. At final tier
can split factors on signs too.

We rarely have to run expensive sign probing to full saturation before a goal
is solved.

We work up through "tiers" of increasing effort to solve common problems more
quickly. The search can require some repetition across tiers. We reuse
information at root, but not within branches.
-/













































