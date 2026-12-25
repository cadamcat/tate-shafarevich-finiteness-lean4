-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

/-!
# A sparse incremental simplex for `money`

Constraints and solutions for the input are homogeneous. A strict row `v > 0`
is imposed as `v ≥ 1` (rescale solutions; no issue since finitely many rows).
Slack columns for equations are suspended; conflict certificates include them.

## Dictionary invariants (intended; proof search heuristic)

One slack variable per input constraint: defined equal to the linear form `v`.
Each has a lower bound `0` (or `1` for strict); for equations it's also
an upper bound. A slack can be out of bounds if basic.

As usual each basic variable is expressed in terms of the nonbasic variables
as a homogeneous linear form (`Row`). We have "suspended" columns:
nonbasic slacks of equations, which can never move from zero. Their contributions
to the row are stored lazily (`trace`). The other columns are "live".

A basic slack never depends on a nonbasic original variable. If a new input constraint
would introduce such a dependency, pivot immediately (such an entering column doesn't
occur in other slack rows). The feasibility check pivots only on slack-for-slack.
-/






























