-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Trop.Magnitude

/-!
Linear consistency check at a candidate assignment of valuations.

Uncommitted variables are provisionally zero (others satisfy their
sign constraints). Check compatibility with linear rows: at each
magnitude level, can the variables at this level be nonzero with the
required signs, setting lower levels to zero and larger levels free?

We use two types of conflict certificates:
* LP infeasible even ignoring nonvanishing on unknown-sign variables.
* Some variable forced to zero even ignoring sign constraints.

This suffices since finitely many proper hyperplanes cannot cover a
relatively open cone.

When potential conflicts compete, it can help to prioritize exact
conflicts (no magnitude comparisons needed), then conflicts that let
us draw a conclusion of the form "one of these terms occurring
directly in input magnitude constraints has to be larger".
-/








-- level 0 request: exact conflict.










