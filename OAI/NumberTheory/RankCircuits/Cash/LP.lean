-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Cash.Build

/-!
Incremental sparse simplex for linear inequalities between polynomials (treated as
linear forms in moments). We also do objective minimization for probing/implied-sign
propagation.

Maintain a basis of constraints held tight, completed to full rank by "free" moments
fixed at 0, and store its sparse inverse both by row and by column. (We don't maintain
the full tableau.) Homogeneity: strict constraints get lower bound 1.
-/

























