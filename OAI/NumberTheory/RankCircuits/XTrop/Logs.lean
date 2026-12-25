-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.XTrop.Ranks

/-!
Log LP: as in trop, find lexicographic weights for terms, subject
to multiplicative identities and magnitude comparisons, or certify
impossibility. Here LP levels tied to an ordering of all scales;
extract learned constraints (cuts) on their relative orders,
any of which can often be reused. All levels in one lexicographic LP.
-/





















