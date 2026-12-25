-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Mist.Rule
public import OAI.NumberTheory.RankCircuits.Trop.Operations
public import OAI.NumberTheory.RankCircuits.Trop.Problem

/-!
# Lowering inequalities for mist

For each parsed real expression we have an LP variable with signs, and
we can additionally ask for an LP variable for its log-abs. The two
views are coupled on explicit comparisons via the bridge clauses, which
split the order into sign literals with conditional order on logs. The
ordinary-scale linear equations can be pruned in multiplicative problems.
Here and in the search we reuse the sign/LRA infrastructure of trop.
-/



















































