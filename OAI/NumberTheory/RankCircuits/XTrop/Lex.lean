-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.XTrop.Alias
public import OAI.NumberTheory.RankCircuits.XTrop.Logs

/-!
Exact linear theory on signed valuations (different from Logs,
theory of multiplicative constraints on the valuations).

Each expression is a linear combination of moments. As in trop,
LP at one magnitude level will detect violated tropical constraints
from (possibly non-obvious) rational linear dependencies.

Given tentative valuation of each bridge term, we can process magnitude
levels in descending order:
* all lower terms must be zero on this level;
* terms here should be nonzero of the required sign (if given);
* higher terms are free.

We use the lexicographic solver in LP to test all levels at once.
And also try a weaker condition where we don't pin all lower terms
(just a subset in view, and for others keep sign requests).
The point is to get clauses forcing promotions -- like tropical-geometry
"bend" conditions -- and sometimes choosing among many available
clauses is crucial.

The solver needn't achieve completeness, but here's supporting intuition.
Once sign choices are made so that all nonzero-flagged terms have either
a sign or are completely agnostic (and have no essential sign splits),
we can wonder about a pseudo-solution:
  evaluate moments linearly in an ordered ℚ-vector space,
  e.g. lex tuples of rationals, and ask that sign and valuation
  (first nonzero index in the tuple) of evaluations of all terms
  are mutually consistent (and consistent with the log solver),
  and with the multiplicative statements of all included pairs.
If LPs don't exhibit a witness, we might hope such evaluations exist:
the level requests can serve to realize a suitable evaluation.
Terms with required sign are taken care of. For nonzero terms with
no required sign (and ignoring special equations), one could perturb on that level without violating
strict sign requests to also arrange nonzero value; this needs
the linear span test with isolate.

Practical details:
* Some terms at the end are special equations: these play no role
  bridging theories, we don't bother about their tentative value.
* Tableau built directly from sparse moment vectors; we use a
  variable that's a multiple of a moment as the coordinate for
  that moment if available.
* In partial assignments, think of not-marked-nonzero terms as
  tentatively zero.
-/
















