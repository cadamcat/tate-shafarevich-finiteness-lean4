-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Money.Translate

/-!
# Parsing and extensions

This stage receives proof terms (for refutation), extracting a `Problem`.
`prop` parses propositions to find comparisons. `parse` moves both sides
of comparisons into the real term DAG via proof-producing reductions.
Some operations are translated by a rewrite and reparsing the RHS.
Unknown heads: treat as atoms; the sharing heuristic groups by head
and tries definitional equality.

See `Money.lean` for assumptions on inputs (including `money_add`
attributes) and limitations.
-/







































