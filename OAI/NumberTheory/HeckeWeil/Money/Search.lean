-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Money.Lin

/-!
# Conflict-driven proof search

The search alternates:

1. Forward chain facts using known rules. (A fact is a linear constraint;
   a rule a Horn clause.) Enforce the facts in simplex.
2. Given a feasible simplex model, find a rule violated by it and assert all
   premises of that rule, as decisions if necessary. They agree with this model;
   asserting the conclusion then rules out the model.
3. Given a conflict, syntactic or from simplex, learn a rule and backjump.
   We use a variant of 1-UIP, allowing out-of-order levels.

The trail carries the implication graph. Each fact has a level given by the
decision-stack depth for decisions (positive), or the maximum level of its
dependencies for propagations (or zero for none). When backtracking, we
erase facts at higher levels only. So we need to handle late low-level
propagations; but level still completely describes retention through search.
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Money

theorem relax (a b : ℝ) : a < b → a ≤ b := le_of_lt
theorem refuteLe (a b : ℝ) : (a ≤ b → False) → b < a := lt_of_not_ge
theorem refuteLt (a b : ℝ) : (a < b → False) → b ≤ a := le_of_not_gt
theorem badPair (x y : ℝ) : x < y → y ≤ x → False := fun h => not_le.mpr h
/-- Identity wrapper used on learned lemmas (to avoid β-reducing lemma application). -/
theorem protectCut (p : Prop) (h : p) : p := h











































end OAI.NumberTheory.HeckeWeil.Money
