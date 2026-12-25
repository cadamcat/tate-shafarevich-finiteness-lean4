-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Money.Bags

/-!
# Theory oracle

Find one violated splitter at an LP model. First try the static theory.
If satisfied and logs enabled: try bridge violations in order of relevance,
starting with tropical bag violations. We can charge some rough search work
for more expensive scans.
-/













