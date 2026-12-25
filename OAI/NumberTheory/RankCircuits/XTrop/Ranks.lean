-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.XTrop.LP
public import OAI.NumberTheory.RankCircuits.XTrop.Cuts

/-!
Solve cut constraints on the scales.

Find a total preorder of scales (including the constant-scale bottom).
Each cut gives: a scale is at most (or strictly below) the maximum of
some others (bottom is implicitly in this maximum).

Kahn style:
* Determine largest possible cohort at the top of the preorder.
* Remove them, and cuts about comparison to (a maximum including) them.
* Repeat to construct as few layers as possible.

If stuck, no remaining scale can be at the top of what remains.
In the proof term we take the maximum G of some scales (roots),
prove more scales are bounded by G (marks), and then
that each root is actually strictly below G.
-/












