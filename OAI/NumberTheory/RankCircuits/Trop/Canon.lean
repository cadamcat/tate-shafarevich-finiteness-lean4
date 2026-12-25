-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module


/-!
Heuristic atom bucketing by a syntactic signature up to shallow depth.
We then use defeq at instances transparency within a bucket. Like
`Lean.Meta.canon`, but try to account also for beta- and abbrev-reduction.
This matters e.g. for coercions, functions under sums, and trigger patterns.
-/









