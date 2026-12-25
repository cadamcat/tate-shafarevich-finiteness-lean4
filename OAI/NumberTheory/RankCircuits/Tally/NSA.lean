-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Tally
public import OAI.NumberTheory.RankCircuits.Tally.NSAOps

/-!
# Tally for NSA sums

Import this file for the instances, tactics and `Legal` side discharger.
-/

public section

namespace OAI.NumberTheory.RankCircuits.Tally.Engine

open NSA Growth

theorem strict_prob {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (0 : K) < 1 := zero_lt_one


















end OAI.NumberTheory.RankCircuits.Tally.Engine
