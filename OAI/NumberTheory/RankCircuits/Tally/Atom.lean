-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Tally.Normal

/-!
# Pushing sums inward
-/

public section
namespace OAI.NumberTheory.RankCircuits.Tally.Engine

universe u v

theorem argEq {K : Type u} {ι : Sort v} (S : (ι → K) → K) (f g : ι → K)
    (h : ∀ i, f i = g i) : S f = S g :=
  congrArg S (funext h)












end OAI.NumberTheory.RankCircuits.Tally.Engine
