-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Mist.Lift
public import OAI.NumberTheory.RankCircuits.Mist.Lower
public import OAI.NumberTheory.RankCircuits.Mist.Trigger
public import OAI.NumberTheory.RankCircuits.Trop.Canon

/-! Parser for mist. Also draws on patterns of Trop.Parse. -/

@[expose] public noncomputable def OAI.NumberTheory.RankCircuits.Mist.kit : OAI.NumberTheory.RankCircuits.Tropic.Kit := {K := ℝ}
































