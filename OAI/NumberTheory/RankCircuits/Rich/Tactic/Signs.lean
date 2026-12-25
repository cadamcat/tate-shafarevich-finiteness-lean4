-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Arithmetic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA



namespace RichRules

variable {G : Scale} {a b : G.R}

theorem sub_nn (h : a ≤ b) : 0 ≤ b - a := sub_nonneg.mpr h
theorem neg_np (h : 0 ≤ a) : -a ≤ 0 := neg_nonpos.mpr h
theorem neg_nn (h : a ≤ 0) : 0 ≤ -a := neg_nonneg.mpr h
theorem inv_nn (h : 0 ≤ a) : 0 ≤ a⁻¹ := inv_nonneg.mpr h
theorem inv_p (h : 0 < a) : 0 < a⁻¹ := inv_pos.mpr h


theorem neg_p (h : a < 0) : 0 < -a := neg_pos.mpr h
theorem neg_n (h : 0 < a) : -a < 0 := neg_neg_of_pos h
