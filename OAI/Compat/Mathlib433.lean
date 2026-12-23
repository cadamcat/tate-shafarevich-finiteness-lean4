-- Added for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import Mathlib.Tactic.GCongr.CoreAttrs

/-! Mathlib attributes that OpenAI's proofs rely on and that Mathlib added after v4.33.1. -/

-- Mathlib #43505 (2026-09-08): `Nat.pow_le_pow_right` has side condition `0 < n`, which `gcongr`
-- discharges by `positivity`, unlike the side condition `1 ≤ a` of the general `pow_le_pow_right₀`.
attribute [gcongr high] Nat.pow_le_pow_right
