-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.HeckeWeil.Flats.Oom.Rules
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Bounding maxima using hints

We use `peak` for maximum over a finite domain.
This file also has some general hints for the tactic, and the syntactic decomposition
(`form`) used in Engine.
-/

public section

namespace OAI.NumberTheory.HeckeWeil.Flats

universe u

/-- Maximum (on a finite domain, default zero). -/
@[expose] noncomputable def peak {α : Type u} (f : α → ℕ) : ℕ := ⨆ i, f i

theorem peak_le {α : Type u} {f : α → ℕ} {n : ℕ} (h : ∀ i, f i ≤ n) : peak f ≤ n :=
  ciSup_le' h

theorem le_peak {α : Type u} [Finite α] (f : α → ℕ) (i : α) : f i ≤ peak f :=
  le_ciSup (Set.finite_range f).bddAbove i

namespace Oom

theorem sum_bound {α : Type u} [Fintype α] (f : α → ℕ) :
    ∑ i, f i ≤ Nat.card α * peak f := by
  rw [Nat.card_eq_fintype_card]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => le_peak f i)

theorem fcard {α : Type u} [Fintype α] :
    Fintype.card α = Nat.card α := Nat.card_eq_fintype_card.symm


theorem card_bool : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]

theorem card_unit : Nat.card Unit = 1 := Nat.card_unique


theorem fin_lt {n : ℕ} (i : Fin n) : i.val < n := i.isLt

theorem ite_up (p : Prop) [Decidable p] (x y : ℕ) :
    (if p then x else y) ≤ max x y := by split <;> omega

theorem ite_lower (p : Prop) [Decidable p] (x y : ℕ) :
    (if p then x else y) ≥ min x y := by split <;> omega

namespace Push

variable (x y X Y : ℕ)

theorem cLog (h : x ≤ X) : Nat.clog 2 x ≤ Nat.clog 2 X := Nat.clog_monotone _ h

theorem add (h : x ≤ X) (k : y ≤ Y) : x + y ≤ X + Y := Nat.add_le_add h k
theorem mul (h : x ≤ X) (k : y ≤ Y) : x * y ≤ X * Y := Nat.mul_le_mul h k
theorem maxi (h : x ≤ X) (k : y ≤ Y) : max x y ≤ max X Y := by omega
theorem mini (h : x ≤ X) (k : y ≤ Y) : min x y ≤ min X Y := by omega

theorem sub (h : x ≤ X) : x - y ≤ X - y := by omega
theorem sub' (h : x ≤ X) : x - y ≤ X := by omega
theorem div (h : x ≤ X) : x / y ≤ X / y := Nat.div_le_div_right h
theorem div' (h : x ≤ X) : x / y ≤ X := le_trans (Nat.div_le_self ..) h
theorem pow (h : x ≤ X) : x ^ y ≤ X ^ y := Nat.pow_le_pow_left h y
theorem pow' (h : x ≤ X) (k : y ≤ Y) : x ^ y ≤ max 1 (X ^ Y) := by
  apply le_trans (pow x y X h)
  rcases X.eq_zero_or_pos with rfl | hp
  · cases y <;> simp
  exact le_trans (Nat.pow_le_pow_right hp k) (le_max_right ..)

end Push












-- Push an upper bound through all active peak binders at once.






-- Bound x using syntax and hints until we get an expression not using any of
-- the active peak binders; return a fact. We can bound even through nested peaks.
-- If needed, fall back on peak itself over the relevant indices.
--
-- Order can matter, as we follow one chain of hints.




end Oom
end OAI.NumberTheory.HeckeWeil.Flats
