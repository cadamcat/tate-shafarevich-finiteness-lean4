-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Wealth
public import OAI.NumberTheory.RankCircuits.Flags.Covered
public import OAI.NumberTheory.RankCircuits.Flags.Flag

/-!
# Compactness of subspaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

/-- Optimizer property for rich penalties on subspaces.

OAI.NumberTheory.EllipticRank: no compact cover assumption as in the seed.
This class is just a wrapper around FullStock. Keeping the
Compact interface for downstream elaboration (including to
avoid widespread term & instance search changes). -/
class Compact {G : Scale} {kx : Sig G} (C : HX G kx) : Prop extends C.FullStock where

variable {G : Scale} {kx : Sig G} {C : HX G kx} {I : NSA.Obj}

theorem detectable_sub (X : I → C.Obj) (hX : Legal X) :
    Detectable G (fun i => (X i).Sub) := by
  refine ⟨fun _ U V => U.leak V + V.leak U, by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Scale.legal_add J_2) (Plot.app (Plot.app (Plot.app
                                                 (Obj.Sub.legal_leak J_2) (Plot.app (hX J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app
                                                 (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_leak J_2) (Plot.app (hX J_2) (Plot.app
                                                 (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) ‹Plot x_2›) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                                 (legal_ieval_const r_1 J_2) (plot_id J_2)))), fun i U V => ?_⟩
  rw [add_eq_zero_iff_of_nonneg (U.leak_nonneg V) (V.leak_nonneg U)]
  rw [Obj.Sub.leak_eq_zero, Obj.Sub.leak_eq_zero]
  exact le_antisymm_iff.symm

end OAI.NumberTheory.RankCircuits.HX
