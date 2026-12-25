-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Fold

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

variable {m : Mill z} {α : Type*} {X : m.C.Obj}

/-- Single-noise cost. -/
def costOne (N U : X.Sub) :=
  charge m U + m.lip * U.travel N

theorem legal_costOne : Legal (@costOne z m) := by unfold costOne; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Scale.legal_add J_2) (Plot.app (Plot.app
                                                     (legal_charge J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)) (Plot.app (Plot.app
  (Scale.legal_mul J_2) (legal_auto m.lip J_2)) (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_travel J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
  (plot_id J_2))))) ‹Plot x_2›) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))

/-- Cost quote restricted to cuts of a given layout. -/
structure Solo (a : Mold m α) (N : a.carrier.Sub) (v : z.G.R) : Prop where
  upper (x) : v ≤ costOne N (a.cut x) + m.δ * charge m (a.cut x)
  lower : ∃ x, costOne N (a.cut x) ≤ v

/-- Legal quotation on layout-restricted cuts for noise with PP recipe. -/
def Board (r : Pool z) (a : Mold m α) :=
  ∀ {T : NSA.Obj.{0}} {N : T → a.carrier.Sub} (d : ∀ t, Shade r (N t)),
    Legal N → Legal d → ∃ v : T → z.G.R, Legal v ∧ ∀ t, Solo a (N t) (v t)
