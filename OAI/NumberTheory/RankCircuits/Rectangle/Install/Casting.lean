-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: install on a fair Boat. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Port
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Basket
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Radar
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Shine
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Hoist
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Arc

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

/-- New hot operations. -/
abbrev stencil : Printing z.toSheets :=
  { z.printing with
    Y s p a := (z.hull s p a).obj
    ey := z.launch
    resY := z.clipHull
    radY := z.radar

    permit := z.permits
    fly := z.carry
    cost s p m := z.unit * z.wharf s p m

    Y₂ s p := (z.hull₂ s p).obj
    ey₂ := z.launch₂
    ver₂ := z.upright₂
    res₂ := z.clipHull₂
    tray := z.basket
    pour := z.drain

    Lens s t p := (z.glass s t p).obj
    lo := z.sightLo
    hi := z.sightHi
    focus := z.shrinkGlass
    beam := z.shine

    cut := z.snip
    arc := z.lunar

    legal_Y := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Stage.legal_obj J_2) (Plot.app (Plot.app (Plot.app (legal_hull z J_2) (Plot.app (Plot.asLegal ‹NSA.Plot x› J_2)
      (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹NSA.Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹NSA.Plot x_2›)
    legal_ey := by exact fun I => legal_launch z I
    legal_resY := by exact fun I => legal_clipHull z I
    legal_radY := by exact fun I => legal_radar z I
    legal_fly := by exact fun I => legal_carry z I
    legal_cost := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Scale.legal_mul J_2) (legal_auto (Chassis.unit z.toChassis) J_2)) (Plot.app (Plot.app (Plot.app
      (Params.legal_wharf z.toParams J_2) (Plot.app (Plot.asLegal ‹NSA.Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹NSA.Plot x_1› J_2) (Plot.app
      (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹NSA.Plot x_2›)
    legal_Y₂ := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Stage.legal_obj J_1) (Plot.app (Plot.app (legal_hull₂ z J_1) (Plot.app (Plot.asLegal ‹NSA.Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
      (plot_id J_1)))) ‹NSA.Plot x_1›)
    legal_ey₂ := by exact fun I => legal_launch₂ z I
    legal_ver₂ := by exact fun I => legal_upright₂ z I
    legal_res₂ := by exact fun I => legal_clipHull₂ z I
    legal_tray := by exact fun I => legal_basket z I
    legal_pour := by exact fun I => legal_drain z I
    legal_Lens := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Stage.legal_obj J_2) (Plot.app (Plot.app (Plot.app (legal_glass z J_2) (Plot.app (Plot.asLegal ‹NSA.Plot x› J_2)
      (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹NSA.Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹NSA.Plot x_2›)
    legal_lo := by exact fun I => legal_sightLo z I
    legal_hi := by exact fun I => legal_sightHi z I
    legal_focus := by exact fun I => legal_shrinkGlass z I
    legal_beam := by exact fun I => legal_shine z I
    legal_cut := by exact fun I => legal_snip z I
    legal_arc := by exact fun I => legal_lunar z I

  }

/-- Plates with these operations. -/
abbrev press := z.hoist z.stencil

lemma mild {x y : ℝˢ} (h : x ≤ₐ[z.sharp.v] y) : x ≤ₐ[z.G.v] y := z.sharp_eq ▸ h

lemma mildEq {x y : ℝˢ} (h : x =ₐ[z.sharp.v] y) : x =ₐ[z.G.v] y := z.sharp_eq ▸ h

variable {z} {s : Slot} {p : HPrime} {a b : Mode} {A : z.localMat p}

lemma flies_iff : z.press.Flies s p a b A ↔ z.Visa s a b A := z.permits_spec ..

end Boat
end OAI.NumberTheory.RankCircuits.Square
