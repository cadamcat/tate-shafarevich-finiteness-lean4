-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Hatch
public import OAI.NumberTheory.EllipticRank.Rebase.Port
public import OAI.NumberTheory.EllipticRank.Rebase.Stitch
public import OAI.NumberTheory.EllipticRank.Rebase.Bind
public import OAI.NumberTheory.EllipticRank.QBar.Flat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

/-- Relation to rebased cold section, by stitching on common wire. -/
def rx (x) : Trace (z.V x) (b.sheets.V x) :=
  stitch (z.restrict b.U x) (b.sheets.den_le x)

/-- Relation to rebased hot double section, again stitching. -/
def rf₂ (x p) : Trace (z.V₂ x p) (b.sheets.V₂ x p) :=
  stitch (z.bind₂ b.U p x) (b.sheets.den₂_le p x)

/-- Middle-window relation via double: pull back to films, project via slices. -/
def rf (x p) : Trace (z.Vy x p) (b.sheets.Vy x p) :=
  ((b.rf₂ x p).on (z.film x p) (b.sheets.film x p)).off (z.slice x p) (b.sheets.slice x p)

theorem legal_rx : Legal b.rx := by unfold rx; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (fixed ℝ)) (a : Plot x) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                      (legal_stitch J) (Plot.app (Sheets.legal_V z.toSheets J) ‹Plot x›)) (Plot.app (Sheets.legal_v (sheets b) J) ‹Plot x›)) (legal_auto (Sheets.den (sheets b)) J)) (Plot.app (Plot.app
                                      (Sheets.legal_restrict z.toSheets J) (legal_auto b.U J)) ‹Plot x›)) (plot_proof fun (i : NSA.Obj.El ↑J) => (fun {z : Plates true} [Rooted z] (b : Span z) (x : NSA.Obj.El (fixed ℝ)) => Sheets.den_le
  (sheets b) x) b (x i))
theorem legal_rf₂ : Legal b.rf₂ := by unfold rf₂; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (fixed ℝ)) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                        (↑J_1 ⟶ᵢ ↑J)) (x_1 : NSA.Obj.El ↑J_1 → HPrime) (a : Plot x_1) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_stitch J_1) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_1) (Plot.app
                                        (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Chassis.legal_red₂ (sheets b).toChassis J_1) ‹Plot x_1›) (legal_auto
                                        (Chassis.w (sheets b).toChassis) J_1)) (Plot.app (Sheets.legal_v (sheets b) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Plot.app
                                        (Sheets.legal_den₂ (sheets b) J_1) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Plates.legal_bind₂ z J_1) (legal_auto b.U J_1)) ‹Plot x_1›) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                        (legal_ieval_const r J_1) (plot_id J_1))))) (plot_proof fun (i : NSA.Obj.El ↑J_1) => (fun {z : Plates true} [Rooted z] (b : Span z) (x : NSA.Obj.El (fixed ℝ)) (p : HPrime) => Sheets.den₂_le
  (sheets b) p x) b (x (ieval r i)) (x_1 i))
theorem legal_rf : Legal b.rf := by unfold rf; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Trace.legal_off J_1) (Plot.app (Plot.app
                                      (Sub.legal_obj J_1) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app
                                      (Sheets.legal_film z.toSheets J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_1) (Plot.app
                                      (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Sub.legal_obj J_1) (Plot.app (Plot.app (Sheets.legal_V₂ (sheets b) J_1) (Plot.app
                                      (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Sheets.legal_film (sheets b) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                      (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (Plot.app (Plot.app (Sheets.legal_Vy (sheets b) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                      (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Trace.legal_on J_1) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                      (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Sheets.legal_V₂ (sheets b) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                      (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (legal_rf₂ b J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app
                                      (Sheets.legal_film z.toSheets J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Sheets.legal_film (sheets b) J_1)
                                      (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (Plot.app (Plot.app (Sheets.legal_slice z.toSheets J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1)
                                      (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Sheets.legal_slice (sheets b) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
  (plot_id J_1)))) ‹Plot x_1›)

variable {x} (hx : z.Slim x)
include hx

theorem ax : Anchor (b.rx x) (z.restrict b.L x) (z.restrict b.U x) := by
  apply Anchor.mk_stitch
  · rw [z.zone_restrict,z.zone_restrict]
    change _ = _ ⊓ b.L
    rw [inf_comm _ b.L,← inf_assoc,inf_eq_left.mpr b.le]
  · rw [z.zone_restrict]
    change b.U ⊓ z.v (min z.ledge (max 0 x)) ⊔ b.L = _ ⊔ b.L
    rw [max_eq_right hx.1,min_eq_right hx.2]

theorem fx : Frames (b.rx x) (z.restrict b.L x) (z.restrict b.U x) :=
  (b.ax hx).frames

variable {p} (hp : z.Has p)
include hp

theorem af₂ : Anchor (b.rf₂ x p) (z.bind₂ b.L p x) (z.bind₂ b.U p x) := by
  have a := b.ax hx
  have u : z.height (z.restrict b.U x).zone = 0 := by
    rw [z.zone_restrict]
    exact z.Q.ht_zero_inf b.syncU.ht (z.ht_v _)
  apply Anchor.mk_stitch
  · rw [Plates.bind₂,Plates.bind₂,z.zone_onDouble,z.zone_onDouble,a.lo]
    exact z.Q.red_inf u b.syncL.ht hp
  · change z.red₂ p (b.sheets.v x) = _
    rw [Plates.bind₂,z.zone_onDouble,a.hi]
    exact z.Q.red_sup u b.syncL.ht hp

theorem ff₂ : Frames (b.rf₂ x p) (z.bind₂ b.L p x) (z.bind₂ b.U p x) :=
  (b.af₂ hx hp).frames

theorem slice :
    Frames (b.rf x p) (z.bind b.L p x) (z.bind b.U p x) ∧
    Ported (b.rf₂ x p) (b.rf x p) (z.slice x p) (b.sheets.slice x p) := by
  have v := z.free_V₂_dim hp x
  have u := b.syncU.free_bind₂ hp (z.slim_width hx)
  have h := b.ff₂ hx hp
  exact h.drip_frames (z.wrap_slice ..) (wrap_crop z.B_pos.le _) v u
    (h.roll_down (u.inf_rollIm v _))

theorem ff : Frames (b.rf x p) (z.bind b.L p x) (z.bind b.U p x) :=
  (b.slice hx hp).1

end Span

end OAI.NumberTheory.RankCircuits.Square
