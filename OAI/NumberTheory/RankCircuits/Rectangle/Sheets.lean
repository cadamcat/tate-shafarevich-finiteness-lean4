-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lanes
public import OAI.NumberTheory.RankCircuits.HX.RollOps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

/-- Vertical sheets. -/
structure Liner (plain : Bool) (z : Chassis) where
  /-- Numerator -/
  v : ℝˢ → z.C.Zone z.w
  legal_v : Legal v
  /-- Denominator, relevant only when not plain. -/
  den : z.C.Zone z.w := ⊥
  le (x) : den ≤ v x := by exact bot_le

/-- Section family on lane wire.
If `plain = true`, use trivial denominator; otherwise we can work on a
quotient (as in rebasing). -/
structure Sheets (plain : Bool) extends Chassis where
  liner : Liner plain toChassis

namespace Sheets
variable {plain : Bool} (z : Sheets plain)

abbrev v := z.liner.v
abbrev den : z.C.Zone z.w := Bool.rec (motive := fun _ => z.C.Zone z.w) z.liner.den ⊥ plain
abbrev den₂ (p : HPrime) : z.H.Zone z.w :=
  Bool.rec (motive := fun _ => z.H.Zone z.w) (z.red₂ p z.liner.den) ⊥ plain

theorem den_le (x) : z.den ≤ z.v x := by
  cases plain
  · exact z.liner.le x
  · exact bot_le

theorem red_den (p : HPrime) : z.red₂ p z.den = z.den₂ p := by
  cases plain
  · rfl
  · exact z.Q.red_bot p

theorem den₂_le (p : HPrime) (x) : z.den₂ p ≤ z.red₂ p (z.v x) := by
  rw [← red_den]
  exact z.Q.red_mono p (z.den_le x)

/-- Cold section -/
abbrev V (x : ℝˢ) : z.C.Obj := ⟨z.w, z.v x, z.den, z.den_le x⟩

/-- Cold slot -/
abbrev X (s : Slot) := z.V s.mu

/-- Double-bar hot section -/
abbrev V₂ (x : ℝˢ) (p : HPrime) : z.H.Obj :=
  ⟨z.w, z.red₂ p (z.v x), z.den₂ p, z.den₂_le p x⟩

/-- Where to start slicing -/
abbrev film (x : ℝˢ) (p : HPrime) := (z.V₂ x p).rollIm (z.B/2)

/-- Hot section (middle window at the prime). -/
@[implicit_reducible] def Vy (x : ℝˢ) (p : HPrime) :=
  ((z.film x p).obj.rollIm z.B).quo

/-- Slice -/
def slice (x : ℝˢ) (p : HPrime) : (z.film x p).obj ⟶ₕ z.Vy x p :=
  ((z.film x p).obj.rollIm z.B).proj

theorem legal_v : Legal z.v := z.liner.legal_v
theorem legal_den₂ : Legal z.den₂ := by
  cases plain
  · change Legal (fun p => z.red₂ p z.liner.den); exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Chassis.legal_red₂ z.toChassis J) ‹Plot x›) (legal_auto (Chassis.w z.toChassis) J)) (legal_auto z.liner.den J)
  · change Legal (fun _ : HPrime => (⊥ : z.H.Zone z.w)); exact fun I => plot_fun fun J r x a => legal_auto ⊥ J

theorem legal_V : Legal (z.V) := by unfold V; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J) (legal_auto (Chassis.w z.toChassis) J)) (Plot.app (legal_v z J) ‹Plot x›)) (legal_auto (den z) J))
                                      (plot_proof fun i => den_le z (x i))
theorem legal_X : Legal (z.X) := by unfold X; exact fun I => plot_fun fun J r x a => Plot.app (legal_V z J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) ‹Plot x›))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
  (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) ‹Plot x›))))))
theorem legal_V₂ : Legal (z.V₂) := by unfold V₂; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J_1) (legal_auto (Chassis.w z.toChassis) J_1)) (Plot.app (Plot.app
                                        (Plot.app (Chassis.legal_red₂ z.toChassis J_1) ‹Plot x_1›) (legal_auto (Chassis.w z.toChassis) J_1)) (Plot.app (legal_v z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                        (plot_id J_1)))))) (Plot.app (legal_den₂ z J_1) ‹Plot x_1›)) (plot_proof fun i => den₂_le z (x_1 i) (x (ieval r i)))
theorem legal_film : Legal (z.film) := by unfold film; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Obj.legal_rollIm J_1) (Plot.app (Plot.app (legal_V₂ z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1)
                                            (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (legal_auto (Params.B z.toParams / 2) J_1)
theorem legal_Vy : Legal (z.Vy) := by unfold Vy; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Obj.Sub.legal_quo J_1) (Plot.app (Plot.app (Obj.Sub.legal_obj J_1) (Plot.app (Plot.app (legal_V₂ z J_1)
                                        (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (legal_film z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                        (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (Plot.app (Plot.app (Obj.legal_rollIm J_1) (Plot.app (Plot.app (Obj.Sub.legal_obj J_1) (Plot.app (Plot.app (legal_V₂ z J_1) (Plot.app
  (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (legal_film z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)))
  (legal_auto (Params.B z.toParams) J_1))
theorem legal_slice : Legal (z.slice) := by unfold slice; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Obj.Sub.legal_proj J_1) (Plot.app (Plot.app (Obj.Sub.legal_obj J_1) (Plot.app (Plot.app
                                              (legal_V₂ z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (legal_film z J_1) (Plot.app
                                              (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (Plot.app (Plot.app (Obj.legal_rollIm J_1) (Plot.app (Plot.app (Obj.Sub.legal_obj J_1) (Plot.app
  (Plot.app (legal_V₂ z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (legal_film z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
  (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (legal_auto (Params.B z.toParams) J_1))

end Sheets
end OAI.NumberTheory.RankCircuits.Square
