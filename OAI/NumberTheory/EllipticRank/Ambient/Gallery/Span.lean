-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Cable
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Reservations
public import OAI.NumberTheory.EllipticRank.Ambient.Showpiece
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Basin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run) [PrismAPI] [z.toPlayhouse.OffBook]

/-- Axis (raw section zone; will have good properties through master width).
Image along the first input spool of a cube cable. -/
def axis (x : ℝˢ) : z.C.Zone z.String :=
  (z.cable (z.cubeKey x)).image z.pull

theorem legal_axis : Legal z.axis := by unfold axis; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J) (legal_auto (Sock z) J)) (legal_auto (String z) J)) (Plot.app (legal_cable z J)
                                          (Plot.app (Playhouse.legal_cubeKey z.toPlayhouse J) ‹Plot x›))) (legal_auto (pull z) J)

abbrev liner : Liner true z.base where
  v x := z.axis (min z.bar (max 0 x))
  legal_v := by exact fun I => plot_fun fun J r x a => Plot.app (legal_axis z J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (Playhouse.bar z.toPlayhouse)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty 0) J) ‹Plot x›))))
  den := ⊥
  le _ := bot_le

abbrev sheets : Sheets true := ⟨z.base,z.liner⟩

lemma axis_strip {x} (h : z.cfg.Strip x) : z.sheets.v x = z.axis x := by
  change z.axis (min z.bar (max 0 x)) = _
  rw [max_eq_right h.1,min_eq_right (show x ≤ z.bar from h.2)]

lemma axis_width {x} (h : z.cfg.Width x) : z.sheets.v x = z.axis x :=
  z.axis_strip h.strip

/-- Facts about sections as zones. -/
class Starry : Prop where
  dims {x} : z.Size x → (z.axis x).dim = z.base.unit * z.G.res x
  widen {x y} : z.Size x → z.Size y → x ≤ₐ[z.G.v] y → z.axis x ≤ z.axis y
  sheath {k} {f : Advert z.toPlayhouse} :
    f.Fit → f.Print k → ∀ a, (z.cable k).image (z.spool a) ≤ z.axis (f.width a)

export Starry (dims widen sheath)

abbrev plates (p : Printing z.sheets) : Plates true := ⟨z.sheets,p⟩

/-- Sections target (see Ambient/Sections). -/
def Span :=
  z.Starry ∧
  (∃ a : ScopeLaw (t := z.sheets) z.motor, Canopy a.action StageSize.rolls) ∧
  ∃ p : Printing z.sheets, SectionPage (z.plates p)

end Run

end OAI.NumberTheory.EllipticRank.Casting
