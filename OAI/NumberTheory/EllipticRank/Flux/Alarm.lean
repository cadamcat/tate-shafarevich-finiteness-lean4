-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Rated
public import OAI.NumberTheory.EllipticRank.Flux.Tiny

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

variable {G : Scale} {N : NSA.Obj.{0}} [Testable N]
open Classical

/-- Maximum together with base level. -/
def alarm (base : G.R) (f : N → G.R) :=
  if h : ∃ i, ∀ j, f j ≤ f i then max base (f h.choose) else base

theorem alarm_le {base e : G.R} {f : N → G.R} (l : Legal f) :
    alarm base f ≤ e ↔ base ≤ e ∧ ∀ i, f i ≤ e := by
  unfold alarm; split
  next h =>
    rw [max_le_iff]
    exact and_congr Iff.rfl ⟨fun b i => (h.choose_spec i).trans b,fun b => b _⟩
  next h =>
    exact ⟨fun k => ⟨k, fun i => letI : Nonempty N := ⟨i⟩; (h l.exists_max).elim⟩,And.left⟩

theorem legal_alarm : Legal (alarm (G := G) (N := N)) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Scale.R G), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → NSA.Obj.El N → Scale.R G), Plot x_1 → Plot fun i => alarm (x i) (x_1 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1
    (fun j => x (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun P b lb f lf => (?_ : Plot fun i => alarm (b i) (f i))
  cases isEmpty_or_nonempty N
  · simpa [alarm]
  obtain ⟨y,ly,t⟩ := lf.asLegal.choose_max (by exact fun I => plot_fun fun J r x a => legal_auto N J)
  have e i : alarm (b i) (f i) = max (b i) (f i (y i)) := by
    have h := alarm_le (base := b i) (lf.legal i) (e := alarm (b i) (f i)) |>.mp le_rfl
    exact le_antisymm ((alarm_le (lf.legal i)).mpr
      ⟨le_max_left ..,fun _ => (t i _).trans (le_max_right ..)⟩) (max_le h.1 (h.2 _))
  simp only [e]
  exact Plot.app (Plot.app (Scale.legal_max P) lb) (Plot.app lf (Plot.app (ly P) (plot_id P)))
