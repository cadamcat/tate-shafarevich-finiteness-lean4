-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Read
public import OAI.NumberTheory.EllipticRank.XTR.Music.Stack

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

open Music

variable {G : Scale} [Big G] {k : HX.Sig G}

/-- Stackable solution test. -/
def transcript (C : HX G k) (p : Concert) : Flux.Template C where
  N := Note p
  emit := emit
  penalty u := fine (decode u)
  legal_emit := legal_emit
  legal_penalty := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Music.legal_fine J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app
    (Plot.app (legal_decode J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
  stack := by
    intro _ _ _ h _ lu _ e
    exact ⟨emit_put h e lu, fine_put h e lu⟩
  lift := printed_lift p

theorem reads (C : HX G k) (p : Concert) : Reads p (transcript C p) := by
  intro V u lu d cost _ _ _ y ly unit h
  exact Music.read lu (zero_lt_one.trans_le d) cost ly unit h

omit [Big G] in
/-- The stackable-test theorem. -/
theorem sheet_music : SheetMusic := by
  intro S m _ C p
  have : Big S := ⟨m⟩
  exact ⟨_,reads C p⟩
