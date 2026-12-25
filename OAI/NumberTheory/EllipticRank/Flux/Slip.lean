-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Alarm
public import OAI.NumberTheory.EllipticRank.Flux.Template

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

/-- A candidate delivery in the actual power. -/
abbrev Slip (p : Job m) (t : Template m.C) (I : NSA.Obj.{0}) [z.G.Small I] :=
  Σ s : (p.V.pow I).Sector, t.N → s.obj.Sub

namespace Slip
variable {t : Template m.C} (x : p.Slip t I)

theorem browsable : Browsable (p.Slip t I) :=
  ((Browsable.sector _).prod (Browsable.cuts (p.V.pow I) t.N)).via (hg := by exact fun I_1 => plot_fun (α := fun i => Obj.Sector (Obj.pow p.V I) × (NSA.Obj.El t.N → Obj.Sub (Obj.pow p.V I))) (β := fun i x => (s : Obj.Sector
                                                                               (Obj.pow p.V I)) × (NSA.Obj.El t.N → Obj.Sub (Obj.Sector.obj s))) fun J r x a => plot_sigma_mk (α := fun i => Obj.Sector (Obj.pow p.V I))
                                                                               (S := Space.prod m.C.zoneSpace m.C.zoneSpace) (T := Space.hom (internalSpace Dyn) m.C.zoneSpace) (γ := fun i s => NSA.Obj.El t.N → Obj.Sub (Obj.Sector.obj s))
                                                                               (x := fun i => (x i).1) (y := fun i i_1 => Obj.Sector.down (x i).1 ((x i).2 i_1)) (plot_fst (α := fun i => Obj.Sector (Obj.pow p.V I)) (β := fun i =>
                                                                               NSA.Obj.El t.N → Obj.Sub (Obj.pow p.V I)) (T := Space.hom (internalSpace Dyn) m.C.zoneSpace) ‹Plot (α := fun i => Obj.Sector
                                                                               (Obj.pow p.V I) × (NSA.Obj.El t.N → Obj.Sub (Obj.pow p.V I))) (S := Space.prod (Space.prod m.C.zoneSpace m.C.zoneSpace) (Space.hom
                                                                               (internalSpace Dyn) m.C.zoneSpace)) x›) (plot_fun (α := fun i => NSA.Obj.El t.N) (β := fun i x_1 => Obj.Sub (Obj.Sector.obj (x i).1)) fun J_1 r x_1 a => Plot.app
    (α := fun i => Obj.Sub (Obj.pow p.V I)) (β := fun i x_2 => Obj.Sub (Obj.Sector.obj (x (ieval r i)).1)) (Plot.app (α := fun i => Obj.Sector (Obj.pow p.V I)) (β := fun i x => Obj.Sub (Obj.pow p.V I) → Obj.Sub (Obj.Sector.obj x)) (Plot.app
    (α := fun i => HX.Obj m.C) (β := fun i x => (s : Obj.Sector x) → Obj.Sub x → Obj.Sub (Obj.Sector.obj s)) (Obj.Sector.legal_down J_1) (legal_auto (Obj.pow p.V I) J_1)) (x := fun i => (x (ieval r i)).1) (plot_fst (α := fun i => Obj.Sector
    (Obj.pow p.V I)) (β := fun i => NSA.Obj.El t.N → Obj.Sub (Obj.pow p.V I)) (T := Space.hom (internalSpace Dyn) m.C.zoneSpace) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => Obj.Sector (Obj.pow p.V I) × (NSA.Obj.El t.N → Obj.Sub
    (Obj.pow p.V I))) (T := Space.prod (Space.prod m.C.zoneSpace m.C.zoneSpace) (Space.hom (internalSpace Dyn) m.C.zoneSpace)) (f := fun x_2 => x) (Plot.asLegal (α := fun i => Obj.Sector (Obj.pow p.V I) × (NSA.Obj.El t.N → Obj.Sub
    (Obj.pow p.V I))) ‹Plot (α := fun i => Obj.Sector (Obj.pow p.V I) × (NSA.Obj.El t.N → Obj.Sub (Obj.pow p.V I))) (S := Space.prod (Space.prod m.C.zoneSpace m.C.zoneSpace) (Space.hom (internalSpace Dyn) m.C.zoneSpace)) x› J_1) (Plot.app
    (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1))))) (x := fun i => (x (ieval r i)).2 (x_1 i)) (Plot.app (α := fun i => NSA.Obj.El t.N) (β := fun i x => Obj.Sub (Obj.pow p.V I))
    (S := internalSpace Dyn) (T := m.C.zoneSpace) (f := fun i => (x (ieval r i)).2) (plot_snd (α := fun i => Obj.Sector (Obj.pow p.V I)) (β := fun i => NSA.Obj.El t.N → Obj.Sub (Obj.pow p.V I)) (S := Space.prod m.C.zoneSpace m.C.zoneSpace)
    (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => Obj.Sector (Obj.pow p.V I) × (NSA.Obj.El t.N → Obj.Sub (Obj.pow p.V I))) (T := Space.prod (Space.prod m.C.zoneSpace m.C.zoneSpace) (Space.hom (internalSpace Dyn) m.C.zoneSpace))
    (f := fun x_2 => x) (Plot.asLegal
    (α := fun i => Obj.Sector (Obj.pow p.V I) × (NSA.Obj.El t.N → Obj.Sub (Obj.pow p.V I))) ‹Plot (α := fun i => Obj.Sector (Obj.pow p.V I) × (NSA.Obj.El t.N → Obj.Sub (Obj.pow p.V I))) (S := Space.prod
      (Space.prod m.C.zoneSpace m.C.zoneSpace) (Space.hom
      (internalSpace Dyn) m.C.zoneSpace)) x› J_1) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_1) (plot_id J_1)))) (x := fun i => x_1 i) ‹Plot (α := fun i => NSA.Obj.El t.N) (S := internalSpace Dyn) x_1›)))
    (fun a => ⟨a.1,fun i => a.1.down (a.2 i)⟩)
    (fun x l => ⟨⟨x.1,fun i => x.1.up (x.2 i)⟩,by exact fun I_1 => plot_pair (legal_auto x.fst I_1) (plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Obj.Sector.legal_up J) (legal_auto (Obj.pow p.V I) J)) (legal_auto x.fst J))
                                                    (Plot.app (plot_sigma_snd (l J)) ‹Plot x_1›)),by simp⟩)

def width := x.1.obj.dim
/-- Price gain excess over `6*target` times width. -/
def pay (j : p.tests) :=
  (p.deck I).price j x.1.hi - (p.deck I).price j x.1.lo - 6 * p.target j * x.width
/-- Lifted signal. -/
def signal (i) := x.1.up (t.emit x.2 i)
/-- Maximum security cost of ends and signals (legal slip). -/
def warn :=
  alarm (max ((p.deck I).security x.1.lo) ((p.deck I).security x.1.hi))
    (fun i => (p.deck I).security (x.signal i))
def pen := t.penalty x.2

theorem legal_width : Legal (width (p:=p) (t:=t) (I:=I)) := by unfold width; exact fun I_1 => plot_fun fun J r x a => Plot.app (Obj.legal_dim J) (Plot.app (Plot.app (Obj.Sector.legal_obj J) (legal_auto (Obj.pow p.V I) J))
  (plot_sigma_fst ‹Plot x›))

theorem legal_pay : Legal (pay (p:=p) (t:=t) (I:=I)) := by unfold pay; exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app
                                                             (Plot.app (Plot.app (Seat.legal_price J_1) (legal_auto (deck p I) J_1)) ‹Plot x_1›) (Plot.app (Plot.app (Obj.Sector.legal_hi J_1) (legal_auto (Obj.pow p.V I) J_1)) (plot_sigma_fst
                                                             (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) (Plot.app (Plot.app (Plot.app (Seat.legal_price J_1) (legal_auto
                                                             (deck p I) J_1)) ‹Plot x_1›) (Plot.app (Plot.app (Obj.Sector.legal_lo J_1) (legal_auto (Obj.pow p.V I) J_1)) (plot_sigma_fst (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                             (legal_ieval_const r J_1) (plot_id J_1)))))))) (Plot.app (Plot.app (Scale.legal_mul J_1) (Plot.app (Plot.app (Scale.legal_mul J_1) (legal_auto 6 J_1)) (Plot.app
  (legal_target p J_1) ‹Plot x_1›))) (Plot.app (legal_width J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))

theorem legal_signal : Legal (signal (p:=p) (t:=t) (I:=I)) := by unfold signal; exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Obj.Sector.legal_up J_1) (legal_auto (Obj.pow p.V I) J_1))
                                                                   (plot_sigma_fst (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Plot.app (t.legal_emit J_1) (Plot.app
  (Plot.app (Obj.Sector.legal_obj J_1) (legal_auto (Obj.pow p.V I) J_1)) (plot_sigma_fst (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (plot_sigma_snd (Plot.app (Plot.asLegal ‹Plot x› J_1)
  (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›)

theorem legal_warn : Legal (warn (p:=p) (t:=t) (I:=I)) := by unfold warn; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_alarm J) (Plot.app (Plot.app (Scale.legal_max J) (Plot.app (Plot.app (Seat.legal_security J)
                                                               (legal_auto (deck p I) J)) (Plot.app (Plot.app (Obj.Sector.legal_lo J) (legal_auto (Obj.pow p.V I) J)) (plot_sigma_fst ‹Plot x›)))) (Plot.app (Plot.app (Seat.legal_security J)
                                                               (legal_auto (deck p I) J)) (Plot.app (Plot.app (Obj.Sector.legal_hi J) (legal_auto (Obj.pow p.V I) J)) (plot_sigma_fst ‹Plot x›))))) (plot_fun fun J_1 r x_1 a => Plot.app
  (Plot.app (Seat.legal_security J_1) (legal_auto (deck p I) J_1)) (Plot.app (Plot.app (legal_signal J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))

theorem legal_pen : Legal (pen (p:=p) (t:=t) (I:=I)) := by unfold pen; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (t.legal_penalty J) (Plot.app (Plot.app (Obj.Sector.legal_obj J) (legal_auto (Obj.pow p.V I) J))
                                                             (plot_sigma_fst ‹Plot x›))) (plot_sigma_snd ‹Plot x›)

theorem warn_le (l : Legal x) {e} :
    x.warn ≤ e ↔ ((p.deck I).security x.1.lo ≤ e ∧ (p.deck I).security x.1.hi ≤ e) ∧
      ∀ i, (p.deck I).security (x.signal i) ≤ e := by
  rw [warn, alarm_le (l := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Seat.legal_security J) (legal_auto (deck p I) J)) (Plot.app (Plot.app (legal_signal J) (l J)) ‹Plot x_1›)), max_le_iff]
