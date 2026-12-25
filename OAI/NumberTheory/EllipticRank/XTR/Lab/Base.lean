-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Stage
public import OAI.NumberTheory.EllipticRank.XTR.Metric
public import OAI.NumberTheory.RankCircuits.Tally.NSA
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ}


/-- Legal family of objects over a testable uniform sample. -/
structure Lab (C : HX G κ) where
  Ω : NSA.Obj.{0}
  [fin : HFinite Ω]
  [test : Testable Ω]
  [ne : Nonempty Ω]
  V : Ω → C.Obj
  legal_V : Legal V
  pos : 0 < ravg (fun w => (V w).dim)

attribute [instance] Lab.fin Lab.test Lab.ne

namespace Lab
variable (E : Lab C)

def mass := ravg (fun w => (E.V w).dim)
/-- Normalized to make average dimension statistic equal one. -/
def mean (f : E.Ω → G.R) := ravg f / E.mass

theorem mass_pos : 0 < E.mass := E.pos

theorem legal_mean : Legal E.mean := by
  unfold mean
  -- division not legal, fixed inverse
  simp only [div_eq_mul_inv]
  exact fun I =>
          plot_fun fun J r x a =>
            Plot.app
              (Plot.app (Scale.legal_mul J)
                (Plot.app
                  (Plot.app
                    (Plot.app
                      (Plot.app (Plot.app (legal_ravg J) (legal_auto E.Ω J)) (plot_proof fun i => E.test))
                      (plot_proof fun i => E.fin))
                    (plot_proof fun i => E.ne))
                  ‹Plot x›))
              (legal_auto (mass E)⁻¹ J)

/-- Linearity certificate, tactic backend. -/
structure Stat (a : G.R) (f : E.Ω → G.R) : Prop where
  leg : Legal f
  eq : a = E.mean f

theorem stat_mean (f) (l : Legal f) :
    E.Stat (E.mean f) f := ⟨l,rfl⟩

theorem stat_const (a : G.R) :
    E.Stat a (fun w => a * (E.V w).dim) :=
  ⟨by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto a J)) (Plot.app (legal_dim J) (Plot.app (E.legal_V J) ‹Plot x›)), by
    rw [mean,ravg_mul _ (by exact fun I => plot_fun fun J r x a => Plot.app (legal_dim J) (Plot.app (E.legal_V J) ‹Plot x›))]
    change a = a * E.mass / _
    rw [mul_div_cancel_right₀ _ E.mass_pos.ne']⟩

theorem stat_zero : E.Stat 0 (fun _ => 0) := by
  simpa using E.stat_const 0

theorem stat_one : E.Stat 1 (fun w => (E.V w).dim) := by simpa using E.stat_const 1

def Goal (_E : Lab C) (p : Prop) (q : _E.Ω → Prop) := (∀ w, q w) → p

variable {E} {a b : G.R} {f g : E.Ω → G.R}
theorem Stat.add (h : E.Stat a f) (k : E.Stat b g) :
    E.Stat (a+b) (fun w => f w + g w) := by
  rcases h with ⟨l,rfl⟩
  rcases k with ⟨m,rfl⟩
  exact ⟨by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (l J) ‹Plot x›)) (Plot.app (m J) ‹Plot x›), by unfold mean; rw [ravg_add l m,add_div]⟩

theorem Stat.sub (h : E.Stat a f) (k : E.Stat b g) :
    E.Stat (a-b) (fun w => f w - g w) := by
  rcases h with ⟨l,rfl⟩
  rcases k with ⟨m,rfl⟩
  exact ⟨by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (l J) ‹Plot x›)) (Plot.app (m J) ‹Plot x›), by unfold mean; rw [ravg_sub l m,sub_div]⟩

theorem Stat.mul (h : E.Stat a f) (x : G.R) :
    E.Stat (x*a) (fun w => x * f w) := by
  rcases h with ⟨l,rfl⟩
  exact ⟨by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto x J)) (Plot.app (l J) ‹Plot x_1›), by unfold mean; rw [ravg_mul x l,mul_div_assoc]⟩

theorem Stat.neg (h : E.Stat a f) : E.Stat (-a) (fun w => -f w) := by
  simpa using h.mul (-1)

theorem Stat.div (h : E.Stat a f) (x : G.R) :
    E.Stat (a/x) (fun w => f w / x) := by
  simpa only [div_eq_inv_mul] using h.mul x⁻¹

theorem Stat.le (h : E.Stat a f) (k : E.Stat b g) :
    E.Goal (a ≤ b) (fun w => f w ≤ g w) := by
  intro e
  rw [h.eq,k.eq]
  exact div_le_div_of_nonneg_right (ravg_mono h.leg k.leg e) E.mass_pos.le

theorem Stat.same (h : E.Stat a f) (k : E.Stat b g) :
    E.Goal (a = b) (fun w => f w = g w) :=
  fun e => by rw [h.eq,k.eq,funext e]

theorem Stat.abs (h : E.Stat a f) (k : E.Stat b g) :
    E.Goal (|a| ≤ b) (fun w => |f w| ≤ g w) :=
  fun e => abs_le.mpr ⟨k.neg.le h (fun w => (abs_le.mp (e w)).1),
    h.le k (fun w => (abs_le.mp (e w)).2)⟩

/-- A marker for expressions to be evaluated as means. -/
def stat (E : Lab C) (f : E.Ω → G.R) (_ : Legal f) : G.R :=
  E.mean f

theorem eval_stat (l : Legal f) : E.Stat (E.stat f l) f := E.stat_mean f l

end Lab
end OAI.NumberTheory.RankCircuits.XTR




