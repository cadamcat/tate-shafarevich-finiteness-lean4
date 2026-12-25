-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.HX.Splice
public import OAI.NumberTheory.EllipticRank.Flux.Moves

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

abbrev Form (p : Job m) := ∀ a : p.Seat, a.X.Sub → z.G.R

/-- A normalized score is splice supermodular for compatible morphisms. -/
structure Score (v : Form p) : Prop where
  legal : Legal v
  bot (a) : v a ⊥ = 0
  splice {a b : p.Seat} {f : a.X ⟶ₕ b.X} :
    Moves a b f → ∀ U V, v a U + v b V ≤
      v a (U ⊓ f.preimage V) + v b (f.image U ⊔ V)

namespace Score

variable {u v : Form p} {a b : p.Seat} {f : a.X ⟶ₕ b.X}

/-- Image+kernel split. -/
theorem split (h : Score v) (k : Moves a b f) (U) :
    v a U ≤ v a (U ⊓ f.ker) + v b (f.image U) := by
  simpa [h.bot] using h.splice k U ⊥

theorem supermod (h : Score v) (U V : a.X.Sub) :
    v a U + v a V ≤ v a (U ⊓ V) + v a (U ⊔ V) := by
  simpa only [Hom.id_preimage,Hom.id_image] using h.splice (.id a) U V

theorem add (h : Score u) (k : Score v) :
    Score fun a U => u a U + v a U where
  legal := by have hu : Legal u := h.legal; have hv : Legal v := k.legal; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Scale.legal_add J_1) (Plot.app (Plot.app (hu J_1) (Plot.app
                (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (hv J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
    (plot_id J_1)))) ‹Plot x_1›)
  bot a := by simp [h.bot,k.bot]
  splice g U V := by
    rw [add_add_add_comm]
    conv => rhs; rw [add_add_add_comm]
    exact add_le_add (h.splice g U V) (k.splice g U V)

theorem mul (h : Score v) {c : z.G.R} (hc : 0 ≤ c) :
    Score fun a U => c * v a U where
  legal := by have hv : Legal v := h.legal; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Scale.legal_mul J_1) (legal_auto c J_1)) (Plot.app (Plot.app (hv J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1)
    (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
  bot a := by simp [h.bot]
  splice g U V := by rw [←mul_add,←mul_add]; exact mul_le_mul_of_nonneg_left (h.splice g _ _) hc

theorem div (h : Score v) {c : z.G.R} (hc : 0 ≤ c) :
    Score fun a U => v a U / c := by
  simpa only [←div_eq_inv_mul] using h.mul (inv_nonneg.mpr hc)

theorem sum {w : I → Form p} (h : ∀ i, Score (w i)) (hw : Legal w) :
    Score fun a U => Scale.sum fun i => w i a U where
  legal := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Scale.legal_sum J_1) (legal_auto I J_1)) (plot_proof fun i => ‹Scale.Small z.G I›)) (plot_fun fun J_2 r_1 x_2 a => Plot.app
    (Plot.app (Plot.app (hw J_2) ‹Plot x_2›) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
    (legal_ieval_const r_1 J_2) (plot_id J_2))))
  bot a := by simp [show ∀ i, w i a ⊥ = 0 from fun i => (h i).bot _]
  splice g U V := by
    rw [← Scale.sum_add, ← Scale.sum_add]
    · exact Scale.sum_mono (by (rename_i p4_1 p4_2 p4_3 p4_4 p4_5; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (Plot.app (hw J) ‹Plot x›) (legal_auto p4_3 J)) (legal_auto U J)))
                                  (Plot.app (Plot.app (Plot.app (hw J) ‹Plot x›) (legal_auto p4_4 J)) (legal_auto V J))))
        (by (rename_i p4_1 p4_2 p4_3 p4_4 p4_5; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (Plot.app (hw J) ‹Plot x›) (legal_auto p4_3 J)) (legal_auto (U ⊓ Hom.preimage p4_5 V) J)))
               (Plot.app (Plot.app (Plot.app (hw J) ‹Plot x›) (legal_auto p4_4 J)) (legal_auto (Hom.image p4_5 U ⊔ V) J)))) (fun i => (h i).splice g U V)
    exacts [(by rename_i p4_1 p4_2 p4_3 p4_4 p4_5; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (hw J) ‹Plot x›) (legal_auto p4_3 J)) (legal_auto
      (U ⊓ Hom.preimage p4_5 V) J)), (by rename_i p4_1 p4_2 p4_3 p4_4 p4_5; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (hw J) ‹Plot x›) (legal_auto p4_4 J)) (legal_auto
      (Hom.image p4_5 U ⊔ V) J)), (by rename_i p4_1 p4_2 p4_3 p4_4 p4_5; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (hw J) ‹Plot x›) (legal_auto p4_3 J))
                                        (legal_auto U J)), (by rename_i p4_1 p4_2 p4_3 p4_4 p4_5; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (hw J) ‹Plot x›) (legal_auto p4_4 J)) (legal_auto V J))]

theorem dim_rate (r : z.G.R) : Score (p := p) fun _ U => r * U.dim where
  legal := by exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a => Plot.app (Plot.app (Scale.legal_mul J_1) (legal_auto r J_1)) (Plot.app (Plot.app (Obj.Sub.legal_dim J_1) (Plot.app (Seat.legal_X p J_1) (Plot.app
    (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) ‹Plot x_1›)
  bot a := by simp
  splice _ U V := by rw [←mul_add,←mul_add,Hom.splice_dim]

theorem minus_charge : Score (p := p) fun _ U => -charge m U where
  legal := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Scale.legal_neg J_1) (Plot.app (Plot.app (legal_charge J_1) (Plot.app (Seat.legal_X p J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
    (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›)
  bot a := by rw [a.bare.charge_bot,neg_zero]
  splice g U V := by rw [←neg_add,←neg_add]; exact neg_le_neg (g.clean.splice ..)
