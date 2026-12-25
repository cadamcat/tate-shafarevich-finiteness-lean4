-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Sight

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX

lemma square_neg_hom {G : Scale} {σ : Sig G} {C : HX G σ} {X Y Z U : C.Obj}
    {f : X ⟶ₕ Y} {g : Z ⟶ₕ U} {a : X ⟶ₕ Z} {b : Y ⟶ₕ U}
    (h : b.comp f = g.comp a) : b.comp (-f) = (-g).comp a := by
  ext x
  rw [Hom.comp_apply,Hom.neg_apply,Hom.comp_apply,Hom.neg_apply,
    Hom.apply_neg,← Hom.comp_apply,h,Hom.comp_apply]

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

/-- Restriction by identity pen. -/
def shrinkGlass (s t r u p) := z.refract s t r u p 1

theorem legal_shrinkGlass : Legal z.shrinkGlass := by unfold shrinkGlass; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app
                                                        (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_refract z J_4) (Plot.app (Plot.asLegal ‹NSA.Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                        (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹NSA.Plot x_1› J_4) (Plot.app
                                                        (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹NSA.Plot x_2› J_4) (Plot.app
                                                        (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal ‹NSA.Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                        (plot_id J_4)))) ‹NSA.Plot x_4›) (Transfer.Prog.plot_read
  ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Rod (ρ.1.2 ρ.1.1.1.1.2) ρ.2 ρ.2) (fun ρ => Atlas.Rod.id)
  (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (Transfer.Prog.plot_push
  ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
  (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J_4) ‹NSA.Plot x_4›) (legal_auto z.n J_4)) (legal_auto z.bar J_4)) (legal_auto (maps z.toParams) J_4)) (legal_auto z.L J_4)))

variable {z} {s t : Slot} {k : ℕˢ}

namespace Hinge
variable (h : z.Hinge s t p k)
include h

lemma shrink_sights {r u} (l : r ≤ s) (m : u ≤ t) (g : z.Hinge r u p k) :
    (z.shrinkGlass s t r u p).comp (z.sightLo s t p) =
      (z.sightLo r u p).comp (z.clipHull s r p .canon) ∧
    (z.shrinkGlass s t r u p).comp (z.sightHi s t p) =
      (z.sightHi r u p).comp (z.clipHull t u p .canon) := by
  have a := h.refract g (Rod.sends_one.mpr (h.split.joint_mono l m g.split))
    (Rod.sends_one.mpr (inf_le_inf (z.berth_mono l _) (z.berth_mono m _)))

  constructor
  · refine (a.comp h.plot_Lo).eq_of
      (g.plot_Lo.comp (z.plot_clipHull h.has h.low z.valid_canon l)) ?_
    rw [one_mul,mul_one]
    exact (Wind.sends ..).mpr (h.split.polaris_mono l m g.split _)
  · refine square_neg_hom ((a.comp h.plot_aux).eq_of
      (g.plot_aux.comp (z.plot_clipHull h.has h.high z.valid_canon m)) ?_)
    rw [one_mul,mul_one,rim_swap]
    exact (Wind.sends ..).mpr (h.split.swap.polaris_mono m l g.split.swap _)
end Hinge

end Boat
end OAI.NumberTheory.RankCircuits.Square
