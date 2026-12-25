-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.UnwrapMatrix
public import OAI.NumberTheory.EllipticRank.Flux.Meet
public import OAI.NumberTheory.EllipticRank.HX.Plate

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

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

open Little

abbrev Wire := Little.Wire compileScale

theorem wire_small (A : Wire) : z.G.Small A.ix := A.small.mono (high z)

attribute [local instance] wire_small

/-- Actual power associated to the Little wire. -/
abbrev slot := on (high z) b.tray

/-- Product via meet of preimages. -/
theorem valid_pi [compileScale.Small I] {W : I → Wire}
    (l : Legal W) {U : ∀ i, (b.slot (W i)).Sub}
    (lu : Legal U) (h : ∀ i, b.Valid (U i)) :
    b.Valid ((onPi (high z) b.tray W l).hom.preimage (.pi U)) := by
  rw [Sub.pi_eq_meet (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_on J) (plot_proof fun i => high z)) (legal_auto (tray b) J)) (Plot.app (l J) ‹Plot x›))
    (hU := by exact fun I => lu I),Hom.preimage_meet (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J) (legal_auto (Πₕ (i : NSA.Obj.El I), on (high z) (tray b) (W i)) J))
                                                                 (Plot.app (Plot.app (Plot.app (legal_on J) (plot_proof fun i => high z)) (legal_auto (tray b) J)) (Plot.app (l J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app
                                                                 (Hom.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)) (plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (legal_on J_1) (plot_proof fun i =>
                                                                 high z)) (legal_auto (tray b) J_1)) (Plot.app (l J_1) ‹Plot x›))) ‹Plot x›)) (Plot.app (lu J) ‹Plot x›)) (onPi (high z) b.tray W l).hom]
  apply b.valid_meet (l := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J) (legal_auto (on (high z) (tray b) (Little.pi W)) J)) (legal_auto (Πₕ (i : NSA.Obj.El I), on (high z)
                                (tray b) (W i)) J)) (legal_auto (onPi (high z) (tray b) W l).hom J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J) (legal_auto (Πₕ (i : NSA.Obj.El I), on (high z) (tray b) (W i)) J))
    (Plot.app (Plot.app (Plot.app (legal_on J) (plot_proof fun i => high z)) (legal_auto (tray b) J)) (Plot.app (l J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J)) (plot_proof fun i =>
    ‹Scale.Small z.G I›)) (plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (legal_on J_1) (plot_proof fun i => high z)) (legal_auto (tray b) J_1)) (Plot.app (l J_1) ‹Plot x›))) ‹Plot x›)) (Plot.app (lu J) ‹Plot x›)))
  intro i
  have e : (Hom.eval _ i).comp (onPi (high z) b.tray W l).hom =
      run (high z) b.tray (Little.eval W i) := by
    apply Hom.ext; intro
    rw [Hom.comp_apply,Hom.eval_apply,run_eval]
  rw [← Hom.preimage_comp,e]
  exact (h i).preimage _

/-- Plate for compiling: `Valid` cuts of tray powers are the codes for tight pairs,
  already equipped with modular length and closed under all required operations;
  enumeration inherited from Mill. -/
def plate : Plate (high z) b.tray where
  Tight := b.Valid
  length U := b.length (b.release U)
  tight_bot _ := b.codes_bot.valid b.tight_s
  tight_top _ := b.codes_top.valid b.tight_n
  tight_inf := Valid.inf
  tight_sup := Valid.sup
  tight_image f := Valid.image f
  tight_preimage f := Valid.preimage f
  tight_pi := b.valid_pi
  legal_length := by
    change Legal (fun (A : Wire) (U : (b.slot A).Sub) (h : b.Valid U) =>
      b.certified (b.release U) h.2)
    exact fun I =>
            plot_fun fun J r x a =>
              plot_fun fun J_1 r x_1 a =>
                plot_fun fun J_2 r_1 x_2 a =>
                  Plot.app
                    (Plot.app
                      (Plot.app
                        (Plot.app
                          (Plot.app (legal_certified b J_2)
                            (Plot.app (Wire.legal_ix J_2)
                              (Plot.app (Plot.asLegal ‹Plot x› J_2)
                                (Plot.app (legal_ieval_const r J_2)
                                  (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))
                          (plot_proof fun i => on._proof_1 (high z) (x (ieval r (ieval r_1 i)))))
                        (plot_proof fun i => (x (ieval r (ieval r_1 i))).small))
                      (Plot.app
                        (Plot.app
                          (Plot.app (legal_release b J_2)
                            (Plot.app (Wire.legal_ix J_2)
                              (Plot.app (Plot.asLegal ‹Plot x› J_2)
                                (Plot.app (legal_ieval_const r J_2)
                                  (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))
                          (plot_proof fun i => on._proof_1 (high z) (x (ieval r (ieval r_1 i)))))
                        (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                          (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                    (plot_proof fun i => (x_2 i).right)
  length_bot _ := by rw [b.codes_bot.release,length_s]
  length_mono t u l := t.2.mono u.2 (b.release_mono l)
  length_modular t u := by
    rw [(t.1.inf u.1).release,(t.1.sup u.1).release]
    exact t.2.modular u.2
  length_split f _ t := t.split f
  browse n A i := (b.slot A).hull (m.browse n _ i)
  legal_browse _ := by unfold slot; (rename_i p4_1 p4_2 p4_3 p4_4; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_hull J_1) (Plot.app (Plot.app (Plot.app (legal_on J_1) (plot_proof fun i =>
                                       high z)) (legal_auto (tray b) J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (m.legal_browse p4_4 J_1) (Plot.app (legal_wire J_1)
    (Plot.app (Plot.app (Plot.app (legal_on J_1) (plot_proof fun i => high z)) (legal_auto (tray b) J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) ‹Plot x_1›))
  enum_all {_ A} l {U} lu _ := by
    obtain ⟨N,g⟩ := m.enum_all (U := fun a => (U a).zone) (by exact fun I => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (Plot.app (Plot.app (legal_on J) (plot_proof fun i => high z)) (legal_auto (tray b) J)) (Plot.app
      (l J) ‹Plot x›))) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_zone J) (Plot.app (Plot.app (Plot.app (legal_on J) (plot_proof fun i => high z)) (legal_auto (tray b) J)) (Plot.app (l J) ‹Plot x›))) (Plot.app
      (lu J) ‹Plot x›))
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨i,e⟩ := g n hn
    exact ⟨i, fun a => by
      rw [e]
      apply Sub.zone_injective
      dsimp only [hull]
      rw [inf_eq_left.mpr (U a).hi,sup_eq_left.mpr (U a).lo]⟩
