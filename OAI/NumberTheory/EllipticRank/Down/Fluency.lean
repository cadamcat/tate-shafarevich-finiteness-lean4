-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Symbols
public import OAI.NumberTheory.RankCircuits.HX.Join

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Plates
open NSA Growth HX

set_option synthInstance.maxSize 4096

variable {plain : Bool} (z : Plates plain)
variable (s : Slot) (p : HPrime) {I : NSA.Obj.{0}}

/-- Incidence maps -/
def rayCanon (t : Slot) (A : z.localMat p) :
    z.Y s p .canon ⟶ₕ z.Y t p .canon :=
  (z.resY s t p .canon).comp (z.fly s p .canon .canon A)

theorem legal_rayCanon : Legal z.rayCanon := by unfold rayCanon; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                                  (Hom.legal_comp J_3) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                  (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                                                  (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3)
                                                  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                                                  (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app
                                                  (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app
                                                  (Plot.app (legal_resY z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                  (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                                                  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_fly z J_3)
  (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Mode.canon J_3)) (legal_auto Mode.canon J_3)) ‹Plot x_3›)

variable [z.G.Small I]

/-- Joint rank -/
def fluency (t : I → Slot) (A : I → z.localMat p) :=
  (Hom.pi (fun i => z.rayCanon s p (t i) (A i))).rank

end OAI.NumberTheory.RankCircuits.Square.Plates
