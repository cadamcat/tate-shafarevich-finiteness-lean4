-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Plates
public import OAI.NumberTheory.RankCircuits.HX.SumHom

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square.Plates
open NSA HX
set_option synthInstance.maxSize 4096

variable {plain : Bool} (z : Plates plain)
  {I : NSA.Obj.{0}} [z.G.Small I]

/-- The residual mapping the section inputs to a slot. -/
def emitCols (s : Slot) (x y : ℝˢ) (c : I → z.branch) :
    ((Πₕ _ : I, z.V x) ×ₕ z.V y) ⟶ₕ z.X s :=
  (-(Hom.copi (fun i => (z.br s (c i)).comp (z.ev s x)))).copair (z.ev s y)

/-- Mask over a target slot cut. -/
def maskCols (s : Slot) (x y : ℝˢ) (c : I → z.branch)
    (U : (z.X s).Sub) : ((Πₕ _ : I, z.V x) ×ₕ z.V y).Sub :=
  (z.emitCols s x y c).preimage U

/-- Height of mask. -/
def bill (s : Slot) (x y : ℝˢ) (c : I → z.branch) (U : (z.X s).Sub) : z.G.R :=
  z.height (z.maskCols s x y c U).zone

theorem legal_emitCols : Legal (@emitCols _ z) := by unfold emitCols; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                       fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_copair J_5) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5)
  (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun i => x_1
  (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (plot_fun fun J_6 r_5 x_6 a => Plot.app (Sheets.legal_V z.toSheets J_6) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
  (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Sheets.legal_V z.toSheets J_5) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app
  (Sheets.legal_X z.toSheets J_5) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.app (Plot.app
  (Hom.legal_neg J_5) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (plot_fun fun J_6 r_5 x_6 a => Plot.app (Sheets.legal_V z.toSheets J_6)
  (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Sheets.legal_X z.toSheets J_5) (Plot.app
  (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_copi J_5)
  (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
  (plot_id J_5)))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.app (Sheets.legal_X z.toSheets J_5) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (plot_fun fun J_6 r_5 x_6 a => Plot.app (Sheets.legal_V z.toSheets J_6) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6)
  (Plot.app (legal_ieval_const r_4 J_6)
                                                                (Plot.app (legal_ieval_const r_5 J_6)
                                                                   (plot_id J_6))))))) (plot_fun fun J_6 r_5 x_6 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_6) (Plot.app (Sheets.legal_V z.toSheets J_6) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (Plot.app (Sheets.legal_X z.toSheets J_6) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Sheets.legal_X z.toSheets J_6) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.app (legal_br z J_6) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_5› J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))) ‹Plot x_6›))) (Plot.app (Plot.app (legal_ev z J_6) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))))) (Plot.app (Plot.app (legal_ev z J_5) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))

theorem legal_maskCols : Legal (@maskCols _ z) := by unfold maskCols; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                       fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_6) (Plot.app (Plot.app (Obj.legal_prod J_6) (Plot.app (Plot.app (Plot.app
                                                       (Obj.legal_pi J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app
                                                       (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3
                                                       (ieval r_4 (ieval r_5 i))))))) (plot_fun fun J_7 r_6 x_7 a => Plot.app (Sheets.legal_V z.toSheets J_7) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7)
                                                       (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Sheets.legal_V z.toSheets J_6)
                                                       (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (Plot.app (Sheets.legal_X z.toSheets J_6)
                                                       (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app
                                                       (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_emitCols z J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app
                                                       (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6)
                                                       (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (Plot.app
                                                       (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
                                                       (plot_id J_6))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
                                                       (plot_id J_6)))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))) (Plot.app
                                                       (Plot.asLegal ‹Plot x_5› J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))) ‹Plot x_6›

theorem legal_bill : Legal (@bill _ z) := by unfold bill; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                               fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => Plot.app (Plot.app (Chassis.legal_height z.toChassis J_6) (Plot.app (Obj.legal_wire J_6) (Plot.app (Plot.app (Obj.legal_prod J_6) (Plot.app
                                               (Plot.app (Plot.app (Obj.legal_pi J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6)
                                               (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3
                                               (ieval r_4 (ieval r_5 i))))))) (plot_fun fun J_7 r_6 x_7 a => Plot.app (Sheets.legal_V z.toSheets J_7) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app
                                               (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Sheets.legal_V z.toSheets J_6) (Plot.app
                                               (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.app (Obj.Sub.legal_zone J_6) (Plot.app (Plot.app
  (Obj.legal_prod J_6) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app
  (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (plot_fun
  fun J_7 r_6 x_7 a => Plot.app (Sheets.legal_V z.toSheets J_7) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
  (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Sheets.legal_V z.toSheets J_6) (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (Plot.app
  (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_maskCols z J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6)
  (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (Plot.app
  (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (Plot.app
  (Plot.asLegal ‹Plot x_3› J_6)
  (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
    (plot_id J_6)))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) ‹Plot x_6›))

end OAI.NumberTheory.RankCircuits.Square.Plates
