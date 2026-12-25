-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Balance

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale}

variable {A B C D : Obj.{0}}
variable [Testable A] [Nonempty A] [Testable B] [Nonempty B]
variable [Testable C] [Nonempty C] [Testable D] [Nonempty D]

theorem ravg_last (f : A → B → C → G.R) (l : Legal f) :
    ravg (fun a => ravg fun b => ravg (f a b)) =
      ravg fun b => ravg fun c => ravg fun a => f a b c := by
  rw [ravg_swap (hf := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto C J_1)) (plot_proof fun i => ‹Testable C›)) (plot_proof fun i =>
                            instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (Obj.El C)›)) (Plot.app (Plot.app (l J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) _]; congr;
    funext; rw [ravg_swap (hf := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (l J) ‹Plot x›) (legal_auto p4_7 J)) _]

theorem ravg_first (f : A → B → C → G.R) (l : Legal f) :
    ravg (fun a => ravg fun b => ravg (f a b)) =
      ravg fun c => ravg fun a => ravg fun b => f a b c := by
  symm; rw [ravg_last (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (l J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                 (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) _]

theorem ravg_blocks (f : A → B → C → D → G.R) (l : Legal f) :
    ravg (fun a => ravg fun b => ravg fun c => ravg (f a b c)) =
      ravg fun c => ravg fun d => ravg fun a => ravg fun b => f a b c d := by
  rw [ravg_first (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2) (legal_auto D J_2)) (plot_proof fun i =>
                            ‹Testable D›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (Obj.El D)›)) (Plot.app (Plot.app (Plot.app (l J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
    (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) _]; congr; funext; rw [ravg_first
    (l := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7 p4_8 p4_9; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (l J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
               (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›) (legal_auto p4_9 J_1)) _]

end OAI.NumberTheory.EllipticRank.SAM
