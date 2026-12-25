-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Prod

/-!
# Additive relations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

namespace Obj.Sub

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

def dom (R : (X ×ₕ Y).Sub) : X.Sub := (Descends.fst X Y).push R

def range (R : (X ×ₕ Y).Sub) : Y.Sub := (Descends.snd X Y).push R

def inv (R : (X ×ₕ Y).Sub) : (Y ×ₕ X).Sub :=
  ((Descends.snd Y X).pair (Descends.fst Y X)).pull R

/-- Hit Y from 0. -/
def vert (R : (X ×ₕ Y).Sub) : Y.Sub := (Descends.inr X Y).pull R

/-- Reach zero. -/
def ker (R : (X ×ₕ Y).Sub) : X.Sub := (Descends.inl X Y).pull R

def relImage (R : (X ×ₕ Y).Sub) (U : X.Sub) : Y.Sub :=
  (R ⊓ U.prod ⊤).range

def relPreimage (R : (X ×ₕ Y).Sub) (V : Y.Sub) : X.Sub :=
  (R ⊓ (⊤ : X.Sub).prod V).dom

open Descends in
def after (S : (Y ×ₕ Z).Sub) (R : (X ×ₕ Y).Sub) : (X ×ₕ Z).Sub :=
  ((fst X _).pair ((snd Y Z).comp (snd ..))).push
    (((fst X _).pair ((fst Y Z).comp (snd ..))).pull R ⊓
      (snd ..).pull S)

open Descends in
def pair (R : (X ×ₕ Y).Sub) (S : (X ×ₕ Z).Sub) : (X ×ₕ Y ×ₕ Z).Sub :=
  ((fst X _).pair ((fst Y Z).comp (snd ..))).pull R ⊓
    ((fst X _).pair ((snd Y Z).comp (snd ..))).pull S

theorem legal_dom : Legal (@dom G kx C) := by unfold dom; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_push J_2)
                                                (Plot.app (Plot.app (Obj.legal_prod J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                (plot_id J_2))))) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_proof fun i =>
                                                Descends.fst (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)))) a_2
theorem legal_range : Legal (@range G kx C) := by unfold range; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_push J_2)
                                                    (Plot.app (Plot.app (Obj.legal_prod J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
                                                    (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.app
                                                    (Knobs.Coherent.legal_snd J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))
                                                    (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_proof fun i => Descends.snd (x (ieval r (ieval r_1 i))) (x_1
                                                    (ieval r_1 i)))) a_2
theorem legal_inv : Legal (@inv G kx C) := by unfold inv; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_pull J_2) (Plot.app (Plot.app (Obj.legal_prod J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                   (plot_id J_2) :) :) :) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (Plot.app
                                                   (Obj.legal_prod J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2)
                                                   (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pair J_2) (Plot.app (legal_wire J_2) (Plot.app
                                                   (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a_1 J_2)
                                                   (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (legal_wire J_2) (Plot.app (Plot.app (Obj.legal_prod J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                   (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) :)
                                                   (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app
                                                   (legal_wire J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) :) (Plot.app (Plot.app
                                                   (Knobs.Coherent.legal_fst J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (legal_wire J_2)
                                                   (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) :) :) (@plot_proof J_2 (fun i => Descends (Obj.prod
                                                   (x_1 (ieval r_1 i)) (x (ieval r (ieval r_1 i)))) (Obj.prod (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i))) (Knobs.Arr.pair (Knobs.snd (x_1 (ieval r_1 i)).wire (x (ieval r
                                                   (ieval r_1 i))).wire) (Knobs.fst (x_1 (ieval r_1 i)).wire (x (ieval r (ieval r_1 i))).wire))) fun i => inv._proof_1) :) a_2 :)
theorem legal_vert : Legal (@vert G kx C) := by unfold vert; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_pull J_2)
                                                  (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.app (Obj.legal_prod J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                                  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app
                                                  (Knobs.Coherent.legal_inr J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))
                                                  (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_proof fun i => Descends.inr (x (ieval r (ieval r_1 i))) (x_1
                                                  (ieval r_1 i)))) a_2
theorem legal_ker : Legal (@ker G kx C) := by unfold ker; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_pull J_2)
                                                (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Obj.legal_prod J_2) (Plot.app
                                                (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                (plot_id J_2))))) (Plot.app (Plot.app (Knobs.Coherent.legal_inl J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_proof fun i =>
                                                Descends.inl (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)))) a_2
theorem legal_relImage : Legal (@relImage G kx C) := by unfold relImage; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app
                                                          (legal_range J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                                                          (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_inf J_3) (Plot.app
  (Plot.app (Obj.legal_prod J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J_3)
  (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3)
  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) a_3) (Plot.app (legal_top J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))))
theorem legal_relPreimage : Legal (@relPreimage G kx C) := by unfold relPreimage; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app
                                                                (Plot.app (legal_dom J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                                (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app
  (legal_inf J_3) (Plot.app (Plot.app (Obj.legal_prod J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
  (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Plot.app
  (Plot.app (legal_prod J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (legal_top J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3))))))) a_3))
theorem legal_after : Legal (@after G kx C) := by unfold after; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                    (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_push J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4)
                                                       (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app
                                                       (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                       (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app
                                                       (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                       (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                       (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pair J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app
                                                       (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app
                                                       (legal_wire J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (legal_wire J_4)
                                                       (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
                                                       (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4)
                                                       (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                       (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app
                                                       (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app
                                                       (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                       (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                       (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4)
                                                       (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                       (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
                                                       (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                       (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                       (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                       (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                       (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
                                                       (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app
                                                       (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_4)
                                                       (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                       (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
                                                       (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
                                                       (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) :) :) (@plot_proof J_4 (fun i => Descends (Obj.prod (x (ieval r (ieval r_1
                                                       (ieval r_2 (ieval r_3 i))))) (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_2
                                                       (ieval r_2 (ieval r_3 i)))) (Knobs.Arr.pair (Knobs.fst (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2
                                                       (ieval r_3 i)))).wire) (Knobs.Arr.comp (Knobs.snd (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))).wire (x_2 (ieval r_2 (ieval r_3 i))).wire) (Knobs.snd (x (ieval r (ieval r_1 (ieval r_2
                                                       (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire)))) fun i => after._proof_1) :) (Plot.app (Plot.app (Plot.app
  (legal_inf J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (Descends.legal_pull J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4)
  (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app
  (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (Knobs.Coherent.legal_pair J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :)
  (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :)
  (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :)
  (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app
  (Knobs.Coherent.legal_fst J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :)
  (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_4) (Plot.app
  (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :)
  (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) :) :) (@plot_proof J_4 (fun i => Descends (Obj.prod (x (ieval r
  (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))))
  (Knobs.Arr.pair (Knobs.fst (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire) (Knobs.Arr.comp (Knobs.fst (x_1 (ieval r_1 (ieval r_2
  (ieval r_3 i)))).wire (x_2 (ieval r_2 (ieval r_3 i))).wire) (Knobs.snd (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire)))) fun i =>
  after._proof_2) :) a_4 :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_pull J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app
  (Knobs.Coherent.legal_snd J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (@plot_proof J_4 (fun i => Descends
  (Obj.prod (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i))))
  (Knobs.snd (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire)) fun i => after._proof_3) :) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :)
theorem legal_pair : Legal (@pair G kx C) := by unfold pair; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                  (Plot.app (Plot.app (Plot.app (legal_inf J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                     (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app
                                                     (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app
                                                     (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                                     (Descends.legal_pull J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                     (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
                                                     (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
                                                     (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app
                                                     (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app
                                                     (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app
                                                     (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pair J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                     (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app
                                                     (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app
                                                     (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                     (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
                                                     (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
                                                     (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_4) (Plot.app (legal_wire J_4)
                                                     (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                     (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                     (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                     (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J_4) (Plot.app (legal_wire J_4) (Plot.app
                                                     (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                     (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                                     (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                     (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
                                                     (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
                                                     (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
                                                     (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_4)
                                                     (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                     (plot_id J_4) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                     (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                     (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app
                                                     (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                     (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) :) :)
                                                     (@plot_proof J_4 (fun i => Descends (Obj.prod (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))))
                                                     (Obj.prod (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Knobs.Arr.pair (Knobs.fst (x (ieval r (ieval r_1 (ieval r_2
                                                     (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire) (Knobs.Arr.comp (Knobs.fst (x_1 (ieval r_1 (ieval r_2
                                                     (ieval r_3 i)))).wire (x_2 (ieval r_2 (ieval r_3 i))).wire) (Knobs.snd (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2
                                                     (ieval r_2 (ieval r_3 i)))).wire)))) fun i => after._proof_2) :) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) (Plot.app (Plot.app
  (Plot.app (Plot.app (Plot.app (Descends.legal_pull J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :)
  (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (Knobs.Coherent.legal_pair J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app
  (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_4) (Plot.app
  (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :)
  (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (Knobs.Coherent.legal_comp J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :)
  (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_2 J_4)
  (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4)
  (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_4) (Plot.app (legal_wire J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) (Plot.app (legal_wire J_4) (Plot.app (Plot.app (Obj.legal_prod J_4) (Plot.app
  (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4)
  (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4) :) :) :) :) :) :) :) :) :) (@plot_proof J_4 (fun i => Descends (Obj.prod (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2
  (ieval r_2 (ieval r_3 i))))) (Obj.prod (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_2 (ieval r_2 (ieval r_3 i)))) (Knobs.Arr.pair (Knobs.fst (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1
  (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire) (Knobs.Arr.comp (Knobs.snd (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))).wire (x_2 (ieval r_2 (ieval r_3 i))).wire) (Knobs.snd (x (ieval r (ieval r_1 (ieval r_2
  (ieval r_3 i))))).wire (Obj.prod (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) (x_2 (ieval r_2 (ieval r_3 i)))).wire)))) fun i => after._proof_1) :) a_4 :) :)

variable {R : (X ×ₕ Y).Sub} {x : X.El s} {y : Y.El s}

theorem mem_dom : x ∈ₕ R.dom ↔ ∃ y, x.pair y ∈ₕ R := by
  simp [dom,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image,El.exists_pair]

theorem mem_range : y ∈ₕ R.range ↔ ∃ x, El.pair x y ∈ₕ R := by
  simp [range,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,El.exists_pair]

@[simp] theorem mem_vert : y ∈ₕ R.vert ↔ El.pair 0 y ∈ₕ R := by simp [vert]
@[simp] theorem mem_ker : x ∈ₕ R.ker ↔ x.pair 0 ∈ₕ R := by simp [ker]

@[simp] theorem mem_inv {z : (Y ×ₕ X).El s} :
    z ∈ₕ R.inv ↔ z.snd.pair z.fst ∈ₕ R := by
  rw [inv, Descends.mem_pull, Descends.pair_act]
  rfl

theorem mem_relImage {U : X.Sub} :
    y ∈ₕ R.relImage U ↔ ∃ x, x ∈ₕ U ∧ x.pair y ∈ₕ R := by
  simp [relImage,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,and_comm]

theorem mem_relPreimage {V : Y.Sub} :
    x ∈ₕ R.relPreimage V ↔ ∃ y, y ∈ₕ V ∧ x.pair y ∈ₕ R := by
  simp [relPreimage,_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,and_comm]

open Descends in
private theorem act12 (z : (X ×ₕ Y ×ₕ Z).El s) :
    ((fst X _).pair ((fst Y Z).comp (snd ..))).act z = z.fst.pair z.snd.fst := by
  rw [pair_act (fst ..) ((fst Y Z).comp (snd ..)), comp_act (fst Y Z) (snd ..)]; rfl

open Descends in
private theorem act13 (z : (X ×ₕ Y ×ₕ Z).El s) :
    ((fst X _).pair ((snd Y Z).comp (snd ..))).act z = z.fst.pair z.snd.snd := by
  rw [pair_act (fst ..) ((snd Y Z).comp (snd ..)), comp_act (snd Y Z) (snd ..)]; rfl

theorem mem_after {S : (Y ×ₕ Z).Sub} {z : (X ×ₕ Z).El s} :
    z ∈ₕ S.after R ↔ ∃ y, z.fst.pair y ∈ₕ R ∧ El.pair y z.snd ∈ₕ S := by
  rw [after, Descends.mem_push]
  simp [act12, act13, El.exists_pair, El.ext_iff]

@[simp] theorem mem_pair {S : (X ×ₕ Z).Sub} {z : (X ×ₕ Y ×ₕ Z).El s} :
    z ∈ₕ R.pair S ↔ z.fst.pair z.snd.fst ∈ₕ R ∧ z.fst.pair z.snd.snd ∈ₕ S := by
  simp [pair, act12, act13]

theorem dim_vert_add_dom (R : (X ×ₕ Y).Sub) :
    R.vert.dim + R.dom.dim = R.dim := by
  have k : R ⊓ (Descends.fst X Y).pull ⊥ = (⊥ : X.Sub).prod R.vert := by
    apply ext
    rw [El.forall_pair]
    intro x y
    by_cases h : x = 0 <;> simp [h]
  simpa [k,dom] using (Descends.fst X Y).dim R

theorem dim_ker_add_range (R : (X ×ₕ Y).Sub) :
    R.ker.dim + R.range.dim = R.dim := by
  have k : R ⊓ (Descends.snd X Y).pull ⊥ = R.ker.prod ⊥ := by
    apply ext
    rw [El.forall_pair]
    intro x y
    by_cases h : y = 0 <;> simp [h]
  simpa [k,range] using (Descends.snd X Y).dim R

/-- No need to saturate the wire domain by the denominator. -/
theorem zone_dom (R : (X ×ₕ Y).Sub) :
    R.dom.zone = R.zone.image (Knobs.fst ..) := by
  change R.zone.image _ ⊔ X.den = _
  apply sup_eq_left.mpr
  intro s x hx
  apply Zone.mem_image.mpr
  exact ⟨x.pair 0, R.lo (by simpa [Obj.prod]), by simp⟩

end Obj.Sub
variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G}

theorem Zone.lift_image {I : NSA.Obj} [Testable I] {A B : I → kx.Wire}
    (U : ∀ i, C.Zone (A i)) (f : ∀ i, kx.Arr (A i) (B i)) (y : ∀ i, C.Pin s (B i))
    (h : ∀ i, y i ∈ₕ (U i).image (f i))
    (hA : Legal A) (hB : Legal B)
    (hU : Legal U) (hf : Legal f) (hy : Legal y) :
    ∃ x : ∀ i, C.Pin s (A i), Legal x ∧ ∀ i, x i ∈ₕ U i ∧ C.act (f i) (x i) = y i := by
  obtain ⟨J,r,t,e⟩ := Testable.exists_retract (A := I)
  obtain ⟨x,hx,g⟩ := C.lift_image
    (A := fun j => A (r j)) (B := fun j => B (r j))
    (U := fun j => U (r j)) (f := fun j => f (r j)) (y := fun j => y (r j))
    (by exact fun I_1 => plot_fun fun J_1 r_1 x a => Plot.app (hA J_1) (Plot.app (legal_ieval_const r J_1) a)) (by exact fun I_1 => plot_fun fun J_1 r_1 x a => Plot.app (hB J_1) (Plot.app (legal_ieval_const r J_1) a))
      (by exact fun I_1 => plot_fun fun J_1 r_1 x a => Plot.app (hU J_1) (Plot.app (legal_ieval_const r J_1) a)) (by exact fun I_1 => plot_fun fun J_1 r_1 x a => Plot.app (hf J_1) (Plot.app (legal_ieval_const r J_1) a))
      (by exact fun I_1 => plot_fun fun J_1 r_1 x a => Plot.app (hy J_1) (Plot.app (legal_ieval_const r J_1) a)) (fun _ => h _)
  let P (k : I → I) := ∃ x : ∀ i, C.Pin s (A (k i)), Legal x ∧
    ∀ i, x i ∈ₕ U (k i) ∧ C.act (f (k i)) (x i) = y (k i)
  have hp : P (fun i => r (t i)) := ⟨fun i => x (t i), by exact fun I_1 => plot_fun fun J_1 r_1 x_1 a => Plot.app (hx J_1) (Plot.app (legal_ieval_const t J_1) a),fun i => g _⟩
  rw [funext e] at hp
  exact hp

namespace Obj

variable {I : NSA.Obj} [Testable I] {X Y : I → C.Obj}

theorem lift_view {x : ∀ i, (X i).El s} (hx : Legal x) :
    ∃ p : ∀ i, C.Pin s (X i).wire, Legal p ∧
      ∃ h : ∀ i, p i ∈ₕ (X i).num, x = fun i => (X i).view (p i) (h i) := by
  obtain ⟨p,hp,g⟩ :=
    (legal_family_present_iff (fun i p x => ∃ h, x = (X i).view p h) x).mp hx
  choose h hh using g
  exact ⟨p,hp,h,funext hh⟩

/-- Legal lift: if one can complete `x` to satisfy the relation, one
can do so legally. -/
theorem Sub.lift_dom (R : ∀ i, (X i ×ₕ Y i).Sub) (x : ∀ i, (X i).El s)
    (h : ∀ i, x i ∈ₕ (R i).dom)
    (hX : Legal X) (hY : Legal Y)
    (hR : Legal R) (hx : Legal x) :
    ∃ y : ∀ i, (Y i).El s, Legal y ∧ ∀ i, (x i).pair (y i) ∈ₕ R i := by
  obtain ⟨p,hp,k,rfl⟩ := lift_view hx
  obtain ⟨z,hz,g⟩ := Zone.lift_image (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (hX J) a)) (Plot.app (hY J) a)))
    (hB := by exact fun I_1 => plot_fun fun J r x a => Plot.app (legal_wire J) (Plot.app (hX J) a))
    (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_zone J) (Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (hX J) a)) (Plot.app (hY J) a))) (Plot.app (hR J) a))
    (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Knobs.Coherent.legal_fst J) (Plot.app (legal_wire J) (Plot.app (hX J) a))) (Plot.app (legal_wire J) (Plot.app (hY J) a))) (hy := by exact fun I => hp I) (fun i =>
    (R i).zone)
    (fun i => Knobs.fst ..) p (by simpa [Sub.zone_dom] using h)
  let w (i : I) := (X i ×ₕ Y i).view (z i) ((R i).hi (g i).1)
  refine ⟨fun i => (w i).snd, by unfold w; exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (El.legal_snd J) (Plot.app (hX J) a)) (Plot.app (hY J) a)) (Plot.app (Plot.app (Plot.app (legal_view J) (Plot.app (Plot.app
                                   (Obj.legal_prod J) (Plot.app (hX J) a)) (Plot.app (hY J) a))) (Plot.app (hz J) a)) (plot_proof fun i => (R (x i)).hi (g (x i)).left)), fun i => ?_⟩
  have e : (w i).fst = (X i).view (p i) (k i) := by
    unfold w
    rw [El.view_fst, view_eq, ← act_fst,(g i).2]
    simp
  dsimp only
  rw [← e, El.eta]
  exact Sub.view_mem.mpr (g i).1

end Obj
end OAI.NumberTheory.RankCircuits.HX
