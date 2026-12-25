-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.HX.LittleOps

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Little
open Scale

abbrev knobs (G : Scale) : Knobs where
  Wire := Wire G
  Arr := Arr
  ar := G.Small
  prodCore := prod
  idCore := id
  compCore := MatZ.comp
  pairCore := pair
  fstCore := fst
  sndCore := snd
  inlCore := inl
  inrCore := inr
  piCore := pi
  tupleCore := tuple
  evalCore := eval
  diagCore := diag
  singleCore := single
  subtotalCore := subtotal

local instance {I : NSA.Obj.{0}} [(knobs G).Ar I] : G.Small I :=
  Knobs.Ar.size (K := knobs G)

instance : (knobs G).Coherent where
  legal_zero := show Legal (fun A B : Wire G => (0 : Arr A B)) by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_zero J_1) (Plot.app (Wire.legal_ix J_1) ‹Plot x_1›))
                                                                    (Plot.app (Wire.legal_ix J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (plot_proof fun i => (x_1 i).small)) (plot_proof
    fun i => (x (ieval r i)).small)
  legal_hadd := show Legal (fun A B : Wire G => fun f g : Arr A B => f+g) by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app
                                                                               (Plot.app (Plot.app (Plot.app (MatZ.legal_add J_3) (Plot.app (Wire.legal_ix J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3)
                                                                               (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Wire.legal_ix J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3)
                                                                               (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_proof fun i => (x_1 (ieval r_1 (ieval r_2 i))).small))
                                                                               (plot_proof fun i => (x (ieval r (ieval r_1 (ieval r_2 i)))).small)) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                                               (plot_id J_3)))) ‹Plot x_3›
  legal_neg := show Legal (fun A B : Wire G => fun f : Arr A B => -f) by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_neg J_2)
                                                                           (Plot.app (Wire.legal_ix J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Wire.legal_ix J_2) (Plot.app
                                                                           (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_proof fun i => (x_1
                                                                           (ieval r_1 i)).small)) (plot_proof fun i => (x (ieval r (ieval r_1 i))).small)) ‹Plot x_2›
  legal_hsub := show Legal (fun A B : Wire G => fun f g : Arr A B => f-g) by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app
                                                                               (Plot.app (Plot.app (Plot.app (MatZ.legal_sub J_3) (Plot.app (Wire.legal_ix J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3)
                                                                               (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Wire.legal_ix J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3)
                                                                               (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_proof fun i => (x_1 (ieval r_1 (ieval r_2 i))).small))
                                                                               (plot_proof fun i => (x (ieval r (ieval r_1 (ieval r_2 i)))).small)) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                                               (plot_id J_3)))) ‹Plot x_3›
  legal_comp := show Legal (fun A B D : Wire G =>
      fun (g : Arr B D) (f : Arr A B) =>
        g.comp f) by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_comp J_4) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (plot_proof fun i => (x_2 (ieval r_2 (ieval r_3 i))).small)) (plot_proof fun i => (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))).small)) (plot_proof fun i => (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).small)) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) ‹Plot x_4›
  legal_prod := legal_prod
  legal_id := legal_id
  legal_pair := legal_pair
  legal_fst := legal_fst
  legal_snd := legal_snd
  legal_inl := legal_inl
  legal_inr := legal_inr
  legal_pi := show Legal (fun I [(knobs G).Ar I] => @pi G I) by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_pi J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                                                  (plot_id J_1)))) (plot_proof fun i => instSmallOfArKnobs)
  legal_eval := show Legal (fun I [(knobs G).Ar I] => @eval G I) by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_eval J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                                      (legal_ieval_const r J_1) (plot_id J_1)))) (plot_proof fun i => instSmallOfArKnobs)
  legal_diag := show Legal (fun I [(knobs G).Ar I] => @diag G I) by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_diag J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                                      (legal_ieval_const r J_1) (plot_id J_1)))) (plot_proof fun i => instSmallOfArKnobs)
  legal_single := show Legal (fun I [(knobs G).Ar I] => @single G I) by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_single J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                                          (legal_ieval_const r J_1) (plot_id J_1)))) (plot_proof fun i => instSmallOfArKnobs)
  legal_subtotal := show Legal (fun I [(knobs G).Ar I] => @subtotal G I) by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_subtotal J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                                              (legal_ieval_const r J_1) (plot_id J_1)))) (plot_proof fun i => instSmallOfArKnobs)
  legal_tuple := show Legal (fun A I [(knobs G).Ar I] => @tuple G I A) by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (legal_tuple J_2) (Plot.app
                                                                            (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (plot_proof fun i => instSmallOfArKnobs)) (Plot.app (Plot.asLegal ‹Plot x› J_2)
    (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
  fst_pair f g := fst_pair f g
  snd_pair f g := snd_pair f g
  fst_inl A B := fst_pair (id A) 0
  fst_inr A B := fst_pair 0 (id B)
  snd_inl A B := snd_pair (id A) 0
  snd_inr A B := snd_pair 0 (id B)
  sum_id A B := sum_id A B
  eval_tuple h k := eval_tuple h k
  eval_diag A i := eval_tuple (i := i) (W := fun _ => A) (f := fun _ => id A) (by exact fun I => plot_fun fun J r x a => legal_auto A J) (by exact fun I => plot_fun fun J r x a => legal_auto (id A) J)
  subtotal_empty := subtotal_empty
  subtotal_plus A _ _ h := subtotal_plus A h
  eval_single_self h := eval_single_self h _
  eval_single_of_ne h hw := eval_single_ne hw h
  codiag_single A i := codiag_single A i
  comp_codiag f := comp_codiag f

/-- HX signature with Little wires: indices as wires and integer matrices as arrows. -/
abbrev sig (G : Scale) : Sig G where
  toKnobs := knobs G
  arity := ⟨by assumption⟩

end Little
end OAI.NumberTheory.RankCircuits.HX
