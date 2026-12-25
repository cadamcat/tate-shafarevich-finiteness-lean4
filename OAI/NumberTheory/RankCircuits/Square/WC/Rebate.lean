-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Clip
public import OAI.NumberTheory.RankCircuits.Square.WC.Spec

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable (a b) (f : X ⟶ₕ Y)

/-- Local deficit between reduced image-side cut and image generated
using the reduced graph over `U`. -/
def refund (U : X.Sub) (V : Y.Sub) (p : HPrime) : G.R :=
  (b.red p (f.pass U V)).leak
    ((Hom.snd ..).pass ((a ×ᵥ b).red p (f.graphOver U)) (b.red p V))

/-- Aggregate of local deficits over paying primes. -/
def rebate (U : X.Sub) (V : Y.Sub) : G.R :=
  Scale.sumOn t.pays (a.refund b f U V)

theorem legal_refund : Legal (@refund G _ C _ H t W) := by unfold refund; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                             fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => plot_fun fun J_8 r_7 x_8 a => plot_fun fun J_9 r_8 x_9 a => Plot.app (Plot.app (Plot.app
                                                             (Sub.legal_leak J_9) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_3› J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app
                                                             (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))) ‹Plot x_9›))
                                                             (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_red J_9) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app
                                                             (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9)
                                                             (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_9) (Plot.app (legal_ieval_const r_3 J_9)
                                                             (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app
                                                             (legal_ieval_const r_8 J_9) (plot_id J_9))))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app
                                                             (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))) ‹Plot x_9›) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pass J_9) (Plot.app
                                                             (Plot.asLegal ‹Plot x› J_9) (Plot.app (legal_ieval_const r J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9)
                                                             (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app
                                                             (legal_ieval_const r_8 J_9) (plot_id J_9)))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app
                                                             (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9)
                                                             (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9)
                                                             (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))) (Plot.app (Plot.asLegal ‹Plot x_7› J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9)
                                                             (plot_id J_9))))) (Plot.app (Plot.asLegal ‹Plot x_8› J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (Hom.legal_pass J_9) (Plot.app (Plot.app (Obj.legal_prod J_9) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app
    (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))) ‹Plot x_9›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_3› J_9) (Plot.app
    (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9)
    (plot_id J_9)))))))) ‹Plot x_9›))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_3› J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))) ‹Plot x_9›)) (Plot.app (Plot.app (Hom.legal_snd J_9) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))) ‹Plot x_9›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_3› J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))) ‹Plot x_9›))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_red J_9) (Plot.app (Plot.app (Obj.legal_prod J_9) (Plot.app (Plot.asLegal ‹Plot x› J_9) (Plot.app (legal_ieval_const r J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))))))) (plot_fun fun J r x a => Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J) (Plot.app (legal_ieval_const r_2 J) (Plot.app (legal_ieval_const r_3 J) (Plot.app (legal_ieval_const r_4 J) (Plot.app (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app (legal_ieval_const r_7 J) (Plot.app (legal_ieval_const r_8 J) (Plot.app
  (legal_ieval_const r J) (plot_id J)))))))))) ‹Plot x›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_3› J) (Plot.app (legal_ieval_const r_3 J) (Plot.app (legal_ieval_const r_4 J) (Plot.app (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app (legal_ieval_const r_7 J) (Plot.app (legal_ieval_const r_8 J) (Plot.app (legal_ieval_const r J) (plot_id J))))))))) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J_9) (Plot.app (Plot.asLegal ‹Plot x› J_9) (Plot.app (legal_ieval_const r J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))) ‹Plot x_9›) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_graphOver J_9) (Plot.app (Plot.asLegal ‹Plot x› J_9) (Plot.app (legal_ieval_const r J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9)
  (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9)
    (plot_id J_9))))))))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))) (Plot.app (Plot.asLegal ‹Plot x_7› J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_red J_9) (Plot.app (Plot.asLegal ‹Plot x_1› J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))) ‹Plot x_9›) (Plot.app (Plot.asLegal ‹Plot x_8› J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))
theorem legal_rebate : Legal (@rebate G _ C _ H t W) := by unfold rebate; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                             fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => plot_fun fun J_8 r_7 x_8 a => Plot.app (Plot.app (Plot.app (Plot.app (Scale.legal_sumOn J_8)
                                                             (legal_auto hPrimes J_8)) (legal_auto t.pays J_8)) (plot_proof fun i => Roof.pays_light t)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (Plot.app (legal_refund J_8) (Plot.app (Plot.asLegal ‹Plot x› J_8) (Plot.app (legal_ieval_const r J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app
  (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_8) (Plot.app
  (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app
  (legal_ieval_const r_7 J_8) (plot_id J_8)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app
  (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app
  (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_8) (Plot.app
  (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_8) (Plot.app
  (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8)
  (plot_id J_8))))) (Plot.app (Plot.asLegal ‹Plot x_7› J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))) ‹Plot x_8›)

theorem legal_refund_p (U : X.Sub) (V : Y.Sub) : Legal (a.refund b f U V) := by
  have ha : Legal X' := a.legal_hot
  have hb : Legal Y' := b.legal_hot
  exact fun I =>
          Plot.app
            (Plot.app
              (Plot.app
                (Plot.app
                  (Plot.app
                    (Plot.app
                      (Plot.app (Plot.app (Plot.app (legal_refund I) (legal_auto X I)) (legal_auto Y I))
                        (ha I))
                      (hb I))
                    (legal_auto a I))
                  (legal_auto b I))
                (legal_auto f I))
              (legal_auto U I))
            (legal_auto V I)

theorem refund_nonneg (U : X.Sub) (V : Y.Sub) (p : HPrime) :
    0 ≤ a.refund b f U V p := Sub.leak_nonneg ..

theorem rebate_nonneg (U : X.Sub) (V : Y.Sub) : 0 ≤ a.rebate b f U V :=
  Scale.sumOn_nonneg t.pays (f:=a.refund b f U V) (a.legal_refund_p b f U V) (fun p _ => a.refund_nonneg b f U V p)

theorem refund_le (U : X.Sub) (V : Y.Sub) (hp : p ∈ t.pays) :
    a.refund b f U V p ≤ a.rebate b f U V :=
  Scale.single_le_sumOn _ (a.legal_refund_p b f U V) (fun _ _ => refund_nonneg ..) hp

variable {a b f} [W.Sound]

namespace Spec

variable {f' : X' p ⟶ₕ Y' p} (hf : a.Spec b p f f')
include hf

theorem pass_le (U : X.Sub) (V : Y.Sub) :
    f'.pass (a.red p U) (b.red p V) ≤ b.red p (f.pass U V) :=
  sup_le (hf.red_maps le_sup_left) (red_mono _ hf.mem le_sup_right)

theorem le_stop (U : X.Sub) (V : Y.Sub) :
    a.red p (f.stop U V) ≤ f'.stop (a.red p U) (b.red p V) :=
  le_inf (red_mono _ hf.mem inf_le_left)
    (Hom.image_le.mp (hf.red_maps (f.image_stop U V)))

theorem refund_eq (U : X.Sub) (V : Y.Sub) :
    a.refund b f U V p =
      (b.red p (f.pass U V)).leak (f'.pass (a.red p U) (b.red p V)) := by
  simp [refund,hf.graphOver,Hom.pass]

theorem refund_eq_pass (U : X.Sub) (V : Y.Sub) :
    a.refund b f U V p = (b.red p (f.pass U V)).dim -
      (f'.pass (a.red p U) (b.red p V)).dim := by
  rw [hf.refund_eq,Sub.leak,inf_of_le_right (hf.pass_le U V)]

theorem refund_eq_stop (U : X.Sub) (V : Y.Sub) :
    a.refund b f U V p = (f'.stop (a.red p U) (b.red p V)).dim -
      (a.red p (f.stop U V)).dim := by
  have e := f'.dim_stop_pass (a.red p U) (b.red p V)
  rw [a.dim_red hf.mem,b.dim_red hf.mem] at e
  rw [hf.refund_eq_pass,a.dim_red hf.mem,b.dim_red hf.mem]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.res G t.bar
   let q3 := Sub.dim (Hom.pass f' (red a p U) (red b p V))
   let q4 := q2 * Sub.dim (Hom.pass f U V) - q3
   let q5 := Sub.dim (Hom.stop f' (red a p U) (red b p V))
   let q6 := q5 - q2 * Sub.dim (Hom.stop f U V)
   have q8 := @Scale.instIsStrictOrderedRingR G
   let q9 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q8 }
   have q10 := @Cash.Proof.normAtom (Scale.R G) q9 (Sub.dim (Hom.stop f U V))
   let q11 := Cash.Proof.pre (Sub.dim (Hom.stop f U V)) 1 Cash.Proof.eps
   have q12 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q9 q11)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
   have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q2) q10 q13
   let q15 := Cash.Proof.pre q2 1 q11
   have q16 := @Cash.Proof.cLeaf (Scale.R G) q9 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q5) (Cash.Proof.normNeg _ _ _ q14 q16) (@Cash.Proof.ajs _ _ _ _)
   have q18 := @Cash.Proof.normAtom (Scale.R G) q9 (Sub.dim (Hom.pass f U V))
   let q19 := Cash.Proof.pre (Sub.dim (Hom.pass f U V)) 1 Cash.Proof.eps
   have q20 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q9 q19)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
   have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q2) q18 q21
   let q23 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q24 := @Cash.Proof.cLeaf (Scale.R G) q9 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q3) q24
   let q26 := Cash.Proof.pre q2 1 q19
   let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
   let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   have q29 := Cash.Proof.normSub _ _ _ _ _ q22 q25 (@Cash.Proof.ajs (Scale.R G) q9 q27 q28)
   have q30 := @Cash.Proof.cLeaf (Scale.R G) q9 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q31 := @Cash.Proof.cLeaf (Scale.R G) q9 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
   have q34 := @Cash.Proof.both (Scale.R G) _ q28 q27 q32 q33 Cash.Proof.z Cash.Proof.z Cash.Proof.z q30 q31 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
   have q35 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q29 q34) (@Cash.Proof.both _ _ _ _ q32 q33 _ _ _ (@Cash.Proof.ajs _ _ _ q32) (@Cash.Proof.ajs _ _ _ q33) (@Cash.Proof.aj _ _ _ _))
   have q36 := fun (q7 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q6) => Cash.Proof.certify _ _ _ _ q35 q7
   have q38 := @Cash.Proof.cLeaf (Scale.R G) q9 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q39 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q40 := @Cash.Proof.cLeaf (Scale.R G) q9 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := Cash.Proof.both _ _ _ _ _ _ _ q38 q40 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
   let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
   let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
   have q44 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q28 q42) (Cash.Proof.node q27 q43)
   have q45 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q9 q28 q42) (@Cash.Proof.aj (Scale.R G) q9 q27 q43) q44
   have q46 := Cash.Proof.normSub _ _ _ _ _ q29 (Cash.Proof.normNeg _ _ _ q17 q41) q45
   have q47 := fun (q37 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q4) => Cash.Proof.certify _ _ _ _ q46 q37
   let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
   let q50 := Cash.Proof.node q32 q49
   let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
   let q52 := Cash.Proof.node q33 q51
   let q53 := Cash.Proof.pre (Sub.dim U) 1 Cash.Proof.eps
   have q54 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q9 q53)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
   have q56 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q2) (@Cash.Proof.normAtom (Scale.R G) q9 (Sub.dim U)) q55
   let q57 := Cash.Proof.pre (Sub.dim V) 1 Cash.Proof.eps
   have q58 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q9 q57)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
   have q60 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 q2) (@Cash.Proof.normAtom (Scale.R G) q9 (Sub.dim V)) q59
   have q61 := Cash.Proof.normAdd _ _ _ _ _ q56 q60 (@Cash.Proof.ajs _ _ _ _)
   have q62 := Cash.Proof.normSub _ _ _ _ _ q61 (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAdd _ _ q5 q3 q51 q32 _ (@Cash.Proof.normAtom (Scale.R G) q9 q5) (@Cash.Proof.normAtom (Scale.R G) q9 q3) (@Cash.Proof.ajs _ _ q51 q32))
     (@Cash.Proof.both _ _ q32 q51 q28 q43 _ _ _ q24 q40 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z))) (@Cash.Proof.both _ _ _ _ q28 q43 _ _ _ (@Cash.Proof.ajs _ _ _ q28) (@Cash.Proof.aj _ _ _ q43) (@Cash.Proof.aj _ _ _ _))
   have q63 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q62 e
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q23) (@Eq.refl Bool true)
   let q65 := Cash.Proof.pre q2 1 q57
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q65) (@Eq.refl Bool true)
   let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
   have q68 := Cash.Proof.mulL _ _ _ _ _ _ q64 q66 (@Cash.Proof.aj (Scale.R G) q9 q32 q67)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q39) (@Eq.refl Bool true)
   let q70 := Cash.Proof.pre q2 1 q53
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q70) (@Eq.refl Bool true)
   let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q70
   have q73 := Cash.Proof.mulL _ _ _ _ _ _ q71 q69 (@Cash.Proof.aj (Scale.R G) q9 q72 q51)
   have q74 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q32 q67) (Cash.Proof.node q72 q51)
   have q75 := Cash.Proof.heqMul _ _ _ q63 (Cash.Proof.mulL _ _ _ _ _ _ q68 q73 q74)
   let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
   let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   have q78 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q9 (Sub.dim U)) (@Cash.Proof.normAtom (Scale.R G) q9 (Sub.dim V)) (@Cash.Proof.aj (Scale.R G) q9 q76 q77)
   have q79 := Cash.Proof.normAdd _ _ _ _ _ q10 q18 (@Cash.Proof.ajs _ _ _ _)
   have q80 := @Cash.Proof.cLeaf (Scale.R G) q9 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q81 := @Cash.Proof.cLeaf (Scale.R G) q9 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := Cash.Proof.both _ _ _ _ _ _ _ q80 q81 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)
   let q83 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q85 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.node q76 q83) (Cash.Proof.node q77 q84)
   have q86 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q9 q76 q83) (@Cash.Proof.aj (Scale.R G) q9 q77 q84) q85
   have q87 := Cash.Proof.normSub _ _ _ _ _ q78 (Cash.Proof.normNeg _ _ _ q79 q82) q86
   have q88 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q87 (@Hom.dim_stop_pass G κC C X Y f U V)
   have q89 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q9 q53)
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
   have q91 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q9 q19)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 rfl
   have q93 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) q33
   have q94 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q9 q57)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
   have q96 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q9 q11)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q96 rfl
   have q98 := @Cash.Proof.aj (Scale.R G) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) q49
   have q99 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q90 q92 q93) (Cash.Proof.mulL _ _ _ _ _ _ q95 q97 q98) (@Cash.Proof.ajs _ _ _ _)
   have q100 := @Cash.Proof.cLeaf (Scale.R G) q9 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q101 := @Cash.Proof.right0 (Scale.R G) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) q49 q67 Cash.Proof.z q49 q100 (@Cash.Proof.azl (Scale.R G) q9 q49)
   have q102 := Cash.Proof.left1 _ _ _ _ _ q101 (@Cash.Proof.aj (Scale.R G) q9 q32 q49)
   have q103 := @Cash.Proof.cLeaf (Scale.R G) q9 q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q104 := @Cash.Proof.right0 (Scale.R G) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) q33 q72 Cash.Proof.z q33 q103 (@Cash.Proof.azl (Scale.R G) q9 q33)
   have q105 := Cash.Proof.left0 _ _ _ _ _ q104 (@Cash.Proof.aj (Scale.R G) q9 q33 q51)
   have q106 := Cash.Proof.both _ _ _ _ _ _ _ q102 q105 (@Cash.Proof.aj (Scale.R G) q9 q50 q52)
   have q107 := Cash.Proof.hadd _ _ _ _ _ q75 (Cash.Proof.heqMul _ _ _ q88 q99) q106
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q23) rfl
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q15) (@Eq.refl Bool true)
   have q110 := @Cash.Proof.mulL (Scale.R G) _ q32 q49 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q28 q42 (Cash.Proof.node q28 q42) q108 q109 (@Cash.Proof.aj (Scale.R G) q9 q28 q42)
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q26) (@Eq.refl Bool true)
   have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q9 q39) rfl
   have q113 := @Cash.Proof.mulL (Scale.R G) _ q33 q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q27 q43 (Cash.Proof.node q27 q43) q111 q112 (@Cash.Proof.aj (Scale.R G) q9 q27 q43)
   have q114 := Cash.Proof.heqMul _ _ _ q107 (Cash.Proof.mulL _ _ _ _ _ _ q110 q113 q44)
   have q116 := fun (q48 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q50 q52)) => have q115 := (Cash.Proof.hadd _ _ _ _ _ q48 q114 (@Cash.Proof.both _ _ q50 q52 _ _ _ _ _ (@Cash.Proof.both _ _ q32 q49 q28 q42 _ _ _ q24 q38
     (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) (@Cash.Proof.both _ _ q33 q51 q27 q43 _ _ _ (@Cash.Proof.cLeaf _ _ q26 _ _ (@Eq.refl Bool true)) q40 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) (@Cash.Proof.azl
     (Scale.R G) q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q115 :)
   have q119 := fun (q1 : ¬q4 = q6) => have q117 := (Or.resolve_left (Or.imp q36 q47 (Cash.Proof.neCases _ _ _ q1)) q116 :); have q118 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q117 q107 (@Cash.Proof.both _ _ _ _ q50 q52 _ _ _
     (@Cash.Proof.both _ _ q28 q42 q32 q49 _ _ _ q30 q16 (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) (@Cash.Proof.both _ _ q27 q43 q33 q51 _ _ _ q31 (@Cash.Proof.cLeaf _ _ q39 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
     (Scale.R G) q9 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q118 :)
   exact Classical.byContradiction q119)

theorem refund_eq_bar (U : X.Sub) (V : Y.Sub) :
    a.refund b f U V p = G.res t.bar * (f.image U).leak V -
      (f'.image (a.red p U)).leak (b.red p V) := by
  rw [hf.refund_eq_pass,b.dim_red hf.mem,Sub.leak_eq,Sub.leak_eq,b.dim_red hf.mem]
  unfold Hom.pass
  ring

set_option maxHeartbeats 4000000 in
theorem refund_lip (U U' : X.Sub) (V V' : Y.Sub) :
    a.refund b f U V p - a.refund b f U' V' p ≤
      G.res t.bar * (U.delta U' + V.delta V') := by
  rw [hf.refund_eq_pass,hf.refund_eq_pass,b.dim_red hf.mem,b.dim_red hf.mem]
  have e : (f.pass U V).dim - (f.pass U' V').dim ≤ U.leak U' + V.leak V' := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Hom.pass f U V
     let q3 := Hom.pass f U' V'
     have q4 := @Sub.leak_nonneg G κC C X (Hom.stop f U V) (Hom.stop f U' V')
     have q5 := @Scale.instIsStrictOrderedRingR G
     let q6 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
     have q7 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q4
     have q8 := @Cash.Proof.normAtom (Scale.R G) q6 (Sub.leak U U')
     have q9 := @Cash.Proof.normAtom (Scale.R G) q6 (Sub.leak V V')
     let q10 := Cash.Proof.pre (Sub.leak U U') 1 Cash.Proof.eps
     let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     let q12 := Cash.Proof.pre (Sub.leak V V') 1 Cash.Proof.eps
     let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     have q14 := Cash.Proof.normAdd _ _ _ _ _ q8 q9 (@Cash.Proof.ajs (Scale.R G) q6 q11 q13)
     have q15 := @Cash.Proof.normAtom (Scale.R G) q6 (Sub.leak (Hom.stop f U V) (Hom.stop f U' V'))
     have q16 := @Cash.Proof.normAtom (Scale.R G) q6 (Sub.leak q2 q3)
     have q17 := Cash.Proof.normAdd _ _ _ _ _ q15 q16 (@Cash.Proof.aj _ _ _ _)
     let q18 := Cash.Proof.pre (Sub.leak (Hom.stop f U V) (Hom.stop f U' V')) 1 Cash.Proof.eps
     have q19 := @Cash.Proof.cLeaf (Scale.R G) q6 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q20 := Cash.Proof.pre (Sub.leak q2 q3) 1 Cash.Proof.eps
     have q21 := @Cash.Proof.cLeaf (Scale.R G) q6 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := Cash.Proof.both _ _ _ _ _ _ _ q19 q21 (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)
     let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
     let q24 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
     let q25 := Cash.Proof.node q23 q13
     have q26 := @Cash.Proof.aj (Scale.R G) q6 q25 (Cash.Proof.node q11 q24)
     have q27 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q6 q13 q23) (@Cash.Proof.aj (Scale.R G) q6 q11 q24) q26
     have q28 := Cash.Proof.normSub _ _ _ _ _ q14 (Cash.Proof.normNeg _ _ _ q17 q22) q27
     have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (@Hom.leak_stop_pass G κC C X Y f U U' V V')
     let q30 := Cash.Proof.pre (Sub.dim q3) 1 Cash.Proof.eps
     have q31 := @Cash.Proof.cLeaf (Scale.R G) q6 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 (Sub.dim q3)) q31
     let q33 := Cash.Proof.pre (Sub.dim q2) 1 Cash.Proof.eps
     let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
     let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
     have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 (Sub.dim q2)) q32 (@Cash.Proof.aj (Scale.R G) q6 q34 q35)
     have q37 := @Cash.Proof.cLeaf (Scale.R G) q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q38 := @Cash.Proof.cLeaf (Scale.R G) q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)
     let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
     have q41 := @Cash.Proof.ajs (Scale.R G) q6 q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
     have q42 := @Cash.Proof.aj (Scale.R G) q6 (Cash.Proof.node q34 q40) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q35)
     have q43 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q6 q34 q40) q41 q42
     have q44 := Cash.Proof.normSub _ _ _ _ _ q36 (Cash.Proof.normNeg _ _ _ q14 q39) q43
     have q46 := @Cash.Proof.left1 (Scale.R G) _ q23 q13 q40 Cash.Proof.z q23 q37 (@Cash.Proof.azr (Scale.R G) q6 q23)
     let q47 := Cash.Proof.node q34 q23
     have q48 := @Cash.Proof.right1 (Scale.R G) _ q34 q40 q25 q23 q47 q46 (@Cash.Proof.aj (Scale.R G) q6 q34 q23)
     let q49 := Cash.Proof.node q35 q24
     have q50 := Cash.Proof.both _ _ _ _ _ _ _ q38 (@Cash.Proof.ajs (Scale.R G) q6 q24 q35) (@Cash.Proof.azl (Scale.R G) q6 q49)
     have q51 := Cash.Proof.both _ _ _ _ _ _ _ q48 q50 (@Cash.Proof.aj (Scale.R G) q6 q47 q49)
     have q52 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 (Sub.dim q3)) q16 (@Cash.Proof.aj _ _ _ _)
     have q53 := @Cash.Proof.cLeaf (Scale.R G) q6 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 (Sub.dim q2)) q53
     have q55 := @Cash.Proof.ajs (Scale.R G) q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf ⟨1, 0, 0⟩ q20)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
     have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q52 q54 q55) (@Sub.dim_le_add_leak G κC C Y q2 q3)
     have q59 := fun (q1 : ¬Sub.dim q2 - Sub.dim q3 ≤ Sub.leak U U' + Sub.leak V V') => have q45 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 (@Cash.Proof.negLE _ _ _ _ q1) :); have q57 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
       (Cash.Proof.hadd _ _ _ _ _ q29 q45 q51) q56 (@Cash.Proof.both _ _ q47 q49 _ _ q23 _ q23 (@Cash.Proof.left0 _ _ q34 q23 _ _ q23 q53 (@Cash.Proof.azl _ _ q23)) (@Cash.Proof.both _ _ q35 q24 _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q30 _ _ rfl)
       (@Cash.Proof.cLeaf _ _ q20 _ _ rfl) (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)) (@Cash.Proof.azr (Scale.R G) q6 q23)) :); have q58 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q57 q19 :); (Cash.Proof.hfalse q58 :)
     exact Classical.byContradiction q59)
  have e' : (f'.pass (a.red p U') (b.red p V')).dim - (f'.pass (a.red p U) (b.red p V)).dim ≤
      G.res t.bar * (U'.leak U + V'.leak V) := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := red a p U'
     let q3 := red b p V'
     let q4 := Hom.pass f' q2 q3
     let q5 := Sub.dim q4
     let q6 := red a p U
     let q7 := red b p V
     let q8 := Hom.pass f' q6 q7
     let q9 := Sub.dim q8
     let q10 := Scale.res G t.bar
     have q11 := @Sub.leak_nonneg G κH H (X' p) (Hom.stop f' q2 q3) (Hom.stop f' q6 q7)
     have q12 := @Scale.instIsStrictOrderedRingR G
     let q13 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q12 }
     have q14 := @Cash.Proof.certify _ q13 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
       (@Cash.Proof.azr _ _ _)) q11
     let q15 := Sub.leak q2 q6
     let q16 := Sub.leak q3 q7
     have q17 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q13 q15) (@Cash.Proof.normAtom (Scale.R G) q13 q16) (@Cash.Proof.aj _ _ _ _)
     let q18 := Sub.leak (Hom.stop f' q2 q3) (Hom.stop f' q6 q7)
     let q19 := Sub.leak q4 q8
     let q20 := Cash.Proof.pre q18 1 Cash.Proof.eps
     let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
     let q22 := Cash.Proof.pre q19 1 Cash.Proof.eps
     let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
     have q24 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q13 q18) (@Cash.Proof.normAtom (Scale.R G) q13 q19) (@Cash.Proof.ajs (Scale.R G) q13 q21 q23)
     have q25 := @Cash.Proof.cLeaf (Scale.R G) q13 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q26 := @Cash.Proof.cLeaf (Scale.R G) q13 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
     let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
     have q29 := @Cash.Proof.both (Scale.R G) _ q23 q21 q27 q28 Cash.Proof.z Cash.Proof.z Cash.Proof.z q25 q26 (@Cash.Proof.azl (Scale.R G) q13 Cash.Proof.z)
     let q30 := Cash.Proof.pre q15 1 Cash.Proof.eps
     let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
     let q32 := Cash.Proof.pre q16 1 Cash.Proof.eps
     let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
     let q34 := Cash.Proof.node q31 q33
     have q35 := @Cash.Proof.aj (Scale.R G) q13 q27 (Cash.Proof.node q34 q28)
     have q36 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q13 q34 q28) q35
     have q37 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q24 q29) q36
     have q38 := @Hom.leak_stop_pass G κH H (X' p) (Y' p) f' q2 q6 q3 q7
     have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q37 q38
     have q40 := @Cash.Proof.epsL (Scale.R G) q13 (Cash.Proof.pre (Sub.leak V' V) 1 Cash.Proof.eps)
     have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q10 _ _ _ 1 q40) rfl
     have q42 := @Cash.Proof.epsL (Scale.R G) q13 (Cash.Proof.pre (Sub.leak U' U) 1 Cash.Proof.eps)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q10 _ _ _ 1 q42) rfl
     let q44 := Cash.Proof.pre q10 1 (Cash.Proof.pre (Sub.leak V' V) 1 Cash.Proof.eps)
     let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
     let q46 := Cash.Proof.pre q10 1 (Cash.Proof.pre (Sub.leak U' U) 1 Cash.Proof.eps)
     let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
     have q48 := Cash.Proof.mulR _ _ _ _ _ _ q41 q43 (@Cash.Proof.ajs (Scale.R G) q13 q45 q47)
     have q49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q13 q10) (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.ajs _ _ _ _)) q48
     have q50 := @Cash.Proof.cLeaf (Scale.R G) q13 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q51 := @Cash.Proof.cLeaf (Scale.R G) q13 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
     let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
     have q54 := @Cash.Proof.both (Scale.R G) _ q47 q45 q52 q53 Cash.Proof.z Cash.Proof.z Cash.Proof.z q50 q51 (@Cash.Proof.azl (Scale.R G) q13 Cash.Proof.z)
     let q55 := Cash.Proof.pre q9 1 Cash.Proof.eps
     have q56 := @Cash.Proof.cLeaf (Scale.R G) q13 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q13 q9) q56
     let q58 := Cash.Proof.pre q5 1 Cash.Proof.eps
     let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
     let q60 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
     have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q13 q5) q57 (@Cash.Proof.aj (Scale.R G) q13 q59 q60)
     let q62 := Cash.Proof.node q59 q60
     have q63 := @Cash.Proof.aj (Scale.R G) q13 q52 (Cash.Proof.node q53 q62)
     have q64 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q13 q62 q53) q63
     have q65 := Cash.Proof.normSub _ _ _ _ _ q61 (Cash.Proof.normNeg _ _ _ q49 q54) q64
     have q67 := @red_leak _ _ _ _ _ _ _ Y Y' _ qi1 b (mem hf) V' V
     have q68 := @Cash.Proof.normAtom (Scale.R G) q13 (Sub.leak V' V)
     have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q13 q10) q68 q41
     have q70 := @Cash.Proof.cLeaf (Scale.R G) q13 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
     have q72 := @Cash.Proof.normNeg (Scale.R G) _ q16 q33 q71 (@Cash.Proof.normAtom (Scale.R G) q13 q16) q70
     have q73 := Cash.Proof.normSub _ _ _ _ _ q69 q72 (@Cash.Proof.ajs (Scale.R G) q13 q45 q71)
     have q74 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 q67
     have q76 := @red_leak _ _ _ _ _ _ _ X X' _ qi1 a (mem hf) U' U
     have q77 := @Cash.Proof.normAtom (Scale.R G) q13 (Sub.leak U' U)
     have q78 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q13 q10) q77 q43
     have q79 := @Cash.Proof.cLeaf (Scale.R G) q13 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
     have q81 := @Cash.Proof.normNeg (Scale.R G) _ q15 q31 q80 (@Cash.Proof.normAtom (Scale.R G) q13 q15) q79
     have q82 := Cash.Proof.normSub _ _ _ _ _ q78 q81 (@Cash.Proof.ajs (Scale.R G) q13 q47 q80)
     have q83 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q82 q76
     have q84 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q13 q9) (@Cash.Proof.normAtom (Scale.R G) q13 q19) (@Cash.Proof.ajs _ _ _ q23)
     have q85 := @Cash.Proof.cLeaf (Scale.R G) q13 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
     have q87 := @Cash.Proof.normNeg (Scale.R G) _ q5 q59 q86 (@Cash.Proof.normAtom (Scale.R G) q13 q5) q85
     let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
     let q89 := Cash.Proof.node q86 q88
     have q90 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q13 q88 q86) (@Cash.Proof.aj (Scale.R G) q13 q23 q89)
     have q91 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q84 q87 q90) (@Sub.dim_le_add_leak G κH H (Y' p) q4 q8)
     have q92 := Cash.Proof.hadd _ _ _ _ _ q83 q91 (@Cash.Proof.right1 _ _ q23 q89 _ _ _ (@Cash.Proof.aj _ _ _ q89) (@Cash.Proof.aj _ _ q23 _))
     have q93 := @Cash.Proof.cLeaf (Scale.R G) q13 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q94 := @Cash.Proof.both (Scale.R G) _ q59 q60 q86 q88 Cash.Proof.z Cash.Proof.z Cash.Proof.z q85 q93 (@Cash.Proof.azl (Scale.R G) q13 Cash.Proof.z)
     have q95 := @Cash.Proof.cLeaf (Scale.R G) q13 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q96 := @Cash.Proof.left0 (Scale.R G) _ q52 q71 q47 Cash.Proof.z q71 q95 (@Cash.Proof.azl (Scale.R G) q13 q71)
     let q97 := Cash.Proof.node q80 q71
     have q98 := @Cash.Proof.right1 (Scale.R G) _ q80 q47 (Cash.Proof.node q52 q71) q71 q97 q96 (@Cash.Proof.aj (Scale.R G) q13 q80 q71)
     have q99 := Cash.Proof.both _ _ _ _ _ _ _ q98 q94 (@Cash.Proof.azr (Scale.R G) q13 q97)
     have q100 := @Cash.Proof.right1 (Scale.R G) _ q23 (Cash.Proof.node (Cash.Proof.node q80 q47) q89) (Cash.Proof.node (Cash.Proof.node q52 q71) q62) q97 (Cash.Proof.node q23 q97) q99 (@Cash.Proof.aj (Scale.R G) q13 q23 q97)
     have q104 := fun (q1 : ¬q5 - q9 ≤ q10 * (Sub.leak U' U + Sub.leak V' V)) => have q66 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q65 (@Cash.Proof.negLE _ _ _ _ q1) :); have q75 := (Cash.Proof.hadd _ _ _ _ _ q66 q74
       (@Cash.Proof.both _ _ q52 _ q71 q45 _ q62 _ (@Cash.Proof.aj _ _ q52 q71) (@Cash.Proof.left0 _ _ q53 q62 q45 _ q62 (@Cash.Proof.cLeaf _ _ q44 _ _ rfl) (@Cash.Proof.azl _ _ q62)) (@Cash.Proof.aj _ _ _ q62)) :);
       have q101 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q75 q92 q100 :); have q102 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q101 (@Cash.Proof.both _ _ q27 _ q23 q97 _ q28 q28
       (@Cash.Proof.cLeaf _ _ q22 _ _ rfl) (@Cash.Proof.left0 _ _ q34 q28 q97 _ q28 (@Cash.Proof.both _ _ q31 q33 q80 q71 _ _ _ q79 q70 (@Cash.Proof.azl (Scale.R G) q13 Cash.Proof.z)) (@Cash.Proof.azl _ _ q28))
       (@Cash.Proof.azl _ _ q28)) :); have q103 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q14 q102 q26 :); (Cash.Proof.hfalse q103 :)
     exact Classical.byContradiction q104)
  have h : 0 ≤ G.res t.bar := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := Scale.res G t.bar
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  let q6 := Tropic.Step.one q5
                                  have q9 := fun (q7 : Tropic.Good q5 false false t.bar) => @Iff.mp (0 < t.bar) (¬Tropic.Good q5 true true t.bar) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) t.bar) (And.left (@Roof.bar_bounds G t))
                                    (Tropic.Step.of_zero q5 t.bar true q7)
                                  have q10 := Tropic.Step.cmp_link q5 (Scale.v t.r) t.bar q6 (And.right (@Roof.bar_bounds G t)) q9
                                  let q11 := Scale.R.val q2
                                  let q12 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q11
                                  let q13 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => t.bar - q11) fun h => q6) (Tropic.fork q5 2 (fun h => q12) (Tropic.fork q5 3 (fun h => q11)
                                                                     fun h => Scale.v G))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h => t.bar) (Tropic.fork q5 7 (fun h => Scale.v t.h)
                                    (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 (Scale.v t.h)) fun h => Tropic.Step.zero q5))) }
                                  have q14 := Tropic.spot_intro q5 q13 5 (Tropic.Step.cost q5 (Scale.v G)) 9 rfl rfl
                                  have q15 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v t.h) (Scale.v G)) (Scale.v t.r))
                                  have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                  have q17 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) (Scale.v G) q6) (Iff.refl (¬Grow (Scale.v t.h) (Scale.v G) 1)) (@And.left _ _ (@Roof.gaps_h G t))
                                  let q18 := Tropic.Step.two q5
                                  have q19 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v t.h) (Scale.v G)) (Scale.v t.r))
                                  have q20 := Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q5 q13 4 (Scale.v G) 9 rfl rfl) _ _ q14 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q17) q19
                                  have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q14 q16) _ q20
                                  have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 9 rfl rfl))) _ q21
                                  have q23 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1))
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
                                  have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 (Scale.v G) 9 rfl rfl) q17 q10 _ q22 q23
                                  have q26 := Tropic.spot_intro q5 q13 7 (Scale.v t.h) 9 rfl rfl
                                  have q27 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.r) (Scale.v t.h) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_h G t)))
                                  have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q13 _ _ (@Tropic.Mag.ofOne q5 q13 _ (Tropic.spot_intro q5 q13 1 q6 9 rfl rfl))) _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.marked q5 q13 _ _ _
                                    (@Tropic.spot_intro q5 q13 8 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15))) _ (@Tropic.Mag.weak q5 q13 _ q18 _ _ q26 _ _ (@Tropic.spot_intro q5 q13 8 _ 9 rfl rfl)
                                    (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 _ _ q6 q27) q19))
                                  have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 9 rfl rfl) _ _ q26 q27 q10 _ q28 (@Tropic.checked q5 q13 _ 9 rfl rfl)
                                  have q31 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) t.bar q6) => have q25 := (Tropic.Mag.joinOut _ _ _ _ q24 (@Tropic.Mag.forceOut q5 q13 _ _ q6 _ (Tropic.spot_intro q5 q13 1 q6 9 rfl rfl) _ _
                                    (@Tropic.spot_intro q5 q13 6 _ 9 rfl rfl) q3 q10 _ (@Tropic.Mag.weak q5 q13 _ _ _ _ (@Tropic.spot_intro q5 q13 6 _ 9 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 1 q6 9 rfl rfl) (And.right
                                    (@Roof.bar_bounds G t)) q9 (@Tropic.Mag.rightMark q5 _ _ _ q15)) (@Tropic.checked q5 q13 _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q29) :)
                                  have q32 := Tropic.Op.impApp _ _ (@Scale.res_approx G t.bar) (Classical.byContradiction q31)
                                  have q33 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 (t.bar - q11)) (@Iff.refl _) q32
                                  have q37 := fun (q35 : ¬Tropic.Good q5 true false t.bar) => @Iff.mp (0 < t.bar) (¬Tropic.Good q5 true true t.bar) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) t.bar) (And.left (@Roof.bar_bounds G t))
                                    (Tropic.Step.sign_cover _ _ q35)
                                  have q38 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q13 6 t.bar 9 rfl rfl) (Classical.byContradiction q37)
                                  have q39 := Tropic.spot_intro q5 q13 0 (t.bar - q11) 9 rfl rfl
                                  have q51 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q11))
                                  have q62 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q12 _ (Tropic.spot_intro q5 q13 2 q12 9 rfl rfl) q11 _ (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl) _ _
                                    (@Tropic.spot_intro q5 q13 9 _ 9 rfl rfl) (@Tropic.Op.subRow q5 _ q11)))
                                  have q63 := Tropic.spot_intro q5 q13 9 (Tropic.Step.zero q5) 9 rfl rfl
                                  have q71 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                  have q73 := fun (q1 : ¬0 ≤ q2) => have q43 := (fun (q42 : Tropic.Good q5 true false q11) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q2) q42) :); have q45 := (fun (q34 : ¬Tropic.Promo q5 true q11 (t.bar - q11)) =>
                                    have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 6)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q34) :);
                                    have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q11 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 0 _ 9 rfl rfl) q11 _ (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl) _ _
                                    (@Tropic.spot_intro q5 q13 6 _ 9 rfl rfl) (@Tropic.Op.subRow q5 _ q11))) _ q40 :); (Tropic.Lin.finish q5 q13 true q11 false (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl)
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q41 0 (@Tropic.checked q5 q13 _ 9 rfl rfl) q43 :) :); have q46 := (Tropic.Step.promo_cmp _ _ _ _
                                    (Classical.byContradiction q45) :); have q49 := (fun (q47 : Tropic.Good q5 false false q11) => have q48 := (@Iff.mpr _ (Tropic.Good q5 true false q11) (@RTrop.le G 0 q2)
                                    (Tropic.Step.of_zero q5 q11 false q47) :); (q1 q48 :) :); have q55 := (fun (q52 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q11) => have q53 := (Tropic.Step.of_zero q5 q11 false (@Iff.mp _ _
                                    (@Tropic.Op.eqZero q5 q11) q52) :); have q54 := (@Iff.mpr _ (Tropic.Good q5 true false q11) (@RTrop.le G 0 q2) q53 :); (q1 q54 :) :); have q56 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2)
                                    (Iff.mpr q51 q55) :); have q58 := (fun (q50 : ¬Tropic.Cmp q5 (Scale.v G) q6 q12) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q12) (@Iff.refl _) q56 (@Iff.mpr _ _ (@Iff.refl _) q50) :);
                                    have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q5 q13 2 q12 9 rfl rfl) (Classical.byContradiction q58) q10 (Tropic.Mag.rootMark q5
                                    (Scale.v G)) :); have q60 := (Tropic.Mag.weak _ _ _ q18 _ _ (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl) _ _ q39 q46 q49 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q66 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q58) q10 :); have q68 := (fun (q61 : ¬Tropic.Cmp q5 q18 q12 q11) => have q64 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl) q61 :);
                                    have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9))) (Tropic.Lin.ofGood _ _ false q12 true _ _ q63 rfl) (Tropic.Pack.spot (Nat.pow 9 3)) q64 :);
                                    (Tropic.Lin.finish q5 q13 false q12 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q5 q13 2 q12 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9)))
                                    (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q65) 0 (@Tropic.checked q5 q13 _ 9 rfl rfl) q66 :) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _
                                    (Tropic.spot_intro q5 q13 2 q12 9 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q11 9 rfl rfl) (Classical.byContradiction q68) q66 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                    have q70 := (Tropic.Mag.plus _ _ _ _ q59 _ (Tropic.Mag.plus _ _ _ _ q60 _ q69) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q5 q13 1 q6 9 rfl rfl) q33
                                    (Tropic.Step.cmp_link _ q18 _ _ q46 q49) _ q70 q71 :); (Tropic.Mag.finish _ _ q72 :)
                                  exact Classical.byContradiction q73)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.res G t.bar
   let q3 := Sub.dim (Hom.pass f U V)
   let q4 := Sub.dim (Hom.pass f' (red a p U) (red b p V))
   let q5 := Sub.dim (Hom.pass f' (red a p U') (red b p V'))
   let q6 := q2 * (Sub.delta U U' + Sub.delta V V')
   have q7 := @Scale.instIsStrictOrderedRingR G
   let q8 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q7 }
   have q9 := @Cash.Proof.certify _ q8 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom _ _ q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) h
   have q10 := @Cash.Proof.normAtom (Scale.R G) q8 (Sub.dim (Hom.pass f U' V'))
   let q11 := Cash.Proof.pre (Sub.dim (Hom.pass f U' V')) 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf (Scale.R G) q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q13 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   have q15 := @Cash.Proof.aj (Scale.R G) q8 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q3) (Cash.Proof.normNeg _ _ _ q10 q12) q15
   have q17 := @Cash.Proof.cLeaf (Scale.R G) q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := @Cash.Proof.cLeaf (Scale.R G) q8 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q19 := Cash.Proof.both _ _ _ _ _ _ _ q17 q18 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
   have q20 := @Cash.Proof.normAtom (Scale.R G) q8 (Sub.leak U U')
   have q21 := @Cash.Proof.normAtom (Scale.R G) q8 (Sub.leak V V')
   let q22 := Cash.Proof.pre (Sub.leak U U') 1 Cash.Proof.eps
   let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
   let q24 := Cash.Proof.pre (Sub.leak V V') 1 Cash.Proof.eps
   let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
   have q26 := Cash.Proof.normAdd _ _ _ _ _ q20 q21 (@Cash.Proof.aj (Scale.R G) q8 q23 q25)
   let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   have q29 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.node q27 q23) (Cash.Proof.node q28 q25)
   have q30 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q8 q23 q27) (@Cash.Proof.ajs (Scale.R G) q8 q25 q28) q29
   have q31 := Cash.Proof.normSub _ _ _ _ _ q26 (Cash.Proof.normNeg _ _ _ q16 q19) q30
   have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 e
   have q33 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q8 q13)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q33 rfl
   have q35 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q8 q22)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
   let q37 := Cash.Proof.pre q2 1 q13
   let q38 := Cash.Proof.pre q2 1 q22
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   have q40 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q37) q39
   have q41 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q8 q11)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
   have q43 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q8 q24)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
   let q45 := Cash.Proof.pre q2 1 q11
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
   let q47 := Cash.Proof.pre q2 1 q24
   let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
   have q49 := Cash.Proof.mulR _ _ _ _ _ _ q42 q44 (@Cash.Proof.aj (Scale.R G) q8 q46 q48)
   have q50 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q34 q36 q40) q49 (@Cash.Proof.ajs _ _ _ _)
   have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q2) q10 q42
   let q52 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q53 := @Cash.Proof.cLeaf (Scale.R G) q8 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q5) q53
   let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
   have q56 := Cash.Proof.normSub _ _ _ _ _ q51 q54 (@Cash.Proof.aj (Scale.R G) q8 q46 q55)
   have q57 := @Cash.Proof.cLeaf (Scale.R G) q8 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q58 := @Cash.Proof.cLeaf (Scale.R G) q8 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
   let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
   have q61 := @Cash.Proof.both (Scale.R G) _ q46 q55 q59 q60 Cash.Proof.z Cash.Proof.z Cash.Proof.z q57 q58 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
   have q64 := @Cash.Proof.normMul (Scale.R G) _ q2 q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) q14 q63 (@Cash.Proof.normAtom (Scale.R G) q8 q2) (@Cash.Proof.normAtom (Scale.R G) q8 q3) q62
   let q65 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q66 := @Cash.Proof.cLeaf (Scale.R G) q8 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q4) q66
   let q68 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
   have q69 := Cash.Proof.normSub _ _ _ _ _ q64 q67 (@Cash.Proof.aj (Scale.R G) q8 q63 q68)
   let q70 := Cash.Proof.node q63 q60
   have q71 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q8 q63 q60) (@Cash.Proof.aj (Scale.R G) q8 q70 q68)
   have q72 := @Cash.Proof.aj (Scale.R G) q8 q59 (Cash.Proof.node q70 q68)
   have q73 := Cash.Proof.normSub _ _ _ _ _ q69 (Cash.Proof.normNeg _ _ _ q56 q61) (Cash.Proof.right1 _ _ _ _ _ q71 q72)
   have q74 := @Cash.Proof.epsL (Scale.R G) q8 (Cash.Proof.pre (Sub.leak U' U) 1 Cash.Proof.eps)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q74) rfl
   let q76 := Cash.Proof.pre q2 1 (Cash.Proof.pre (Sub.leak U' U) 1 Cash.Proof.eps)
   let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
   have q78 := Cash.Proof.mulR _ _ _ _ _ _ q75 q36 (@Cash.Proof.ajs (Scale.R G) q8 q77 q39)
   have q79 := @Cash.Proof.epsL (Scale.R G) q8 (Cash.Proof.pre (Sub.leak V' V) 1 Cash.Proof.eps)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q79) rfl
   let q81 := Cash.Proof.pre q2 1 (Cash.Proof.pre (Sub.leak V' V) 1 Cash.Proof.eps)
   let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ q81
   have q83 := Cash.Proof.mulR _ _ _ _ _ _ q44 q80 (@Cash.Proof.aj (Scale.R G) q8 q48 q82)
   have q84 := Cash.Proof.mulR _ _ _ _ _ _ q78 q83 (@Cash.Proof.ajs _ _ _ _)
   have q85 := Cash.Proof.normMul _ (Sub.delta U U' + (Sub.leak V V' + Sub.leak V' V)) _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q2) (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAdd _ _ _ _ q23 _ _ q20 (@Cash.Proof.normAtom _ _ _)
     (@Cash.Proof.ajs _ _ q23 _)) (@Cash.Proof.normAdd _ _ _ _ q25 _ _ q21 (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.aj _ _ q25 _)) (@Cash.Proof.aj _ _ _ _)) q84
   have q86 := @Cash.Proof.cLeaf (Scale.R G) q8 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q87 := @Cash.Proof.cLeaf (Scale.R G) q8 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q88 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
   let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q81
   have q90 := @Cash.Proof.both (Scale.R G) _ q48 q82 q88 q89 Cash.Proof.z Cash.Proof.z Cash.Proof.z q86 q87 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
   have q91 := @Cash.Proof.cLeaf (Scale.R G) q8 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q92 := @Cash.Proof.cLeaf (Scale.R G) q8 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q93 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
   let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
   have q95 := @Cash.Proof.both (Scale.R G) _ q39 q77 q93 q94 Cash.Proof.z Cash.Proof.z Cash.Proof.z q91 q92 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
   have q96 := Cash.Proof.both _ _ _ _ _ _ _ q90 q95 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
   let q97 := Cash.Proof.node q88 q89
   let q98 := Cash.Proof.node q93 q60
   have q99 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q8 q60 q93) (@Cash.Proof.aj (Scale.R G) q8 q63 q98)
   let q100 := Cash.Proof.node q63 q98
   let q101 := Cash.Proof.node q94 q68
   have q102 := Cash.Proof.both _ _ _ _ _ _ _ q99 (@Cash.Proof.ajs (Scale.R G) q8 q68 q94) (@Cash.Proof.aj (Scale.R G) q8 q100 q101)
   have q103 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.node q59 q97) (Cash.Proof.node q100 q101)
   have q104 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q8 q59 q97) q102 q103
   have q105 := Cash.Proof.normSub _ _ _ _ _ q73 (Cash.Proof.normNeg q6 _ _ q85 q96) q104
   have q107 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q2) (@Cash.Proof.normAdd _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.mulR _ _ _ _ _ q77 q82 _ q75 q80 (@Cash.Proof.ajs _ _ q77 q82))
   have q108 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q8 q5) q67 (@Cash.Proof.aj (Scale.R G) q8 q60 q68)
   have q109 := @Cash.Proof.cLeaf (Scale.R G) q8 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
   have q111 := @Cash.Proof.both (Scale.R G) _ q60 q68 q55 q110 Cash.Proof.z Cash.Proof.z Cash.Proof.z q53 q109 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
   let q112 := Cash.Proof.node q77 q110
   have q113 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Scale.R G) q8 q77 q110) (@Cash.Proof.aj (Scale.R G) q8 q55 q112)
   have q114 := @Cash.Proof.aj (Scale.R G) q8 q82 (Cash.Proof.node q55 q112)
   have q115 := Cash.Proof.normSub _ _ _ _ _ q107 (Cash.Proof.normNeg _ _ _ q108 q111) (Cash.Proof.left1 _ _ _ _ _ q113 q114)
   have q116 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q115 e'
   have q117 := @Cash.Proof.cLeaf (Scale.R G) q8 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q118 := @Cash.Proof.both (Scale.R G) _ q94 q68 q77 q110 Cash.Proof.z Cash.Proof.z Cash.Proof.z q117 q109 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)
   have q119 := @Cash.Proof.left1 (Scale.R G) _ q93 q60 q55 Cash.Proof.z q93 q53 (@Cash.Proof.azr (Scale.R G) q8 q93)
   let q120 := Cash.Proof.node q63 q93
   have q121 := @Cash.Proof.left1 (Scale.R G) _ q63 q98 q55 q93 q120 q119 (@Cash.Proof.aj (Scale.R G) q8 q63 q93)
   have q122 := Cash.Proof.both _ _ _ _ _ _ _ q121 q118 (@Cash.Proof.azr (Scale.R G) q8 q120)
   have q123 := @Cash.Proof.cLeaf (Scale.R G) q8 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q124 := @Cash.Proof.left1 (Scale.R G) _ q88 q89 q82 Cash.Proof.z q88 q123 (@Cash.Proof.azr (Scale.R G) q8 q88)
   have q125 := @Cash.Proof.left1 (Scale.R G) _ q59 q97 q82 q88 (Cash.Proof.node q59 q88) q124 (@Cash.Proof.aj (Scale.R G) q8 q59 q88)
   have q126 := @Cash.Proof.aj (Scale.R G) q8 (Cash.Proof.node q59 q88) q120
   have q129 := fun (q1 : ¬q2 * q3 - q4 - (q2 * Sub.dim (Hom.pass f U' V') - q5) ≤ q6) => have q106 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q105 (@Cash.Proof.negLE _ _ _ q6 q1) :); have q127 := (Cash.Proof.hadd _ _ _ _ _ q106 q116
     (Cash.Proof.both _ _ _ _ _ _ _ q125 q122 q126) :); have q128 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q9 q32 q50) q127 (@Cash.Proof.both _ _ _ _ _ q120 _ _ _
     (@Cash.Proof.both _ _ q46 q48 q59 q88 _ _ _ q57 q86 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)) (@Cash.Proof.both _ _ _ q39 q63 q93 _ _ _ (@Cash.Proof.cLeaf _ _ q37 _ _ rfl) q91 (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z))
     (@Cash.Proof.azl (Scale.R G) q8 Cash.Proof.z)) :); (Cash.Proof.hfalse q128 :)
   exact Classical.byContradiction q129)

end Spec

theorem Arrow.rebate_lip {f'} (hf : a.Arrow b f f')
    (U U' : X.Sub) (V V' : Y.Sub) :
    a.rebate b f U V - a.rebate b f U' V' ≤
      G.res (HFinset.card t.pays) * (G.res t.bar * (U.delta U' + V.delta V')) := by
  rw [← Scale.sumOn_const (G:=G) t.pays, rebate, rebate,
    ← Scale.sumOn_sub _ (a.legal_refund_p b f U V) (a.legal_refund_p b f U' V')]
  have ha : Legal X' := a.legal_hot
  have hb : Legal Y' := b.legal_hot
  refine Scale.sumOn_mono t.pays ?_ ?_ ?_
  · exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_refund J) (legal_auto X J)) (legal_auto Y J))
      (ha J)) (hb J)) (legal_auto a J)) (legal_auto b J)) (legal_auto f J)) (legal_auto U J)) (legal_auto V J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_refund J)
    (legal_auto X J)) (legal_auto Y J)) (ha J)) (hb J)) (legal_auto a J)) (legal_auto b J)) (legal_auto f J)) (legal_auto U' J)) (legal_auto V' J)) ‹Plot x›)
  · exact fun I => plot_fun fun J r x a => legal_auto (Scale.res G t.bar * (Sub.delta U U' + Sub.delta V V')) J
  · exact (fun _ hp => (hf.spec (t.only hp)).refund_lip U U' V V')

theorem rebate_graphOver (a : W.Bundle X X') (b : W.Bundle Y Y') (f : X ⟶ₕ Y)
    (U : X.Sub) (V : Y.Sub) :
    (a ×ᵥ b).rebate b (Hom.snd ..) (f.graphOver U) V = a.rebate b f U V := by
  unfold rebate
  refine Scale.sumOn_congr t.pays ((a ×ᵥ b).legal_refund_p b _ _ _) (a.legal_refund_p b _ _ _) ?_
  intro p hp
  rw [(a.spec_snd b (t.only hp)).refund_eq,refund]
  simp [Hom.pass]

theorem mod_rebate (a : W.Bundle X X') (b : W.Bundle Y Y') (f : X ⟶ₕ Y)
    (U : X.Sub) (V : Y.Sub) : t.r.Mod (a.rebate b f U V) := by
  have h : a.rebate b f U V ≤ G.res (HFinset.card t.pays) * (G.res t.bar * Y.dim) := by
    rw [← Scale.sumOn_const (G:=G) t.pays, rebate]
    refine Scale.sumOn_mono t.pays (a.legal_refund_p b _ _ _) ?_ ?_
    · exact fun I => plot_fun fun J r x a => legal_auto (Scale.res G t.bar * dim Y) J
    · intro p hp
      rw [← b.dim_hot (t.only hp),refund]
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Sub.dim_le G κH H (Y' p) (red b p (Hom.pass f U V))
       have q3 := @Scale.instIsStrictOrderedRingR G
       let q4 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
       have q5 := @Cash.Proof.normAtom (Scale.R G) q4 (Sub.dim (red b p (Hom.pass f U V)))
       have q6 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre (Sub.dim (red b p (Hom.pass f U V))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q7 := @Cash.Proof.ajs (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (dim (Y' p)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Sub.dim (red b p (Hom.pass f U V))) 1 Cash.Proof.eps))
       have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (dim (Y' p))) (Cash.Proof.normNeg _ _ _ q5 q6) q7
       have q9 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q8 q2
       have q10 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre (dim (Y' p)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (dim (Y' p))) q10
       have q12 := @Cash.Proof.normAtom (Scale.R G) q4 (Sub.leak (red b p (Hom.pass f U V)) (Hom.pass (Hom.snd (X' p) (Y' p)) (red (prod a b) p (Hom.graphOver f U)) (red b p V)))
       have q13 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Sub.leak (red b p (Hom.pass f U V)) (Hom.pass (Hom.snd (X' p) (Y' p)) (red (prod a b) p (Hom.graphOver f U)) (red b p V))) 1 Cash.Proof.eps))
         (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (dim (Y' p)) 1 Cash.Proof.eps))
       have q15 := @Cash.Proof.cLeaf (Scale.R G) q4 (Cash.Proof.pre (Sub.leak (red b p (Hom.pass f U V)) (Hom.pass (Hom.snd (X' p) (Y' p)) (red (prod a b) p (Hom.graphOver f U)) (red b p V))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q16 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Sub.dim (red b p (Hom.pass f U V))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Sub.leak (red b p (Hom.pass f U V)) (Hom.pass
         (Hom.snd (X' p) (Y' p)) (red (prod a b) p (Hom.graphOver f U)) (red b p V))) 1 Cash.Proof.eps))
       have q17 := Cash.Proof.normSub _ _ _ _ _ q5 (Cash.Proof.normNeg _ _ _ q12 q15) q16
       have q18 := @Sub.leak_le_dim G κH H (Y' p) (red b p (Hom.pass f U V)) (Hom.pass (Hom.snd (X' p) (Y' p)) (red (prod a b) p (Hom.graphOver f U)) (red b p V))
       have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 q18
       have q22 := fun (q1 : ¬Sub.leak (red b p (Hom.pass f U V)) (Hom.pass (Hom.snd (X' p) (Y' p)) (red (prod a b) p (Hom.graphOver f U)) (red b p V)) ≤ dim (Y' p)) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
         (Cash.Proof.normSub _ _ _ _ _ q12 q11 q13) (Cash.Proof.negLE _ _ _ q1) :); have q20 := (Cash.Proof.hadd _ _ _ _ _ q14 q19 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ q15 (@Cash.Proof.azr _ _ _))
         (@Cash.Proof.aj _ _ _ _)) :); have q21 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q20 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) q10 (@Cash.Proof.azl _ _ _)) :); (Cash.Proof.hfalse q21 :)
       exact Classical.byContradiction q22)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.R.val (rebate a b f U V)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q9 := fun (q7 : Tropic.Good q5 false false t.bar) => @Iff.mp (0 < t.bar) (¬Tropic.Good q5 true true t.bar) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) t.bar) (And.left (@Roof.bar_bounds G t)) (Tropic.Step.of_zero q5 t.bar true q7)
   let q10 := Scale.v t.r
   have q11 := Tropic.Step.cmp_link q5 q10 t.bar q6 (And.right (@Roof.bar_bounds G t)) q9
   let q12 := Scale.R.val (Scale.res G t.bar)
   let q13 := t.bar - q12
   let q14 : (Hy ℝ) := hnatCast (HFinset.card t.pays)
   let q15 := q12 * Scale.R.val (dim Y)
   let q16 := Scale.R.val (Scale.res G q14)
   let q17 := Scale.res G t.bar * dim Y
   let q18 := q16 * Scale.R.val q17
   let q19 := Tropic.Step.cost q5 (Scale.v G)
   let q20 := Tropic.Op.sub q5 q2 q18
   let q21 := q14 - q16
   let q22 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q6) (Tropic.fork q5 2 (fun h => q2) fun h => Scale.R.val (dim Y))) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => q14) fun h => q12) (Tropic.fork q5 6 (fun h => q15) fun h => q16))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => q18) fun h => Scale.v t.h)
     (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 (Scale.v t.h)) fun h => Scale.v G)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q19) fun h => t.bar) (Tropic.fork q5 14 (fun h => q20) fun h => q21))) }
   let q23 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v G) q10) (Scale.v t.h)
   have q24 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q23)
   have q25 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 13 t.bar 23 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl) (And.right (@Roof.bar_bounds G t)) q9 (Tropic.Mag.rightMark _ _ _ _ q24)
   have q27 := Tropic.spot_intro q5 q22 9 (Scale.v t.h) 23 rfl rfl
   have q28 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Scale.v t.h) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_h G t)))
   have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl)
   have q30 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q29) _ (@Tropic.Mag.plus q5 q22 q23 _ (@Tropic.Mag.marked q5 q22 q23 _ _ (@Tropic.spot_intro q5 q22 10 _ 23 rfl rfl) (@Tropic.Mag.rightMark q5 q23 _ _
     (Tropic.Mag.rootMark q5 q23))) _ (@Tropic.Mag.weak q5 q22 q23 _ _ _ q27 _ _ (@Tropic.spot_intro q5 q22 10 _ 23 rfl rfl) (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 q10 _ q6 q28) (@Tropic.Mag.twoMark q5 q23)))
   have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl) _ _ q27 q28 q11 _ q30 (@Tropic.checked q5 q22 _ 23 rfl rfl)
   have q32 := Tropic.spot_intro q5 q22 11 (Scale.v G) 23 rfl rfl
   have q33 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q22 12 q19 23 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q24)
   have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v t.h) (Scale.v G) q6) (Iff.refl (¬Grow (Scale.v t.h) (Scale.v G) 1)) (@And.left _ _ (@Roof.gaps_h G t))
   let q35 := Tropic.Step.two q5
   have q36 := Tropic.Mag.weak q5 q22 q23 q35 (Scale.v G) (Tropic.Pack.spot (Nat.pow 23 11)) q32 q19 (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q5 q22 12 q19 23 rfl rfl) (Tropic.Step.cost_lb q5 (Scale.v G))
     (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q5 q23)
   have q37 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q29) _ (Tropic.Mag.plus _ _ _ _ q33 _ q36)
   have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl) _ _ q32 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Roof.gaps_h G t))) q11 _ q37 (@Tropic.checked q5 q22 _ 23 rfl rfl)
   have q40 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) t.bar q6) => have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 23 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 13 _ 23 rfl rfl) q3 q11 _ q25
     (@Tropic.checked q5 q22 _ 23 rfl rfl) :); have q39 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q31) q38 :); (Tropic.Mag.finish _ _ q39 :)
   have q41 := Tropic.Op.impApp _ _ (@Scale.res_approx G t.bar) (Classical.byContradiction q40)
   have q42 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q13) (@Iff.refl _) q41
   have q44 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q13 _ (@Tropic.spot_intro q5 q22 0 q13 23 rfl rfl) q12 _ (Tropic.spot_intro q5 q22 5 q12 23 rfl rfl) _ _
     (Tropic.spot_intro q5 q22 13 t.bar 23 rfl rfl) (@Tropic.Op.subRow q5 _ q12)))
   have q46 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q29)
   have q47 := Tropic.spot_intro q5 q22 3 (Scale.R.val (dim Y)) 23 rfl rfl
   have q51 := @Iff.mp (q2 ≤ Scale.R.val (Scale.res G q14 * q17)) (Tropic.Good q5 true true q20) (Tropic.Op.leSub q5 q2 q18) (@Iff.mp _ _ (@RTrop.le G _ _) h)
   have q52 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q22 14 q20 23 rfl rfl) q51
   have q56 := @rebate_nonneg G κC C κH H t W X Y X' Y' a b f U V
   have q57 := @Iff.mp _ (Tropic.Good q5 true false q2) (@RTrop.le G 0 (rebate a b f U V)) q56
   have q69 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q21 _ (@Tropic.spot_intro q5 q22 15 q21 23 rfl rfl) q16 _ (Tropic.spot_intro q5 q22 7 q16 23 rfl rfl) q14 _
     (Tropic.spot_intro q5 q22 4 q14 23 rfl rfl) (@Tropic.Op.subRow q5 q14 q16)))
   have q75 := fun (q72 : ¬Tropic.Cmp q5 (Scale.v G) q14 q6) => have q73 := (Tropic.Mag.joinOut _ _ _ _ (@Tropic.Mag.forceOut q5 q22 q23 _ q6 _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl) q14 _
     (Tropic.spot_intro q5 q22 4 q14 23 rfl rfl) q72 q11 _ (@Tropic.Mag.weak q5 q22 q23 q10 q14 _ (Tropic.spot_intro q5 q22 4 q14 23 rfl rfl) q6 _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl) (@Scale.light_mod _ _ _ (@Roof.pays_small G t))
     (@Tropic.Step.cmp_z q5 _ q14 q6 q72) (Tropic.Mag.rightMark _ _ _ _ q24)) (@Tropic.checked q5 q22 _ 23 rfl rfl)) q31 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q38) :)
   have q76 := Tropic.Op.impApp _ _ (@Scale.res_approx G q14) (Classical.byContradiction q75)
   have q77 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q21) (@Iff.refl _) q76
   have q81 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q29)
   have q99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 13 t.bar 23 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl) (And.right (@Roof.bar_bounds G t)) q9 (Tropic.Mag.rootMark q5 q10)
   have q126 := fun (q1 : ¬Scale.Mod t.r q2) => have q59 := (fun (q55 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z q5 q10 q2 q6 q1 (Tropic.Step.sign_zero _ _ q57 q55) :); have q61 := (fun (q49 : ¬Tropic.Promo q5 true q2 q18) =>
     have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q22 8 q18 23 rfl rfl) q49 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q50 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 14))) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ q2 _ (@Tropic.Lin.radd q5 q22 q20 _ (@Tropic.spot_intro q5 q22 14 q20 23 rfl rfl) q18 _ (@Tropic.spot_intro q5 q22 8 q18 23 rfl rfl) q2 _
     (Tropic.spot_intro q5 q22 2 q2 23 rfl rfl) (@Tropic.Op.subRow q5 q2 q18))) _ q53 :); (Tropic.Lin.finish q5 q22 true q2 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q5 q22 2 q2 23 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) q54 0 (@Tropic.checked q5 q22 _ 23 rfl rfl) q59 :) :); have q62 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61) :); have q65 := (fun
     (q48 : Tropic.Good q5 false false (Scale.R.val (dim Y))) => have q63 := (Tropic.Step.prod_right q5 q12 (Scale.R.val (dim Y)) q15 rfl q48 :); (Tropic.Step.cmp_link _ q35 _ _ q62 (Tropic.Step.cmp_z q5 q10 q2 q6 q1)
     (Tropic.Step.prod_right q5 q16 q15 q18 rfl q63) :) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl) (@mod_dim _ _ _ _ _ _ _ qi1 Y Y' b) q65 (Tropic.Mag.rootMark q5 q10) :);
     have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q46 2) _ q66 :); have q80 := (fun (q78 : Tropic.Good q5 false false q16) => Tropic.Step.cmp_link _ q35 _ _ q62 (Tropic.Step.cmp_z q5 q10 q2 q6 q1)
     (Tropic.Step.prod_left q5 q16 q15 q18 rfl q78) :); have q82 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q5 q22 2 q2 23 rfl rfl) q1 q11 :);
     have q83 := (Tropic.Mag.plus _ _ _ _ q82 _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofMul q5 q22 q16 _ (Tropic.spot_intro q5 q22 7 q16 23 rfl rfl) q15 _ (@Tropic.spot_intro q5 q22 6 q15 23 rfl rfl) q18 _
     (Tropic.spot_intro q5 q22 8 q18 23 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q35 q2 q18 q62 (Tropic.Step.cmp_z q5 q10 q2 q6 q1)))) :); have q86 := (fun (q84 : Tropic.Good q5 false false q15) => Tropic.Step.cmp_link _ q35 _ _ q62
     (Tropic.Step.cmp_z q5 q10 q2 q6 q1) (Tropic.Step.prod_right q5 q16 q15 q18 rfl q84) :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 6 q15 23 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl)
     (@Scale.R.mod G q17) q86 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q91 := (fun (q71 : Tropic.Cmp q5 q35 q16 q21) => have q88 := (Tropic.Mag.plus _ _ _ _ q87 _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.weak q5 q22 _ q35 q2 _
     (Tropic.spot_intro q5 q22 2 q2 23 rfl rfl) q18 _ (Tropic.spot_intro q5 q22 8 q18 23 rfl rfl) q62 (Tropic.Step.cmp_z q5 q10 q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q22 _ q35 q16 _
     (Tropic.spot_intro q5 q22 7 q16 23 rfl rfl) q21 _ (Tropic.spot_intro q5 q22 15 q21 23 rfl rfl) q71 q80 (@Tropic.Mag.twoMark q5 _))) :); have q89 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q81 _ q83) _ q88 :);
     have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 15 q21 23 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl) q77 (Tropic.Step.cmp_link _ _ _ _ q71 q80) _ q89 (@Tropic.checked q5 q22 _ 23 rfl rfl) :);
     (Tropic.Mag.finish _ _ q90 :) :); have q92 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q22 15 q21 23 rfl rfl) q91 :); have q95 := (fun (q68 : ¬Tropic.Cmp q5 q35 q16 q14) =>
     have q70 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q22 4 q14 23 rfl rfl) q68 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q70 (Tropic.Pack.spot
     (Nat.pow 23 15)) q92 :); (Tropic.Lin.finish q5 q22 false q16 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q5 q22 7 q16 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.spot (Nat.pow 23 15))))
     (Tropic.Lin.plus _ _ _ _ _ q69 _ q93) 0 (@Tropic.checked q5 q22 _ 23 rfl rfl) q80 :) :); have q96 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q95) q80 :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q22 4 q14 23 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl) (@Scale.light_mod _ _ _ (@Roof.pays_small G t)) q96 (Tropic.Mag.rootMark q5 q10) :); have q98 := (Tropic.Mag.plus _ _ _ _ q97 _
     (@Tropic.Mag.ofUnit q5 q22 q10 _ (@Tropic.Mag.ofMul q5 q22 q12 _ (Tropic.spot_intro q5 q22 5 q12 23 rfl rfl) _ _ q47 q15 _ (Tropic.spot_intro q5 q22 6 q15 23 rfl rfl) rfl q86)) :); have q100 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 q22 q10 _ (@Tropic.Mag.ofMul q5 q22 q16 _ (Tropic.spot_intro q5 q22 7 q16 23 rfl rfl) q15 _ (Tropic.spot_intro q5 q22 6 q15 23 rfl rfl) q18 _ (Tropic.spot_intro q5 q22 8 q18 23 rfl rfl) rfl
     (@Tropic.Step.cmp_link q5 q35 q2 q18 q62 (Tropic.Step.cmp_z q5 q10 q2 q6 q1)))) _ q99 :); have q101 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q5 q22 2 q2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q22 8 q18 23 rfl rfl) q62
     (Tropic.Step.cmp_z q5 q10 q2 q6 q1) (Tropic.Mag.twoMark q5 q10) :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 7 q16 23 rfl rfl) _ _ (Tropic.spot_intro q5 q22 4 q14 23 rfl rfl)
     (Classical.byContradiction q95) q80 (Tropic.Mag.twoMark q5 q10) :); have q106 := (fun (q103 : Tropic.Good q5 false false q12) => have q104 := (Tropic.Step.prod_left q5 q12 (Scale.R.val (dim Y)) q15 rfl q103 :);
     (Tropic.Step.cmp_link _ q35 _ _ q62 (Tropic.Step.cmp_z q5 q10 q2 q6 q1) (Tropic.Step.prod_right q5 q16 q15 q18 rfl q104) :) :); have q111 := (fun (q45 : Tropic.Cmp q5 q35 q12 t.bar) => have q107 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q22 5 q12 23 rfl rfl) _ _ (Tropic.spot_intro q5 q22 13 t.bar 23 rfl rfl) q45 q106 (Tropic.Mag.twoMark q5 q10) :); have q108 := (Tropic.Mag.plus _ _ _ _ q101 _ (Tropic.Mag.plus _ _ _ _ q102 _ q107) :);
     have q109 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q67 _ q98) _ (Tropic.Mag.plus _ _ _ _ q100 _ q108) :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl) _ _
     (Tropic.spot_intro q5 q22 2 q2 23 rfl rfl) q1 q11 _ q109 (@Tropic.checked q5 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q110 :) :); have q112 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q5 q22 13 t.bar 23 rfl rfl) q111 :); have q116 := (fun (q43 : ¬Tropic.Cmp q5 q35 q12 q13) => have q113 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q22 0 q13 23 rfl rfl) q43 :);
     have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q112 (Tropic.Pack.spot (Nat.pow 23 0)) q113 :); (Tropic.Lin.finish q5 q22 false q12 true (Tropic.Pack.spot (Nat.pow 23 5))
     (Tropic.spot_intro q5 q22 5 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q114) 0 (@Tropic.checked q5 q22 _ 23 rfl rfl) q106 :) :);
     have q117 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q116) q106 :); have q118 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q22 q23 _ (@Tropic.Mag.times q5 q22 q23 _ (@Tropic.Mag.ofUnit q5 q22 q23 _
     (Tropic.Mag.negUnit _ _ _ q29)) 2) _ (@Tropic.Mag.strong q5 q22 q23 q10 q6 _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl) q2 _ (Tropic.spot_intro q5 q22 2 q2 23 rfl rfl) q1 q11)) _ (@Tropic.Mag.plus q5 q22 q23 _
     (@Tropic.Mag.weak q5 q22 q23 q10 _ _ q47 q6 _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl) (@mod_dim _ _ _ _ _ _ _ qi1 Y Y' b) q65 (Tropic.Mag.rightMark _ _ _ _ q24)) _ (@Tropic.Mag.weak q5 q22 q23 q10 q14 _
     (Tropic.spot_intro q5 q22 4 q14 23 rfl rfl) q6 _ (Tropic.spot_intro q5 q22 1 q6 23 rfl rfl) (@Scale.light_mod _ _ _ (@Roof.pays_small G t)) q96 (Tropic.Mag.rightMark _ _ _ _ q24))) :); have q119 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q5 q22 5 q12 23 rfl rfl) _ _ q47 _ _ (Tropic.spot_intro q5 q22 6 q15 23 rfl rfl) rfl q86 :); have q120 := (Tropic.Step.cmp_link _ q35 _ _ q62 (Tropic.Step.cmp_z q5 q10 q2 q6 q1) :);
     have q121 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q22 7 q16 23 rfl rfl) _ _ (Tropic.spot_intro q5 q22 6 q15 23 rfl rfl) _ _ (Tropic.spot_intro q5 q22 8 q18 23 rfl rfl) rfl q120 :); have q122 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q23 _ q119) _ (Tropic.Mag.ofUnit _ _ q23 _ q121) :); have q123 := (Tropic.Mag.plus _ _ _ _ q122 _ (@Tropic.Mag.plus q5 q22 q23 _ (@Tropic.Mag.weak q5 q22 q23 q35 q2 _
     (Tropic.spot_intro q5 q22 2 q2 23 rfl rfl) q18 _ (Tropic.spot_intro q5 q22 8 q18 23 rfl rfl) q62 (Tropic.Step.cmp_z q5 q10 q2 q6 q1) (Tropic.Mag.twoMark q5 q23)) _ (@Tropic.Mag.plus q5 q22 q23 _ (@Tropic.Mag.weak q5 q22 q23 q35 q16 _
     (Tropic.spot_intro q5 q22 7 q16 23 rfl rfl) q14 _ (Tropic.spot_intro q5 q22 4 q14 23 rfl rfl) (Classical.byContradiction q95) q80 (Tropic.Mag.twoMark q5 q23)) _ (@Tropic.Mag.weak q5 q22 q23 q35 q12 _
     (Tropic.spot_intro q5 q22 5 q12 23 rfl rfl) q13 _ (Tropic.spot_intro q5 q22 0 q13 23 rfl rfl) (Classical.byContradiction q116) q106 (Tropic.Mag.twoMark q5 q23)))) :); have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q42 q117 _ (Tropic.Mag.plus _ _ _ _ q118 _ q123) (@Tropic.checked q5 q22 _ 23 rfl rfl) :); have q125 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q124 q31) q38 :); (Tropic.Mag.finish _ _ q125 :)
   exact Classical.byContradiction q126)
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
