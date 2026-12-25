-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Shrink

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable {X₀ Y₀ : HPrime → H.Obj}
  {a₀ : W.Bundle X X₀} {b₀ : W.Bundle Y Y₀}
  {i : ∀ p, X₀ p ⟶ₕ X' p} {j : ∀ p, Y₀ p ⟶ₕ Y' p}
  {s : Scale}

/-- Effect on pole locally: graph wear minus source wear. -/
def damage (a : W.Bundle X X') (b : W.Bundle Y Y')
    (i : ∀ p, X₀ p ⟶ₕ X' p) (j : ∀ p, Y₀ p ⟶ₕ Y' p)
    (f : X ⟶ₕ Y) (p : HPrime) : G.R :=
  (a ×ᵥ b).wear (fun p => (i p).prod (j p)) f.graph p - a.wear i ⊤ p

theorem legal_damage : Legal (@damage G _ C _ H t W) := by unfold damage; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                             fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => plot_fun fun J_8 r_7 x_8 a => plot_fun fun J_9 r_8 x_9 a => plot_fun fun J_10 r_9 x_10 a =>
                                                             plot_fun fun J_11 r_10 x_11 a => Plot.app (Plot.app (Scale.legal_sub J_11) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_wear J_11) (Plot.app
  (Plot.app (Obj.legal_prod J_11) (Plot.app (Plot.asLegal ‹Plot x› J_11) (Plot.app (legal_ieval_const r J_11) (Plot.app (legal_ieval_const r_1 J_11) (Plot.app (legal_ieval_const r_2 J_11) (Plot.app (legal_ieval_const r_3 J_11) (Plot.app
  (legal_ieval_const r_4 J_11) (Plot.app (legal_ieval_const r_5 J_11) (Plot.app (legal_ieval_const r_6 J_11) (Plot.app (legal_ieval_const r_7 J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app
  (legal_ieval_const r_10 J_11) (plot_id J_11)))))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_11) (Plot.app (legal_ieval_const r_1 J_11) (Plot.app (legal_ieval_const r_2 J_11) (Plot.app (legal_ieval_const r_3 J_11) (Plot.app
  (legal_ieval_const r_4 J_11) (Plot.app (legal_ieval_const r_5 J_11) (Plot.app (legal_ieval_const r_6 J_11) (Plot.app (legal_ieval_const r_7 J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app
  (legal_ieval_const r_10 J_11) (plot_id J_11)))))))))))))) (plot_fun fun J r x a => Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J) (Plot.app (legal_ieval_const r_2 J) (Plot.app
  (legal_ieval_const r_3 J) (Plot.app (legal_ieval_const r_4 J) (Plot.app (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app (legal_ieval_const r_7 J) (Plot.app (legal_ieval_const r_8 J) (Plot.app
  (legal_ieval_const r_9 J) (Plot.app (legal_ieval_const r_10 J) (Plot.app (legal_ieval_const r J) (plot_id J)))))))))))) ‹Plot x›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_3› J) (Plot.app (legal_ieval_const r_3 J) (Plot.app
  (legal_ieval_const r_4 J) (Plot.app (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app (legal_ieval_const r_7 J) (Plot.app (legal_ieval_const r_8 J) (Plot.app (legal_ieval_const r_9 J) (Plot.app
  (legal_ieval_const r_10 J) (Plot.app (legal_ieval_const r J) (plot_id J))))))))))) ‹Plot x›))) (plot_fun fun J r x a => Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_4› J) (Plot.app
  (legal_ieval_const r_4 J) (Plot.app (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app (legal_ieval_const r_7 J) (Plot.app (legal_ieval_const r_8 J) (Plot.app (legal_ieval_const r_9 J) (Plot.app
  (legal_ieval_const r_10 J) (Plot.app (legal_ieval_const r J) (plot_id J)))))))))) ‹Plot x›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_5› J) (Plot.app
                                                                      (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app (legal_ieval_const r_7 J) (Plot.app (legal_ieval_const r_8 J) (Plot.app (legal_ieval_const r_9 J)
                                                                        (Plot.app (legal_ieval_const r_10 J) (Plot.app (legal_ieval_const r J)
                                                                        (plot_id J))))))))) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J_11) (Plot.app (Plot.asLegal ‹Plot x› J_11) (Plot.app (legal_ieval_const r J_11) (Plot.app (legal_ieval_const r_1 J_11) (Plot.app (legal_ieval_const r_2 J_11) (Plot.app (legal_ieval_const r_3 J_11) (Plot.app (legal_ieval_const r_4 J_11) (Plot.app (legal_ieval_const r_5 J_11) (Plot.app (legal_ieval_const r_6 J_11) (Plot.app (legal_ieval_const r_7 J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app (legal_ieval_const r_10 J_11) (plot_id J_11)))))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_11) (Plot.app (legal_ieval_const r_1 J_11) (Plot.app (legal_ieval_const r_2 J_11) (Plot.app (legal_ieval_const r_3 J_11) (Plot.app (legal_ieval_const r_4 J_11) (Plot.app (legal_ieval_const r_5 J_11) (Plot.app (legal_ieval_const r_6 J_11) (Plot.app (legal_ieval_const r_7 J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app (legal_ieval_const r_10 J_11) (plot_id J_11))))))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_11) (Plot.app (legal_ieval_const r_2 J_11) (Plot.app (legal_ieval_const r_3 J_11) (Plot.app (legal_ieval_const r_4 J_11) (Plot.app (legal_ieval_const r_5 J_11) (Plot.app (legal_ieval_const r_6 J_11) (Plot.app (legal_ieval_const r_7 J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app (legal_ieval_const r_10 J_11) (plot_id J_11)))))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_11) (Plot.app (legal_ieval_const r_3 J_11) (Plot.app (legal_ieval_const r_4 J_11) (Plot.app (legal_ieval_const r_5 J_11) (Plot.app (legal_ieval_const r_6 J_11) (Plot.app (legal_ieval_const r_7 J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app (legal_ieval_const r_10 J_11) (plot_id J_11))))))))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_11) (Plot.app (legal_ieval_const r_6 J_11) (Plot.app (legal_ieval_const r_7 J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app (legal_ieval_const r_10 J_11) (plot_id J_11)))))))) (Plot.app (Plot.asLegal ‹Plot x_7› J_11) (Plot.app (legal_ieval_const r_7 J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app (legal_ieval_const r_10 J_11) (plot_id J_11)))))))) (plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_prod J) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_4› J) (Plot.app (legal_ieval_const r_4 J) (Plot.app (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app (legal_ieval_const r_7 J) (Plot.app (legal_ieval_const r_8 J) (Plot.app
                                                                      (legal_ieval_const r_9 J) (Plot.app (legal_ieval_const r_10 J) (Plot.app (legal_ieval_const r J)
                                                                        (plot_id J)))))))))) ‹Plot x›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J) (Plot.app (legal_ieval_const r_2 J) (Plot.app (legal_ieval_const r_3 J) (Plot.app (legal_ieval_const r_4 J) (Plot.app (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app (legal_ieval_const r_7 J) (Plot.app (legal_ieval_const r_8 J) (Plot.app (legal_ieval_const r_9 J) (Plot.app (legal_ieval_const r_10 J) (Plot.app (legal_ieval_const r J) (plot_id J)))))))))))) ‹Plot x›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_5› J) (Plot.app (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app (legal_ieval_const r_7 J) (Plot.app (legal_ieval_const r_8 J) (Plot.app (legal_ieval_const r_9 J) (Plot.app (legal_ieval_const r_10 J) (Plot.app (legal_ieval_const r J) (plot_id J))))))))) ‹Plot x›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_3› J) (Plot.app (legal_ieval_const r_3 J) (Plot.app (legal_ieval_const r_4 J) (Plot.app (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app (legal_ieval_const r_7 J) (Plot.app (legal_ieval_const r_8 J) (Plot.app (legal_ieval_const r_9 J) (Plot.app (legal_ieval_const r_10 J) (Plot.app (legal_ieval_const r J) (plot_id J))))))))))) ‹Plot x›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_8› J) (Plot.app (legal_ieval_const r_8 J) (Plot.app (legal_ieval_const r_9 J) (Plot.app (legal_ieval_const r_10 J) (Plot.app (legal_ieval_const r J) (plot_id J)))))) ‹Plot x›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_9› J) (Plot.app (legal_ieval_const r_9 J) (Plot.app (legal_ieval_const r_10 J) (Plot.app (legal_ieval_const r J) (plot_id J))))) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Hom.legal_graph J_11) (Plot.app (Plot.asLegal ‹Plot x› J_11) (Plot.app (legal_ieval_const r J_11) (Plot.app (legal_ieval_const r_1 J_11) (Plot.app (legal_ieval_const r_2 J_11) (Plot.app (legal_ieval_const r_3 J_11) (Plot.app (legal_ieval_const r_4 J_11) (Plot.app (legal_ieval_const r_5 J_11) (Plot.app (legal_ieval_const r_6 J_11) (Plot.app (legal_ieval_const r_7 J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app (legal_ieval_const r_10 J_11) (plot_id J_11)))))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_11) (Plot.app (legal_ieval_const r_1 J_11) (Plot.app (legal_ieval_const r_2 J_11) (Plot.app (legal_ieval_const r_3 J_11) (Plot.app (legal_ieval_const r_4 J_11) (Plot.app (legal_ieval_const r_5 J_11) (Plot.app (legal_ieval_const r_6 J_11) (Plot.app (legal_ieval_const r_7 J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app (legal_ieval_const r_10 J_11) (plot_id J_11))))))))))))) (Plot.app (Plot.asLegal ‹Plot x_10› J_11) (Plot.app (legal_ieval_const r_10 J_11) (plot_id J_11))))) ‹Plot x_11›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_wear J_11) (Plot.app
  (Plot.asLegal ‹Plot x› J_11) (Plot.app (legal_ieval_const r J_11) (Plot.app (legal_ieval_const r_1 J_11) (Plot.app (legal_ieval_const r_2 J_11) (Plot.app (legal_ieval_const r_3 J_11) (Plot.app (legal_ieval_const r_4 J_11) (Plot.app
    (legal_ieval_const r_5 J_11) (Plot.app (legal_ieval_const r_6 J_11) (Plot.app (legal_ieval_const r_7 J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app (legal_ieval_const r_10 J_11)
    (plot_id J_11)))))))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_11) (Plot.app (legal_ieval_const r_2 J_11) (Plot.app (legal_ieval_const r_3 J_11) (Plot.app (legal_ieval_const r_4 J_11) (Plot.app (legal_ieval_const r_5 J_11) (Plot.app (legal_ieval_const r_6 J_11) (Plot.app (legal_ieval_const r_7 J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app (legal_ieval_const r_10 J_11) (plot_id J_11)))))))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_11) (Plot.app (legal_ieval_const r_4 J_11) (Plot.app (legal_ieval_const r_5 J_11) (Plot.app (legal_ieval_const r_6 J_11) (Plot.app (legal_ieval_const r_7 J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app (legal_ieval_const r_10 J_11) (plot_id J_11)))))))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_11) (Plot.app (legal_ieval_const r_6 J_11) (Plot.app (legal_ieval_const r_7 J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app (legal_ieval_const r_10 J_11) (plot_id J_11)))))))) (Plot.app (Plot.asLegal ‹Plot x_8› J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app (legal_ieval_const r_10 J_11) (plot_id J_11)))))) (Plot.app (Sub.legal_top J_11) (Plot.app (Plot.asLegal ‹Plot x› J_11) (Plot.app (legal_ieval_const r J_11) (Plot.app (legal_ieval_const r_1 J_11) (Plot.app (legal_ieval_const r_2 J_11) (Plot.app (legal_ieval_const r_3 J_11) (Plot.app (legal_ieval_const r_4 J_11) (Plot.app (legal_ieval_const r_5 J_11) (Plot.app (legal_ieval_const r_6 J_11) (Plot.app (legal_ieval_const r_7 J_11) (Plot.app (legal_ieval_const r_8 J_11) (Plot.app (legal_ieval_const r_9 J_11) (Plot.app (legal_ieval_const r_10 J_11) (plot_id J_11))))))))))))))) ‹Plot x_11›)

/-- Formula for damage at a prime where the map specialises. -/
theorem Spec.damage_eq [W.Sound] {f f'} (hf : a.Spec b p f f')
    (i : ∀ p, X₀ p ⟶ₕ X' p) (j : ∀ p, Y₀ p ⟶ₕ Y' p) :
    a.damage b i j f p = (f'.image (i p).range).leak (j p).range := by
  rw [damage,a.wear_top i hf.mem,wear,hf.graph,range_prod_eq,Hom.leak_image]
  have e : f'.graph ⊓ (i p).range.prod (j p).range =
      f'.graphOver ((i p).range ⊓ f'.preimage (j p).range) := by
    ext x
    by_cases h : f' x.fst = x.snd <;> simp [h]
  rw [Sub.leak,Sub.leak,e,Hom.dim_graphOver,Hom.dim_graph]
  abel

theorem damage_zero (a : W.Bundle X X') (b : W.Bundle Y Y')
    (f : X ⟶ₕ Y) (hi : (i p).Surjective) (hj : (j p).Surjective) :
    a.damage b i j f p = 0 := by
  have etop : (⊤ : (X' p).Sub).prod (⊤ : (Y' p).Sub) = ⊤ := by ext; simp
  simp [damage,wear,range_prod_eq,hi.range,hj.range,etop]

theorem pole_affordable [C.Compact] [W.Sound] (a : W.Bundle X X') (b : W.Bundle Y Y')
    (f : X ⟶ₕ Y) :
    t.r.Mod (a.pole b f) ↔ t.r.Mod ((a ×ᵥ b).d f.graph) := by
  unfold pole
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := vol a
   let q3 := Scale.R.val (d (prod a b) f.graph)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Scale.R.val q2 - q3
   let q8 := Tropic.Step.one q6
   have q13 := fun (q11 : Tropic.Good q6 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
   have q14 := @mod_cap _ _ _ _ _ _ _ (Obj.prod X Y) (fun p => Obj.prod (X' p) (Y' p)) (prod a b) qi1 qi2
   let q16 := Scale.R.val (cap (prod a b))
   let q17 := Tropic.Op.sub q6 q3 q16
   let q18 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q7) fun h => q16)) (Tropic.fork q6 3 (fun h => q17) (Tropic.fork q6 4 (fun h => q3) fun h =>
     Scale.R.val q2)) }
   have q19 := Tropic.spot_intro q6 q18 5 (Scale.R.val q2) 11 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q3 11 rfl rfl) _ _ q19 (Tropic.Op.subRow q6 (Scale.R.val q2) q3)
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q18 3 q17 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q3 11 rfl rfl) (Tropic.Op.subRow q6 q3 q16)
   have q22 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
   have q24 := @mod_vol _ _ _ _ _ _ _ X X' a qi1 qi2 (Roof.fast t)
   let q26 := Tropic.Step.two q6
   have q105 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
   have q107 := fun (q1 : ¬(Scale.Mod t.r (Scale.R.val (q2 - d (prod a b) f.graph)) ↔ Scale.Mod t.r q3)) => have q65 := (fun (q4 : Tropic.Cmp q6 (Scale.v t.r) q7 q8) => have q10 := (fun (q9 : Tropic.Cmp q6 (Scale.v t.r) q3 q8) => q1
     (@Tropic.Op.iffPos _ _ q4 q9) :); have q32 := (fun (q27 : Tropic.Cmp q6 q26 q3 q16) => have q28 := (Tropic.Step.cmp_link _ _ _ _ q27 (Tropic.Step.cmp_z _ _ _ _ q10) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl) q14 q28 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 4 q3 11 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) q27 (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q6 (Scale.v t.r)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 4 q3 11 rfl rfl) q10 q13 _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) (@Tropic.checked q6 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :) :); have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) q32 :); have q38 := (fun (q25 : ¬Tropic.Cmp q6 q26 q3 q17) => have q34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q18 3 q17 11 rfl rfl) q25 :);
     have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 2)) q33 (Tropic.Pack.spot (Nat.pow 11 3)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q3 _ (@Tropic.Lin.rzNeg q6 q18 _ q21)) _ q35 :);
     (Tropic.Lin.finish q6 q18 false q3 false (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q6 q18 4 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
     (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))) q36 0 (@Tropic.checked q6 q18 _ 11 rfl rfl)
     (Tropic.Step.cmp_z _ _ _ _ q10) :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q10) :); have q44 := (fun (q23 : Tropic.Promo q6 false q17 (Scale.R.val q2)) =>
     have q40 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) q39 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl) q24 q40 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :);
     have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q6 q18 _ _ (@Tropic.Mag.weak q6 q18 _ q26 q3 _ (Tropic.spot_intro q6 q18 4 q3 11 rfl rfl) q17 _ (Tropic.spot_intro q6 q18 3 q17 11 rfl rfl) (Classical.byContradiction q38)
     (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q18 _ q26 q17 _ (Tropic.spot_intro q6 q18 3 q17 11 rfl rfl) _ _ q19 (Tropic.Step.promo_cmp _ _ _ _ q23) q39 (Tropic.Mag.twoMark q6
     (Scale.v t.r)))) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q3 11 rfl rfl) q10 q13 _ q42 (@Tropic.checked q6 q18 _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q44) :); have q51 := (fun (q46 : Tropic.Promo q6 true q17 q7) =>
     have q47 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q46) q39 :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl) q4 q47
     (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q49 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.plus q6 q18 _ _ (@Tropic.Mag.weak q6 q18 _ q26 q3 _ (Tropic.spot_intro q6 q18 4 q3 11 rfl rfl) q17 _
     (Tropic.spot_intro q6 q18 3 q17 11 rfl rfl) (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q18 _ q26 q17 _ (Tropic.spot_intro q6 q18 3 q17 11 rfl rfl) q7 _
     (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q46) q39 (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 4 q3 11 rfl rfl) q10 q13 _ q49 (@Tropic.checked q6 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) q51 :);
     have q58 := (fun (q55 : Tropic.Good q6 true false q17) => have q56 := (Tropic.Step.sign_zero _ _ q55 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q3 q16) (@Iff.mp _ _ (@RTrop.le G _ _) (@d_le_cap G κC C κH H t W _ _ _ qi1 qi2 _ _))) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q10) q56 :) :); have q60 := (fun (q15 : ¬Tropic.Promo q6 true q17 q16) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) q15 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q53 :);
     (Tropic.Lin.finish q6 q18 true q17 false (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q6 _ 3 q17 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
     (Tropic.Lin.plus _ _ _ _ _ q45 _ q54) 0 (@Tropic.checked q6 q18 _ 11 rfl rfl) q58 :) :); have q61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl) q14 (Tropic.Step.cmp_link _ q26 _ _ q61 q39) (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q63 := (Tropic.Mag.plus _ _ _ _ q62 _
     (@Tropic.Mag.plus q6 q18 _ _ (@Tropic.Mag.weak q6 q18 _ q26 q3 _ (Tropic.spot_intro q6 q18 4 q3 11 rfl rfl) q17 _ (Tropic.spot_intro q6 q18 3 q17 11 rfl rfl) (Classical.byContradiction q38) (Tropic.Step.cmp_z _ _ _ _ q10)
     (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q18 _ q26 q17 _ (Tropic.spot_intro q6 q18 3 q17 11 rfl rfl) q16 _ (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) q61 q39 (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :);
     have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 q3 11 rfl rfl) q10 q13 _ q63 (@Tropic.checked q6 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :) :);
     have q69 := (fun (q68 : ¬Tropic.Cmp q6 (Scale.v t.r) q3 q8) => q1 (@Tropic.Op.iffNeg _ _ q65 q68) :); have q76 := (fun (q71 : Tropic.Cmp q6 q26 q7 (Scale.R.val q2)) => have q72 := (Tropic.Step.cmp_link _ _ _ _ q71
     (Tropic.Step.cmp_z _ _ _ _ q65) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl) q24 q72 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) _ _ q19 q71 (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q6 (Scale.v t.r)) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) q65 q13 _ (Tropic.Mag.plus _ _ _ _ q73 _ q74) (@Tropic.checked q6 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :); have q77 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q6 q18 _ q7 _ (@Tropic.Lin.rzPlus q6 q18 _ (@Tropic.Lin.rzNeg q6 q18 _ q20) _ (@Tropic.Lin.rzNeg q6 q18 _ q21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q19 q76) :); have q80 := (fun (q78 : Tropic.Cmp q6 q26 q7 q16) => have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) q65 q13 _ (@Tropic.Mag.plus q6 q18 _ _ (@Tropic.Mag.weak q6 q18 _ _ q16 _ (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) q8 _ (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl) q14
     (@Tropic.Step.cmp_link q6 q26 q7 q16 q78 (Tropic.Step.cmp_z _ _ _ _ q65)) (Tropic.Mag.rootMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q18 _ q26 q7 _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) q16 _
     (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) q78 (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q6 (Scale.v t.r)))) (@Tropic.checked q6 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :) :);
     have q81 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) q80 :); have q85 := (fun (q70 : ¬Tropic.Cmp q6 q26 q7 q17) => have q82 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q6 q18 3 q17 11 rfl rfl) q70 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 2)) q81 (Tropic.Pack.spot (Nat.pow 11 3)) q82 :); (Tropic.Lin.finish q6 q18 false q7 true (Tropic.Pack.spot
     (Nat.pow 11 1)) (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q83) 0 (@Tropic.checked q6 q18 _ 11 rfl rfl)
     (Tropic.Step.cmp_z _ _ _ _ q65) :) :); have q86 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q85) (Tropic.Step.cmp_z _ _ _ _ q65) :); have q91 := (fun (q67 : Tropic.Promo q6 false q17 q3) =>
     have q87 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q67) q86 :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 4 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl)
     (Classical.byContradiction q69) q87 (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.plus q6 q18 _ _ (@Tropic.Mag.weak q6 q18 _ q26 q7 _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) q17 _
     (Tropic.spot_intro q6 q18 3 q17 11 rfl rfl) (Classical.byContradiction q85) (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q18 _ q26 q17 _ (Tropic.spot_intro q6 q18 3 q17 11 rfl rfl) q3 _
     (Tropic.spot_intro q6 q18 4 q3 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q67) q86 (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) q65 q13 _ q89 (@Tropic.checked q6 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :) :); have q92 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 4 q3 11 rfl rfl) q91 :);
     have q99 := (fun (q96 : Tropic.Good q6 true false q17) => have q97 := (Tropic.Step.sign_zero _ _ q96 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q3 q16) (@Iff.mp _ _ (@RTrop.le G _ _) (@d_le_cap G κC C κH H t W _ _ _ qi1 qi2 _ _))) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q85) (Tropic.Step.cmp_z _ _ _ _ q65) q97 :) :); have q101 := (fun (q66 : ¬Tropic.Promo q6 true q17 q16) => have q93 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) q66 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q6 q18 _ q17 _ q21) _ q94 :); (Tropic.Lin.finish q6 q18 true q17 false (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q6 q18 3 q17 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) q95 0
     (@Tropic.checked q6 q18 _ 11 rfl rfl) q99 :) :); have q102 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q101) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl) q14 (Tropic.Step.cmp_link _ q26 _ _ q102 q86) (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q104 := (Tropic.Mag.plus _ _ _ _ q103 _ (@Tropic.Mag.plus q6 q18 _ _
     (@Tropic.Mag.weak q6 q18 _ q26 q17 _ (Tropic.spot_intro q6 q18 3 q17 11 rfl rfl) q16 _ (Tropic.spot_intro q6 q18 2 q16 11 rfl rfl) q102 q86 (Tropic.Mag.twoMark q6 (Scale.v t.r))) _ (@Tropic.Mag.weak q6 q18 _ q26 q7 _
     (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) q17 _ (Tropic.spot_intro q6 q18 3 q17 11 rfl rfl) (Classical.byContradiction q85) (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q6 (Scale.v t.r)))) :);
     have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 11 rfl rfl) q65 q13 _ q104 q105 :); (Tropic.Mag.finish _ _ q106 :)
   exact Classical.byContradiction q107)

namespace Shrink

variable (h : a.Shrink a₀ i s) (k : b.Shrink b₀ j s)
include h k

theorem legal_damage_p (f : X ⟶ₕ Y) : Legal (a.damage b i j f) := by
  have hx : Legal X₀ := a₀.legal_hot
  have hy : Legal Y₀ := b₀.legal_hot
  have ha : Legal X' := a.legal_hot
  have hb : Legal Y' := b.legal_hot
  have hi : Legal i := h.legal_i
  have hj : Legal j := k.legal_i
  exact fun I =>
          Plot.app
            (Plot.app
              (Plot.app
                (Plot.app
                  (Plot.app
                    (Plot.app
                      (Plot.app
                        (Plot.app
                          (Plot.app (Plot.app (Plot.app (legal_damage I) (legal_auto X I)) (legal_auto Y I))
                            (ha I))
                          (hb I))
                        (hx I))
                      (hy I))
                    (legal_auto a I))
                  (legal_auto b I))
                (hi I))
              (hj I))
            (legal_auto f I)

variable [C.Compact] [W.Graded]

theorem mod_pole (f : X ⟶ₕ Y) :
    t.r.Mod (a₀.pole b₀ f) ↔ t.r.Mod (a.pole b f) := by
  rw [pole_affordable,pole_affordable]
  exact (h.prod k).mod_degree _

/-- Pole change is the sum of local damage. -/
theorem pole_change (f : X ⟶ₕ Y) (pf : t.r.Mod (a.pole b f)) :
    a₀.pole b₀ f =ₐ[s.v] a.pole b f + Scale.sumOn t.pays (a.damage b i j f) := by
  have d := (h.prod k).degree ((a.pole_affordable b f).mp pf)
  have e := h.volume
  have z : Scale.sumOn t.pays (a.damage b i j f) =
      (a ×ᵥ b).fee (fun p => (i p).prod (j p)) f.graph - a.fee i ⊤ :=
    Scale.sumOn_sub t.pays ((h.prod k).legal_wear_p _) (h.legal_wear_p _)
  rw [z]
  unfold pole
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (vol a₀ - Bundle.d (Bundle.prod a₀ b₀) f.graph)
   let q3 := fee (Bundle.prod a b) (fun p => Hom.prod (i p) (j p)) f.graph
   let q4 := Scale.R.val (vol a - Bundle.d (Bundle.prod a b) f.graph) + Scale.R.val (q3 - fee a i ⊤)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := q2 - q4
   have q10 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤))) fun h => Tropic.Step.one q7)
                                         (Tropic.fork q7 2 (fun h => q9) fun h => Scale.R.val (vol a₀) - Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph))) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a₀ b₀) f.graph)) fun h => Scale.R.val (vol a₀)) (Tropic.fork q7 6 (fun h => Scale.R.val (vol a) - Scale.R.val (Bundle.d (Bundle.prod a b) f.graph)) fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a b) f.graph)))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.R.val (vol a)) fun h => Scale.R.val q3 - Scale.R.val (fee a i ⊤)) (Tropic.fork q7 10 (fun h =>
     Scale.R.val (fee a i ⊤)) fun h => Scale.R.val q3)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q4) fun h => Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3) (Tropic.fork q7 14 (fun h => Scale.R.val (Bundle.d
     (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3)) fun h => Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)))) }) 3 (Scale.R.val (vol a₀) - Scale.R.val (Bundle.d
     (Bundle.prod a₀ b₀) f.graph)) 31 rfl rfl
   have q11 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤))) fun h => Tropic.Step.one q7)
                                         (Tropic.fork q7 2 (fun h => q9) fun h => Scale.R.val (vol a₀) - Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph))) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a₀ b₀) f.graph)) fun h => Scale.R.val (vol a₀)) (Tropic.fork q7 6 (fun h => Scale.R.val (vol a) - Scale.R.val (Bundle.d (Bundle.prod a b) f.graph)) fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a b) f.graph)))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.R.val (vol a)) fun h => Scale.R.val q3 - Scale.R.val (fee a i ⊤)) (Tropic.fork q7 10 (fun h =>
     Scale.R.val (fee a i ⊤)) fun h => Scale.R.val q3)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q4) fun h => Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3) (Tropic.fork q7 14 (fun h => Scale.R.val (Bundle.d
     (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3)) fun h => Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)))) }) 4 (Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph)) 31 rfl rfl
   have q12 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤))) fun h => Tropic.Step.one q7)
                                         (Tropic.fork q7 2 (fun h => q9) fun h => Scale.R.val (vol a₀) - Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph))) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a₀ b₀) f.graph)) fun h => Scale.R.val (vol a₀)) (Tropic.fork q7 6 (fun h => Scale.R.val (vol a) - Scale.R.val (Bundle.d (Bundle.prod a b) f.graph)) fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a b) f.graph)))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.R.val (vol a)) fun h => Scale.R.val q3 - Scale.R.val (fee a i ⊤)) (Tropic.fork q7 10 (fun h =>
     Scale.R.val (fee a i ⊤)) fun h => Scale.R.val q3)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q4) fun h => Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3) (Tropic.fork q7 14 (fun h => Scale.R.val (Bundle.d
     (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3)) fun h => Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)))) }) 5 (Scale.R.val (vol a₀)) 31 rfl rfl
   have q13 := Tropic.Op.subRow q7 (Scale.R.val (vol a₀)) (Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph))
   have q14 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤))) fun h => Tropic.Step.one q7)
                                         (Tropic.fork q7 2 (fun h => q9) fun h => Scale.R.val (vol a₀) - Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph))) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a₀ b₀) f.graph)) fun h => Scale.R.val (vol a₀)) (Tropic.fork q7 6 (fun h => Scale.R.val (vol a) - Scale.R.val (Bundle.d (Bundle.prod a b) f.graph)) fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a b) f.graph)))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.R.val (vol a)) fun h => Scale.R.val q3 - Scale.R.val (fee a i ⊤)) (Tropic.fork q7 10 (fun h =>
     Scale.R.val (fee a i ⊤)) fun h => Scale.R.val q3)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q4) fun h => Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3) (Tropic.fork q7 14 (fun h => Scale.R.val (Bundle.d
     (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3)) fun h => Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)))) }) 6 (Scale.R.val (vol a) - Scale.R.val (Bundle.d
     (Bundle.prod a b) f.graph)) 31 rfl rfl
   have q15 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤))) fun h => Tropic.Step.one q7)
                                         (Tropic.fork q7 2 (fun h => q9) fun h => Scale.R.val (vol a₀) - Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph))) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a₀ b₀) f.graph)) fun h => Scale.R.val (vol a₀)) (Tropic.fork q7 6 (fun h => Scale.R.val (vol a) - Scale.R.val (Bundle.d (Bundle.prod a b) f.graph)) fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a b) f.graph)))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.R.val (vol a)) fun h => Scale.R.val q3 - Scale.R.val (fee a i ⊤)) (Tropic.fork q7 10 (fun h =>
     Scale.R.val (fee a i ⊤)) fun h => Scale.R.val q3)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q4) fun h => Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3) (Tropic.fork q7 14 (fun h => Scale.R.val (Bundle.d
     (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3)) fun h => Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)))) }) 7 (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph)) 31 rfl rfl
   have q16 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤))) fun h => Tropic.Step.one q7)
                                         (Tropic.fork q7 2 (fun h => q9) fun h => Scale.R.val (vol a₀) - Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph))) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a₀ b₀) f.graph)) fun h => Scale.R.val (vol a₀)) (Tropic.fork q7 6 (fun h => Scale.R.val (vol a) - Scale.R.val (Bundle.d (Bundle.prod a b) f.graph)) fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a b) f.graph)))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.R.val (vol a)) fun h => Scale.R.val q3 - Scale.R.val (fee a i ⊤)) (Tropic.fork q7 10 (fun h =>
     Scale.R.val (fee a i ⊤)) fun h => Scale.R.val q3)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q4) fun h => Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3) (Tropic.fork q7 14 (fun h => Scale.R.val (Bundle.d
     (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3)) fun h => Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)))) }) 8 (Scale.R.val (vol a)) 31 rfl rfl
   have q17 := Tropic.Op.subRow q7 (Scale.R.val (vol a)) (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph))
   have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17)
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q13) _ q18
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 9 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 10 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 11 _ 31 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.radd q7 _ _ _ q14 _ _ (@Tropic.spot_intro q7 _ 9 _ 31 rfl rfl) q4 _ (@Tropic.spot_intro q7 _ 12 q4 31 rfl rfl) rfl)
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ q9 _ (@Tropic.spot_intro q7 _ 2 q9 31 rfl rfl) q4 _ (@Tropic.spot_intro q7 _ 12 q4 31 rfl rfl) _ _ q10 (@Tropic.Op.subRow q7 _ q4)) _ (@Tropic.Lin.rzNeg q7 _ _
     (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 13 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 11 _ 31 rfl rfl) _ _ q15 (@Tropic.Op.subRow q7 _ _)))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 15 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 10 _ 31 rfl rfl) _ _ q16 (@Tropic.Op.subRow q7 _ _)) _ (@Tropic.Lin.rzNeg q7 _ _
     (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 0 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 15 _ 31 rfl rfl) _ _ q12 (@Tropic.Op.subRow q7 _ _)))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 14 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 13 _ 31 rfl rfl) _ _ q11 (@Tropic.Op.subRow q7 _ _)) _ q22
   have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
   have q29 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤))) fun h => Tropic.Step.one q7)
                                         (Tropic.fork q7 2 (fun h => q9) fun h => Scale.R.val (vol a₀) - Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph))) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a₀ b₀) f.graph)) fun h => Scale.R.val (vol a₀)) (Tropic.fork q7 6 (fun h => Scale.R.val (vol a) - Scale.R.val (Bundle.d (Bundle.prod a b) f.graph)) fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a b) f.graph)))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.R.val (vol a)) fun h => Scale.R.val q3 - Scale.R.val (fee a i ⊤)) (Tropic.fork q7 10 (fun h =>
     Scale.R.val (fee a i ⊤)) fun h => Scale.R.val q3)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q4) fun h => Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3) (Tropic.fork q7 14 (fun h => Scale.R.val (Bundle.d
     (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3)) fun h => Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)))) }) 1 (Tropic.Step.one q7) 31 rfl rfl
   have q30 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤))) fun h => Tropic.Step.one q7)
                                         (Tropic.fork q7 2 (fun h => q9) fun h => Scale.R.val (vol a₀) - Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph))) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a₀ b₀) f.graph)) fun h => Scale.R.val (vol a₀)) (Tropic.fork q7 6 (fun h => Scale.R.val (vol a) - Scale.R.val (Bundle.d (Bundle.prod a b) f.graph)) fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a b) f.graph)))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.R.val (vol a)) fun h => Scale.R.val q3 - Scale.R.val (fee a i ⊤)) (Tropic.fork q7 10 (fun h =>
     Scale.R.val (fee a i ⊤)) fun h => Scale.R.val q3)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q4) fun h => Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3) (Tropic.fork q7 14 (fun h => Scale.R.val (Bundle.d
     (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3)) fun h => Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)))) }) 2 q9 31 rfl rfl
   have q31 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v s) (Tropic.Step.one q7) (Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)))) (@Iff.refl _) e
   have q34 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤))) fun h => Tropic.Step.one q7)
                                         (Tropic.fork q7 2 (fun h => q9) fun h => Scale.R.val (vol a₀) - Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph))) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a₀ b₀) f.graph)) fun h => Scale.R.val (vol a₀)) (Tropic.fork q7 6 (fun h => Scale.R.val (vol a) - Scale.R.val (Bundle.d (Bundle.prod a b) f.graph)) fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a b) f.graph)))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.R.val (vol a)) fun h => Scale.R.val q3 - Scale.R.val (fee a i ⊤)) (Tropic.fork q7 10 (fun h =>
     Scale.R.val (fee a i ⊤)) fun h => Scale.R.val q3)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q4) fun h => Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3) (Tropic.fork q7 14 (fun h => Scale.R.val (Bundle.d
     (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3)) fun h => Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)))) }) 14 (Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val
     (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3)) 31 rfl rfl
   have q35 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v s) (Tropic.Step.one q7) (Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3))) (@Iff.refl _) d
   have q36 := Tropic.checked q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤))) fun h => Tropic.Step.one q7)
                                      (Tropic.fork q7 2 (fun h => q9) fun h => Scale.R.val (vol a₀) - Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph))) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val (Bundle.d
                                      (Bundle.prod a₀ b₀) f.graph)) fun h => Scale.R.val (vol a₀)) (Tropic.fork q7 6 (fun h => Scale.R.val (vol a) - Scale.R.val (Bundle.d (Bundle.prod a b) f.graph)) fun h => Scale.R.val (Bundle.d
                                      (Bundle.prod a b) f.graph)))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.R.val (vol a)) fun h => Scale.R.val q3 - Scale.R.val (fee a i ⊤)) (Tropic.fork q7 10 (fun h =>
     Scale.R.val (fee a i ⊤)) fun h => Scale.R.val q3)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q4) fun h => Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3) (Tropic.fork q7 14 (fun h => Scale.R.val (Bundle.d
     (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3)) fun h => Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
   have q39 := Tropic.spot_intro q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤))) fun h => Tropic.Step.one q7)
                                         (Tropic.fork q7 2 (fun h => q9) fun h => Scale.R.val (vol a₀) - Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph))) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a₀ b₀) f.graph)) fun h => Scale.R.val (vol a₀)) (Tropic.fork q7 6 (fun h => Scale.R.val (vol a) - Scale.R.val (Bundle.d (Bundle.prod a b) f.graph)) fun h => Scale.R.val (Bundle.d
                                         (Bundle.prod a b) f.graph)))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.R.val (vol a)) fun h => Scale.R.val q3 - Scale.R.val (fee a i ⊤)) (Tropic.fork q7 10 (fun h =>
     Scale.R.val (fee a i ⊤)) fun h => Scale.R.val q3)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q4) fun h => Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3) (Tropic.fork q7 14 (fun h => Scale.R.val (Bundle.d
     (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3)) fun h => Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)))) }) 0 (Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val
     (fee a i ⊤))) 31 rfl rfl
   have q46 := Tropic.checked q7 ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤))) fun h => Tropic.Step.one q7)
                                      (Tropic.fork q7 2 (fun h => q9) fun h => Scale.R.val (vol a₀) - Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph))) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val (Bundle.d
                                      (Bundle.prod a₀ b₀) f.graph)) fun h => Scale.R.val (vol a₀)) (Tropic.fork q7 6 (fun h => Scale.R.val (vol a) - Scale.R.val (Bundle.d (Bundle.prod a b) f.graph)) fun h => Scale.R.val (Bundle.d
                                      (Bundle.prod a b) f.graph)))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Scale.R.val (vol a)) fun h => Scale.R.val q3 - Scale.R.val (fee a i ⊤)) (Tropic.fork q7 10 (fun h =>
     Scale.R.val (fee a i ⊤)) fun h => Scale.R.val q3)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q4) fun h => Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3) (Tropic.fork q7 14 (fun h => Scale.R.val (Bundle.d
     (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3)) fun h => Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
   have q48 := fun (q1 : ¬AlmostEq (Scale.v s) q2 q4) => have q27 := (fun (q26 : ¬Tropic.Cmp q7 (Scale.v s) (Tropic.Step.one q7) q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q28 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q27) (@Tropic.Step.cmp_z q7 _ _ _ (@Iff.mp _ _ (@Iff.refl _) e)) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ q30 (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q31)
     (Tropic.Mag.rootMark q7 (Scale.v s)) :); have q38 := (fun (q25 : Tropic.Cmp q7 q8 q9 (Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3))) =>
     have q33 := (Tropic.Mag.plus _ _ _ _ q32 _ (@Tropic.Mag.weak q7 _ _ q8 q9 _ q30 _ _ (@Tropic.spot_intro q7 _ 14 _ 31 rfl rfl) q25 q28 (@Tropic.Mag.twoMark q7 _)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q29 q35
     (Tropic.Step.cmp_link _ _ _ _ q25 q28) _ q33 q36 :); (Tropic.Mag.finish _ _ q37 :) :); have q43 := (fun (q5 : ¬Tropic.Cmp q7 q8 q9 (Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤)))) =>
     have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q34 q38) (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q39 q5) :);
     have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q24) _ q40 :); (Tropic.Lin.finish q7
     ({ base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Scale.R.val (vol a₀) - (Scale.R.val (vol a) - Scale.R.val (fee a i ⊤))) fun h => Tropic.Step.one q7) (Tropic.fork q7 2 (fun h => q9)
          fun h => Scale.R.val (vol a₀) - Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph))) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph)) fun h => Scale.R.val (vol a₀))
          (Tropic.fork q7 6 (fun h => Scale.R.val (vol a) - Scale.R.val (Bundle.d (Bundle.prod a b) f.graph)) fun h => Scale.R.val (Bundle.d (Bundle.prod a b) f.graph)))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h =>
     Scale.R.val (vol a)) fun h => Scale.R.val q3 - Scale.R.val (fee a i ⊤)) (Tropic.fork q7 10 (fun h => Scale.R.val (fee a i ⊤)) fun h => Scale.R.val q3)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q4) fun h => Scale.R.val (Bundle.d
     (Bundle.prod a b) f.graph) - Scale.R.val q3) (Tropic.fork q7 14 (fun h => Scale.R.val (Bundle.d (Bundle.prod a₀ b₀) f.graph) - (Scale.R.val (Bundle.d (Bundle.prod a b) f.graph) - Scale.R.val q3)) fun h => Scale.R.val
     (vol a) - Scale.R.val (fee a i ⊤)))) }) false q9 false (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro q7 _ 2 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6))
     (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot
     (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.spot (Nat.pow 31 0)))) q41 0 (@Tropic.checked q7 _ _ 31 rfl rfl) q28 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q28 :);
     have q45 := (Tropic.Mag.plus _ _ _ _ q32 _ (@Tropic.Mag.weak q7 _ _ q8 q9 _ q30 _ _ q39 (Classical.byContradiction q43) q28 (@Tropic.Mag.twoMark q7 _)) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q29 q31 q44 _ q45 q46 :);
     (Tropic.Mag.finish _ _ q47 :)
   exact Classical.byContradiction q48)

/-- In particular the pole doesn't change when both the larger and smaller
labels specialise (at primes where the shrinking matters). -/
theorem pole_eq (f : X ⟶ₕ Y) (pf : t.r.Mod (a.pole b f))
    (hf : ∀ p ∈ t.pays, ((∃ g, a.Spec b p f g) ∧ (∃ g, a₀.Spec b₀ p f g)) ∨
      ((i p).Surjective ∧ (j p).Surjective)) :
    a₀.pole b₀ f =ₐ[s.v] a.pole b f := by
  have d := h.pole_change k f pf
  have e : Scale.sumOn t.pays (a.damage b i j f) = 0 := by
    rw [← reval_zero (HMeasure.count t.pays)]
    refine Scale.sumOn_congr t.pays (h.legal_damage_p k f) ?_ ?_
    · exact fun I => plot_fun fun J r x a => legal_auto 0 J
    · intro p hp
      rcases hf p hp with ⟨⟨g,hg⟩,⟨g₀,hg₀⟩⟩ | ⟨e₁,e₂⟩
      · rw [hg.damage_eq, Sub.leak_eq_zero]
        have u := hg.comp (h.spec hp)
        have v := (k.spec hp).comp hg₀
        rw [Hom.comp_id] at u
        rw [Hom.id_comp] at v
        rw [← Hom.image_top,← Hom.image_comp,u.unique v,Hom.image_comp]
        exact Hom.image_le_range ..
      · exact damage_zero _ _ _ e₁ e₂
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.R.val (pole a₀ b₀ f)
   let q3 := Scale.R.val (pole a b f)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := q2 - q3
   have q8 := @Roof.pays_light G t
   have q9 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q2 - (q3 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q7))
                                        (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2) (Tropic.fork q6 5 (fun h => Scale.R.val (Scale.sumOn t.pays (damage a b i j f))) fun h => q3 + Scale.R.val (Scale.sumOn t.pays
     (damage a b i j f)))) }) 3 q3 13 rfl rfl
   have q10 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q2 - (q3 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q7))
                                         (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2) (Tropic.fork q6 5 (fun h => Scale.R.val (Scale.sumOn t.pays (damage a b i j f))) fun h => q3 + Scale.R.val (Scale.sumOn t.pays
     (damage a b i j f)))) }) 5 (Scale.R.val (Scale.sumOn t.pays (damage a b i j f))) 13 rfl rfl
   have q11 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q2 - (q3 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q7))
                                         (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2) (Tropic.fork q6 5 (fun h => Scale.R.val (Scale.sumOn t.pays (damage a b i j f))) fun h => q3 + Scale.R.val (Scale.sumOn t.pays
     (damage a b i j f)))) }) 6 (q3 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f))) 13 rfl rfl
   have q12 := @Eq.refl (Hy ℝ) (q3 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))
   have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q12)
   have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 0 _ 13 rfl rfl) _ _ q11 q2 _ (@Tropic.spot_intro q6 _ 4 q2 13 rfl rfl) (@Tropic.Op.subRow q6 q2 _))
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ q7 _ (@Tropic.spot_intro q6 _ 2 q7 13 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 3 q3 13 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 4 q2 13 rfl rfl) (@Tropic.Op.subRow q6 q2 q3)) _
     (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
   have q16 := @RTrop.eq G (Scale.sumOn t.pays (damage a b i j f)) 0
   have q17 := @Iff.mp _ (Tropic.Good q6 false false (Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) q16 e
   have q18 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q2 - (q3 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q7))
                                         (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2) (Tropic.fork q6 5 (fun h => Scale.R.val (Scale.sumOn t.pays (damage a b i j f))) fun h => q3 + Scale.R.val (Scale.sumOn t.pays
     (damage a b i j f)))) }) 0 (q2 - (q3 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) 13 rfl rfl
   have q27 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q2 - (q3 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q7))
                                         (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2) (Tropic.fork q6 5 (fun h => Scale.R.val (Scale.sumOn t.pays (damage a b i j f))) fun h => q3 + Scale.R.val (Scale.sumOn t.pays
     (damage a b i j f)))) }) 1 (Tropic.Step.one q6) 13 rfl rfl
   have q28 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q2 - (q3 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q7))
                                         (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2) (Tropic.fork q6 5 (fun h => Scale.R.val (Scale.sumOn t.pays (damage a b i j f))) fun h => q3 + Scale.R.val (Scale.sumOn t.pays
     (damage a b i j f)))) }) 2 q7 13 rfl rfl
   have q29 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v s) (Tropic.Step.one q6) (q2 - (q3 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f))))) (@Iff.refl _) d
   have q32 := Tropic.checked q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q2 - (q3 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q7))
                                      (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2) (Tropic.fork q6 5 (fun h => Scale.R.val (Scale.sumOn t.pays (damage a b i j f))) fun h => q3 + Scale.R.val (Scale.sumOn t.pays
     (damage a b i j f)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q34 := fun (q1 : ¬AlmostEq (Scale.v s) q2 q3) => have q22 := (fun (q21 : ¬Tropic.Cmp q6 (Scale.v s) (Tropic.Step.one q6) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q23 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q22) (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) d)) :); have q25 := (fun (q4 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q7 (q2 - (q3 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f))))) =>
     have q19 := (Tropic.Lin.plus q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q2 - (q3 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q7))
                                          (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => q2) (Tropic.fork q6 5 (fun h => Scale.R.val (Scale.sumOn t.pays (damage a b i j f))) fun h => q3 + Scale.R.val (Scale.sumOn t.pays
     (damage a b i j f)))) }) false q7 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q10 q17) (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q18 q4) :);
     have q20 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q15) _ q19 :); (Tropic.Lin.finish q6
     ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q2 - (q3 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => q7)) (Tropic.fork q6 4 (Tropic.fork q6 3
     (fun h => q3) fun h => q2) (Tropic.fork q6 5 (fun h => Scale.R.val (Scale.sumOn t.pays (damage a b i j f))) fun h => q3 + Scale.R.val (Scale.sumOn t.pays (damage a b i j f)))) }) false q7 false (Tropic.Pack.spot (Nat.pow 13 2))
     (@Tropic.spot_intro q6 _ 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
     (Nat.pow 13 0)))) q20 0 (@Tropic.checked q6 _ _ 13 rfl rfl) q23 :) :); have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q23 :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ q28
     (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.rootMark q6 (Scale.v s)) :); have q31 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.weak q6 _ _ _ q7 _ q28 _ _ q18 (Classical.byContradiction q25) q23
     (@Tropic.Mag.twoMark q6 _)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q27 q29 q26 _ q31 q32 :); (Tropic.Mag.finish _ _ q33 :)
   exact Classical.byContradiction q34)

end Shrink

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
