-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Red
public import OAI.NumberTheory.RankCircuits.Square.WC.Delta
public import OAI.NumberTheory.RankCircuits.HX.Compact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Roof

variable {G : Scale}

/-- Speed at which we clip for degree. -/
structure Speed (t : Roof G) where
  rate : G.R
  nonneg : 0 ≤ rate
  le : rate ≤ G.res t.h.v

def fast (t : Roof G) : t.Speed := ⟨G.res t.h.v, by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := Scale.v t.h
                                                     let q3 := Scale.res G q2
                                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                     let q7 := Tropic.Step.one q6
                                                     have q8 := @Iff.mp _ (¬Tropic.Cmp q6 q2 (Scale.v G) q7) (Iff.refl (¬Grow q2 (Scale.v G) 1)) (@And.right _ _ (@And.right _ _ (@gaps_r G t)))
                                                     let q10 := Scale.R.val q3
                                                     let q14 := Tropic.Mag.join q6 q2 (Scale.v G)
                                                     have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q14)
                                                     let q16 := q2 - q10
                                                     have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q18 := Tropic.Op.sub q6 2 q2
                                                     let q19 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q16) fun h => q7) (Tropic.fork q6 2 (fun h => q2) fun h => q18))
                                                                                        (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q6 (Scale.v G)) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q2)
                                                       (Tropic.fork q6 7 (fun h => q10) fun h => 2))) }
                                                     have q20 := Tropic.spot_intro q6 q19 5 (Tropic.Step.cost q6 (Scale.v G)) 15 rfl rfl
                                                     have q21 := Tropic.spot_intro q6 q19 4 (Scale.v G) 15 rfl rfl
                                                     let q22 := Tropic.Step.two q6
                                                     have q23 := Tropic.Mag.weak _ _ _ q22 _ _ q21 _ _ q20 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q6 q14)
                                                     have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q20 q15) _ q23
                                                     have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 15 rfl rfl))) _ q24
                                                     have q27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl)
                                                     have q28 := Tropic.spot_intro q6 q19 6 (Tropic.Step.cost q6 q2) 15 rfl rfl
                                                     have q29 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q14)
                                                     have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.r) q2 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_r G t)))
                                                     have q31 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q6 q14)
                                                     have q32 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q28 q29) _ q31
                                                     have q33 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q27) _ q32
                                                     have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q19 0 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 7 q10 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl)
                                                       (Tropic.Op.subRow q6 q2 q10)
                                                     have q41 := Tropic.Lin.rzPlus _ _ _ q40 _ (@Tropic.Lin.rzPlus q6 q19 _ (@Tropic.Lin.rscale q6 q19 _ _ (@Tropic.spot_intro q6 q19 8 _ 15 rfl rfl) q7 _
                                                       (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q19 q18 _ (@Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) q2 _
                                                       (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 8 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q2)))
                                                     have q44 := fun (q42 : ¬Tropic.Good q6 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q42)
                                                     have q45 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) (Classical.byContradiction q44)
                                                     have q46 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q45 2
                                                     have q47 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q41) _ q46
                                                     have q49 := @Iff.mp _ (Tropic.Good q6 true true q18) (Tropic.Op.leSub q6 2 q2) (Scale.two_le t.h)
                                                     have q50 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) q49
                                                     have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.rscale q6 q19 _ _ (@Tropic.spot_intro q6 q19 8 _ 15 rfl rfl) q7 _
                                                       (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q18 _ (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) q2 _
                                                       (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 8 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q2)))
                                                     have q75 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) (Classical.byContradiction q44)
                                                     have q76 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q75 2
                                                     have q77 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q18 _ q41) _ q76
                                                     have q86 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                                     have q88 := fun (q1 : ¬0 ≤ q3) => have q12 := (fun (q9 : Tropic.Good q6 false false q10) => have q11 := (@Iff.mpr _ (Tropic.Good q6 true false q10) (@RTrop.le G 0 q3)
                                                       (Tropic.Step.of_zero q6 q10 false q9) :); (q1 q11 :) :); have q13 := (Tropic.Step.cmp_link q6 (Scale.v G) q10 q7 (@Scale.R.mod G q3) q12 :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (@Tropic.spot_intro q6 _ 1 q7 15 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 15 rfl rfl) q8 q13 _ q25 (@Tropic.checked q6 q19 _ 15 rfl rfl) :); have q36 := (fun (q4 : ¬Tropic.Cmp q6
                                                       (Scale.v G) q2 q7) => have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) q4 q13 _ q33
                                                       (@Tropic.checked q6 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q34) :) :); have q37 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
                                                       (Classical.byContradiction q36) :); have q38 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q16) (@Iff.refl _) q37 :); have q53 := (fun (q52 : Tropic.Good q6 true false q10) => q1
                                                       (@Iff.mpr _ _ (@RTrop.le G 0 q3) q52) :); have q55 := (fun (q39 : ¬Tropic.Promo q6 true q10 q16) => have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                       (Tropic.spot_intro q6 q19 0 q16 15 rfl rfl) q39 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q48 (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 15 3))) q50 :); (Tropic.Lin.finish q6 q19 true q10 false (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q6 q19 7 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.times (Tropic.Pack.spot
                                                       (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q51) 0
                                                       (@Tropic.checked q6 q19 _ 15 rfl rfl) q53 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55) :); have q57 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
                                                       (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) q30 q13 :); have q62 := (fun (q60 : Tropic.Cmp q6 q22 q2 q7) => Tropic.Mag.finish _ _
                                                       (@Tropic.Mag.forceOut q6 q19 _ _ q7 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q2 _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) q30 q13 _ (@Tropic.Mag.weak q6 q19 _ q22 q2 _
                                                       (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q60 (Tropic.Step.cmp_z _ _ _ _ q30) (@Tropic.Mag.twoMark q6 _))
                                                       (@Tropic.checked q6 q19 _ 15 rfl rfl)) :); have q63 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q62 :); have q64 := (Tropic.Lin.times _ _ _ _
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q63 2 :); have q69 := (fun (q58 : ¬Tropic.Cmp q6 q22 q2 q18) => have q65 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                       (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) q58 :); have q66 := (Tropic.Lin.plus _ _ _ _ _ q64 (Tropic.Pack.spot (Nat.pow 15 3)) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ _
                                                       (Tropic.Lin.ofZero _ _ false q2 _ q59) _ q66 :); (Tropic.Lin.finish q6 q19 false q2 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                       (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 15 8)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 3)))) q67 0
                                                       (@Tropic.checked q6 q19 _ 15 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q30) :) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) _ _
                                                       (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                                       have q72 := (Tropic.Lin.ofGood _ _ true q18 true _ _ (Tropic.spot_intro q6 q19 7 q10 15 rfl rfl) (Tropic.Step.sign_cover _ _ q53) :); have q80 := (fun
                                                       (q78 : Tropic.Good q6 true false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Step.sign_zero _ _ q78 q49) :);
                                                       have q82 := (fun (q71 : ¬Tropic.Cmp q6 q22 q18 q16) => have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 0 q16 15 rfl rfl) q71 :);
                                                       have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q73 :);
                                                       (Tropic.Lin.finish q6 q19 true q18 false (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q74) 0
                                                       (@Tropic.checked q6 q19 _ 15 rfl rfl) q80 :) :); have q83 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q30) :);
                                                       have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 0 q16 15 rfl rfl) (Classical.byContradiction q82) q83
                                                       (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q85 := (Tropic.Mag.plus _ _ _ _ q57 _ (Tropic.Mag.plus _ _ _ _ q70 _ q84) :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q6 q19 0 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q38 (Tropic.Step.cmp_link _ q22 _ _ q56 q12) _ q85 q86 :); (Tropic.Mag.finish _ _ q87 :)
                                                     exact Classical.byContradiction q88), le_rfl⟩

variable {t : Roof G}


@[simp] theorem rate_fast : t.fast.rate = G.res t.h.v := rfl


namespace Speed

instance : Law t.Speed (Space.witness (internalSpace Dyn.{0})) := Law.pull rate
instance : AllLegal t.Speed := ⟨fun k => legal_all k.rate⟩

theorem legal_rate : Legal (@rate G t) := legal_fun (fun _ _ h => h)

theorem legal_mk : Legal (@mk G t) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Scale.R G), Plot (α := fun i => Scale.R G) (S := Space.witness (internalSpace Dyn)) x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), 0 ≤ x i), Plot (α := fun i => 0 ≤ x i)
    (S := trivialSpace Unit) x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), x i ≤ Scale.res G (Scale.v t.h)), Plot (α := fun i => x i ≤ Scale.res G (Scale.v t.h)) (S := trivialSpace Unit) x_2 → Plot (α := fun i => Speed t) (S := Space.witness
    (internalSpace Dyn)) fun i => { rate := x i, nonneg := x_1 i, le := x_2 i } from fun I => plot_fun (α := fun i => Scale.R G) (β := fun i x => 0 ≤ x → x ≤ Scale.res G (Scale.v t.h) → Speed t) fun J r x a => plot_fun (α := fun i =>
    0 ≤ x i) (β := fun i x_1 => x i ≤ Scale.res G (Scale.v t.h) → Speed t) fun J_1 r x_1 a_1 => plot_fun (α := fun i => x (ieval r i) ≤ Scale.res G (Scale.v t.h)) (β := fun i x => Speed t) fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r
    (ieval r_1 j))) (Plot.reindex (α := fun j => Scale.R G) (Plot.reindex (α := fun i => Scale.R G) a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex (α := fun i => 0 ≤ x (ieval r i)) a_1 r_1) x_2 a_2
  refine fun I r hr a ha b hb => (?_ : Plot (α := fun i => Speed t) (S := Space.witness (internalSpace Dyn)) fun i => { rate := r i, nonneg := a i, le := b i })
  exact hr

end Speed
end Roof

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}
variable (a b)

/-- Penalised score. -/
def score (U V : X.Sub) (k : t.Speed) : G.R :=
  a.mark V - k.rate * U.delta V

theorem legal_score : Legal (@score G _ C _ H t W) := by unfold score; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                           plot_fun fun J_5 r_4 x_5 a_5 => Plot.app (Plot.app (Scale.legal_sub J_5) (Plot.app (Plot.app (Plot.app (Plot.app (legal_mark J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app
                                                           (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                           (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
                                                           (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
                                                           (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.app (Scale.legal_mul J_5)
  (Plot.app (Roof.Speed.legal_rate J_5) a_5)) (Plot.app (Plot.app (Plot.app (Sub.legal_delta J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5)
  (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app
  (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))

open Classical in
/-- Clipped score before normalisation. -/
def clip (U : X.Sub) (k : t.Speed) : G.R :=
  if h : ∃ V, ∀ V', a.score U V' k ≤ a.score U V k
  then a.score U h.choose k else 0

/-- Bundle degree. `a.d U` uses fastest clipping. -/
def d (U : X.Sub) (k : t.Speed := t.fast) : G.R :=
  a.clip U k - a.clip ⊥ k

/-- Bundle volume. -/
def vol (k : t.Speed := t.fast) : G.R := a.d ⊤ k

/-- Pole of a map: cost of its graph vs volume of source. -/
def pole (f : X ⟶ₕ Y) (k : t.Speed := t.fast) : G.R :=
  a.vol k - (a ×ᵥ b).d f.graph k

@[simp] theorem d_bot (k : t.Speed := t.fast) : a.d ⊥ k = 0 := sub_self _

@[simp] theorem d_top (k : t.Speed := t.fast) : a.d ⊤ k = a.vol k := rfl

/-- Optimizer for clipping. -/
def Best (U V : X.Sub) (k : t.Speed) : Prop :=
  ∀ V', a.score U V' k ≤ a.score U V k

theorem Best.clip {a : W.Bundle X X'} {k : t.Speed} {U V : X.Sub} (h : a.Best U V k) :
    a.clip U k = a.mark V - k.rate * U.delta V := by
  have e : ∃ V, ∀ V', a.score U V' k ≤ a.score U V k := ⟨V,h⟩
  rw [Bundle.clip, dif_pos e]
  exact le_antisymm (h _) (e.choose_spec V)

section
-- OAI.NumberTheory.EllipticRank rich API.
variable {I : NSA.Obj.{3}} {A : I → C.Obj} {B : I → HPrime → H.Obj}
  {x : ∀ i, W.Bundle (A i) (B i)} {U V : ∀ i, (A i).Sub}
  {k : I → t.Speed}


theorem reward_score (h : Petit A) (b : Petit B) (l : Petit x)
    (u : Richly U) (v : Richly V) (s : Petit k) :
    Reward (fun i => (x i).score (U i) (V i) (k i)) := by
  have := W.fertile
  unfold score
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := fun (q1 : NSA.Obj.El I) => @Roof.Speed.nonneg G t (k q1)
   have q7 := fun (q3 : NSA.Obj.El I) (q4 : NSA.Obj.El I) (q5 : k q3 ≍ k q4) => @Eq.ndrec (Roof.Speed t) (k q3) (fun self' => (k q3).rate ≍ self'.rate) (@HEq.refl (Scale.R G) ((k q3).rate)) (k q4) (eq_of_heq q5)
   have q8 := RichMeta.Knot.plug (OnKernel.all q7) (Petit.knotted s)
   have q17 := fun (q9 : Probe) => have q15 := (fun (q10 : Probe) (q11 : NSA.Obj.El (Arr q10.obj q9.obj)) (q12 : NSA.Obj.El q10.obj → NSA.Obj.El I) (q13 : Plot q12) => Plot.app (@Roof.Speed.legal_rate G t q10) (Plot.app
     (Petit.legal s q10) q13) :); (@plot_fun q9 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                     Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => (k i_1).rate) q15 :)
   have q18 := TwoWay.penalty (@Sub.twoway_leak _ _ _ this _ _ _ _ h u v)
   have q19 := TwoWay.penalty (@Sub.twoway_leak _ _ _ this _ _ _ _ h v u)
   have q20 := @RichRules.mul_penalty_left _ _ (fun i => Sub.delta (U i) (V i)) _ q2 (Petit.global (Petit.of_knotted q8 q17)) (Penalty.add q18 q19)
   exact Reward.sub_penalty (reward_mark h b l v) q20)

end

variable [C.Compact]

theorem exists_best_family {I : NSA.Obj} [Testable I]
    {X : I → C.Obj} {X' : I → HPrime → H.Obj} (a : ∀ i, W.Bundle (X i) (X' i))
    (U : ∀ i, (X i).Sub) (k : I → t.Speed)
    (hx : Legal X) (hx' : Legal X')
    (ha : Legal a) (hu : Legal U) (hk : Legal k) :
    ∃ V : ∀ i, (X i).Sub, Legal V ∧ ∀ i, (a i).Best (U i) (V i) (k i) :=
  (stocked_sub (h := by exact fun I => hx I) X).max (fun i V => (a i).score (U i) V (k i)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                rename_i qi1 qi2
                                                                                                let q19 : (Space.{4}) := internalSpace Dyn
                                                                                                have q55 := @FullStock.toWealth _ _ _ (@Compact.toFullStock _ _ _ qi1)
                                                                                                exact fun (q1 : Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El I) (q3 : IsInternal q2) (q4 : (j : NSA.Obj.El q1) → Obj.Sub (X (q2 j)))
                                                                                                  (q5 : Richly q4) => have q10 := (fun (q6 : NSA.Obj.El q1) (q7 : NSA.Obj.El q1) (q8 : q2 q6 ≍ q2 q7) => @Eq.ndrec (NSA.Obj.El I) (q2 q6)
                                                                                                  (fun a' => X (q2 q6) ≍ X a') (@HEq.refl (HX.Obj C) (X (q2 q6))) (q2 q7) (eq_of_heq q8) :); have q12 := (@Boxed.petit _ _ (fun
                                                                                                  (q11 : NSA.Obj.El q1) => qi2) _ (IsInternal.boxed q3) (@Knotted.const q1 Obj I) :); have q13 := (RichMeta.Knot.plug (OnKernel.all q10)
                                                                                                  (Petit.knotted q12) :); have q23 := (fun (q14 : Probe) => have q21 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q14.obj))
                                                                                                  (q17 : NSA.Obj.El q15.obj → NSA.Obj.El q1) (q18 : Plot q17) => Plot.app (hx q15) (Plot.app (IsInternal.legal q3 q15) q18) :); (@plot_fun q14
                                                                                                  (fun i => NSA.Obj.El q1) (fun i x => HX.Obj C) q19 (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κC C)
                                                                                                  (@zoneSpace G κC C))) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => X
                                                                                                  (q2 i_1)) q21 :) :); have q28 := (fun (q24 : NSA.Obj.El q1) (q25 : NSA.Obj.El q1) (q26 : q2 q24 ≍ q2 q25) => @Eq.ndrec (NSA.Obj.El I) (q2 q24)
                                                                                                  (fun a' => X' (q2 q24) ≍ X' a') (@HEq.refl (HPrime → HX.Obj H) (X' (q2 q24))) (q2 q25) (eq_of_heq q26) :); have q29 := (RichMeta.Knot.plug
                                                                                                  (OnKernel.all q28) (Petit.knotted q12) :); have q38 := (fun (q30 : Probe) => have q36 := (fun (q31 : Probe) (q32 : NSA.Obj.El
                                                                                                  (Arr q31.obj q30.obj)) (q33 : NSA.Obj.El q31.obj → NSA.Obj.El q1) (q34 : Plot q33) => Plot.app (hx' q31) (Plot.app
                                                                                                  (IsInternal.legal q3 q31) q34) :); (@plot_fun q30 (fun i => NSA.Obj.El q1) (fun i x => HPrime → HX.Obj H) q19
                                                                                                  (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κH H)
                                                                                                  (@zoneSpace G κH H)))) (fun i => instLawElInternalSpaceDyn q1) (fun i x => instLawForallHom) (fun i i_1 => X' (q2 i_1)) q36 :) :);
                                                                                                  have q44 := (fun (q39 : NSA.Obj.El q1) (q40 : NSA.Obj.El q1) (q41 : q2 q39 ≍ q2 q40) => have q42 := (@HEq.refl (W.Bundle (X (q2 q39)) (X'
                                                                                                  (q2 q39))) (a (q2 q39)) :); (@Eq.ndrec (NSA.Obj.El I) (q2 q39) (fun i' => a (q2 q39) ≍ a i') q42 (q2 q40) (eq_of_heq q41) :) :);
                                                                                                  have q45 := (RichMeta.Knot.plug (OnKernel.all q44) (Petit.knotted q12) :); have q54 := (fun (q46 : Probe) => have q52 := (fun (q47 : Probe)
                                                                                                  (q48 : NSA.Obj.El (Arr q47.obj q46.obj)) (q49 : NSA.Obj.El q47.obj → NSA.Obj.El q1) (q50 : Plot q49) => Plot.app (ha q47) (Plot.app
                                                                                                  (IsInternal.legal q3 q47) q50) :); (@plot_fun q46 (fun i => NSA.Obj.El q1) (fun i x => W.Bundle (X (q2 x)) (X' (q2 x))) q19 W.space (fun i =>
                                                                                                  instLawElInternalSpaceDyn q1) (fun i x => W.law (X (q2 x)) (X' (q2 x))) (fun i i_1 => a (q2 i_1)) q52 :) :); have q60 := (fun
                                                                                                  (q56 : NSA.Obj.El q1) (q57 : NSA.Obj.El q1) (q58 : q2 q56 ≍ q2 q57) => @Eq.ndrec (NSA.Obj.El I) (q2 q56) (fun i' => U (q2 q56) ≍ U i')
                                                                                                  (@HEq.refl (Obj.Sub (X (q2 q56))) (U (q2 q56))) (q2 q57) (eq_of_heq q58) :); have q61 := (RichMeta.Knot.plug (OnKernel.all q60)
                                                                                                  (Petit.knotted q12) :); have q70 := (fun (q62 : Probe) => have q68 := (fun (q63 : Probe) (q64 : NSA.Obj.El (Arr q63.obj q62.obj))
                                                                                                  (q65 : NSA.Obj.El q63.obj → NSA.Obj.El q1) (q66 : Plot q65) => Plot.app (hu q63) (Plot.app (IsInternal.legal q3 q63) q66) :); (@plot_fun q62
                                                                                                  (fun i => NSA.Obj.El q1) (fun i x => Obj.Sub (X (q2 x))) q19 C.zoneSpace (fun i => instLawElInternalSpaceDyn q1) (fun i x =>
                                                                                                  Sub.instLawZoneSpace) (fun i i_1 => U (q2 i_1)) q68 :) :); have q71 := (@Sub.rich_petit _ _ _ q55 _ _ _ (Petit.of_knotted q13 q23)
                                                                                                  (Petit.of_knotted q61 q70) :); have q76 := (fun (q72 : NSA.Obj.El q1) (q73 : NSA.Obj.El q1) (q74 : q2 q72 ≍ q2 q73) => @Eq.ndrec
                                                                                                  (NSA.Obj.El I) (q2 q72) (fun a' => k (q2 q72) ≍ k a') (@HEq.refl (Roof.Speed t) (k (q2 q72))) (q2 q73) (eq_of_heq q74) :);
                                                                                                  have q77 := (RichMeta.Knot.plug (OnKernel.all q76) (Petit.knotted q12) :); have q86 := (fun (q78 : Probe) => have q84 := (fun (q79 : Probe)
                                                                                                  (q80 : NSA.Obj.El (Arr q79.obj q78.obj)) (q81 : NSA.Obj.El q79.obj → NSA.Obj.El q1) (q82 : Plot q81) => Plot.app (hk q79) (Plot.app
                                                                                                  (IsInternal.legal q3 q79) q82) :); (@plot_fun q78 (fun i => NSA.Obj.El q1) (fun i x => Roof.Speed t) q19 (Space.witness (internalSpace Dyn))
                                                                                                  (fun i => instLawElInternalSpaceDyn q1) (fun i x => Roof.Speed.instLawWitnessInternalSpaceDyn) (fun i i_1 => k (q2 i_1)) q84 :) :);
                                                                                                  (reward_score (Petit.of_knotted q13 q23) (Petit.of_knotted q29 q38) (Petit.of_knotted q45 q54) q71 q5 (Petit.of_knotted q77 q86) :)))

theorem best (U : X.Sub) (k : t.Speed) : ∃ V, a.Best U V k := by
  have := a.legal_hot
  obtain ⟨V,_,h⟩ := exists_best_family (hx := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hx' := by exact fun I => plot_fun fun J r x a => this J) (ha := by exact fun I => plot_fun fun J r x a_1 => legal_auto a J)
    (hu := by exact fun I => plot_fun fun J r x a => legal_auto U J) (hk := by exact fun I => plot_fun fun J r x a => legal_auto k J) (fun _ : fixed Unit => a) (fun _ => U) (fun _ => k)
  exact ⟨_,h (std ())⟩

theorem legal_clip : Legal (@clip G _ C _ H t W) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → HPrime → HX.Obj H), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → W.Bundle (x i) (x_1 i)), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → Obj.Sub
    (x i)), Plot x_3 → ∀ (x_4 : NSA.Obj.El ↑I → Roof.Speed t), Plot x_4 → Plot fun i => clip (x_2 i) (x_3 i) (x_4 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun
    fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) (fun j => x_1 (ieval r_1 (ieval r_2
    (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) (fun j => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex a_2 r_2) r_3) (fun j => x_3 (ieval r_3 j)) (Plot.reindex a_3 r_3) x_4 a_4
  refine fun I X hx X' hx' a ha U hu k hk => (?_ : Plot fun i => clip (a i) (U i) (k i))
  obtain ⟨V,hv,h⟩ := exists_best_family (hx := by exact fun I_1 => Plot.asLegal hx I_1) (hx' := by exact fun I_1 => Plot.asLegal hx' I_1) (ha := by exact fun I_1 => Plot.asLegal ha I_1) (hu := by exact fun I_1 => Plot.asLegal hu I_1)
    (hk := by exact fun I_1 => Plot.asLegal hk I_1) a U k
  rw [show (fun i => (a i).clip (U i) (k i)) =
    (fun i => (a i).score (U i) (V i) (k i)) from funext (fun i => (h i).clip)]
  exact Plot.app
          (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_score I) hx) hx') ha) hu)
            (Plot.app (hv I) (plot_id I)))
          hk

theorem legal_d : Legal (@d G _ C _ H t W) := by unfold d; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => Plot.app
                                                   (Plot.app (Scale.legal_sub J_4) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_clip J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                                   (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app
                                                   (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
                                                   (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a_4)) (Plot.app
  (Plot.app (Plot.app (Plot.app (Plot.app (legal_clip J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Sub.legal_bot J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) a_4)
theorem legal_vol : Legal (@vol G _ C _ H t W) := by unfold vol; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app
                                                       (Plot.app (legal_d J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                                                       (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app
                                                       (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Sub.legal_top J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3)
                                                       (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) a_3
theorem legal_pole : Legal (@pole G _ C _ H t W) := by unfold pole; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                         plot_fun fun J_5 r_4 x_5 a_5 => plot_fun fun J_6 r_5 x_6 a_6 => plot_fun fun J_7 r_6 x_7 a_7 => Plot.app (Plot.app (Scale.legal_sub J_7) (Plot.app (Plot.app (Plot.app (Plot.app
                                                         (legal_vol J_7) (Plot.app (Plot.asLegal a J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app
                                                         (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app
                                                         (Plot.asLegal a_2 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7)
                                                         (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.asLegal a_4 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
                                                         (legal_ieval_const r_6 J_7) (plot_id J_7)))))) a_7)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_d J_7) (Plot.app (Plot.app (Obj.legal_prod J_7) (Plot.app
  (Plot.asLegal a J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app
  (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal a_1 J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7)
  (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (plot_fun fun J r x a => Plot.app (Plot.app (Obj.legal_prod J) (Plot.app (Plot.app
  (Plot.asLegal a_2 J) (Plot.app (legal_ieval_const r_2 J) (Plot.app (legal_ieval_const r_3 J) (Plot.app (legal_ieval_const r_4 J) (Plot.app (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app (legal_ieval_const r J)
  (plot_id J)))))))) a)) (Plot.app (Plot.app (Plot.asLegal a_3 J) (Plot.app (legal_ieval_const r_3 J) (Plot.app (legal_ieval_const r_4 J) (Plot.app (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app
  (legal_ieval_const r J) (plot_id J))))))) a))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_prod J_7) (Plot.app (Plot.asLegal a J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app
  (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal a_1 J_7)
  (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7)
  (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
    (plot_id J_7))))))))) (Plot.app (Plot.asLegal a_2 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.asLegal a_3 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.asLegal a_4 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.asLegal a_5 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.app (Plot.app (Hom.legal_graph J_7) (Plot.app (Plot.asLegal a J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal a_1 J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal a_6 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))) a_7)

theorem le_clip (U V : X.Sub) (k : t.Speed) :
    a.mark V - k.rate * U.delta V ≤ a.clip U k := by
  obtain ⟨U',h⟩ := a.best U k
  rw [h.clip]
  exact h V

section
variable {I : NSA.Obj.{3}} {A : I → C.Obj} {B : I → HPrime → H.Obj}
  {x : ∀ i, W.Bundle (A i) (B i)} {U : ∀ i, (A i).Sub} {k : I → t.Speed}

theorem minted_sub_petit (h : Petit A) :
    Minted (fun i => (A i).Sub) := by
  (suffices q0 : ∀ (P : Probe) (r : NSA.Obj.El (Arr P.obj I)) (f : NSA.Obj.El (Arr I P.obj)), Minted fun i => Obj.Sub (A (ieval r (ieval f i))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => trivial
      have q4 := OnKernel.and (@Petit.knotted I _ _ _ A h) (OnKernel.all q3)
      have q18 := fun (q5 : Probe) (q6 : ∃ (u : NSA.Obj.El (Arr q5.obj I)) (r : NSA.Obj.El (Arr I q5.obj)), ∀ (i : NSA.Obj.El I), A (ieval u (ieval r i)) ≍ A i ∧ True) => have q16 := (fun (q7 : NSA.Obj.El (Arr q5.obj I))
        (q8 : ∃ r, ∀ (i : NSA.Obj.El I), A (ieval q7 (ieval r i)) ≍ A i ∧ True) => have q14 := (fun (q9 : NSA.Obj.El (Arr I q5.obj)) (q10 : ∀ (i : NSA.Obj.El I), A (ieval q7 (ieval q9 i)) ≍ A i ∧ True) => have q12 := (hoistAux (fun
        (q11 : NSA.Obj.El I) => And.left (q10 q11)) :); have q13 := (@Eq.ndrec (NSA.Obj.El I → HX.Obj C) (fun i => A (ieval q7 (ieval q9 i))) (fun A' => (Minted fun i => Obj.Sub (A (ieval q7 (ieval q9 i)))) ≍ Minted fun i => Obj.Sub (A' i))
        (@HEq.refl Prop _) A (eq_of_heq q12) :); (Eq.mp (eq_of_heq q13) (q0 q5 q7 q9) :) :); (@Exists.casesOn _ _ (fun x => Minted fun i => Obj.Sub (A i)) q8 q14 :) :); (@Exists.casesOn _ _ (fun x => Minted fun i => Obj.Sub (A i)) q6 q16 :)
      exact @Exists.casesOn _ _ (fun x => Minted fun i => Obj.Sub (A i)) (OnKernel.factor q4) q18); intro P r f)
  exact (minted_sub (fun p => A (r p)) (by (set_option backward.isDefEq.respectTransparency false in
                                            exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) => Plot.app (Petit.legal h q2) (Plot.app
                                              (@legal_ieval_const P.obj I r q2) q5) :); (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                                           (Space.prod.{2, 2} (@zoneSpace G κC C) (@zoneSpace G κC C))) (fun i => instLawElInternalSpaceDyn P.obj) (fun i x =>
                                                                                           instLawProdInternalSpaceDynZoneSpace) (fun i p => A (ieval r p)) q7 :)))).pull
                                                      (hf := by (set_option backward.isDefEq.respectTransparency false in
                                                       have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
                                                         (GermKit.U.standard (Type 3)) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q41 := (fun (q4 : ShelfModel.Sample → Type 3) (q5 : Rep q1 P.obj q4) =>
                                                         have q7 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                         ρ.1.2 → ρ.2) _ _ q7 :); have q40 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → q4 (q9.run i)) (q11 : Rep q9.stage f q10) =>
                                                         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ I _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                                         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :);
                                                         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q34 := (fun (q15 : NSA.Obj.El (Arr I P.obj)) (q16 : Reidx q9.stage)
                                                         (q17 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run i)) → q4 (q9.run (q16.run i))) (q18 : Rep q16.stage q15 q17) => have q32 := (fun (q19 : NSA.Obj.El I) (q20 : Reidx q16.stage)
                                                         (q21 : (i : ShelfModel.Sample) → q2 (q9.run (q16.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
                                                         (Type 3)) _ I _ (fun i => q2 (q9.run (q16.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q20) :);
                                                         have q24 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ P.obj _ (fun i => q4 (q9.run (q16.run (q20.run i)))) q23 (Rep.reidx (Rep.reidx
                                                         (Rep.reidx q5 q9) q16) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ f _ (fun i => q10 (q16.run (q20.run i))) q24 (Rep.reidx
                                                         (Rep.reidx q11 q16) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q25 q22 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
                                                         (@ieval._proof_1 I P.obj f q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I P.obj) _ q15 _ (fun i => q17 (q20.run i)) q24
                                                         (@Rep.reidx _ _ _ q15 q17 q18 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q19 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _
                                                         (@ieval._proof_1 I P.obj q15 q19) _ q29 :); (Transfer.tr_eq _ _ (ieval f q19) (ieval q15 q19) _ _ q27 q30 :) :); (Transfer.tr_all _ _ (fun i => ieval f i = ieval q15 i) (fun i i_1 =>
                                                         q10 (q16.run i) i_1 = q17 i i_1) (Rep.reidx (Rep.reidx q3 q9) q16) q32 :) :); have q35 := (@Transfer.tr_ex q9.stage (Arr I P.obj) (fun i => q2 (q9.run i) → q4 (q9.run i)) (fun g =>
                                                         ∀ (i : NSA.Obj.El I), ieval f i = ieval g i) (fun i g => ∀ (i_1 : q2 (q9.run i)), q10 i i_1 = g i_1) q14 q34 :); have q38 := (fun (q36 : ShelfModel.Sample) => @AutoInt.solve (q2
                                                         (q9.run q36)) (q4 (q9.run q36)) (q10 q36) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q35 q38) :) :); (Transfer.discharge _ _ (Arr I P.obj) _ _ q8 q40 :) :);
                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q43 :)
                                                       exact AutoInt.of_spec (Transfer.doneClose _ _ q45))) f

theorem reward_clip (h : Petit A) (b : Petit B) (l : Petit x)
    (u : Richly U) (s : Petit k) :
    Reward (fun i => (x i).clip (U i) (k i)) := by
  refine (minted_sub_petit h).stocked.reward
    (fun i V => (x i).score (U i) V (k i)) (fun i V => (x i).le_clip ..) ?_ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                 exact fun (q1 : Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El I) (q3 : IsInternal q2) (q4 : (j : NSA.Obj.El q1) → Obj.Sub (A (q2 j))) (q5 : Richly q4) => reward_score
                                                                                   (@Petit.pull I _ _ _ A h q1 q2 q3) (@Petit.pull I _ _ _ B b q1 q2 q3) (Petit.pull l _ q3) (Richly.pull u _ q3) q5 (Petit.pull s _ q3)))
  intro i
  obtain ⟨V,v⟩ := (x i).best (U i) (k i)
  exact ⟨_,v.clip.symm⟩

theorem reward_d (h : Petit A) (b : Petit B) (l : Petit x)
    (u : Richly U) (s : Petit k) :
    Reward (fun i => (x i).d (U i) (k i)) := by unfold d; (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1
                                                           have q1 := @reward_clip _ _ _ _ _ _ _ qi1 _ _ _ _ _ _ h b l u s
                                                           have q30 := fun (q2 : NSA.Obj.El I) (q3 : NSA.Obj.El I) (q4 : A q2 ≍ A q3) (q5 : B q2 ≍ B q3) (q6 : x q2 ≍ x q3) (q7 : HEq (α := Obj.Sub (A q2)) ⊥ (β := Obj.Sub (A q3)) ⊥)
                                                             (q8 : k q2 ≍ k q3) => have q28 := (fun (q9 : HPrime → HX.Obj H) (q10 : HPrime → HX.Obj H) (q11 : q9 = q10) => have q26 := (fun (q12 : W.Bundle (A q2) q9) (q13 : W.Bundle
                                                             (A q2) q9) (q14 : q12 ≍ q13) => have q24 := (fun (q15 : Obj.Sub (A q2)) (q16 : Obj.Sub (A q2)) (q17 : q15 ≍ q16) => have q22 := (fun (q18 : Roof.Speed t) (q19 : Roof.Speed t)
                                                             (q20 : q18 = q19) => @Eq.ndrec (Roof.Speed t) q18 (fun k' => clip q12 q15 q18 ≍ clip q12 q15 k') (@HEq.refl (Scale.R G) (clip q12 q15 q18)) q19 q20 :); (@Eq.ndrec _ _ (fun U' =>
                                                             ∀ (k k' : Roof.Speed t), k = k' → clip q12 q15 k ≍ clip q12 U' k') q22 _ (eq_of_heq q17) :) :); (@Eq.ndrec _ _ (fun a' => ∀ (U U' : Obj.Sub
                                                             (A q2)), U ≍ U' → ∀ (k k' : Roof.Speed t), k = k' → clip q12 U k ≍ clip a' U' k') q24 _ (eq_of_heq q14) :) :); (@Eq.ndrec _ _ (fun X'' => ∀ (a : W.Bundle (A q2) q9) (a' : W.Bundle
                                                             (A q2) X''), a ≍ a' → ∀ (U U' : Obj.Sub (A q2)), U ≍ U' → ∀ (k k' : Roof.Speed t), k = k' → clip a U k ≍ clip a' U' k') q26 _ q11 :) :);
                                                             (@Eq.ndrec (HX.Obj C) (A q2) (fun X' => ∀ (X'_1 X'' : HPrime → HX.Obj H), X'_1 = X'' → ∀ (a : W.Bundle (A q2) X'_1) (a' : W.Bundle X' X''), a ≍ a' → ∀ (U : Obj.Sub (A q2))
                                                                (U' : Obj.Sub X'), U ≍ U' → ∀ (k k' : Roof.Speed t), k = k' → clip a U k ≍ clip a' U' k') q28 (A q3) (eq_of_heq q4) (B q2) (B q3) (eq_of_heq q5) (x q2) (x q3) q6 ⊥ ⊥ q7 (k q2)
                                                                (k q3) (eq_of_heq q8) :)
                                                           have q31 := RichMeta.Knot.plug (OnKernel.all q30) (@Petit.knotted I _ _ _ A h)
                                                           have q32 := RichMeta.Knot.plug q31 (@Petit.knotted I _ _ _ B b)
                                                           have q44 := fun (q33 : NSA.Obj.El I) (q34 : NSA.Obj.El I) (q35 : Obj.Sub (A q33) ≍ Obj.Sub (A q34)) (q36 : HEq (α := Bot (Obj.Sub (A q33))) Sub.instBot (β := Bot (Obj.Sub
                                                             (A q34))) Sub.instBot) => have q42 := (fun (q37 : Bot (Obj.Sub (A q33))) (q38 : Bot (Obj.Sub (A q33))) (q39 : q37 ≍ q38) => have q40 := (@HEq.refl (Obj.Sub (A q33)) (@Bot.bot
                                                             (Obj.Sub (A q33)) q37) :); (@Eq.ndrec (Bot (Obj.Sub (A q33))) q37 (fun (self' : Bot (Obj.Sub (A q33))) => @HEq (Obj.Sub (A q33)) (@Bot.bot (Obj.Sub (A q33)) q37) (Obj.Sub
                                                             (A q33)) ⊥) q40 q38 (eq_of_heq q39) :) :); (@Eq.ndrec (Type 1) (Obj.Sub (A q33)) (fun (α' : Type 1) => ∀ (self : Bot (Obj.Sub (A q33))) (self' : Bot α'), self ≍ self' → HEq
                                                                                                           (α := Obj.Sub (A q33)) ⊥ (β := α') ⊥) q42 (Obj.Sub (A q34)) (eq_of_heq q35) Sub.instBot Sub.instBot q36 :)
                                                           have q49 := fun (q45 : NSA.Obj.El I) (q46 : NSA.Obj.El I) (q47 : A q45 ≍ A q46) => @Eq.ndrec (HX.Obj C) (A q45) (fun X' => Obj.Sub (A q45) ≍ Obj.Sub X') (@HEq.refl (Type 1) (Obj.Sub
                                                             (A q45))) (A q46) (eq_of_heq q47)
                                                           have q50 := RichMeta.Knot.plug (OnKernel.all q49) (@Petit.knotted I _ _ _ A h)
                                                           have q55 := fun (q51 : NSA.Obj.El I) (q52 : NSA.Obj.El I) (q53 : A q51 ≍ A q52) => @Eq.ndrec (HX.Obj C) (A q51) (fun (X' : HX.Obj C) => HEq (α := Bot (Obj.Sub (A q51))) Sub.instBot
                                                             (β := Bot (Obj.Sub X')) Sub.instBot) (@HEq.refl (Bot (Obj.Sub (A q51))) Sub.instBot) (A q52) (eq_of_heq q53)
                                                           have q56 := RichMeta.Knot.plug (OnKernel.all q55) (@Petit.knotted I _ _ _ A h)
                                                           have q57 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q44) q50) q56
                                                           have q58 := RichMeta.Knot.plug (RichMeta.Knot.plug q32 (Petit.knotted l)) q57
                                                           have q70 := fun (q59 : Probe) => have q68 := (fun (q60 : Probe) (q61 : NSA.Obj.El (Arr q60.obj q59.obj)) (q62 : NSA.Obj.El q60.obj → NSA.Obj.El I) (q63 : Plot q62) =>
                                                             have q64 := (Plot.app (@legal_clip _ _ _ κH H t W qi1 q60) (Plot.app (Petit.legal h q60) q63) :); have q65 := (Plot.app (Plot.app q64 (Plot.app (Petit.legal b q60) q63)) (Plot.app
                                                             (Petit.legal l q60) q63) :); have q66 := (Plot.app (@Sub.legal_bot G κC C q60) (Plot.app (Petit.legal h q60) q63) :); (Plot.app (Plot.app q65 q66) (Plot.app
                                                             (Petit.legal s q60) q63) :) :); (@plot_fun q59 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i =>
                                                                                                instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => clip (x i_1) ⊥ (k i_1)) q68 :)
                                                           have q71 := Petit.of_knotted (RichMeta.Knot.plug q58 (Petit.knotted s)) q70
                                                           have q72 := TwoWay.penalty (Global.twoWay (Petit.global q71))
                                                           exact Reward.sub_penalty q1 q72)

end

theorem mark_le_clip (U : X.Sub) (k : t.Speed) : a.mark U ≤ a.clip U k := by
  simpa using a.le_clip U U k

theorem clip_lip (U V : X.Sub) (k : t.Speed) :
    |a.clip U k - a.clip V k| ≤ k.rate * U.delta V := by
  have aux (U V : X.Sub) : a.clip U k - a.clip V k ≤ k.rate * U.delta V := by
    obtain ⟨U',h⟩ := a.best U k
    have e := V.delta_triangle U U'
    rw [V.delta_comm U] at e
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _
     let q2 := k.rate
     have q3 := @Scale.instIsStrictOrderedRingR G
     let q4 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q3 }
     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q4) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q6 := @Cash.Proof.azr (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
     have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 q2) q5 q6
     have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (@Roof.Speed.nonneg G t k)
     have q9 := @Cash.Proof.normAtom (Scale.R G) q4 (Sub.delta U V)
     have q10 := @Cash.Proof.normAtom (Scale.R G) q4 (Sub.delta U U')
     have q11 := Cash.Proof.normAdd _ _ _ _ _ q9 q10 (@Cash.Proof.aj _ _ _ _)
     have q12 := @Cash.Proof.normAtom (Scale.R G) q4 (Sub.delta V U')
     let q13 := Cash.Proof.pre (Sub.delta V U') 1 Cash.Proof.eps
     have q14 := @Cash.Proof.cLeaf (Scale.R G) q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q15 := Cash.Proof.pre (Sub.delta U V) 1 Cash.Proof.eps
     have q16 := @Cash.Proof.ajs (Scale.R G) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
     let q17 := Cash.Proof.pre (Sub.delta U U') 1 Cash.Proof.eps
     have q18 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
     have q19 := Cash.Proof.normSub _ _ _ _ _ q11 (Cash.Proof.normNeg _ _ _ q12 q14) (Cash.Proof.left0 _ _ _ _ _ q16 q18)
     have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 e
     have q21 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q13)
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q21 rfl
     have q23 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q15)
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
     let q25 := Cash.Proof.pre q2 1 q13
     let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
     let q27 := Cash.Proof.pre q2 1 q15
     let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
     have q29 := Cash.Proof.mulR _ _ _ _ _ _ q22 q24 (@Cash.Proof.aj (Scale.R G) q4 q26 q28)
     have q30 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q4 q17)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
     let q32 := Cash.Proof.pre q2 1 q17
     have q33 := @Cash.Proof.ajs (Scale.R G) q4 (Cash.Proof.node q26 q28) (Cash.Proof.leaf ⟨1, 0, 0⟩ q32)
     have q34 := Cash.Proof.hmul _ _ _ _ _ q8 q20 (Cash.Proof.mulR _ _ _ _ _ _ q29 q31 q33)
     have q35 := @Cash.Proof.cLeaf (Scale.R G) q4 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 q2) q10 q31
     let q37 := Cash.Proof.pre (mark a U') 1 Cash.Proof.eps
     let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
     let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
     have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (mark a U')) (Cash.Proof.normNeg _ _ _ q36 q35) (@Cash.Proof.ajs (Scale.R G) q4 q38 q39)
     let q41 := Cash.Proof.pre (clip a U k) 1 Cash.Proof.eps
     have q42 := @Cash.Proof.cLeaf (Scale.R G) q4 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (clip a U k)) q42
     have q44 := @Cash.Proof.ajs (Scale.R G) q4 q39 (Cash.Proof.leaf ⟨0, 1, 0⟩ q41)
     have q45 := @Cash.Proof.aj (Scale.R G) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q41) q39) q38
     have q46 := Cash.Proof.normSub _ _ _ _ _ q40 q43 (Cash.Proof.left0 _ _ _ _ _ q44 q45)
     have q47 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q46 (Best.clip h)
     let q48 := Cash.Proof.pre (clip a V k) 1 Cash.Proof.eps
     have q49 := @Cash.Proof.cLeaf (Scale.R G) q4 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (clip a V k)) q49
     let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
     let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
     have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (clip a U k)) q50 (@Cash.Proof.aj (Scale.R G) q4 q51 q52)
     have q54 := @Cash.Proof.cLeaf (Scale.R G) q4 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 q2) q9 q24
     let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
     have q57 := @Cash.Proof.aj (Scale.R G) q4 q51 (Cash.Proof.node q56 q52)
     have q58 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q52 q56) q57
     have q59 := Cash.Proof.normSub _ _ _ _ _ q53 (Cash.Proof.normNeg _ _ _ q55 q54) q58
     have q61 := @Cash.Proof.cLeaf (Scale.R G) q4 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
     let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
     have q64 := @Cash.Proof.normMul (Scale.R G) _ q2 (Sub.delta V U') (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) q63 (@Cash.Proof.normAtom (Scale.R G) q4 q2) q12 q62
     have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (mark a U')) (Cash.Proof.normNeg _ _ _ q64 q61) (@Cash.Proof.ajs (Scale.R G) q4 q38 q26)
     have q66 := @Cash.Proof.cLeaf (Scale.R G) q4 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q67 := @Cash.Proof.cLeaf (Scale.R G) q4 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q68 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
     have q69 := @Cash.Proof.both (Scale.R G) _ q26 q38 q63 q68 Cash.Proof.z Cash.Proof.z Cash.Proof.z q66 q67 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)
     have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q4 (clip a V k)) (Cash.Proof.normNeg _ _ _ q65 q69) (@Cash.Proof.right1 _ _ q63 q68 _ _ _ (@Cash.Proof.aj _ _ _ q68) (@Cash.Proof.aj _ _ q63 _))
     have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q70 (@le_clip _ _ _ κH H t W X X' a qi1 V U' k)
     have q72 := @Cash.Proof.cLeaf (Scale.R G) q4 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q73 := @Cash.Proof.right0 (Scale.R G) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) q68 q52 Cash.Proof.z q68 q72 (@Cash.Proof.azl (Scale.R G) q4 q68)
     let q74 := Cash.Proof.node q63 q56
     have q75 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q4 q56 q63) q73 (@Cash.Proof.aj (Scale.R G) q4 q74 q68)
     have q76 := @Cash.Proof.aj (Scale.R G) q4 q51 (Cash.Proof.node q74 q68)
     have q80 := fun (q1 : ¬clip a U k - clip a V k ≤ q2 * Sub.delta U V) => have q60 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q59 (Cash.Proof.negLE _ _ _ q1) :); have q77 := (Cash.Proof.hadd _ _ _ _ _ q60 q71
       (Cash.Proof.left1 _ _ _ _ _ q75 q76) :); have q78 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q47 q77 (@Cash.Proof.both _ _ _ q38 q51 _ q39 q74 _ (@Cash.Proof.left0 _ _ _ q39 q51 _ q39 (@Cash.Proof.cLeaf _ _ q41 _ _ rfl)
       (@Cash.Proof.azl _ _ q39)) (@Cash.Proof.right1 _ _ q74 q68 q38 _ q74 q67 (@Cash.Proof.azr _ _ q74)) (@Cash.Proof.aj _ _ q39 q74)) :); have q79 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q34 q78
       (@Cash.Proof.both _ _ _ _ q39 q74 _ _ _ q35 (@Cash.Proof.both _ _ q26 q28 q63 q56 _ _ _ q66 q54 (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) (@Cash.Proof.azl (Scale.R G) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q79 :)
     exact Classical.byContradiction q80)
  have := aux V U
  rw [V.delta_comm] at this
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := clip a U k - clip a V k
   let q3 := |q2|
   have q5 := @Scale.instIsStrictOrderedRingR G
   let q6 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q5 }
   let q7 := Cash.Proof.pre (clip a V k) 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf (Scale.R G) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 (clip a V k)) q8
   let q10 := Cash.Proof.pre (clip a U k) 1 Cash.Proof.eps
   have q11 := @Cash.Proof.aj (Scale.R G) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 (clip a U k)) q9 q11
   let q13 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q14 := @Cash.Proof.cLeaf (Scale.R G) q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 q3) q14
   let q16 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   have q18 := Cash.Proof.normSub _ _ _ _ _ q12 q15 (@Cash.Proof.ajs (Scale.R G) q6 q16 q17)
   have q20 := fun (q4 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q18 q4
   have q22 := @Cash.Proof.cLeaf (Scale.R G) q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := @Cash.Proof.cLeaf (Scale.R G) q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)
   have q25 := @Cash.Proof.ajs (Scale.R G) q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)) q17
   have q26 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q12 q24) q15 q25
   have q28 := fun (q21 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q26 q21
   have q29 := And.right (@Cash.Rules.abs_rule (Scale.R G) q6 q2)
   have q31 := @Cash.Proof.normAtom (Scale.R G) q6 (Sub.delta U V)
   let q32 := Cash.Proof.pre (Sub.delta U V) 1 Cash.Proof.eps
   have q33 := Cash.Proof.preL k.rate _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q6 q32)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 k.rate) q31 q34
   have q36 := @Cash.Proof.cLeaf (Scale.R G) q6 (Cash.Proof.pre k.rate 1 q32) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 q3) (Cash.Proof.normNeg _ _ _ q35 q36) (@Cash.Proof.aj _ _ _ _)
   have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ q2 _ _ _ q35 (Cash.Proof.normNeg _ _ _ q12 q24) (@Cash.Proof.aj _ _ _ _)) (aux U V)
   have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 (clip a V k)) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q6 (clip a U k)) q22) (@Cash.Proof.ajs _ _ _ _)
   have q45 := @Cash.Proof.cLeaf (Scale.R G) q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q46 := Cash.Proof.both _ _ _ _ _ _ _ q45 q8 (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)
   have q47 := @Cash.Proof.aj (Scale.R G) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.rate 1 q32)) q16
   have q48 := Cash.Proof.normSub _ _ _ _ _ q35 (Cash.Proof.normNeg _ _ _ q44 q46) q47
   have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 this
   have q52 := fun (q1 : ¬q3 ≤ k.rate * Sub.delta U V) => have q38 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q37 (Cash.Proof.negLE _ _ _ q1) :); have q40 := (Cash.Proof.hadd _ _ _ _ _ q38 q39 (@Cash.Proof.left1 _ _ _ _ _ _ _
     (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q42 := (fun (q30 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q17 q16)) =>
     have q41 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q30 q40 (@Cash.Proof.both _ _ q17 q16 _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q13 _ _ rfl) q24 (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q41 :) :);
     have q43 := (Or.resolve_left (Or.imp q20 q28 (And.right (And.right q29))) q42 :); have q50 := (Cash.Proof.hadd _ _ _ _ _ q49 q38 (@Cash.Proof.right1 _ _ _ _ _ q16 _ (@Cash.Proof.left0 _ _ _ q16 _ _ q16 q36 (@Cash.Proof.azl _ _ q16))
     (@Cash.Proof.aj _ _ _ q16)) :); have q51 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q50 (@Cash.Proof.both _ _ q17 _ _ q16 _ _ _ (@Cash.Proof.cLeaf _ _ q13 _ _ rfl) q46 (@Cash.Proof.azl (Scale.R G) q6 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q51 :)
   exact Classical.byContradiction q52)

theorem d_lip (U V : X.Sub) (k : t.Speed := t.fast) :
    |a.d U k - a.d V k| ≤ k.rate * U.delta V := by
  simpa [d] using a.clip_lip U V k

theorem abs_d_le (U : X.Sub) (k : t.Speed := t.fast) :
    |a.d U k| ≤ k.rate * U.dim := by simpa using a.d_lip U ⊥ k

variable [W.Sound]

theorem clip_bot_nonneg (k : t.Speed) : 0 ≤ a.clip ⊥ k := by simpa using a.mark_le_clip ⊥ k

set_option maxHeartbeats 4000000 in
theorem clip_upper (U : X.Sub) (k : t.Speed) : t.r.Mod (max (a.clip U k) 0) := by
  obtain ⟨V,h⟩ := a.best U k
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.R.val (clip a U k)
   let q3 := max q2 0
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
   let q11 := Tropic.Op.sub q6 q3 (Tropic.Step.zero q6)
   let q12 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => max (Scale.R.val (mark a V)) 0)) (Tropic.fork q6 3 (fun h => q2)
                                      (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Op.sub q6 q3 q2))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.zero q6) (Tropic.fork q6 7 (fun h => Scale.R.val (mark a V) - Scale.R.val
     (k.rate * Sub.delta U V)) fun h => Scale.R.val k.rate * Scale.R.val (Sub.delta U V))) (Tropic.fork q6 9 (fun h => Scale.R.val (mark a V)) (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 q2 (Scale.R.val (mark a V) - Scale.R.val
     (k.rate * Sub.delta U V))) fun h => Tropic.Op.sub q6 (max (Scale.R.val (mark a V)) 0) (Scale.R.val (mark a V))))) }
   have q13 := Tropic.spot_intro q6 q12 5 (Tropic.Op.sub q6 q3 q2) 23 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q6 q12 3 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 23 rfl rfl) (Tropic.Op.subRow q6 q3 q2)
   have q15 := Tropic.spot_intro q6 q12 6 (Tropic.Step.zero q6) 23 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 4 q11 23 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q6 q12 1 q3 23 rfl rfl) (Tropic.Op.subRow q6 q3 (Tropic.Step.zero q6))
   have q17 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 7 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q6 q12 3 q2 23 rfl rfl) (@Tropic.Op.subRow q6 q2 _)) _
     (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 11 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 2 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 9 _ 23 rfl rfl)
     (@Tropic.Op.subRow q6 _ _))) _ q18
   have q20 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
   have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
   have q31 := Tropic.spot_intro q6 q12 8 (Scale.R.val k.rate * Scale.R.val (Sub.delta U V)) 23 rfl rfl
   have q32 := Tropic.Step.prod_sign q6 (Scale.R.val k.rate) (Scale.R.val (Sub.delta U V)) (Scale.R.val k.rate * Scale.R.val (Sub.delta U V)) rfl false false (@Iff.mp _ _ (@RTrop.le G _ _) (@Roof.Speed.nonneg G t k)) (@Iff.mp _ _
     (@RTrop.le G _ _) (@Sub.delta_nonneg G κC C X U V))
   have q33 := @Iff.mp (q2 = Scale.R.val (mark a V - k.rate * Sub.delta U V)) (Tropic.Good q6 false false (Tropic.Op.sub q6 q2 (Scale.R.val (mark a V) - Scale.R.val (k.rate * Sub.delta U V)))) (@Tropic.Op.eqSub q6 q2 _) (@Iff.mp _ _
     (@RTrop.eq G _ _) (@Best.clip G κC C κH H t W X X' a k U V h))
   have q34 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q6 q12 10 _ 23 rfl rfl) (Tropic.Step.of_zero _ _ true q33)
   have q35 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Lin.ofGood _ _ _ q11 false _ _ q31 q32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q34
   have q36 := Tropic.spot_intro q6 q12 2 (max (Scale.R.val (mark a V)) 0) 23 rfl rfl
   have q37 := Tropic.Op.maxX q6 (Scale.R.val (mark a V)) (Tropic.Step.zero q6)
   have q38 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q6 q12 11 _ 23 rfl rfl) q37
   let q54 := Tropic.Step.two q6
   have q60 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 1))) 23 rfl rfl
   have q66 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q12 _ q2 _ (@Tropic.Lin.rzPlus q6 q12 _ (@Tropic.Lin.rzNeg q6 q12 _ q14) _ q16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))
     (Tropic.Lin.ofGood _ _ false q2 true _ _ q15 rfl)
   have q74 := Tropic.checked q6 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))))) 23 rfl rfl
   have q76 := fun (q1 : ¬Scale.Mod t.r q3) => have q28 := (fun (q22 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q3 q2)) => have q23 := (Tropic.Op.maxComp q6 q2 (Tropic.Step.zero q6) q22 :);
     have q24 := (Tropic.Lin.ofGood _ _ false q3 false _ _ (Tropic.spot_intro q6 q12 4 q11 23 rfl rfl) q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Lin.ofGood _ _ false q3 false _ _ q15 rfl)
     (Tropic.Pack.spot (Nat.pow 23 4)) q24 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q12 _ q3 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q25 :); (Tropic.Lin.finish q6 q12 false q3 false (Tropic.Pack.spot (Nat.pow 23 1))
     (Tropic.spot_intro q6 q12 1 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4)))) q26 0 (@Tropic.checked q6 q12 _ 23 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v t.r) q3 q7 q1) :) :);
     have q29 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q28) :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q15 q21) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q13 q29) :); have q47 := (fun (q41 : Tropic.Good q6 true true q11) => have q42 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q6 q2 (Tropic.Step.zero q6)) q41 :);
     have q43 := (Tropic.Lin.ofGood _ _ false q3 false _ _ (Tropic.spot_intro q6 q12 4 q11 23 rfl rfl) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Lin.ofGood _ _ false q3 false _ _ q15 rfl)
     (Tropic.Pack.spot (Nat.pow 23 4)) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q12 _ q3 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q44 :); (Tropic.Lin.finish q6 q12 false q3 false (Tropic.Pack.spot (Nat.pow 23 1))
     (Tropic.spot_intro q6 q12 1 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4)))) q45 0 (@Tropic.checked q6 q12 _ 23 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v t.r) q3 q7 q1) :) :); have q49 := (fun
     (q10 : ¬Tropic.Promo q6 true q11 (max (Scale.R.val (mark a V)) 0)) => have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q36 q10) (Tropic.Pack.spot
     (Nat.pow 23 11)) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q20 _ q30) _ (Tropic.Lin.plus _ _ _ _ _ q35 _ q39) :); (Tropic.Lin.finish q6 q12 true q11 true (Tropic.Pack.spot (Nat.pow 23 4))
     (@Tropic.spot_intro q6 _ 4 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11))
     (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.spot (Nat.pow 23 11))))) q40 0
     (@Tropic.checked q6 q12 _ 23 rfl rfl) q47 :) :); have q50 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49) :); have q53 := (fun (q51 : Tropic.Good q6 false false q11) => Tropic.Lin.finish q6 q12 false q3 false
     (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q12 1 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 4)))) (@Tropic.Lin.plus q6 q12 _ q3 _ (@Tropic.Lin.ofZero q6 q12 _ q3 _ (Tropic.Lin.rzNeg _ _ _ q16)) _
     (@Tropic.Lin.plus q6 q12 _ q3 _ (Tropic.Lin.ofGood _ _ false q3 false _ _ q15 rfl) _ (@Tropic.Lin.ofGood q6 q12 _ q3 _ q11 _ (Tropic.spot_intro q6 q12 4 q11 23 rfl rfl) q51))) 0 (@Tropic.checked q6 q12 _ 23 rfl rfl)
     (Tropic.Step.cmp_z q6 (Scale.v t.r) q3 q7 q1) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q6 q12 0 q7 23 rfl rfl) (@mark_upper _ _ _ _ _ _ _ qi1 X X' a V) (Tropic.Step.cmp_link _ q54 _ _ q50 q53)
     (Tropic.Mag.rootMark q6 (Scale.v t.r)) :); have q62 := (fun (q56 : ¬Tropic.Cmp q6 q54 q3 q2) => have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q12 3 q2 23 rfl rfl) q56 :);
     have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q57 (Tropic.Pack.spot (Nat.pow 23 5)) (@Tropic.Lin.ofGood q6 q12 _ q3 _ _ _ q13 (Classical.byContradiction q28)) :); have q59 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q6 q12 _ q3 _ (@Tropic.Lin.rzNeg q6 q12 _ q14)) _ q58 :); (Tropic.Lin.finish q6 q12 false q3 false (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q12 1 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
     (Nat.pow 23 5)))) q59 0 q60 (Tropic.Step.cmp_z q6 (Scale.v t.r) q3 q7 q1) :) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q12 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q12 3 q2 23 rfl rfl)
     (Classical.byContradiction q62) (Tropic.Step.cmp_z q6 (Scale.v t.r) q3 q7 q1) (Tropic.Mag.twoMark q6 (Scale.v t.r)) :); have q64 := (Tropic.Mag.weak _ _ _ q54 _ _ (Tropic.spot_intro q6 q12 4 q11 23 rfl rfl) _ _ q36 q50 q53
     (Tropic.Mag.twoMark q6 (Scale.v t.r)) :); have q69 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) (Tropic.Step.cmp_z q6 (Scale.v t.r) q3 q7 q1) :); have q71 := (fun (q65 : ¬Tropic.Cmp q6 q54 q2 q11) =>
     have q67 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q12 4 q11 23 rfl rfl) q65 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 5)) (@Tropic.Lin.ofGood q6 q12 _ q2 _ _ _ q13
     (Classical.byContradiction q28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q67 :); (Tropic.Lin.finish q6 q12 false q2 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q12 3 q2 23 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q68) 0 (@Tropic.checked q6 q12 _ 23 rfl rfl) q69 :) :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q12 3 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q12 4 q11 23 rfl rfl) (Classical.byContradiction q71) q69 (Tropic.Mag.twoMark q6 (Scale.v t.r)) :); have q73 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q55 _ q63) _ (Tropic.Mag.plus _ _ _ _ q64 _ q72) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q12 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q3 23 rfl rfl) q1 q9 _ q73 q74 :);
     (Tropic.Mag.finish _ _ q75 :)
   exact Classical.byContradiction q76)

theorem clip_bot_mod (k : t.Speed) : t.r.Mod (a.clip ⊥ k) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (clip a ⊥ k)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => max q2 0) fun h => Tropic.Op.sub q4 (max q2 0) q2) }) 3 (Tropic.Op.sub q4
     (max q2 0) q2) 7 rfl rfl
   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => max q2 0) fun h => Tropic.Op.sub q4 (max q2 0) q2) }) 1 q2 7 rfl rfl
   have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => max q2 0) fun h => Tropic.Op.sub q4 (max q2 0) q2) }) 2 (max q2 0) 7 rfl rfl
   have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q4 (max q2 0) q2)
   have q12 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q11)
   have q13 := Tropic.Lin.ofGood _ _ true q2 false _ _ q8 (Tropic.Op.maxX q4 q2 (Tropic.Step.zero q4))
   have q16 := @Iff.mp _ (Tropic.Good q4 true false q2) (@RTrop.le G 0 (clip a ⊥ k)) (@clip_bot_nonneg _ _ _ _ _ _ _ X X' a qi1 qi2 k)
   have q23 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => max q2 0) fun h => Tropic.Op.sub q4 (max q2 0) q2) }) 0 q5 7 rfl rfl
   have q26 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => max q2 0) fun h => Tropic.Op.sub q4 (max q2 0) q2) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q28 := fun (q1 : ¬Scale.Mod t.r q2) => have q6 := (Tropic.Step.cmp_link q4 (Scale.v G) q2 q5 (@Scale.R.mod G (clip a ⊥ k)) (Tropic.Step.cmp_z q4 (Scale.v t.r) q2 q5 q1) :); have q18 := (fun (q15 : Tropic.Good q4 true true q2) =>
     Tropic.Step.cmp_z q4 (Scale.v t.r) q2 q5 q1 (Tropic.Step.sign_zero _ _ q16 q15) :); have q20 := (fun (q7 : ¬Tropic.Promo q4 true q2 (max q2 0)) => have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q10 q7) (Tropic.Pack.spot (Nat.pow 7 3)) q13 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q2) (Tropic.fork q4 2 (fun h => max q2 0) fun h =>
     Tropic.Op.sub q4 (max q2 0) q2) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
     (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q14) 0
     (@Tropic.checked q4 _ _ 7 rfl rfl) q18 :) :); have q21 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q20) :); have q22 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q21 (Tropic.Step.cmp_z q4
     (Scale.v t.r) q2 q5 q1) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q23 (@clip_upper _ _ _ _ _ _ _ X X' a qi1 qi2 ⊥ k) q22 (Tropic.Mag.rootMark q4 (Scale.v t.r)) :); have q25 := (Tropic.Mag.plus _ _ _ _ q24 _
     (@Tropic.Mag.weak q4 _ _ _ q2 _ q9 _ _ q10 q21 (Tropic.Step.cmp_z q4 (Scale.v t.r) q2 q5 q1) (@Tropic.Mag.twoMark q4 _)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q23 _ _ q9 q1 q6 _ q25 q26 :); (Tropic.Mag.finish _ _ q27 :)
   exact Classical.byContradiction q28)

set_option maxHeartbeats 4000000 in
theorem d_upper (U : X.Sub) (k : t.Speed := t.fast) : t.r.Mod (max (a.d U k) 0) := by
  unfold d
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := max (Scale.R.val (clip a U k - clip a ⊥ k)) 0
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q9 := Scale.R.val (clip a ⊥ k)
   let q10 := Scale.R.val (clip a U k)
   let q11 := max q10 0
   let q12 := q10 - q9
   let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h => q9) fun h => q12)))
                                      (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q10) fun h => Tropic.Op.sub q5 q11 q10) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q2 q12) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 q2
     (Tropic.Step.zero q5)) fun h => Tropic.Step.zero q5))) }
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 4 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q10 11 rfl rfl) (Tropic.Op.subRow q5 q10 q9)
   have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 11 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 5 q10 11 rfl rfl) q11 _ (@Tropic.spot_intro q5 q13 2 q11 11 rfl rfl)
     (@Tropic.Op.subRow q5 q11 q10))
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 7 _ 11 rfl rfl) q12 _ (Tropic.spot_intro q5 q13 4 q12 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 q13 1 q2 11 rfl rfl)
     (@Tropic.Op.subRow q5 q2 q12)) _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 8 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 9 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 q13 1 q2 11 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _)))
   have q20 := Tropic.spot_intro q5 q13 9 (Tropic.Step.zero q5) 11 rfl rfl
   have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
   have q22 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q19) (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q20 q21)
   have q24 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 8 _ 11 rfl rfl) _ _ q20 q2 _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
   have q33 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q5 q13 8 _ 11 rfl rfl) (Tropic.Op.maxY q5 q12 (Tropic.Step.zero q5))
   have q42 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q5 q13 6 _ 11 rfl rfl) (Tropic.Op.maxX q5 q10 (Tropic.Step.zero q5))
   let q46 := Tropic.Step.two q5
   have q47 := Tropic.Lin.rzPlus _ _ _ q14 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 7 _ 11 rfl rfl) q12 _ (Tropic.spot_intro q5 q13 4 q12 11 rfl rfl) q2 _
     (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q12)))
   have q49 := Tropic.spot_intro q5 q13 0 (Tropic.Step.one q5) 11 rfl rfl
   have q51 := @Iff.mp _ (Tropic.Good q5 true false q9) (@RTrop.le G 0 (clip a ⊥ k)) (@clip_bot_nonneg _ _ _ _ _ _ _ X X' a qi1 qi2 k)
   have q52 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q13 3 q9 11 rfl rfl) q51
   have q53 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q12 _ q16) (Tropic.Pack.spot (Nat.pow 11 3)) q52
   have q55 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q5 q13 6 _ 11 rfl rfl) (Tropic.Op.maxX q5 q10 (Tropic.Step.zero q5))
   have q104 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
   have q106 := fun (q1 : ¬Scale.Mod t.r q2) => have q28 := (Tropic.Step.cmp_z q5 (Scale.v t.r) q2 (Tropic.Step.one q5) q1 :); have q30 := (fun (q23 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q2 q12)) =>
     have q25 := (Tropic.Op.maxComp q5 q12 (Tropic.Step.zero q5) q23 :); have q26 := (Tropic.Lin.ofGood _ _ false q2 false _ _ (@Tropic.spot_intro q5 q13 8 _ 11 rfl rfl) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 11 9)) (Tropic.Lin.ofGood _ _ false q2 false _ _ q20 rfl) (Tropic.Pack.spot (Nat.pow 11 8)) q26 :); (Tropic.Lin.finish q5 q13 false q2 false (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) q28 :) :); have q31 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q30) :);
     have q32 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q13 7 _ 11 rfl rfl) q31 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q32 (Tropic.Pack.spot (Nat.pow 11 8)) q33 :);
     have q36 := (fun (q18 : ¬Tropic.Good q5 true false q12) => Tropic.Lin.finish q5 q13 true q12 false (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q13 4 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.spot
     (Nat.pow 11 8)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q34) 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) q18 :); have q38 := (fun (q17 : Tropic.Promo q5 false q9 q12) => Tropic.Step.promo_sign _ _ _ _ q17 (Classical.byContradiction q36) :);
     have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 4 q12 11 rfl rfl) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q16) (Tropic.Pack.spot (Nat.pow 11 4)) q39 :); have q89 := (fun
     (q48 : Tropic.Cmp q5 q46 q2 q10) => have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 5 q10 11 rfl rfl) q48 q28 (Tropic.Mag.twoMark q5 (Scale.v t.r)) :); have q72 := (fun
     (q59 : Tropic.Cmp q5 q46 q10 q9) => have q63 := (fun (q61 : Tropic.Good q5 true true q9) => Tropic.Step.cmp_link _ _ _ _ q59 (Tropic.Step.cmp_link _ _ _ _ q48 q28) (Tropic.Step.sign_zero _ _ q51 q61) :); have q65 := (fun
     (q60 : ¬Tropic.Promo q5 true q9 q11) => Tropic.Lin.finish q5 q13 true q9 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q13 3 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot
     (Nat.pow 11 6)))) (@Tropic.Lin.plus q5 q13 _ q9 _ q40 _ (@Tropic.Lin.plus q5 q13 _ q9 _ (@Tropic.Lin.ofNotPromo q5 q13 q9 _ q11 _ (Tropic.spot_intro q5 q13 2 q11 11 rfl rfl) q60) _ q42)) 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) q63 :);
     have q66 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q65) :); have q67 := (Tropic.Step.cmp_link _ _ _ _ q59 (Tropic.Step.cmp_link _ _ _ _ q48 q28) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q13 2 q11 11 rfl rfl) _ _ q49 (@clip_upper _ _ _ _ _ _ _ X X' a qi1 qi2 U k) (Tropic.Step.cmp_link _ q46 _ _ q66 q67) (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q70 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q68 _ q69) _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ q46 q10 _ (Tropic.spot_intro q5 q13 5 q10 11 rfl rfl) q9 _ (Tropic.spot_intro q5 q13 3 q9 11 rfl rfl) q59
     (Tropic.Step.cmp_link _ _ _ _ q48 q28) (Tropic.Mag.twoMark q5 (Scale.v t.r))) _ (@Tropic.Mag.weak q5 q13 _ q46 q9 _ (Tropic.spot_intro q5 q13 3 q9 11 rfl rfl) q11 _ (Tropic.spot_intro q5 q13 2 q11 11 rfl rfl) q66 q67
     (Tropic.Mag.twoMark q5 (Scale.v t.r)))) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q1 q7 _ q70 (@Tropic.checked q5 q13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :) :);
     have q73 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q13 3 q9 11 rfl rfl) q72 :); have q78 := (fun (q58 : ¬Tropic.Cmp q5 q46 q10 q12) => have q74 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q5 q13 4 q12 11 rfl rfl) q58 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q74 :);
     have q76 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q10 _ q14) _ q75 :); (Tropic.Lin.finish q5 q13 false q10 true (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.spot_intro q5 q13 5 q10 11 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) q76 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q48 q28) :) :); have q81 := (fun (q57 : Tropic.Good q5 true true q12) =>
     have q79 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q36) q57 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) (Tropic.Step.cmp_link _ _ _ _ q48 q28) q79 :) :); have q83 := (fun
     (q50 : ¬Tropic.Promo q5 true q12 q11) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q11 11 rfl rfl) q50 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q54
     (Tropic.Pack.spot (Nat.pow 11 6)) q55 :); (Tropic.Lin.finish q5 q13 true q12 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q13 4 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot
     (Nat.pow 11 6)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) q81 :) :); have q84 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q83) :); have q85 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q78) (Tropic.Step.cmp_link _ _ _ _ q48 q28) :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q11 11 rfl rfl) _ _ q49 (@clip_upper _ _ _ _ _ _ _ X X' a qi1 qi2 U k)
     (Tropic.Step.cmp_link _ q46 _ _ q84 q85) (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q86 _ q69) _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ q46 q10 _
     (Tropic.spot_intro q5 q13 5 q10 11 rfl rfl) q12 _ (Tropic.spot_intro q5 q13 4 q12 11 rfl rfl) (Classical.byContradiction q78) (Tropic.Step.cmp_link _ _ _ _ q48 q28) (Tropic.Mag.twoMark q5 (Scale.v t.r))) _
     (@Tropic.Mag.weak q5 q13 _ q46 q12 _ (Tropic.spot_intro q5 q13 4 q12 11 rfl rfl) q11 _ (Tropic.spot_intro q5 q13 2 q11 11 rfl rfl) q84 q85 (Tropic.Mag.twoMark q5 (Scale.v t.r)))) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _
     (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q1 q7 _ q87 (@Tropic.checked q5 q13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :) :); have q90 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q13 5 q10 11 rfl rfl) q89 :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q47) (Tropic.Pack.spot (Nat.pow 11 5)) q90 :); have q95 := (fun (q45 : ¬Tropic.Cmp q5 q46 q2 q9) =>
     have q92 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q13 3 q9 11 rfl rfl) q45 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q92 (Tropic.Pack.spot (Nat.pow 11 7))
     (@Tropic.Lin.ofGood q5 q13 _ q2 _ _ _ (@Tropic.spot_intro q5 q13 7 _ 11 rfl rfl) (Classical.byContradiction q30)) :); (Tropic.Lin.finish q5 q13 false q2 false (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.spot (Nat.pow 11 7)))) (Tropic.Lin.plus _ _ _ _ _ q91 _ q93) 0 (@Tropic.checked q5 q13 _ 11 rfl rfl) q28 :) :); have q97 := (fun (q44 : Tropic.Good q5 true true q9) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q95) q28 (Tropic.Step.sign_zero _ _ q51 q44) :); have q99 := (fun (q8 : ¬Tropic.Promo q5 true q9 q11) => have q41 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q5 q13 2 q11 11 rfl rfl) q8 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q41 (Tropic.Pack.spot (Nat.pow 11 6)) q42 :); (Tropic.Lin.finish q5 q13 true q9 true
     (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q5 _ 3 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
     (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q43) 0
     (@Tropic.checked q5 q13 _ 11 rfl rfl) q97 :) :); have q100 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q99) :); have q101 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q95) q28 :);
     have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 2 q11 11 rfl rfl) _ _ q49 (@clip_upper _ _ _ _ _ _ _ X X' a qi1 qi2 U k) (Tropic.Step.cmp_link _ q46 _ _ q100 q101) (Tropic.Mag.rootMark q5 (Scale.v t.r)) :);
     have q103 := (Tropic.Mag.plus _ _ _ _ q102 _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ q46 q2 _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q9 _ (Tropic.spot_intro q5 q13 3 q9 11 rfl rfl)
     (Classical.byContradiction q95) q28 (Tropic.Mag.twoMark q5 (Scale.v t.r))) _ (@Tropic.Mag.weak q5 q13 _ q46 q9 _ (Tropic.spot_intro q5 q13 3 q9 11 rfl rfl) q11 _ (Tropic.spot_intro q5 q13 2 q11 11 rfl rfl) q100 q101
     (Tropic.Mag.twoMark q5 (Scale.v t.r)))) :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q1 q7 _ q103 q104 :); (Tropic.Mag.finish _ _ q105 :)
   exact Classical.byContradiction q106)

set_option maxHeartbeats 4000000 in
theorem mod_d (U : X.Sub) (k : t.Speed := t.fast) : t.h.Mod (a.d U k) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (d a U k)
   let q3 := Scale.v t.h
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.r) q3 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_r G t)))
   have q10 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Scale.v G) q3)
   let q11 := Tropic.Step.two q6
   let q12 := q3 - Scale.R.val (Scale.res G q3)
   let q13 := Scale.R.val k.rate
   let q14 := |q2|
   let q15 := Tropic.Op.sub q6 q14 q2
   let q16 := Scale.R.val (Sub.dim U)
   let q17 := q13 * q16
   let q18 : (Tropic.Basis q6) := { base := 21, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => q7) (Tropic.fork q6 2 (fun h => q3) (Tropic.fork q6 3 (fun h => q13) fun h =>
                                      Tropic.Step.cost q6 q3))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Scale.v G) fun h => Tropic.Step.cost q6 (Scale.v G)) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 q13 (Scale.R.val
                                      (Scale.res G q3))) (Tropic.fork q6 8 (fun h => Scale.R.val (Scale.res G q3)) fun h => Tropic.Op.neg q6 q2)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q2) fun h =>
     Tropic.Step.zero q6) (Tropic.fork q6 12 (fun h => q15) (Tropic.fork q6 13 (fun h => q14) fun h => Tropic.Op.sub q6 q14 (Tropic.Op.neg q6 q2)))) (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 q14 q17) fun h => q17)
     (Tropic.fork q6 17 (fun h => Tropic.Op.sub q6 q16 (Scale.R.val (dim X))) (Tropic.fork q6 18 (fun h => Scale.R.val (dim X)) fun h => q16)))) }
   have q19 := Tropic.spot_intro q6 q18 4 (Tropic.Step.cost q6 q3) 21 rfl rfl
   have q20 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) _ _ q19 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q9) q10
   have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q3 _ (@Tropic.spot_intro q6 _ 4 _ 21 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q3 (@Tropic.Mag.rootMark q6 _))) _ q20
   have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 21 rfl rfl))) _ q21
   have q24 := Tropic.spot_intro q6 q18 5 (Scale.v G) 21 rfl rfl
   have q25 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (Scale.v G) q7) (Iff.refl (¬Grow q3 (Scale.v G) 1)) (@And.right _ _ (@And.right _ _ (@Roof.gaps_r G t)))
   have q26 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl)
   have q27 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Scale.v G) q3) _ q26
   have q28 := Tropic.spot_intro q6 q18 6 (Tropic.Step.cost q6 (Scale.v G)) 21 rfl rfl
   have q29 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v G) q3)
   have q30 := Tropic.Mag.marked _ _ _ _ _ q28 (Tropic.Mag.leftMark _ _ _ _ q29)
   have q31 := Tropic.Mag.weak _ _ _ q11 _ _ q24 _ _ q28 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q25) q10
   have q32 := Tropic.Mag.plus _ _ _ _ q27 _ (Tropic.Mag.plus _ _ _ _ q30 _ q31)
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 7 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 8 _ 21 rfl rfl) q13 _ (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) (@Tropic.Op.subRow q6 q13 _)) _
     (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q12 _ (@Tropic.spot_intro q6 q18 0 q12 21 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 8 _ 21 rfl rfl) q3 _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) (@Tropic.Op.subRow q6 q3 _)))
   let q41 := Tropic.Mag.join q6 q3 (Scale.v t.r)
   have q42 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q41)
   have q43 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) _ _ q19 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q41)
   have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q19 q42) _ q43
   have q47 := Tropic.spot_intro q6 q18 15 (Tropic.Op.sub q6 q14 q17) 21 rfl rfl
   have q48 := @Iff.mp (Scale.R.val |d a U k| ≤ Scale.R.val (k.rate * Sub.dim U)) (Tropic.Good q6 true true (Tropic.Op.sub q6 q14 q17)) (Tropic.Op.leSub q6 q14 q17) (@Iff.mp _ _ (@RTrop.le G _ _) (@abs_d_le G κC C κH H t W X X' a qi1 U k))
   have q53 := Tropic.spot_intro q6 q18 9 (Tropic.Op.neg q6 q2) 21 rfl rfl
   have q54 := Tropic.spot_intro q6 q18 11 (Tropic.Step.zero q6) 21 rfl rfl
   have q55 := Tropic.Lin.radd _ _ _ _ q53 _ _ (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) _ _ q54 (Tropic.Op.negRow q6 q2)
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q15 _ (Tropic.spot_intro q6 q18 12 q15 21 rfl rfl) q2 _ (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) q14 _
     (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (@Tropic.Op.subRow q6 q14 q2))) _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 14 _ 21 rfl rfl) _ _ q53 q14 _
     (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (@Tropic.Op.subRow q6 q14 _)))
   have q57 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q56)
   have q58 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
   have q59 := Tropic.Lin.plus _ _ _ _ _ q57 (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q54 q58)
   have q62 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q6 q18 14 _ 21 rfl rfl) (Tropic.Op.maxY q6 q2 (Tropic.Op.neg q6 q2))
   have q66 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q15 _ (Tropic.spot_intro q6 q18 12 q15 21 rfl rfl) q2 _ (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) q14 _
     (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (@Tropic.Op.subRow q6 q14 q2)))
   have q74 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q6 q18 12 q15 21 rfl rfl) (Tropic.Op.maxX q6 q2 (Tropic.Op.neg q6 q2))
   have q75 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q6 q18 14 _ 21 rfl rfl) (Tropic.Op.maxY q6 q2 (Tropic.Op.neg q6 q2))
   have q76 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 12)) q74 (Tropic.Pack.spot (Nat.pow 21 14)) q75
   have q77 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q14 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q56)) (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q54 q58)
   have q79 := fun (q73 : ¬Tropic.Good q6 true false q14) => Tropic.Lin.finish q6 q18 true q14 false (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot
     (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))))) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 14))))
     (Tropic.Lin.plus _ _ _ _ _ q77 _ q76) 1 (@Tropic.checked q6 q18 _ 21 rfl rfl) q73
   have q88 := Tropic.spot_intro q6 q18 18 (Scale.R.val (dim X)) 21 rfl rfl
   have q90 := Tropic.spot_intro q6 q18 17 (Tropic.Op.sub q6 q16 (Scale.R.val (dim X))) 21 rfl rfl
   have q91 := Iff.mp (@RTrop.le G (Sub.dim U) (dim X)) (@Sub.dim_le G κC C X U)
   have q92 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q16 (Scale.R.val (dim X)))) (Tropic.Op.leSub q6 q16 (Scale.R.val (dim X))) q91
   have q96 := @Iff.mp _ (Tropic.Good q6 true false q16) (@RTrop.le G 0 (Sub.dim U)) (@Sub.dim_nonneg G κC C X U)
   have q106 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q41)
   have q164 := Tropic.spot_intro q6 q18 7 (Tropic.Op.sub q6 q13 (Scale.R.val (Scale.res G q3))) 21 rfl rfl
   have q165 := Tropic.Op.leSub q6 q13 (Scale.R.val (Scale.res G q3))
   have q166 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q13 (Scale.R.val (Scale.res G q3)))) q165 (@Iff.mp _ _ (@RTrop.le G _ _) (@Roof.Speed.le G t k))
   have q170 := @Iff.mp _ (Tropic.Good q6 true false q13) (@RTrop.le G 0 k.rate) (@Roof.Speed.nonneg G t k)
   have q351 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have q353 := fun (q1 : ¬Scale.Mod t.h q2) => have q8 := (Tropic.Step.cmp_link q6 (Scale.v G) q2 q7 (@Scale.R.mod G (d a U k)) (Tropic.Step.cmp_z q6 q3 q2 q7 q1) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) _ _ q24 q25 q8 _ q32 (@Tropic.checked q6 q18 _ 21 rfl rfl) :); have q35 := (fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 1 q7 21 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 2 q3 21 rfl rfl) q4 q8 _ q22 (@Tropic.checked q6 q18 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q33) :) :);
     have q36 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q35) :); have q37 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q12) (@Iff.refl _) q36 :); have q177 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
     (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) q9 q8 :); have q187 := (fun (q121 : Tropic.Cmp q6 q11 q2 q14) => have q131 := (fun (q128 : Tropic.Good q6 true true q14) =>
     have q129 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q79) q128 :); (Tropic.Step.cmp_link _ _ _ _ q121 (Tropic.Step.cmp_z q6 q3 q2 q7 q1) q129 :) :); have q133 := (fun (q124 : ¬Tropic.Cmp q6 q11 q14 q17) =>
     have q125 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) q125 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q47 q48) :); have q127 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q14 _ (@Tropic.Lin.radd q6 q18 _ _ q47 q17 _
     (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) q14 _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (@Tropic.Op.subRow q6 q14 q17))) _ q126 :); (Tropic.Lin.finish q6 q18 true q14 true (Tropic.Pack.spot (Nat.pow 21 13))
     (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))))) q127 0 (@Tropic.checked q6 q18 _ 21 rfl rfl) q131 :) :); have q134 := (Tropic.Step.cmp_link _ _ _ _ q121
     (Tropic.Step.cmp_z q6 q3 q2 q7 q1) :); have q135 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q133) q134 :); have q136 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) rfl q135 :); have q143 := (fun (q140 : Tropic.Good q6 true true q16) => have q141 := (Tropic.Step.prod_right q6 q13 q16 q17 rfl
     (Tropic.Step.sign_zero _ _ q96 q140) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q133) q134 q141 :) :); have q145 := (fun (q137 : ¬Tropic.Cmp q6 q11 q16 (Scale.R.val (dim X))) => have q138 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q88 q137) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q90 q92) :);
     have q139 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q16 _ (@Tropic.Lin.radd q6 q18 _ _ q90 _ _ q88 q16 _ (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) (@Tropic.Op.subRow q6 q16 _))) _ q138 :);
     (Tropic.Lin.finish q6 q18 true q16 true (Tropic.Pack.spot (Nat.pow 21 19)) (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 17)) (Tropic.Pack.spot
     (Nat.pow 21 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))))) q139 0
     (@Tropic.checked q6 q18 _ 21 rfl rfl) q143 :) :); have q148 := (fun (q146 : Tropic.Good q6 false false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q133) q134 (Tropic.Step.prod_right q6 q13 q16 q17 rfl q146) :);
     have q149 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q145) q148 :); have q150 := (Tropic.Mag.weak _ _ _ _ _ _ q88 _ _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) (@mod_dim _ _ _ _ _ _ _ qi2 X X' a) q149 q106 :);
     have q151 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q136) _ q150 :); have q154 := (fun (q152 : Tropic.Good q6 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q133) q134
     (Tropic.Step.prod_left q6 q13 q16 q17 rfl q152) :); have q156 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) q121 (Tropic.Step.cmp_z q6 q3 q2 q7 q1)
     (Tropic.Mag.twoMark q6 q41) :); have q161 := (fun (q123 : Tropic.Promo q6 true q13 q3) => have q155 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q123) q154 (Tropic.Mag.twoMark q6 q41) :); have q157 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q18 q41 _ (@Tropic.Mag.weak q6 q18 q41 q11 q14 _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) q17 _
     (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) (Classical.byContradiction q133) q134 (Tropic.Mag.twoMark q6 q41)) _ (@Tropic.Mag.weak q6 q18 q41 q11 q16 _ (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) _ _ q88
     (Classical.byContradiction q145) q148 (Tropic.Mag.twoMark q6 q41))) _ (Tropic.Mag.plus _ _ _ _ q155 _ q156) :); have q158 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q151) _ q157 :);
     have q159 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) q1 q8 _ q158 (@Tropic.checked q6 q18 _ 21 rfl rfl) :);
     have q160 := (Tropic.Mag.joinOut _ _ _ _ q159 (@Tropic.Mag.forceOut q6 q18 q41 _ q7 _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) q3 _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) q9 q8 _ (@Tropic.Mag.plus q6 q18 q41 _
     (@Tropic.Mag.ofUnit q6 q18 q41 _ q26) _ q44) (@Tropic.checked q6 q18 _ 21 rfl rfl)) :); (Tropic.Mag.finish _ _ q160 :) :); have q162 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) q161 :);
     have q163 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q162 :); have q173 := (fun (q169 : Tropic.Good q6 true true q13) =>
     have q171 := (Tropic.Step.prod_left q6 q13 q16 q17 rfl (Tropic.Step.sign_zero _ _ q170 q169) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q133) q134 q171 :) :); have q175 := (fun
     (q122 : ¬Tropic.Promo q6 false q13 q12) => have q167 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q12 21 rfl rfl) q122 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))
     (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q164 q166) (Tropic.Pack.spot (Nat.pow 21 0)) q167 :); (Tropic.Lin.finish q6 q18 true q13 true (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Lin.plus _ _ _ _ _ q163 _ q168) 0 (@Tropic.checked q6 q18 _ 21 rfl rfl) q173 :) :); have q176 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q175) :); have q182 := (fun (q178 : Tropic.Cmp q6 q11 q13 q3) => have q179 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q151) _ (@Tropic.Mag.plus q6 q18 q41 _ (@Tropic.Mag.plus q6 q18 q41 _
     (@Tropic.Mag.weak q6 q18 q41 q11 q14 _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) q17 _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) (Classical.byContradiction q133) q134 (Tropic.Mag.twoMark q6 q41)) _
     (@Tropic.Mag.weak q6 q18 q41 q11 q16 _ (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) _ _ q88 (Classical.byContradiction q145) q148 (Tropic.Mag.twoMark q6 q41))) _ (@Tropic.Mag.plus q6 q18 q41 _ (@Tropic.Mag.weak q6 q18 q41 q11 q13 _
     (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) q3 _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) q178 q154 (Tropic.Mag.twoMark q6 q41)) _ q156)) :); have q180 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) q1 q8 _ q179 (@Tropic.checked q6 q18 _ 21 rfl rfl) :); have q181 := (Tropic.Mag.joinOut _ _ _ _ q180 (@Tropic.Mag.forceOut q6 q18 q41 _ q7 _
     (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) q3 _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) q9 q8 _ (@Tropic.Mag.plus q6 q18 q41 _ (@Tropic.Mag.ofUnit q6 q18 q41 _ q26) _ q44) (@Tropic.checked q6 q18 _ 21 rfl rfl)) :);
     (Tropic.Mag.finish _ _ q181 :) :); have q183 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) q182 (Tropic.Step.cmp_z _ _ _ _ q9) :);
     have q184 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 0 q12 21 rfl rfl) q176 q154 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q185 := (Tropic.Mag.plus _ _ _ _ q177 _
     (Tropic.Mag.plus _ _ _ _ q183 _ q184) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q12 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) q37 (Tropic.Step.cmp_link _ q11 _ _ q176 q154) _ q185
     (@Tropic.checked q6 q18 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q186 :) :); have q188 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) q187 :); have q192 := (fun
     (q120 : ¬Tropic.Cmp q6 q11 q2 q15) => have q189 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q18 12 q15 21 rfl rfl) q120 :); have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 13))) q188 (Tropic.Pack.spot (Nat.pow 21 12)) q189 :); (Tropic.Lin.finish q6 q18 false q2 true (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))
     (Tropic.Pack.spot (Nat.pow 21 12)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q190) 0 (@Tropic.checked q6 q18 _ 21 rfl rfl) (Tropic.Step.cmp_z q6 q3 q2 q7 q1) :) :); have q195 := (fun (q119 : Tropic.Good q6 true true q15) =>
     have q193 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxX q6 q2 (Tropic.Op.neg q6 q2)) q119 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q192) (Tropic.Step.cmp_z q6 q3 q2 q7 q1) q193 :) :); have q197 := (fun
     (q115 : ¬Tropic.Cmp q6 q11 q15 q14) => have q116 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) q115 :); have q117 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 13))) q116 2 :); have q118 := (Tropic.Lin.plus _ _ _ _ _ q117 (Tropic.Pack.spot (Nat.pow 21 14)) q62 :); (Tropic.Lin.finish q6 q18 true q15 true (Tropic.Pack.spot (Nat.pow 21 12))
     (Tropic.spot_intro q6 q18 12 q15 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))))) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) 2) (Tropic.Pack.spot (Nat.pow 21 14)))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q118) 0 (@Tropic.checked q6 q18 _ 21 rfl rfl) q195 :) :);
     have q198 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q192) (Tropic.Step.cmp_z q6 q3 q2 q7 q1) :); have q201 := (fun (q114 : Tropic.Good q6 true true q14) => have q199 := (Tropic.Step.sign_zero _ _
     (Classical.byContradiction q79) q114 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q197) q198 q199 :) :); have q203 := (fun (q110 : ¬Tropic.Cmp q6 q11 q14 q17) => have q111 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) q110 :); have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) q111 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))
     (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q47 q48) :); have q113 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q14 _ (@Tropic.Lin.radd q6 q18 _ _ q47 q17 _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) q14 _
     (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (@Tropic.Op.subRow q6 q14 q17))) _ q112 :); (Tropic.Lin.finish q6 q18 true q14 true (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))))) q113 0 (@Tropic.checked q6 q18 _ 21 rfl rfl) q201 :) :); have q204 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q197) q198 :); have q206 := (fun
     (q109 : Tropic.Good q6 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q203) q204 (Tropic.Step.prod_left q6 q13 q16 q17 rfl q109) :); have q252 := (fun (q40 : Tropic.Promo q6 true q13 q3) =>
     have q207 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q40) q206 (Tropic.Mag.twoMark q6 q41) :); have q213 := (fun
     (q67 : Tropic.Cmp q6 q11 q2 q14) => have q82 := (fun (q72 : Tropic.Good q6 true true q14) => have q80 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q79) q72 :); (Tropic.Step.cmp_link _ _ _ _ q67
     (Tropic.Step.cmp_z q6 q3 q2 q7 q1) q80 :) :); have q84 := (fun (q68 : ¬Tropic.Cmp q6 q11 q14 q17) => have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) q68 :);
     have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q47 q48) :); have q71 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q6 q18 _ q14 _ (@Tropic.Lin.radd q6 q18 _ _ q47 q17 _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) q14 _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (@Tropic.Op.subRow q6 q14 q17))) _ q70 :);
     (Tropic.Lin.finish q6 q18 true q14 true (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot
     (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))))) q71 0
     (@Tropic.checked q6 q18 _ 21 rfl rfl) q82 :) :); have q85 := (Tropic.Step.cmp_link _ _ _ _ q67 (Tropic.Step.cmp_z q6 q3 q2 q7 q1) :); have q86 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q84) q85 :);
     have q87 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) rfl q86 :); have q99 := (fun
     (q95 : Tropic.Good q6 true true q16) => have q97 := (Tropic.Step.prod_right q6 q13 q16 q17 rfl (Tropic.Step.sign_zero _ _ q96 q95) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q84) q85 q97 :) :); have q101 := (fun
     (q89 : ¬Tropic.Cmp q6 q11 q16 (Scale.R.val (dim X))) => have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q88 q89) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 17))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q90 q92) :); have q94 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q16 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 17 _ 21 rfl rfl) _ _ q88 q16 _
     (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) (@Tropic.Op.subRow q6 q16 _))) _ q93 :); (Tropic.Lin.finish q6 q18 true q16 true (Tropic.Pack.spot (Nat.pow 21 19)) (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 17)) (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))))) q94 0 (@Tropic.checked q6 q18 _ 21 rfl rfl) q99 :) :); have q104 := (fun (q102 : Tropic.Good q6 false false q16) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q84) q85 (Tropic.Step.prod_right q6 q13 q16 q17 rfl q102) :); have q105 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q104 :); have q107 := (Tropic.Mag.weak _ _ _ _ _ _ q88 _ _
     (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) (@mod_dim _ _ _ _ _ _ _ qi2 X X' a) q105 q106 :); have q108 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q87) _ q107 :); have q208 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) q67 (Tropic.Step.cmp_z q6 q3 q2 q7 q1) (Tropic.Mag.twoMark q6 q41) :); have q209 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q18 q41 _
     (@Tropic.Mag.weak q6 q18 q41 q11 q14 _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) q17 _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) (Classical.byContradiction q84) q85 (Tropic.Mag.twoMark q6 q41)) _
     (@Tropic.Mag.weak q6 q18 q41 q11 q16 _ (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) _ _ q88 (Classical.byContradiction q101) q104 (Tropic.Mag.twoMark q6 q41))) _ (Tropic.Mag.plus _ _ _ _ q207 _ q208) :);
     have q210 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q108) _ q209 :); have q211 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) q1 q8 _ q210
     (@Tropic.checked q6 q18 _ 21 rfl rfl) :); have q212 := (Tropic.Mag.joinOut _ _ _ _ q211 (@Tropic.Mag.forceOut q6 q18 q41 _ q7 _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) q3 _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) q9 q8 _
     (@Tropic.Mag.plus q6 q18 q41 _ (@Tropic.Mag.ofUnit q6 q18 q41 _ q26) _ q44) (@Tropic.checked q6 q18 _ 21 rfl rfl)) :); (Tropic.Mag.finish _ _ q212 :) :); have q214 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) q213 :); have q218 := (fun (q65 : ¬Tropic.Cmp q6 q11 q2 q15) => have q215 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q18 12 q15 21 rfl rfl) q65 :);
     have q216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q214 (Tropic.Pack.spot (Nat.pow 21 12)) q215 :); (Tropic.Lin.finish q6 q18 false q2 true (Tropic.Pack.spot (Nat.pow 21 10))
     (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.spot (Nat.pow 21 12)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q216) 0 (@Tropic.checked q6 q18 _ 21 rfl rfl)
     (Tropic.Step.cmp_z q6 q3 q2 q7 q1) :) :); have q221 := (fun (q64 : Tropic.Good q6 true true q15) => have q219 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxX q6 q2 (Tropic.Op.neg q6 q2)) q64 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q218) (Tropic.Step.cmp_z q6 q3 q2 q7 q1) q219 :) :); have q223 := (fun (q52 : ¬Tropic.Cmp q6 q11 q15 q14) => have q60 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) q52 :); have q61 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q60 2 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ q61 (Tropic.Pack.spot
     (Nat.pow 21 14)) q62 :); (Tropic.Lin.finish q6 q18 true q15 true (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.spot_intro q6 q18 12 q15 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12))
     (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 13))))))) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) 2) (Tropic.Pack.spot (Nat.pow 21 14))))
     (Tropic.Lin.plus _ _ _ _ _ q59 _ q63) 0 (@Tropic.checked q6 q18 _ 21 rfl rfl) q221 :) :); have q224 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q218) (Tropic.Step.cmp_z q6 q3 q2 q7 q1) :); have q227 := (fun
     (q51 : Tropic.Good q6 true true q14) => have q225 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q79) q51 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q223) q224 q225 :) :); have q229 := (fun
     (q45 : ¬Tropic.Cmp q6 q11 q14 q17) => have q46 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) q45 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 16))) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q47 q48) :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q14 _ (@Tropic.Lin.radd q6 q18 _ _
     (@Tropic.spot_intro q6 q18 15 _ 21 rfl rfl) q17 _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) q14 _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (@Tropic.Op.subRow q6 q14 q17))) _ q49 :); (Tropic.Lin.finish q6 q18 true q14 true
     (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))))) q50 0 (@Tropic.checked q6 q18 _ 21 rfl rfl) q227 :) :);
     have q230 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q223) q224 :); have q231 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q229) q230 :); have q232 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) rfl q231 :); have q239 := (fun (q236 : Tropic.Good q6 true true q16) =>
     have q237 := (Tropic.Step.prod_right q6 q13 q16 q17 rfl (Tropic.Step.sign_zero _ _ q96 q236) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q229) q230 q237 :) :); have q241 := (fun (q233 : ¬Tropic.Cmp q6 q11 q16
     (Scale.R.val (dim X))) => have q234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q88 q233) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17)))
     (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q90 q92) :); have q235 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q16 _ (@Tropic.Lin.radd q6 q18 _ _ q90 _ _ q88 q16 _ (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl)
     (@Tropic.Op.subRow q6 q16 _))) _ q234 :); (Tropic.Lin.finish q6 q18 true q16 true (Tropic.Pack.spot (Nat.pow 21 19)) (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 17)) (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 17))))) q235 0 (@Tropic.checked q6 q18 _ 21 rfl rfl) q239 :) :); have q244 := (fun (q242 : Tropic.Good q6 false false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q229) q230
     (Tropic.Step.prod_right q6 q13 q16 q17 rfl q242) :); have q245 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q241) q244 :); have q246 := (Tropic.Mag.weak _ _ _ _ _ _ q88 _ _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl)
     (@mod_dim _ _ _ _ _ _ _ qi2 X X' a) q245 q106 :); have q247 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q232) _ q246 :); have q248 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q18 q41 _
     (@Tropic.Mag.weak q6 q18 q41 q11 q14 _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) q17 _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) (Classical.byContradiction q229) q230 (Tropic.Mag.twoMark q6 q41)) _
     (@Tropic.Mag.weak q6 q18 q41 q11 q16 _ (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) _ _ q88 (Classical.byContradiction q241) q244 (Tropic.Mag.twoMark q6 q41))) _ (@Tropic.Mag.plus q6 q18 q41 _ q207 _ (@Tropic.Mag.plus q6 q18 q41 _
     (@Tropic.Mag.weak q6 q18 q41 q11 q2 _ (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) q15 _ (Tropic.spot_intro q6 q18 12 q15 21 rfl rfl) (Classical.byContradiction q218) (Tropic.Step.cmp_z q6 q3 q2 q7 q1) (Tropic.Mag.twoMark q6 q41)) _
     (@Tropic.Mag.weak q6 q18 q41 q11 q15 _ (Tropic.spot_intro q6 q18 12 q15 21 rfl rfl) q14 _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (Classical.byContradiction q223) q224 (Tropic.Mag.twoMark q6 q41)))) :);
     have q249 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q247) _ q248 :); have q250 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) q1 q8 _ q249
     (@Tropic.checked q6 q18 _ 21 rfl rfl) :); have q251 := (Tropic.Mag.joinOut _ _ _ _ q250 (@Tropic.Mag.forceOut q6 q18 q41 _ q7 _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) q3 _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) q9 q8 _
     (@Tropic.Mag.plus q6 q18 q41 _ (@Tropic.Mag.ofUnit q6 q18 q41 _ q26) _ q44) (@Tropic.checked q6 q18 _ 21 rfl rfl)) :); (Tropic.Mag.finish _ _ q251 :) :); have q253 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) q252 :); have q254 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q253 :); have q260 := (fun
     (q257 : Tropic.Good q6 true true q13) => have q258 := (Tropic.Step.prod_left q6 q13 q16 q17 rfl (Tropic.Step.sign_zero _ _ q170 q257) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q203) q204 q258 :) :); have q262 := (fun
     (q38 : ¬Tropic.Promo q6 false q13 q12) => have q255 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q12 21 rfl rfl) q38 :); have q256 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))
     (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q164 q166) (Tropic.Pack.spot (Nat.pow 21 0)) q255 :); (Tropic.Lin.finish q6 q18 true q13 true (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Lin.plus _ _ _ _ _ q254 _ q256) 0 (@Tropic.checked q6 q18 _ 21 rfl rfl) q260 :) :); have q263 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q262) :); have q347 := (fun (q264 : Tropic.Cmp q6 q11 q13 q3) => have q308 := (fun (q276 : Tropic.Cmp q6 q11 q2 q14) => have q284 := (fun (q281 : Tropic.Good q6 true true q14) =>
     have q282 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q79) q281 :); (Tropic.Step.cmp_link _ _ _ _ q276 (Tropic.Step.cmp_z q6 q3 q2 q7 q1) q282 :) :); have q286 := (fun (q277 : ¬Tropic.Cmp q6 q11 q14 q17) =>
     have q278 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) q277 :); have q279 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) q278 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q47 q48) :); have q280 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q14 _ (@Tropic.Lin.radd q6 q18 _ _ q47 q17 _
     (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) q14 _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (@Tropic.Op.subRow q6 q14 q17))) _ q279 :); (Tropic.Lin.finish q6 q18 true q14 true (Tropic.Pack.spot (Nat.pow 21 13))
     (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))))) q280 0 (@Tropic.checked q6 q18 _ 21 rfl rfl) q284 :) :); have q287 := (Tropic.Step.cmp_link _ _ _ _ q276
     (Tropic.Step.cmp_z q6 q3 q2 q7 q1) :); have q288 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q286) q287 :); have q289 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) rfl q288 :); have q296 := (fun (q293 : Tropic.Good q6 true true q16) => have q294 := (Tropic.Step.prod_right q6 q13 q16 q17 rfl
     (Tropic.Step.sign_zero _ _ q96 q293) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q286) q287 q294 :) :); have q298 := (fun (q290 : ¬Tropic.Cmp q6 q11 q16 (Scale.R.val (dim X))) => have q291 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q88 q290) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q90 q92) :);
     have q292 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q16 _ (@Tropic.Lin.radd q6 q18 _ _ q90 _ _ q88 q16 _ (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) (@Tropic.Op.subRow q6 q16 _))) _ q291 :);
     (Tropic.Lin.finish q6 q18 true q16 true (Tropic.Pack.spot (Nat.pow 21 19)) (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 17)) (Tropic.Pack.spot
     (Nat.pow 21 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))))) q292 0
     (@Tropic.checked q6 q18 _ 21 rfl rfl) q296 :) :); have q301 := (fun (q299 : Tropic.Good q6 false false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q286) q287 (Tropic.Step.prod_right q6 q13 q16 q17 rfl q299) :);
     have q302 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q298) q301 :); have q303 := (Tropic.Mag.weak _ _ _ _ _ _ q88 _ _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) (@mod_dim _ _ _ _ _ _ _ qi2 X X' a) q302 q106 :);
     have q304 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q289) _ q303 :); have q305 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q304) _ (@Tropic.Mag.plus q6 q18 q41 _ (@Tropic.Mag.plus q6 q18 q41 _
     (@Tropic.Mag.weak q6 q18 q41 q11 q14 _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) q17 _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) (Classical.byContradiction q286) q287 (Tropic.Mag.twoMark q6 q41)) _
     (@Tropic.Mag.weak q6 q18 q41 q11 q16 _ (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) _ _ q88 (Classical.byContradiction q298) q301 (Tropic.Mag.twoMark q6 q41))) _ (@Tropic.Mag.plus q6 q18 q41 _ (@Tropic.Mag.weak q6 q18 q41 q11 q13 _
     (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) q3 _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) q264 q206 (Tropic.Mag.twoMark q6 q41)) _ (@Tropic.Mag.weak q6 q18 q41 q11 q2 _ (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) q14 _
     (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) q276 (Tropic.Step.cmp_z q6 q3 q2 q7 q1) (Tropic.Mag.twoMark q6 q41)))) :); have q306 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) q1 q8 _ q305 (@Tropic.checked q6 q18 _ 21 rfl rfl) :); have q307 := (Tropic.Mag.joinOut _ _ _ _ q306 (@Tropic.Mag.forceOut q6 q18 q41 _ q7 _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) q3 _
     (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) q9 q8 _ (@Tropic.Mag.plus q6 q18 q41 _ (@Tropic.Mag.ofUnit q6 q18 q41 _ q26) _ q44) (@Tropic.checked q6 q18 _ 21 rfl rfl)) :); (Tropic.Mag.finish _ _ q307 :) :);
     have q309 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) q308 :); have q313 := (fun (q275 : ¬Tropic.Cmp q6 q11 q2 q15) => have q310 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q6 q18 12 q15 21 rfl rfl) q275 :); have q311 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q309 (Tropic.Pack.spot (Nat.pow 21 12)) q310 :); (Tropic.Lin.finish q6 q18 false q2 true
     (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.spot (Nat.pow 21 12)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q311) 0
     (@Tropic.checked q6 q18 _ 21 rfl rfl) (Tropic.Step.cmp_z q6 q3 q2 q7 q1) :) :); have q316 := (fun (q274 : Tropic.Good q6 true true q15) => have q314 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxX q6 q2 (Tropic.Op.neg q6 q2)) q274 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q313) (Tropic.Step.cmp_z q6 q3 q2 q7 q1) q314 :) :); have q318 := (fun (q270 : ¬Tropic.Cmp q6 q11 q15 q14) => have q271 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) q270 :); have q272 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q271 2 :); have q273 := (Tropic.Lin.plus _ _ _ _ _ q272 (Tropic.Pack.spot
     (Nat.pow 21 14)) q62 :); (Tropic.Lin.finish q6 q18 true q15 true (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.spot_intro q6 q18 12 q15 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12))
     (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 13))))))) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) 2) (Tropic.Pack.spot (Nat.pow 21 14))))
     (Tropic.Lin.plus _ _ _ _ _ q59 _ q273) 0 (@Tropic.checked q6 q18 _ 21 rfl rfl) q316 :) :); have q319 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q313) (Tropic.Step.cmp_z q6 q3 q2 q7 q1) :); have q322 := (fun
     (q269 : Tropic.Good q6 true true q14) => have q320 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q79) q269 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q318) q319 q320 :) :); have q324 := (fun
     (q265 : ¬Tropic.Cmp q6 q11 q14 q17) => have q266 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) q265 :); have q267 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 16))) q266 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q47 q48) :); have q268 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q14 _
     (@Tropic.Lin.radd q6 q18 _ _ q47 q17 _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) q14 _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (@Tropic.Op.subRow q6 q14 q17))) _ q267 :); (Tropic.Lin.finish q6 q18 true q14 true
     (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))))) q268 0 (@Tropic.checked q6 q18 _ 21 rfl rfl) q322 :) :);
     have q325 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q318) q319 :); have q326 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q324) q325 :); have q327 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) rfl q326 :); have q334 := (fun (q331 : Tropic.Good q6 true true q16) =>
     have q332 := (Tropic.Step.prod_right q6 q13 q16 q17 rfl (Tropic.Step.sign_zero _ _ q96 q331) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q324) q325 q332 :) :); have q336 := (fun (q328 : ¬Tropic.Cmp q6 q11 q16
     (Scale.R.val (dim X))) => have q329 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q88 q328) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17)))
     (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q90 q92) :); have q330 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q16 _ (@Tropic.Lin.radd q6 q18 _ _ q90 _ _ q88 q16 _ (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl)
     (@Tropic.Op.subRow q6 q16 _))) _ q329 :); (Tropic.Lin.finish q6 q18 true q16 true (Tropic.Pack.spot (Nat.pow 21 19)) (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 17)) (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 17))))) q330 0 (@Tropic.checked q6 q18 _ 21 rfl rfl) q334 :) :); have q339 := (fun (q337 : Tropic.Good q6 false false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q324) q325
     (Tropic.Step.prod_right q6 q13 q16 q17 rfl q337) :); have q340 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q336) q339 :); have q341 := (Tropic.Mag.weak _ _ _ _ _ _ q88 _ _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl)
     (@mod_dim _ _ _ _ _ _ _ qi2 X X' a) q340 q106 :); have q342 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q327) _ q341 :); have q343 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q18 q41 _
     (@Tropic.Mag.weak q6 q18 q41 q11 q14 _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) q17 _ (Tropic.spot_intro q6 q18 16 q17 21 rfl rfl) (Classical.byContradiction q324) q325 (Tropic.Mag.twoMark q6 q41)) _
     (@Tropic.Mag.weak q6 q18 q41 q11 q16 _ (Tropic.spot_intro q6 q18 19 q16 21 rfl rfl) _ _ q88 (Classical.byContradiction q336) q339 (Tropic.Mag.twoMark q6 q41))) _ (@Tropic.Mag.plus q6 q18 q41 _ (@Tropic.Mag.weak q6 q18 q41 q11 q13 _
     (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) q3 _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) q264 q206 (Tropic.Mag.twoMark q6 q41)) _ (@Tropic.Mag.plus q6 q18 q41 _ (@Tropic.Mag.weak q6 q18 q41 q11 q2 _
     (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) q15 _ (Tropic.spot_intro q6 q18 12 q15 21 rfl rfl) (Classical.byContradiction q313) (Tropic.Step.cmp_z q6 q3 q2 q7 q1) (Tropic.Mag.twoMark q6 q41)) _ (@Tropic.Mag.weak q6 q18 q41 q11 q15 _
     (Tropic.spot_intro q6 q18 12 q15 21 rfl rfl) q14 _ (Tropic.spot_intro q6 q18 13 q14 21 rfl rfl) (Classical.byContradiction q318) q319 (Tropic.Mag.twoMark q6 q41)))) :); have q344 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q44 _ q342) _ q343 :); have q345 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 10 q2 21 rfl rfl) q1 q8 _ q344
     (@Tropic.checked q6 q18 _ 21 rfl rfl) :); have q346 := (Tropic.Mag.joinOut _ _ _ _ q345 (@Tropic.Mag.forceOut q6 q18 q41 _ q7 _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) q3 _ (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) q9 q8 _
     (@Tropic.Mag.plus q6 q18 q41 _ (@Tropic.Mag.ofUnit q6 q18 q41 _ q26) _ q44) (@Tropic.checked q6 q18 _ 21 rfl rfl)) :); (Tropic.Mag.finish _ _ q346 :) :); have q348 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
     (Tropic.spot_intro q6 q18 2 q3 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) q347 (Tropic.Step.cmp_z _ _ _ _ q9) :); have q349 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q18 3 q13 21 rfl rfl) _ _
     (Tropic.spot_intro q6 q18 0 q12 21 rfl rfl) q263 q206 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q350 := (Tropic.Mag.plus _ _ _ _ q177 _ (Tropic.Mag.plus _ _ _ _ q348 _ q349) :); have q352 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q18 0 q12 21 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 21 rfl rfl) q37 (Tropic.Step.cmp_link _ q11 _ _ q263 q206) _ q350 q351 :); (Tropic.Mag.finish _ _ q352 :)
   exact Classical.byContradiction q353)

theorem mod_vol (k : t.Speed := t.fast) : t.r.Mod (a.vol k) := by
  unfold vol d
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := clip a ⊤ k
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Op.sub q5 (Scale.R.val (mark a ⊤)) (Scale.R.val q2)
   have q7 := Tropic.Op.subRow q5 (max (Scale.R.val q2) 0) (Scale.R.val q2)
   let q8 := Scale.R.val q2 - Scale.R.val (clip a ⊥ k)
   let q9 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.R.val (mark a ⊤)) fun h => q6)) (Tropic.fork q5 5
     (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 (max (Scale.R.val q2) 0) (Scale.R.val q2)) fun h => Scale.R.val q2) (Tropic.fork q5 6 (fun h => max (Scale.R.val q2) 0) fun h => Scale.R.val (clip a ⊥ k))) }
   have q10 := Tropic.spot_intro q5 q9 4 (Tropic.Op.sub q5 (max (Scale.R.val q2) 0) (Scale.R.val q2)) 11 rfl rfl
   have q11 := Tropic.spot_intro q5 q9 5 (Scale.R.val q2) 11 rfl rfl
   have q12 := Tropic.spot_intro q5 q9 6 (max (Scale.R.val q2) 0) 11 rfl rfl
   have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q7)
   have q14 := Tropic.spot_intro q5 q9 2 (Scale.R.val (mark a ⊤)) 11 rfl rfl
   have q15 := Tropic.Op.subRow q5 (Scale.R.val (mark a ⊤)) (Scale.R.val q2)
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 3 q6 11 rfl rfl) _ _ q11 _ _ q14 q15
   have q17 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q16)
   have q19 := Tropic.spot_intro q5 q9 0 (Tropic.Step.one q5) 11 rfl rfl
   let q23 := Tropic.Step.two q5
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q8 _ (Tropic.spot_intro q5 q9 1 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 7 _ 11 rfl rfl) _ _ q11 (@Tropic.Op.subRow q5 _ _))) _
     (@Tropic.Lin.rzNeg q5 q9 _ q16)
   have q25 := Tropic.spot_intro q5 q9 7 (Scale.R.val (clip a ⊥ k)) 11 rfl rfl
   have q44 := Tropic.Op.maxX q5 (Scale.R.val q2) (Tropic.Step.zero q5)
   have q55 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
   have q57 := fun (q1 : ¬Scale.Mod t.r (Scale.R.val (q2 - clip a ⊥ k))) => have q20 := (Tropic.Step.cmp_z q5 (Scale.v t.r) q8 (Tropic.Step.one q5) q1 :); have q21 := (Tropic.Step.cmp_link q5 (Scale.v G) q8 (Tropic.Step.one q5)
     (@Scale.R.mod G (q2 - clip a ⊥ k)) q20 :); have q28 := (fun (q26 : Tropic.Cmp q5 q23 q8 (Scale.R.val (clip a ⊥ k))) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q5 q9 1 q8 11 rfl rfl) q1 q21 _
     (@Tropic.Mag.plus q5 q9 _ _ (@Tropic.Mag.weak q5 q9 _ _ _ _ q25 _ _ q19 (@clip_bot_mod G κC C κH H t W X X' a qi1 qi2 k) (@Tropic.Step.cmp_link q5 q23 q8 _ q26 q20) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q9 _ q23 q8 _
     (Tropic.spot_intro q5 q9 1 q8 11 rfl rfl) _ _ q25 q26 q20 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q9 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :); have q29 := (Tropic.Lin.plus q5 q9 false q8 (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Lin.ofZero _ _ false q8 _ q24) (Tropic.Pack.spot (Nat.pow 11 7))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q25 q28) :); have q32 := (fun (q30 : Tropic.Cmp q5 q23 q8 (Scale.R.val (mark a ⊤))) => have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q5 q9 1 q8 11 rfl rfl) q1 q21 _
     (@Tropic.Mag.plus q5 q9 _ _ (@Tropic.Mag.weak q5 q9 _ _ _ _ q14 _ _ q19 (@mark_top _ _ _ _ _ _ _ qi2 X X' a) (@Tropic.Step.cmp_link q5 q23 q8 _ q30 q20) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q9 _ q23 q8 _
     (Tropic.spot_intro q5 q9 1 q8 11 rfl rfl) _ _ q14 q30 q20 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q9 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :) :); have q36 := (fun (q22 : ¬Tropic.Cmp q5 q23 q8 q6) =>
     have q33 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q9 3 q6 11 rfl rfl) q22 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
     (Tropic.Lin.ofSmall _ _ false _ true _ _ q14 q32) (Tropic.Pack.spot (Nat.pow 11 3)) q33 :); (Tropic.Lin.finish q5 q9 false q8 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q9 1 q8 11 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q34) 0 (@Tropic.checked q5 q9 _ 11 rfl rfl) q20 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q36) q20 :); have q42 := (fun (q18 : Tropic.Promo q5 true q6 (max (Scale.R.val q2) 0)) => have q38 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q18) q37 :);
     have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q19 (@clip_upper _ _ _ _ _ _ _ X X' a qi1 qi2 ⊤ k) q38 (Tropic.Mag.rootMark q5 (Scale.v t.r)) :); have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.plus q5 q9 _ _
     (@Tropic.Mag.weak q5 q9 _ q23 q8 _ (Tropic.spot_intro q5 q9 1 q8 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q9 3 q6 11 rfl rfl) (Classical.byContradiction q36) q20 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q9 _ q23 q6 _
     (Tropic.spot_intro q5 q9 3 q6 11 rfl rfl) _ _ q12 (Tropic.Step.promo_cmp _ _ _ _ q18) q37 (@Tropic.Mag.twoMark q5 _))) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q5 q9 1 q8 11 rfl rfl) q1 q21 _ q40
     (@Tropic.checked q5 q9 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :) :); have q43 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q12 q42) :); have q49 := (fun
     (q46 : Tropic.Good q5 true false q6) => have q47 := (Tropic.Step.sign_zero _ _ q46 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ _) (@Iff.mp _ _ (@RTrop.le G _ q2) (@mark_le_clip G κC C κH H t W X X' a qi1 _ k))) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q20 q47 :) :); have q51 := (fun (q3 : ¬Tropic.Promo q5 false q6 (Scale.R.val (mark a ⊤))) => have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4))
     (Tropic.Lin.ofGood _ _ true q6 false _ _ q10 q44) (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q3) :); (Tropic.Lin.finish q5 q9 true q6 false (Tropic.Pack.spot (Nat.pow 11 3))
     (@Tropic.spot_intro q5 _ 3 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q45) 0 (@Tropic.checked q5 q9 _ 11 rfl rfl) q49 :) :);
     have q52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q19 (@mark_top _ _ _ _ _ _ _ qi2 X X' a) (Tropic.Step.cmp_link _ q23 _ _ q52 q37) (Tropic.Mag.rootMark q5
     (Scale.v t.r)) :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q5 q9 _ _ (@Tropic.Mag.weak q5 q9 _ q23 q8 _ (Tropic.spot_intro q5 q9 1 q8 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q9 3 q6 11 rfl rfl)
     (Classical.byContradiction q36) q20 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q9 _ q23 q6 _ (Tropic.spot_intro q5 q9 3 q6 11 rfl rfl) _ _ q14 q52 q37 (@Tropic.Mag.twoMark q5 _))) :);
     have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q5 q9 1 q8 11 rfl rfl) q1 q21 _ q54 q55 :); (Tropic.Mag.finish _ _ q56 :)
   exact Classical.byContradiction q57)

theorem mod_clip (U : X.Sub) (k : t.Speed) : t.h.Mod (a.clip U k) := by
  have h := a.mod_d U k
  unfold d at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (clip a U k)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   let q8 := Tropic.Step.two q4
   let q9 := Scale.R.val (clip a ⊥ k)
   let q10 := q2 - q9
   let q11 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => q10)) (Tropic.fork q4 3 (fun h => q9) (Tropic.fork q4 4 (fun h => Scale.v t.h) fun h =>
     Tropic.Step.cost q4 (Scale.v t.h))) }
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 2 q10 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q9 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q2 7 rfl rfl) (Tropic.Op.subRow q4 q2 q9)
   have q13 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q12)
   let q16 := Tropic.Mag.join q4 (Scale.v t.h) (Scale.v t.r)
   have q17 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q16)
   have q21 := Tropic.spot_intro q4 q11 4 (Scale.v t.h) 7 rfl rfl
   have q22 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v t.r) (Scale.v t.h) q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_r G t)))
   have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q11 0 q5 7 rfl rfl)
   have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q23) _ (@Tropic.Mag.plus q4 q11 q16 _ (@Tropic.Mag.marked q4 q11 q16 _ _ (@Tropic.spot_intro q4 q11 5 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 q16 _ _
     (Tropic.Mag.rootMark q4 q16))) _ (@Tropic.Mag.weak q4 q11 q16 q8 _ _ q21 _ _ (@Tropic.spot_intro q4 q11 5 _ 7 rfl rfl) (@Tropic.Step.cost_lb q4 _) (@Tropic.Step.cmp_z q4 _ _ q5 q22) (Tropic.Mag.twoMark q4 q16)))
   have q36 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q38 := fun (q1 : ¬Scale.Mod t.h q2) => have q6 := (Tropic.Step.cmp_link q4 (Scale.v G) q2 q5 (@Scale.R.mod G (clip a U k)) (Tropic.Step.cmp_z q4 (Scale.v t.h) q2 q5 q1) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 0 q5 7 rfl rfl) _ _ q21 q22 q6 _ q24 (@Tropic.checked q4 q11 _ 7 rfl rfl) :); have q27 := (fun (q14 : Tropic.Cmp q4 q8 q2 q9) => have q15 := (Tropic.Step.cmp_link _ _ _ _ q14 (Tropic.Step.cmp_z q4
     (Scale.v t.h) q2 q5 q1) :); have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 3 q9 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 7 rfl rfl) (@clip_bot_mod _ _ _ _ _ _ _ X X' a qi1 qi2 k) q15 q17 :);
     have q19 := (Tropic.Mag.weak q4 q11 q16 q8 q2 (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q4 q11 1 q2 7 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q4 q11 3 q9 7 rfl rfl) q14 (Tropic.Step.cmp_z q4
     (Scale.v t.h) q2 q5 q1) (Tropic.Mag.twoMark q4 q16) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q11 0 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q2 7 rfl rfl) q1 q6 _ (Tropic.Mag.plus _ _ _ _ q18 _ q19)
     (@Tropic.checked q4 q11 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q25) :) :); have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 3 q9 7 rfl rfl) q27 :); have q32 := (fun
     (q7 : ¬Tropic.Cmp q4 q8 q2 q10) => have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 2 q10 7 rfl rfl) q7 :); have q30 := (Tropic.Lin.plus q4 q11 false q2 (Tropic.Pack.spot (Nat.pow 7 3)) q28
     (Tropic.Pack.spot (Nat.pow 7 2)) q29 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q4 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q30) 0 (@Tropic.checked q4 q11 _ 7 rfl rfl) (Tropic.Step.cmp_z q4
     (Scale.v t.h) q2 q5 q1) :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z q4 (Scale.v t.h) q2 q5 q1) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 2 q10 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q5 7 rfl rfl) h q33 (Tropic.Mag.rootMark q4 (Scale.v t.h)) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q2 7 rfl rfl) _ _
     (Tropic.spot_intro q4 q11 2 q10 7 rfl rfl) (Classical.byContradiction q32) (Tropic.Step.cmp_z q4 (Scale.v t.h) q2 q5 q1) (Tropic.Mag.twoMark q4 (Scale.v t.h)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q11 0 q5 7 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q2 7 rfl rfl) q1 q6 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) q36 :); (Tropic.Mag.finish _ _ q37 :)
   exact Classical.byContradiction q38)

theorem mod_pole (f : X ⟶ₕ Y) (k : t.Speed := t.fast) : t.h.Mod (a.pole b f k) := by
  unfold pole
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := d (prod a b) f.graph k
   let q3 := vol a k - q2
   have q4 := @mod_d _ _ _ _ _ _ _ (Obj.prod X Y) (fun p => Obj.prod (X' p) (Y' p)) (prod a b) qi1 qi2 f.graph k
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := Scale.R.val (vol a k)
   let q10 := Scale.R.val q2
   let q11 := q9 - q10
   let q12 := Tropic.Step.one q7
   let q13 := Scale.v t.h
   let q14 : (Tropic.Basis q7) := { base := 7, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q12) (Tropic.fork q7 1 (fun h => q11) fun h => q10)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q13) fun h =>
     Tropic.Step.cost q7 q13)) }
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 1 q11 7 rfl rfl) _ _ (Tropic.spot_intro q7 q14 2 q10 7 rfl rfl) _ _ (Tropic.spot_intro q7 q14 3 q9 7 rfl rfl) (Tropic.Op.subRow q7 q9 q10)
   have q16 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzNeg _ _ _ q15)
   let q20 := Tropic.Mag.join q7 q13 (Scale.v t.r)
   have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q20)
   have q25 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v t.r) q13 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_r G t)))
   have q26 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q14 0 q12 7 rfl rfl)
   have q27 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q26) _ (@Tropic.Mag.plus q7 q14 q20 _ (@Tropic.Mag.marked q7 q14 q20 q13 _ (@Tropic.spot_intro q7 q14 5 _ 7 rfl rfl) (@Tropic.Mag.leftMark q7 q20 q13 _
     (Tropic.Mag.rootMark q7 q20))) _ (@Tropic.Mag.weak q7 q14 q20 q8 q13 _ (Tropic.spot_intro q7 q14 4 q13 7 rfl rfl) _ _ (@Tropic.spot_intro q7 q14 5 _ 7 rfl rfl) (@Tropic.Step.cost_lb q7 q13) (@Tropic.Step.cmp_z q7 _ q13 q12 q25)
     (Tropic.Mag.twoMark q7 q20)))
   have q39 := Tropic.checked q7 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q41 := fun (q1 : ¬Scale.Mod t.h (Scale.R.val q3)) => have q18 := (@Tropic.Step.cmp_link.{0} q7 (Scale.v G) q11 q12 (@Scale.R.mod G q3) (Tropic.Step.cmp_z q7 q13 q11 q12 q1) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q14 0 q12 7 rfl rfl) _ _ (Tropic.spot_intro q7 q14 4 q13 7 rfl rfl) q25 q18 _ q27 (@Tropic.checked q7 q14 _ 7 rfl rfl) :); have q30 := (fun (q17 : Tropic.Cmp q7 q8 q11 q9) =>
     have q19 := (Tropic.Step.cmp_link _ _ _ _ q17 (Tropic.Step.cmp_z q7 q13 q11 q12 q1) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q14 3 q9 7 rfl rfl) _ _ (Tropic.spot_intro q7 q14 0 q12 7 rfl rfl)
     (@mod_vol _ _ _ _ _ _ _ X X' a qi1 qi2 k) q19 q21 :); have q23 := (Tropic.Mag.weak q7 q14 q20 q8 q11 (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q7 q14 1 q11 7 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 7 3))
     (Tropic.spot_intro q7 q14 3 q9 7 rfl rfl) q17 (Tropic.Step.cmp_z q7 q13 q11 q12 q1) (Tropic.Mag.twoMark q7 q20) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q14 0 q12 7 rfl rfl) _ _
     (Tropic.spot_intro q7 q14 1 q11 7 rfl rfl) q1 q18 _ (Tropic.Mag.plus _ _ _ _ q22 _ q23) (@Tropic.checked q7 q14 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q28) :) :);
     have q31 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q14 3 q9 7 rfl rfl) q30 :); have q35 := (fun (q5 : ¬Tropic.Cmp q7 q8 q11 q10) => have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q7 q14 2 q10 7 rfl rfl) q5 :); have q33 := (Tropic.Lin.plus q7 q14 false q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q31 (Tropic.Pack.spot (Nat.pow 7 2)) q32 :); (Tropic.Lin.finish _ _ _ _ true _
     (@Tropic.spot_intro q7 _ 1 q11 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q33) 0 (@Tropic.checked q7 q14 _ 7 rfl rfl) (Tropic.Step.cmp_z q7 q13 q11 q12 q1) :) :); have q36 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q35) (Tropic.Step.cmp_z q7 q13 q11 q12 q1) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q14 2 q10 7 rfl rfl) _ _ (Tropic.spot_intro q7 q14 0 q12 7 rfl rfl) q4 q36
     (Tropic.Mag.rootMark q7 q13) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q14 1 q11 7 rfl rfl) _ _ (Tropic.spot_intro q7 q14 2 q10 7 rfl rfl) (Classical.byContradiction q35) (Tropic.Step.cmp_z q7 q13 q11 q12 q1)
     (Tropic.Mag.twoMark q7 q13) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q14 0 q12 7 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 q11 7 rfl rfl) q1 q18 _ (Tropic.Mag.plus _ _ _ _ q37 _ q38) q39 :);
     (Tropic.Mag.finish _ _ q40 :)
   exact Classical.byContradiction q41)

omit [C.Compact] [W.Sound] in
set_option maxHeartbeats 4000000 in
/-- A common upper bound. -/
def cap : G.R := a.clip ⊥ ⟨0, le_rfl, by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := Scale.v t.h
                                          let q3 := Scale.res G q2
                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                          let q7 := Tropic.Step.one q6
                                          have q8 := @Iff.mp _ (¬Tropic.Cmp q6 q2 (Scale.v G) q7) (Iff.refl (¬Grow q2 (Scale.v G) 1)) (@And.right _ _ (@And.right _ _ (@Roof.gaps_r G t)))
                                          let q10 := Scale.R.val q3
                                          let q14 := Tropic.Mag.join q6 q2 (Scale.v G)
                                          have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q14)
                                          let q16 := q2 - q10
                                          have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q18 := Tropic.Op.sub q6 2 q2
                                          let q19 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q16) fun h => q7) (Tropic.fork q6 2 (fun h => q2) fun h => q18)) (Tropic.fork q6 5
                                            (Tropic.fork q6 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q6 (Scale.v G)) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q2) (Tropic.fork q6 7 (fun h => q10) fun h => 2))) }
                                          have q20 := Tropic.spot_intro q6 q19 5 (Tropic.Step.cost q6 (Scale.v G)) 15 rfl rfl
                                          have q21 := Tropic.spot_intro q6 q19 4 (Scale.v G) 15 rfl rfl
                                          let q22 := Tropic.Step.two q6
                                          have q23 := Tropic.Mag.weak _ _ _ q22 _ _ q21 _ _ q20 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q6 q14)
                                          have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q20 q15) _ q23
                                          have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 15 rfl rfl))) _ q24
                                          have q27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl)
                                          have q28 := Tropic.spot_intro q6 q19 6 (Tropic.Step.cost q6 q2) 15 rfl rfl
                                          have q29 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q14)
                                          have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.r) q2 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_r G t)))
                                          have q31 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q6 q14)
                                          have q32 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q28 q29) _ q31
                                          have q33 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q27) _ q32
                                          have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q19 0 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 7 q10 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl)
                                            (Tropic.Op.subRow q6 q2 q10)
                                          have q41 := Tropic.Lin.rzPlus _ _ _ q40 _ (@Tropic.Lin.rzPlus q6 q19 _ (@Tropic.Lin.rscale q6 q19 _ _ (@Tropic.spot_intro q6 q19 8 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) 1 2
                                            (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q19 q18 _ (@Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) q2 _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) _ _
                                            (@Tropic.spot_intro q6 q19 8 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q2)))
                                          have q44 := fun (q42 : ¬Tropic.Good q6 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q42)
                                          have q45 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) (Classical.byContradiction q44)
                                          have q46 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q45 2
                                          have q47 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q41) _ q46
                                          have q49 := @Iff.mp _ (Tropic.Good q6 true true q18) (Tropic.Op.leSub q6 2 q2) (Scale.two_le t.h)
                                          have q50 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) q49
                                          have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.rscale q6 q19 _ _ (@Tropic.spot_intro q6 q19 8 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) 1 2
                                            (@Tropic.Op.castRow q6 2))) _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q18 _ (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) q2 _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) _ _
                                            (@Tropic.spot_intro q6 q19 8 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q2)))
                                          have q75 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) (Classical.byContradiction q44)
                                          have q76 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q75 2
                                          have q77 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q18 _ q41) _ q76
                                          have q86 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                          have q88 := fun (q1 : ¬0 ≤ q3) => have q12 := (fun (q9 : Tropic.Good q6 false false q10) => have q11 := (@Iff.mpr _ (Tropic.Good q6 true false q10) (@RTrop.le G 0 q3)
                                            (Tropic.Step.of_zero q6 q10 false q9) :); (q1 q11 :) :); have q13 := (Tropic.Step.cmp_link q6 (Scale.v G) q10 q7 (@Scale.R.mod G q3) q12 :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                            (@Tropic.spot_intro q6 _ 1 q7 15 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 15 rfl rfl) q8 q13 _ q25 (@Tropic.checked q6 q19 _ 15 rfl rfl) :); have q36 := (fun (q4 : ¬Tropic.Cmp q6
                                            (Scale.v G) q2 q7) => have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) q4 q13 _ q33
                                            (@Tropic.checked q6 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q34) :) :); have q37 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
                                            (Classical.byContradiction q36) :); have q38 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q16) (@Iff.refl _) q37 :); have q53 := (fun (q52 : Tropic.Good q6 true false q10) => q1 (@Iff.mpr _ _
                                            (@RTrop.le G 0 q3) q52) :); have q55 := (fun (q39 : ¬Tropic.Promo q6 true q10 q16) => have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q16 15 rfl rfl) q39 :);
                                            have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q50 :); (Tropic.Lin.finish q6 q19 true q10 false
                                            (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q6 q19 7 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 8)) 1)
                                            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q51) 0 (@Tropic.checked q6 q19 _ 15 rfl rfl) q53 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _
                                            (Classical.byContradiction q55) :); have q57 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) q30 q13 :);
                                            have q62 := (fun (q60 : Tropic.Cmp q6 q22 q2 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 q19 _ _ q7 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q2 _
                                            (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) q30 q13 _ (@Tropic.Mag.weak q6 q19 _ q22 q2 _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q60
                                            (Tropic.Step.cmp_z _ _ _ _ q30) (@Tropic.Mag.twoMark q6 _)) (@Tropic.checked q6 q19 _ 15 rfl rfl)) :); have q63 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                            (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q62 :); have q64 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q63 2 :); have q69 := (fun
                                            (q58 : ¬Tropic.Cmp q6 q22 q2 q18) => have q65 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) q58 :); have q66 := (Tropic.Lin.plus _ _ _ _ _ q64
                                            (Tropic.Pack.spot (Nat.pow 15 3)) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q59) _ q66 :); (Tropic.Lin.finish q6 q19 false q2 true (Tropic.Pack.spot
                                            (Nat.pow 15 2)) (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 8)) 1)
                                            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                                            (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot
                                            (Nat.pow 15 3)))) q67 0 (@Tropic.checked q6 q19 _ 15 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q30) :) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) _ _
                                            (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                            have q72 := (Tropic.Lin.ofGood _ _ true q18 true _ _ (Tropic.spot_intro q6 q19 7 q10 15 rfl rfl) (Tropic.Step.sign_cover _ _ q53) :); have q80 := (fun (q78 : Tropic.Good q6 true false q18) =>
                                            Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Step.sign_zero _ _ q78 q49) :); have q82 := (fun (q71 : ¬Tropic.Cmp q6 q22 q18 q16) =>
                                            have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 0 q16 15 rfl rfl) q71 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 15 7))) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q73 :); (Tropic.Lin.finish q6 q19 true q18 false (Tropic.Pack.spot (Nat.pow 15 3))
                                            (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
                                            (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 8)) 1) (Tropic.Pack.swap
                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q74) 0 (@Tropic.checked q6 q19 _ 15 rfl rfl) q80 :) :); have q83 := (Tropic.Step.cmp_link _ _ _ _
                                            (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q30) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) _ _
                                            (Tropic.spot_intro q6 q19 0 q16 15 rfl rfl) (Classical.byContradiction q82) q83 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q85 := (Tropic.Mag.plus _ _ _ _ q57 _
                                            (Tropic.Mag.plus _ _ _ _ q70 _ q84) :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q38
                                            (Tropic.Step.cmp_link _ q22 _ _ q56 q12) _ q85 q86 :); (Tropic.Mag.finish _ _ q87 :)
                                          exact Classical.byContradiction q88)⟩

theorem mod_cap : t.r.Mod a.cap := a.clip_bot_mod _

omit [W.Sound] in
set_option maxHeartbeats 4000000 in
theorem mark_le_cap (U : X.Sub) : a.mark U ≤ a.cap := by
  unfold cap
  simpa using a.le_clip ⊥ U ⟨0, le_rfl, by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := Scale.v t.h
                                            let q3 := Scale.res G q2
                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                            let q7 := Tropic.Step.one q6
                                            have q8 := @Iff.mp _ (¬Tropic.Cmp q6 q2 (Scale.v G) q7) (Iff.refl (¬Grow q2 (Scale.v G) 1)) (@And.right _ _ (@And.right _ _ (@Roof.gaps_r G t)))
                                            let q10 := Scale.R.val q3
                                            let q14 := Tropic.Mag.join q6 q2 (Scale.v G)
                                            have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q14)
                                            let q16 := q2 - q10
                                            have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q18 := Tropic.Op.sub q6 2 q2
                                            let q19 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q16) fun h => q7) (Tropic.fork q6 2 (fun h => q2) fun h => q18))
                                                                               (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q6 (Scale.v G)) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q2)
                                              (Tropic.fork q6 7 (fun h => q10) fun h => 2))) }
                                            have q20 := Tropic.spot_intro q6 q19 5 (Tropic.Step.cost q6 (Scale.v G)) 15 rfl rfl
                                            have q21 := Tropic.spot_intro q6 q19 4 (Scale.v G) 15 rfl rfl
                                            let q22 := Tropic.Step.two q6
                                            have q23 := Tropic.Mag.weak _ _ _ q22 _ _ q21 _ _ q20 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q6 q14)
                                            have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q20 q15) _ q23
                                            have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 15 rfl rfl))) _ q24
                                            have q27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl)
                                            have q28 := Tropic.spot_intro q6 q19 6 (Tropic.Step.cost q6 q2) 15 rfl rfl
                                            have q29 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q14)
                                            have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v t.r) q2 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_r G t)))
                                            have q31 := Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q6 q14)
                                            have q32 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q28 q29) _ q31
                                            have q33 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q27) _ q32
                                            have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q19 0 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 7 q10 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl)
                                              (Tropic.Op.subRow q6 q2 q10)
                                            have q41 := Tropic.Lin.rzPlus _ _ _ q40 _ (@Tropic.Lin.rzPlus q6 q19 _ (@Tropic.Lin.rscale q6 q19 _ _ (@Tropic.spot_intro q6 q19 8 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) 1 2
                                              (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q19 q18 _ (@Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) q2 _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) _ _
                                              (@Tropic.spot_intro q6 q19 8 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q2)))
                                            have q44 := fun (q42 : ¬Tropic.Good q6 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q42)
                                            have q45 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) (Classical.byContradiction q44)
                                            have q46 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q45 2
                                            have q47 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q41) _ q46
                                            have q49 := @Iff.mp _ (Tropic.Good q6 true true q18) (Tropic.Op.leSub q6 2 q2) (Scale.two_le t.h)
                                            have q50 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) q49
                                            have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.rscale q6 q19 _ _ (@Tropic.spot_intro q6 q19 8 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) 1 2
                                              (@Tropic.Op.castRow q6 2))) _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 q18 _ (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) q2 _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) _ _
                                              (@Tropic.spot_intro q6 q19 8 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q2)))
                                            have q75 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) (Classical.byContradiction q44)
                                            have q76 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q75 2
                                            have q77 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q18 _ q41) _ q76
                                            have q86 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                            have q88 := fun (q1 : ¬0 ≤ q3) => have q12 := (fun (q9 : Tropic.Good q6 false false q10) => have q11 := (@Iff.mpr _ (Tropic.Good q6 true false q10) (@RTrop.le G 0 q3)
                                              (Tropic.Step.of_zero q6 q10 false q9) :); (q1 q11 :) :); have q13 := (Tropic.Step.cmp_link q6 (Scale.v G) q10 q7 (@Scale.R.mod G q3) q12 :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                              (@Tropic.spot_intro q6 _ 1 q7 15 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 15 rfl rfl) q8 q13 _ q25 (@Tropic.checked q6 q19 _ 15 rfl rfl) :); have q36 := (fun (q4 : ¬Tropic.Cmp q6
                                              (Scale.v G) q2 q7) => have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) q4 q13 _ q33
                                              (@Tropic.checked q6 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q34) :) :); have q37 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
                                              (Classical.byContradiction q36) :); have q38 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q16) (@Iff.refl _) q37 :); have q53 := (fun (q52 : Tropic.Good q6 true false q10) => q1 (@Iff.mpr _ _
                                              (@RTrop.le G 0 q3) q52) :); have q55 := (fun (q39 : ¬Tropic.Promo q6 true q10 q16) => have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q16 15 rfl rfl) q39 :);
                                              have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q50 :);
                                              (Tropic.Lin.finish q6 q19 true q10 false (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q6 q19 7 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q51) 0
                                              (@Tropic.checked q6 q19 _ 15 rfl rfl) q53 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55) :); have q57 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
                                              (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) q30 q13 :); have q62 := (fun (q60 : Tropic.Cmp q6 q22 q2 q7) => Tropic.Mag.finish _ _
                                              (@Tropic.Mag.forceOut q6 q19 _ _ q7 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q2 _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) q30 q13 _ (@Tropic.Mag.weak q6 q19 _ q22 q2 _
                                              (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q60 (Tropic.Step.cmp_z _ _ _ _ q30) (@Tropic.Mag.twoMark q6 _))
                                              (@Tropic.checked q6 q19 _ 15 rfl rfl)) :); have q63 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q62 :); have q64 := (Tropic.Lin.times _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q63 2 :); have q69 := (fun (q58 : ¬Tropic.Cmp q6 q22 q2 q18) => have q65 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                              (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) q58 :); have q66 := (Tropic.Lin.plus _ _ _ _ _ q64 (Tropic.Pack.spot (Nat.pow 15 3)) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ _
                                              (Tropic.Lin.ofZero _ _ false q2 _ q59) _ q66 :); (Tropic.Lin.finish q6 q19 false q2 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))))
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))))
                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 3)))) q67 0 (@Tropic.checked q6 q19 _ 15 rfl rfl)
                                              (Tropic.Step.cmp_z _ _ _ _ q30) :) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 2 q2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl)
                                              (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q72 := (Tropic.Lin.ofGood _ _ true q18 true _ _
                                              (Tropic.spot_intro q6 q19 7 q10 15 rfl rfl) (Tropic.Step.sign_cover _ _ q53) :); have q80 := (fun (q78 : Tropic.Good q6 true false q18) => Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Step.sign_zero _ _ q78 q49) :); have q82 := (fun (q71 : ¬Tropic.Cmp q6 q22 q18 q16) =>
                                              have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 0 q16 15 rfl rfl) q71 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 15 7))) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q73 :); (Tropic.Lin.finish q6 q19 true q18 false (Tropic.Pack.spot (Nat.pow 15 3))
                                              (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
                                              (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 8)) 1) (Tropic.Pack.swap
                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q74) 0 (@Tropic.checked q6 q19 _ 15 rfl rfl) q80 :) :); have q83 := (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q69) (Tropic.Step.cmp_z _ _ _ _ q30) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 3 q18 15 rfl rfl) _ _
                                              (Tropic.spot_intro q6 q19 0 q16 15 rfl rfl) (Classical.byContradiction q82) q83 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q85 := (Tropic.Mag.plus _ _ _ _ q57 _
                                              (Tropic.Mag.plus _ _ _ _ q70 _ q84) :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q7 15 rfl rfl) q38
                                              (Tropic.Step.cmp_link _ q22 _ _ q56 q12) _ q85 q86 :); (Tropic.Mag.finish _ _ q87 :)
                                            exact Classical.byContradiction q88)⟩

omit [W.Sound] in
theorem clip_le_cap (U : X.Sub) (k : t.Speed) : a.clip U k ≤ a.cap := by
  obtain ⟨V,h⟩ := a.best U k
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Scale.instIsStrictOrderedRingR G
   let q3 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q2 }
   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Scale.R G) q3) (@Cash.Proof.azl (Scale.R G) q3 Cash.Proof.z)
   have q5 := @Cash.Proof.azr (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k.rate 1 Cash.Proof.eps))
   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 k.rate) q4 q5
   have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Roof.Speed.nonneg G t k)
   have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) q4 (@Cash.Proof.azr _ _ _)) (@Sub.delta_nonneg G κC C X U V)
   let q9 := Cash.Proof.pre (Sub.delta U V) 1 Cash.Proof.eps
   have q10 := Cash.Proof.preL k.rate _ _ _ 1 (@Cash.Proof.epsL (Scale.R G) q3 q9)
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
   have q12 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre (cap a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (cap a)) q12
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (clip a U k)) q13 (@Cash.Proof.aj _ _ _ _)
   let q16 := Cash.Proof.pre (mark a V) 1 Cash.Proof.eps
   have q17 := @Cash.Proof.cLeaf (Scale.R G) q3 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (mark a V)) q17
   have q19 := @Cash.Proof.ajs (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (cap a) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
   have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (cap a)) q18 q19
   have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 (@mark_le_cap _ _ _ κH H t W X X' a qi1 V)
   have q23 := @Cash.Proof.normAtom (Scale.R G) q3 (Sub.delta U V)
   have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 k.rate) q23 q11
   have q25 := @Cash.Proof.cLeaf (Scale.R G) q3 (Cash.Proof.pre k.rate 1 q9) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre k.rate 1 q9)
   have q27 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) q26
   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (mark a V)) (Cash.Proof.normNeg _ _ _ q24 q25) q27
   let q29 := Cash.Proof.pre (clip a U k) 1 Cash.Proof.eps
   have q30 := @Cash.Proof.cLeaf (Scale.R G) q3 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Scale.R G) q3 (clip a U k)) q30
   have q32 := @Cash.Proof.ajs (Scale.R G) q3 q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
   have q33 := @Cash.Proof.aj (Scale.R G) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q26)
   have q34 := Cash.Proof.normSub _ _ _ _ _ q28 q31 (Cash.Proof.left1 _ _ _ _ _ q32 q33)
   have q35 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q34 (Best.clip h)
   have q38 := fun (q1 : ¬clip a U k ≤ cap a) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (Cash.Proof.negLE _ _ _ q1) :); have q22 := (Cash.Proof.hadd _ _ _ _ _ q15 q21 (@Cash.Proof.both _ _ _ _ _ _ _ _ _
     (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)) :); have q36 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q22 q35 (@Cash.Proof.both _ _ _ _ _ _ _ q26 q26 (@Cash.Proof.cLeaf _ _ q16 _ _ rfl)
     (@Cash.Proof.right0 _ _ _ q26 _ _ q26 q30 (@Cash.Proof.azl _ _ q26)) (@Cash.Proof.azl _ _ q26)) :); have q37 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q7 q8 q11) q36 q25 :);
     (Cash.Proof.hfalse q37 :)
   exact Classical.byContradiction q38)

theorem d_le_cap (U : X.Sub) (k : t.Speed := t.fast) : a.d U k ≤ a.cap :=
  (sub_le_self _ (a.clip_bot_nonneg k)).trans (a.clip_le_cap U k)

omit [W.Sound] in
set_option maxHeartbeats 20000000 in
theorem legal_cap : Legal (@cap G _ C _ H t W) := by unfold cap; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                       (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_clip J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                          (plot_id J_2) :) :) :) :) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) a_2 :) (Plot.app (Sub.legal_bot J_2) (Plot.app
                                                          (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :)
                                                          (legal_auto { rate := 0, nonneg := cap._proof_1, le := Roof.fast._proof_1 t } J_2) :)

namespace Best
variable {a} {U V : X.Sub} {k : t.Speed}

theorem affordable (h : a.Best U V k) : t.h.Mod (a.mark V) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (mark a V)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.v t.h
   let q6 := Tropic.Step.one q4
   let q9 := Tropic.Step.two q4
   let q10 := Scale.R.val (Bundle.clip a U k)
   let q11 := Scale.R.val k.rate * Scale.R.val (Sub.delta U V)
   let q12 := q2 - Scale.R.val (k.rate * Sub.delta U V)
   let q13 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => q10) (Tropic.fork q4 3 (fun h => q12) fun h => q11))) (Tropic.fork q4 6
     (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 q10 q12) fun h => Tropic.Op.sub q4 (max q2 0) q2) (Tropic.fork q4 7 (fun h => max q2 0) (Tropic.fork q4 8 (fun h => q5) fun h => Tropic.Step.cost q4 q5))) }
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 3 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 4 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q2 15 rfl rfl) (Tropic.Op.subRow q4 q2 q11)
   have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q13 5 _ 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 3 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q10 15 rfl rfl) (Tropic.Op.subRow q4 q10 q12)
   have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
   have q21 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 6 _ 15 rfl rfl) q2 _ (Tropic.spot_intro q4 q13 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 7
     (max q2 0) 15 rfl rfl) (@Tropic.Op.subRow q4 _ q2)))
   have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q21
   have q32 := @Iff.mp (q10 = Scale.R.val (mark a V - k.rate * Sub.delta U V)) (Tropic.Good q4 false false (Tropic.Op.sub q4 q10 q12)) (Tropic.Op.eqSub q4 q10 q12) (@Iff.mp _ _ (@RTrop.eq G _ _) (@clip G κC C κH H t W X X' a k U V h))
   have q33 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q4 q13 5 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ true q32)
   have q35 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q4 q13 6 _ 15 rfl rfl) (Tropic.Op.maxX q4 q2 (Tropic.Step.zero q4))
   have q39 := Tropic.Step.prod_sign q4 (Scale.R.val k.rate) (Scale.R.val (Sub.delta U V)) q11 rfl false false (@Iff.mp _ _ (@RTrop.le G _ _) (@Roof.Speed.nonneg G t k)) (@Iff.mp _ _ (@RTrop.le G _ _) (@Sub.delta_nonneg G κC C X U V))
   have q45 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q5 (Scale.v t.r))
   have q49 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v t.r) q5 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_r G t)))
   have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q13 _ _ (@Tropic.Mag.ofOne q4 q13 _ (Tropic.spot_intro q4 q13 0 q6 15 rfl rfl))) _ (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.marked q4 q13 _ q5 _
     (@Tropic.spot_intro q4 q13 9 _ 15 rfl rfl) (@Tropic.Mag.leftMark q4 _ q5 _ q45)) _ (@Tropic.Mag.weak q4 q13 _ q9 q5 _ (Tropic.spot_intro q4 q13 8 q5 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 9 _ 15 rfl rfl)
     (@Tropic.Step.cost_lb q4 q5) (@Tropic.Step.cmp_z q4 _ q5 q6 q49) (@Tropic.Mag.twoMark q4 _)))
   have q55 := Tropic.Lin.ofGood _ _ false q2 true _ _ (@Tropic.spot_intro q4 q13 5 _ 15 rfl rfl) q32
   have q62 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
   have q64 := fun (q1 : ¬Scale.Mod t.h q2) => have q7 := (Tropic.Step.cmp_link q4 (Scale.v G) q2 q6 (@Scale.R.mod G (mark a V)) (Tropic.Step.cmp_z q4 q5 q2 q6 q1) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q13 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 8 q5 15 rfl rfl) q49 q7 _ q50 (@Tropic.checked q4 q13 _ 15 rfl rfl) :); have q53 := (fun (q19 : Tropic.Cmp q4 q9 q2 q11) =>
     have q24 := (Tropic.Step.cmp_link _ _ _ _ q19 (Tropic.Step.cmp_z q4 q5 q2 q6 q1) :); have q29 := (fun (q23 : Tropic.Promo q4 false q11 q10) => have q25 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q23) q24 :);
     have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 2 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 q6 15 rfl rfl) (@mod_clip _ _ _ _ _ _ _ X X' a qi1 qi2 U k) q25 (Tropic.Mag.rootMark q4 q5) :);
     have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.plus q4 q13 q5 _ (@Tropic.Mag.weak q4 q13 q5 q9 q2 _ (Tropic.spot_intro q4 q13 1 q2 15 rfl rfl) q11 _ (Tropic.spot_intro q4 q13 4 q11 15 rfl rfl) q19
     (Tropic.Step.cmp_z q4 q5 q2 q6 q1) (@Tropic.Mag.twoMark q4 q5)) _ (@Tropic.Mag.weak q4 q13 q5 q9 q11 _ (Tropic.spot_intro q4 q13 4 q11 15 rfl rfl) q10 _ (Tropic.spot_intro q4 q13 2 q10 15 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q23) q24 (@Tropic.Mag.twoMark q4 q5))) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q2 15 rfl rfl) q1 q7 _ q27
     (@Tropic.checked q4 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :) :); have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 2 q10 15 rfl rfl) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q11 _ q22) (Tropic.Pack.spot (Nat.pow 15 2)) q30 :); have q41 := (fun (q38 : Tropic.Good q4 true true q11) => Tropic.Step.cmp_link _ _ _ _ q19 (Tropic.Step.cmp_z q4 q5 q2 q6 q1)
     (Tropic.Step.sign_zero _ _ q39 q38) :); have q43 := (fun (q20 : ¬Tropic.Promo q4 true q11 (max q2 0)) => have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 7 (max q2 0) 15 rfl rfl) q20 :);
     have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q34 (Tropic.Pack.spot (Nat.pow 15 6)) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 5))) q33 _ q36 :); (Tropic.Lin.finish q4 q13 true q11 true (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q4 q13 4 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))
     (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q37) 0 (@Tropic.checked q4 q13 _ 15 rfl rfl) q41 :) :); have q44 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43) :);
     have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 7 (max q2 0) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 q6 15 rfl rfl) (@mark_upper _ _ _ _ _ _ _ qi2 X X' a V) (Tropic.Step.cmp_link _ q9 _ _ q44 q24)
     (Tropic.Mag.rightMark _ _ _ _ q45) :); have q47 := (Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.plus q4 q13 _ _ (@Tropic.Mag.weak q4 q13 _ q9 q2 _ (Tropic.spot_intro q4 q13 1 q2 15 rfl rfl) q11 _
     (Tropic.spot_intro q4 q13 4 q11 15 rfl rfl) q19 (Tropic.Step.cmp_z q4 q5 q2 q6 q1) (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q13 _ q9 q11 _ (Tropic.spot_intro q4 q13 4 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 7
     (max q2 0) 15 rfl rfl) q44 q24 (@Tropic.Mag.twoMark q4 _))) :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q2 15 rfl rfl) q1 q7 _ q47
     (@Tropic.checked q4 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q51) :) :); have q54 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 4 q11 15 rfl rfl) q53 :);
     have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q55 :); have q58 := (fun (q8 : ¬Tropic.Cmp q4 q9 q2 q10) =>
     have q17 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 2 q10 15 rfl rfl) q8 :); have q18 := (Tropic.Lin.plus q4 q13 false q2 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Lin.ofZero _ _ false q2 _ q16) (Tropic.Pack.spot (Nat.pow 15 2)) q17 :); (Tropic.Lin.finish q4 q13 false q2 false (Tropic.Pack.spot (Nat.pow 15 1))
     (@Tropic.spot_intro q4 _ 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.spot
     (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q56) 0 (@Tropic.checked q4 q13 _ 15 rfl rfl)
     (Tropic.Step.cmp_z q4 q5 q2 q6 q1) :) :); have q59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) (Tropic.Step.cmp_z q4 q5 q2 q6 q1) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q13 2 q10 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 q6 15 rfl rfl) (@mod_clip _ _ _ _ _ _ _ X X' a qi1 qi2 U k) q59 (Tropic.Mag.rootMark q4 q5) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q13 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q10 15 rfl rfl) (Classical.byContradiction q58) (Tropic.Step.cmp_z q4 q5 q2 q6 q1) (Tropic.Mag.twoMark q4 q5) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q13 0 q6 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q2 15 rfl rfl) q1 q7 _ (Tropic.Mag.plus _ _ _ _ q60 _ q61) q62 :); (Tropic.Mag.finish _ _ q63 :)
   exact Classical.byContradiction q64)

set_option maxHeartbeats 4000000 in
theorem close (h : a.Best U V t.fast) (hm : t.r.Mod (a.d U)) :
    t.r.Tiny (U.delta V) := by
  unfold d at hm
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.R.val (Sub.delta U V)
   let q3 := Scale.v t.h
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q10 := fun (q8 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
   let q11 := Scale.v t.r
   have q12 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q3 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Roof.gaps_h G t)))
   let q13 := Tropic.Mag.join q6 (Scale.v G) q3
   let q14 := Scale.R.val (Scale.res G q3)
   let q15 := q3 - q14
   let q16 := Scale.R.val (Roof.fast t).rate
   let q17 := Tropic.Op.sub q6 q16 q14
   let q18 := Scale.R.val (Bundle.clip a ⊥ (Roof.fast t))
   let q19 := q16 * q2
   let q20 := Scale.R.val (mark a V)
   let q21 := Scale.R.val (Bundle.clip a U (Roof.fast t))
   let q22 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q15) fun h => q7) (Tropic.fork q6 2 (fun h => q3) fun h => Tropic.Step.cost q6 q3)) (Tropic.fork q6 5
                                      (Tropic.fork q6 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q6 (Scale.v G)) (Tropic.fork q6 6 (fun h => q17) (Tropic.fork q6 7 (fun h => q14) fun h => q16)))) (Tropic.fork q6 13 (Tropic.fork q6 10
     (Tropic.fork q6 9 (fun h => q2) fun h => q18) (Tropic.fork q6 11 (fun h => q19) (Tropic.fork q6 12 (fun h => Tropic.Op.sub q6 (max q20 0) q20) fun h => q20))) (Tropic.fork q6 15 (Tropic.fork q6 14 (fun h => max q20 0) fun h =>
     q20 - Scale.R.val ((Roof.fast t).rate * Sub.delta U V)) (Tropic.fork q6 16 (fun h => Tropic.Op.sub q6 q21 (q20 - Scale.R.val ((Roof.fast t).rate * Sub.delta U V))) (Tropic.fork q6 17 (fun h => q21) fun h => q21 - q18)))) }
   have q23 := Tropic.spot_intro q6 q22 3 (Tropic.Step.cost q6 q3) 17 rfl rfl
   let q24 := Tropic.Step.two q6
   have q25 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q6 q22 2 q3 17 rfl rfl) _ _ q23 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q6 q13)
   have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q3 _ (@Tropic.spot_intro q6 _ 3 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q3 (@Tropic.Mag.rootMark q6 _))) _ q25
   have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 17 rfl rfl))) _ q26
   have q29 := Tropic.spot_intro q6 q22 4 (Scale.v G) 17 rfl rfl
   have q30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q22 1 q7 17 rfl rfl)
   have q31 := Tropic.spot_intro q6 q22 5 (Tropic.Step.cost q6 (Scale.v G)) 17 rfl rfl
   have q32 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q13)
   have q33 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (Scale.v G) q7) (Iff.refl (¬Grow q3 (Scale.v G) 1)) (@And.left _ _ (@Roof.gaps_h G t))
   have q34 := Tropic.Mag.weak _ _ _ q24 _ _ q29 _ _ q31 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.twoMark q6 q13)
   have q35 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q31 q32) _ q34
   have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q30) _ q35
   have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q7 17 rfl rfl) _ _ q29 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Roof.gaps_h G t))) q10 _ q36 (@Tropic.checked q6 q22 _ 17 rfl rfl)
   have q39 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 17 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 2 q3 17 rfl rfl) q4 q10 _ q27
     (@Tropic.checked q6 q22 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q37) :)
   have q40 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q39)
   have q41 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q40
   have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q22 0 q15 17 rfl rfl) _ _ (Tropic.spot_intro q6 q22 7 q14 17 rfl rfl) _ _ (Tropic.spot_intro q6 q22 2 q3 17 rfl rfl) (Tropic.Op.subRow q6 q3 q14)
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 q17 _ (@Tropic.spot_intro q6 q22 6 q17 17 rfl rfl) q14 _ (@Tropic.spot_intro q6 q22 7 q14 17 rfl rfl) q16 _
     (@Tropic.spot_intro q6 q22 8 q16 17 rfl rfl) (@Tropic.Op.subRow q6 q16 q14))) _ q43
   have q53 := Tropic.Mag.ofUnit _ _ q11 _ q30
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 16 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 15 _ 17 rfl rfl) q21 _ (@Tropic.spot_intro q6 q22 17 q21 17 rfl rfl)
     (@Tropic.Op.subRow q6 q21 _)) _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 18 _ 17 rfl rfl) q18 _ (@Tropic.spot_intro q6 q22 10 q18 17 rfl rfl) q21 _
     (@Tropic.spot_intro q6 q22 17 q21 17 rfl rfl) (@Tropic.Op.subRow q6 q21 q18)))
   have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 15 _ 17 rfl rfl) q19 _ (Tropic.spot_intro q6 q22 11 q19 17 rfl rfl) q20 _
     (@Tropic.spot_intro q6 q22 13 q20 17 rfl rfl) (@Tropic.Op.subRow q6 q20 q19))) _ q56
   have q59 := @clip_bot_mod _ _ _ _ _ _ _ X X' a qi1 qi2 (Roof.fast t)
   have q69 := Tropic.spot_intro q6 q22 14 (max q20 0) 17 rfl rfl
   have q71 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q6 q22 _ (@Tropic.Lin.radd q6 q22 _ _ (@Tropic.spot_intro q6 q22 12 _ 17 rfl rfl) q20 _ (Tropic.spot_intro q6 q22 13 q20 17 rfl rfl) _ _ q69 (@Tropic.Op.subRow q6 _ q20)))
   have q72 := Tropic.Lin.ofGood _ _ true q20 false _ _ (@Tropic.spot_intro q6 q22 12 _ 17 rfl rfl) (Tropic.Op.maxX q6 q20 (Tropic.Step.zero q6))
   have q85 := @Iff.mp (q21 = Scale.R.val (mark a V - (Roof.fast t).rate * Sub.delta U V)) (Tropic.Good q6 false false (Tropic.Op.sub q6 q21 (q20 - Scale.R.val ((Roof.fast t).rate * Sub.delta U V)))) (@Tropic.Op.eqSub q6 q21 _) (@Iff.mp _ _
     (@RTrop.eq G _ _) (@clip G κC C κH H t W X X' a _ U V h))
   have q86 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q6 q22 16 _ 17 rfl rfl) (Tropic.Step.of_zero _ _ true q85)
   have q90 := Tropic.Step.prod_sign q6 q16 q2 q19 rfl false false (@Iff.mp _ _ (@RTrop.le G _ _) (@Roof.Speed.nonneg G t _)) (@Iff.mp _ _ (@RTrop.le G _ _) (@Sub.delta_nonneg G κC C X U V))
   have q104 := @Iff.mp _ (Tropic.Good q6 false false q17) (Tropic.Op.eqSub q6 q16 q14) (@Iff.mp _ _ (@RTrop.eq G _ _) (@Roof.rate_fast G t))
   have q105 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q22 6 q17 17 rfl rfl) q104
   have q111 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q22 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q22 2 q3 17 rfl rfl) q12 q10
   have q113 := Tropic.checked q6 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q115 := fun (q1 : ¬Scale.Tiny t.r q2) => have q47 := (fun (q46 : ¬Tropic.Cmp q6 q11 q7 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q46) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q7 17 rfl rfl) _ _
     (Tropic.spot_intro q6 q22 9 q2 17 rfl rfl) (Classical.byContradiction q47) q10 (Tropic.Mag.rootMark q6 q11) :); have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q10 :); have q101 := (fun
     (q45 : Tropic.Cmp q6 q24 q3 q16) => have q49 := (Tropic.Step.cmp_link _ _ _ _ q45 (Tropic.Step.cmp_z _ _ _ _ q12) :); have q51 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q22 8 q16 17 rfl rfl) _ _
     (Tropic.spot_intro q6 q22 9 q2 17 rfl rfl) _ _ (Tropic.spot_intro q6 q22 11 q19 17 rfl rfl) rfl (Tropic.Step.prod_nz q6 q16 q2 q19 rfl q49 q50) :); have q52 := (Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q51) :);
     have q54 := (Tropic.Mag.plus _ _ _ _ q48 _ q52 :); have q65 := (fun (q58 : Tropic.Promo q6 false q19 q18) => have q60 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q58)
     (Tropic.Step.prod_nz q6 q16 q2 q19 rfl q49 q50) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 10 q18 17 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q7 17 rfl rfl) q59 q60 (Tropic.Mag.rootMark q6 q11) :);
     have q62 := (Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.plus _ _ _ _ q48 _ q61) :); have q63 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.plus q6 q22 q11 _ (@Tropic.Mag.weak q6 q22 q11 q24 q3 _
     (Tropic.spot_intro q6 q22 2 q3 17 rfl rfl) q16 _ (Tropic.spot_intro q6 q22 8 q16 17 rfl rfl) q45 (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.twoMark q6 q11)) _ (@Tropic.Mag.weak q6 q22 q11 q24 q19 _
     (Tropic.spot_intro q6 q22 11 q19 17 rfl rfl) q18 _ (Tropic.spot_intro q6 q22 10 q18 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q58) (Tropic.Step.prod_nz q6 q16 q2 q19 rfl q49 q50) (@Tropic.Mag.twoMark q6 q11))) :);
     have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q22 2 q3 17 rfl rfl) q12 q10 _ (Tropic.Mag.plus _ _ _ _ q62 _ q63) (@Tropic.checked q6 q22 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q22 10 q18 17 rfl rfl) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q57) (Tropic.Pack.spot
     (Nat.pow 17 10)) q66 :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 2 q3 17 rfl rfl) _ _ (Tropic.spot_intro q6 q22 8 q16 17 rfl rfl) q45 (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q6 q11) :);
     have q83 := (fun (q68 : Tropic.Promo q6 true q19 q20) => have q75 := (fun (q70 : ¬Tropic.Promo q6 true q20 (max q20 0)) => have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q69 q70) (Tropic.Pack.spot (Nat.pow 17 12)) q72 :); (Tropic.Lin.finish q6 q22 true q20 true (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.spot_intro q6 q22 13 q20 17 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 14))) (Tropic.Pack.spot (Nat.pow 17 12)))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q73) 0 (@Tropic.checked q6 q22 _ 17 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q68) :) :); have q76 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q75) :); have q77 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q68) (Tropic.Step.prod_nz q6 q16 q2 q19 rfl q49 q50) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ q69 _ _
     (Tropic.spot_intro q6 q22 1 q7 17 rfl rfl) (@mark_upper _ _ _ _ _ _ _ qi2 X X' a V) (Tropic.Step.cmp_link _ q24 _ _ q76 q77) (Tropic.Mag.rootMark q6 q11) :); have q80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q78 _ q79) _
     (@Tropic.Mag.plus q6 q22 q11 _ (@Tropic.Mag.weak q6 q22 q11 q24 q19 _ (Tropic.spot_intro q6 q22 11 q19 17 rfl rfl) q20 _ (Tropic.spot_intro q6 q22 13 q20 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q68)
     (Tropic.Step.prod_nz q6 q16 q2 q19 rfl q49 q50) (Tropic.Mag.twoMark q6 q11)) _ (@Tropic.Mag.weak q6 q22 q11 q24 q20 _ (Tropic.spot_intro q6 q22 13 q20 17 rfl rfl) _ _ q69 q76 q77 (Tropic.Mag.twoMark q6 q11))) :);
     have q81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q53 _ q54) _ q80 :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q22 2 q3 17 rfl rfl) q12 q10 _ q81
     (@Tropic.checked q6 q22 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q82 :) :); have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q22 13 q20 17 rfl rfl) q83 :); have q92 := (fun (q89 : Tropic.Good q6 true true q19) =>
     Tropic.Step.prod_nz q6 q16 q2 q19 rfl q49 q50 (Tropic.Step.sign_zero _ _ q90 q89) :); have q94 := (fun (q55 : ¬Tropic.Promo q6 false q19 (q21 - q18)) => have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 16))) q86 (Tropic.Pack.spot (Nat.pow 17 18)) (@Tropic.Lin.ofNotPromo q6 q22 q19 _ _ _ (@Tropic.spot_intro q6 q22 18 _ 17 rfl rfl) q55) :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 13))) q84 _ q87 :); (Tropic.Lin.finish q6 q22 true q19 true (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.spot_intro q6 q22 11 q19 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 15)) (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 16)) (Tropic.Pack.spot (Nat.pow 17 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 18)) (Tropic.Pack.spot (Nat.pow 17 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 17))))))) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 16))) (Tropic.Pack.spot (Nat.pow 17 18))))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q88) 0 (@Tropic.checked q6 q22 _ 17 rfl rfl) q92 :) :); have q95 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94) :);
     have q96 := (Tropic.Step.cmp_link _ q24 _ _ q95 (Tropic.Step.prod_nz q6 q16 q2 q19 rfl q49 q50) :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q22 18 _ 17 rfl rfl) _ _
     (Tropic.spot_intro q6 q22 1 q7 17 rfl rfl) hm q96 (Tropic.Mag.rootMark q6 q11) :); have q98 := (Tropic.Mag.plus _ _ _ _ q97 _ (@Tropic.Mag.plus q6 q22 q11 _ q79 _ (@Tropic.Mag.weak q6 q22 q11 q24 q19 _
     (Tropic.spot_intro q6 q22 11 q19 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q22 18 _ 17 rfl rfl) q95 (Tropic.Step.prod_nz q6 q16 q2 q19 rfl q49 q50) (Tropic.Mag.twoMark q6 q11))) :); have q99 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q53 _ q54) _ q98 :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q22 2 q3 17 rfl rfl) q12 q10 _ q99
     (@Tropic.checked q6 q22 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q100 :) :); have q102 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q22 8 q16 17 rfl rfl) q101 :); have q103 := (Tropic.Lin.plus q6 q22 false q3
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Lin.ofZero _ _ false q3 _ q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q102 :);
     have q109 := (fun (q42 : ¬Tropic.Cmp q6 q24 q3 q15) => have q106 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q22 0 q15 17 rfl rfl) q42 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 17 6)) q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q106 :); (Tropic.Lin.finish q6 q22 false q3 true (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q6 q22 2 q3 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Lin.plus _ _ _ _ _ q103 _ q107) 0 (@Tropic.checked q6 q22 _ 17 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q12) :) :); have q110 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q109) (Tropic.Step.cmp_z _ _ _ _ q12) :); have q112 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q22 2 q3 17 rfl rfl) _ _ (Tropic.spot_intro q6 q22 0 q15 17 rfl rfl) (Classical.byContradiction q109)
     (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q22 0 q15 17 rfl rfl) _ _ (Tropic.spot_intro q6 q22 1 q7 17 rfl rfl) q41 q110 _
     (Tropic.Mag.plus _ _ _ _ q111 _ q112) q113 :); (Tropic.Mag.finish _ _ q114 :)
   exact Classical.byContradiction q115)

end Best
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square

/-! Optional automation for degree size bounds. -/
namespace OAI.NumberTheory.RankCircuits.HX.Sizes
open Square.Curve.Bundle
end OAI.NumberTheory.RankCircuits.HX.Sizes
