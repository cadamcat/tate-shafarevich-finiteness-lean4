-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Section.Split

/-!
# Root localization at finite places

If a section is more expensive at a nearby test point than at a
given point, then a genuine root is nearby too. This elementary
substitute for local analytic charts also works at bad places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter


variable {E : Geo} {w : World} [Mist.Ultra w.v]

private lemma delta_mid {P Q} (h : E.rho w Q < E.rho w P) :
    E.delta w P ^ 2 = E.delta w (P+Q) * E.delta w (P-Q) := by
  rcases eq_or_ne Q 0 with rfl|hq
  · simp [sq]
  have hp : P ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                         let q4 := Model.rho E.toModel w P
                         have q5 := Tropic.Op.ltNot Mist.kit (Model.rho E.toModel w Q) q4
                         have q6 := Tropic.Op.leSub Mist.kit q4 (Model.rho E.toModel w Q)
                         have q8 := fun (q3 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 (Model.rho E.toModel w Q))) => have q7 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4
                           (Model.rho E.toModel w Q))) q6 q3 :); (Iff.mp q5 h q7 :)
                         have q9 := And.right (And.right (Model.rho_basic E.toModel w P))
                         have q12 := fun (q2 : P = 0) => have q10 := (Tropic.Step.of_zero Mist.kit q4 true (Iff.mpr q9 q2) :); (Mist.Rule.bridge_pn q4 (Model.rho E.toModel w Q) false q8 (@And.left _ _ (@Model.rho_basic _ w Q)) q10 :)
                         have q13 := fun (q1 : ¬P ≠ 0) => q1 (Iff.mpr (Iff.refl (¬P = 0)) q12)
                         exact Classical.byContradiction q13)
  rw [← E.chordal w hp hq,E.delta_small w (h.trans_le (E.rho_le_one ..))]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := E.delta w P
   let q3 := Model.rho E.toModel w Q
   let q4 := Theta.x E.T P
   let q5 := Theta.x E.T Q
   let q6 := DFunLike.coe (World.v w) (q4 - q5)
   let q7 := Model.rho E.toModel w P
   have q8 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q3)
   let q9 : ℝ := Tropic.Op.pow Mist.kit q3 2
   let q10 : ℝ := Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)
   let q11 : ℝ := Tropic.Step.one Mist.kit
   let q12 := DFunLike.coe (World.v w) q5
   let q13 : ℝ := Tropic.Op.sup Mist.kit q11 q12
   let q14 := Real.log q13
   let q15 : ℝ := Tropic.Op.mul Mist.kit q9 q13
   let q16 : ℝ := Tropic.Op.pow Mist.kit q7 2
   let q17 := DFunLike.coe (World.v w) q4
   let q18 : ℝ := Tropic.Op.sup Mist.kit q11 q17
   let q19 : ℝ := Tropic.Op.pow Mist.kit q2 2
   let q20 : ℝ := Tropic.Op.mul Mist.kit q19 q9
   let q21 := Real.log q20
   let q22 : ℝ := Tropic.Op.mul Mist.kit q20 q6
   let q23 := Real.log q22
   let q24 : ℝ := Tropic.Op.sub Mist.kit (Real.log q19) q23
   let q25 : (Tropic.Basis Mist.kit) := { base := 51, env := Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q9) fun h => Real.log q3)
                                            (Tropic.fork Mist.kit 2 (fun h => q10) fun h => Real.log q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit q14 (Real.log q11)) fun h => Real.log q11)
                                            (Tropic.fork Mist.kit 6 (fun h => q14) fun h => Tropic.Op.add Mist.kit (Real.log q9) q14))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h =>
                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q14) (Real.log q15)) fun h => Real.log q15) (Tropic.fork Mist.kit 10 (fun h => Real.log q16) fun h => Tropic.Op.sub Mist.kit
                                            (Real.log q18) (Real.log q11))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Real.log q18) fun h => Tropic.Op.add Mist.kit (Real.log q16) (Real.log q18)) (Tropic.fork Mist.kit 14
                                            (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16) (Real.log q18)) (Real.log (Tropic.Op.mul Mist.kit q16 q18))) fun h => Real.log (Tropic.Op.mul Mist.kit q16 q18)))))
                                            (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit q14 (Real.log q12)) fun h => Real.log q12)
     (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q12)) fun h => Real.log q17)) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q18) (Real.log q17)) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q6)) (Tropic.fork Mist.kit 22 (fun h => Real.log q6) fun h => Real.log q19))) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => Tropic.Op.add Mist.kit
     (Real.log q19) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q9)) q21) (Tropic.fork Mist.kit 26 (fun h => q21) fun h => Tropic.Op.add Mist.kit q21 (Real.log q6)))
     (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q21 (Real.log q6)) q23) fun h => q23) (Tropic.fork Mist.kit 30 (fun h => q24) fun h => Tropic.Op.sub Mist.kit (Real.log q6)
     (Real.log q17))))) }
   have q26 := Tropic.spot_intro Mist.kit q25 1 (Real.log q3) 51 rfl rfl
   have q27 := Tropic.spot_intro Mist.kit q25 3 (Real.log q7) 51 rfl rfl
   have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 2 q10 51 rfl rfl) _ _ q26 _ _ q27 q8
   have q29 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) 2
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 51 rfl rfl) 1 2 (@Mist.Rule.log_pow q3 2))) _ q29
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 0 _ 51 rfl rfl) q14 _ (@Tropic.spot_intro _ q25 6 q14 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 7 _ 51 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q25 _
     (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 8 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 9 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 7 _ 51 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q32 := Tropic.spot_intro Mist.kit q25 5 (Real.log q11) 51 rfl rfl
   have q33 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q25 4 _ 51 rfl rfl) _ _ q32 _ _ (Tropic.spot_intro Mist.kit q25 6 q14 51 rfl rfl) (Tropic.Op.subRow Mist.kit q14 (Real.log q11))
   have q34 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q31)
   have q35 := Tropic.spot_intro Mist.kit q25 10 (Real.log q16) 51 rfl rfl
   have q36 := Tropic.Lin.rscale _ _ _ _ q35 _ _ q27 _ _ (Mist.Rule.log_pow q7 2)
   have q37 := Tropic.spot_intro Mist.kit q25 11 (Tropic.Op.sub Mist.kit (Real.log q18) (Real.log q11)) 51 rfl rfl
   have q38 := Tropic.spot_intro Mist.kit q25 12 (Real.log q18) 51 rfl rfl
   have q39 := Tropic.Op.subRow Mist.kit (Real.log q18) (Real.log q11)
   have q40 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q37 _ _ q32 _ _ q38 q39)
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 9 _ 51 rfl rfl) _ _ q32 (@Mist.Rule.eq_log q15 q11 (@Model.rho_x _ w qi1 Q hq))) _ (Tropic.Lin.rzPlus _ _ _ q36 _ q40)
   have q42 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 15 _ 51 rfl rfl) _ _ q32 (@Mist.Rule.eq_log _ q11 (@Model.rho_x _ w qi1 P hp)))
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 14 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 15 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 13 _ 51 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q42
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ q35 _ _ q38 _ _ (@Tropic.spot_intro _ q25 13 _ 51 rfl rfl) rfl)) _ q43
   have q45 := Tropic.Lin.rzPlus _ _ _ q34 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q44)
   have q47 := Tropic.spot_intro Mist.kit q25 23 (Real.log q19) 51 rfl rfl
   have q48 := Tropic.spot_intro Mist.kit q25 0 (Real.log q9) 51 rfl rfl
   have q49 := Tropic.Lin.radd _ _ _ _ q47 _ _ q48 _ _ (@Tropic.spot_intro _ q25 24 _ 51 rfl rfl) rfl
   have q50 := Tropic.spot_intro Mist.kit q25 25 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q9)) q21) 51 rfl rfl
   have q51 := Tropic.spot_intro Mist.kit q25 24 (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q9)) 51 rfl rfl
   have q52 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q9)) q21
   have q53 := Tropic.Lin.radd _ _ _ _ q50 _ _ (Tropic.spot_intro Mist.kit q25 26 q21 51 rfl rfl) _ _ q51 q52
   have q54 := Tropic.Lin.rzPlus _ _ _ q49 _ (Tropic.Lin.rzNeg _ _ _ q53)
   have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.rscale _ q25 _ _ (@Tropic.spot_intro _ q25 0 _ 51 rfl rfl) _ _ q26 1 2 (@Mist.Rule.log_pow q3 2))) _ q54
   have q56 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 30 q24 51 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 29 q23 51 rfl rfl) _ _ q47 (Tropic.Op.subRow Mist.kit (Real.log q19) q23)
   have q57 := Tropic.spot_intro Mist.kit q25 28 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q21 (Real.log q6)) q23) 51 rfl rfl
   have q58 := Tropic.spot_intro Mist.kit q25 27 (Tropic.Op.add Mist.kit q21 (Real.log q6)) 51 rfl rfl
   have q59 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q21 (Real.log q6)) q23
   have q60 := Tropic.Lin.radd _ _ _ _ q57 _ _ (Tropic.spot_intro Mist.kit q25 29 q23 51 rfl rfl) _ _ q58 q59
   have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q60) _ q56
   have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q25 q21 _ (Tropic.spot_intro Mist.kit q25 26 q21 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 22 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 27 _ 51 rfl rfl) rfl) _ q61
   have q63 := Tropic.spot_intro Mist.kit q25 20 (Tropic.Op.sub Mist.kit (Real.log q18) (Real.log q17)) 51 rfl rfl
   have q64 := Tropic.spot_intro Mist.kit q25 19 (Real.log q17) 51 rfl rfl
   have q65 := Tropic.Op.subRow Mist.kit (Real.log q18) (Real.log q17)
   have q66 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q63 _ _ q64 _ _ q38 q65)
   have q67 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q66)
   have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ q35 _ _ q38 _ _ (@Tropic.spot_intro _ q25 13 _ 51 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 14 _ 51 rfl rfl) _ _
     (@Tropic.spot_intro _ q25 15 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 13 _ 51 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q69 := Tropic.spot_intro Mist.kit q25 31 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q17)) 51 rfl rfl
   have q70 := Tropic.spot_intro Mist.kit q25 22 (Real.log q6) 51 rfl rfl
   have q71 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q17)
   have q72 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.radd _ _ _ _ q69 _ _ q64 _ _ q70 q71)
   have q73 := Tropic.Lin.rzPlus _ _ _ q67 _ (Tropic.Lin.rzPlus _ _ _ q68 _ q72)
   have q74 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q55 _ q62) _ q73
   have q78 := fun (q76 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q3)) => have q77 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q3)) (Tropic.Op.leSub Mist.kit q7 q3) q76 :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q3 q7) h q77 :)
   have q81 := @Iff.mp (q7 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q11)) (Tropic.Op.leSub Mist.kit q7 q11) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
   have q83 := fun (q80 : ¬Tropic.Good Mist.kit true false q11) => Mist.Rule.bridge_np q7 q11 true q81 q80 (@And.left _ _ (@Model.rho_basic _ w P))
   have q84 := @Iff.mp (1 ≤ Geo.slack E w) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 (Geo.slack E w))) (Tropic.Op.leSub Mist.kit q11 (Geo.slack E w)) (And.left (Geo.slack_basic E w))
   have q86 := fun (q79 : ¬Tropic.Good Mist.kit true false (Geo.slack E w)) => Mist.Rule.bridge_np q11 (Geo.slack E w) true q84 q79 (Classical.byContradiction q83)
   let q88 : ℝ := Tropic.Op.mul Mist.kit (Geo.slack E w) q2
   have q90 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q88)) (Tropic.Op.leSub Mist.kit q7 q88) (@And.right _ _ (@Geo.delta_compare E w P))
   have q92 := fun (q75 : Tropic.Good Mist.kit false false q19) => have q87 := (@Iff.mp (Tropic.Good Mist.kit false false q19) (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q19 1 rfl) q75 :);
     have q89 := (Tropic.Step.prod_sign _ _ _ q88 rfl _ _ (Classical.byContradiction q86) (Tropic.Step.of_zero Mist.kit q2 true q87) :);
     (Mist.Rule.bridge_pn q7 q3 false q78 (@And.left _ _ (@Model.rho_basic _ w Q)) (Mist.Rule.bridge_nn q7 q88 true q90 q89) :)
   have q94 := Mist.Rule.eq_sign q15 q11 true (@Model.rho_x E.toModel _ qi1 _ hq)
   have q95 := Mist.Rule.bridge_nn q13 q12 false (Tropic.Op.maxY Mist.kit q11 q12) (@And.left _ _ (@Mist.Abs.basic _ _ _ q5))
   have q99 := fun (q93 : Tropic.Good Mist.kit false false q9) => have q96 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero Mist.kit q9 true q93) q95 :); have q97 := (@Iff.mp (Tropic.Good Mist.kit true true q15)
     (Tropic.Good Mist.kit true true q11) q94 q96 :); (Mist.Rule.bridge_pn q7 q3 false q78 (@And.left _ _ (@Model.rho_basic _ w Q)) (Mist.Rule.bridge_nn q7 q11 true q81 q97) :)
   have q100 := Tropic.Step.prod_nz Mist.kit q19 q9 q20 (@Eq.refl ℝ q20) q92 q99
   have q101 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q9)) q21) false (Mist.Rule.log_mul _ _ _ rfl q100)
   have q102 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q74) (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q50 q101)
   have q104 := Tropic.Lin.rscale _ _ _ _ q48 _ _ q26 _ _ (Mist.Rule.log_pow q3 2)
   have q105 := Tropic.spot_intro Mist.kit q25 16 (Tropic.Op.sub Mist.kit q14 (Real.log q12)) 51 rfl rfl
   have q106 := Tropic.spot_intro Mist.kit q25 17 (Real.log q12) 51 rfl rfl
   have q107 := Tropic.Lin.radd _ _ _ _ q105 _ _ q106 _ _ (Tropic.spot_intro Mist.kit q25 6 q14 51 rfl rfl) (Tropic.Op.subRow Mist.kit q14 (Real.log q12))
   have q108 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q104) _ (Tropic.Lin.rzPlus _ _ _ q29 _ q107)
   have q109 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 8 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 9 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 7 _ 51 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 9 _ 51 rfl rfl) _ _ q32 (@Mist.Rule.eq_log q15 q11 (@Model.rho_x E.toModel _ qi1 _ hq)))
   have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q25 _ _ q48 q14 _ (Tropic.spot_intro Mist.kit q25 6 q14 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 7 _ 51 rfl rfl) rfl) _ q109
   have q111 := Tropic.Lin.rzPlus _ _ _ q40 _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ q35 _ _ q38 _ _ (@Tropic.spot_intro _ q25 13 _ 51 rfl rfl) rfl))
   have q112 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q25 14 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 15 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 13 _ 51 rfl rfl) (@Tropic.Op.subRow _ _ _)
   have q113 := Tropic.spot_intro Mist.kit q25 21 (Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q6)) 51 rfl rfl
   have q114 := Tropic.Op.subRow Mist.kit (Real.log q12) (Real.log q6)
   have q115 := Tropic.Lin.radd _ _ _ _ q113 _ _ q70 _ _ q106 q114
   have q116 := Tropic.Lin.rzPlus _ _ _ q112 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q115)
   have q117 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q36 _ q111) _ q116
   have q118 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q108 _ q110) _ q117
   have q121 := Tropic.Step.of_zero Mist.kit (Real.log q11) false Real.log_one
   have q128 := fun (q126 : Tropic.Good Mist.kit true true q11) => Mist.Rule.bridge_pn q7 q3 false q78 (@And.left _ _ (@Model.rho_basic _ w Q)) (Mist.Rule.bridge_nn q7 q11 true q81 q126)
   have q130 := fun (q125 : Tropic.Good Mist.kit false false q13) => Mist.Rule.bridge_np q13 q11 false (Tropic.Op.maxX Mist.kit q11 q12) q128 (Tropic.Step.of_zero Mist.kit q13 true q125)
   have q131 := Tropic.Step.prod_nz Mist.kit q9 q13 q15 (@Eq.refl ℝ q15) q99 q130
   have q132 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q14) (Real.log q15)) false (Mist.Rule.log_mul _ _ _ rfl q131)
   have q133 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro _ q25 8 _ 51 rfl rfl) q132
   have q134 := Mist.Rule.bridge_l q18 q11 false (Tropic.Op.maxX Mist.kit q11 q17) q128
   have q135 := Tropic.Lin.ofGood _ _ true q10 false _ _ q37 q134
   have q136 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 8)) q133 (Tropic.Pack.spot (Nat.pow 51 11)) q135
   have q138 := @Eq.refl ℝ (Tropic.Op.mul Mist.kit (Geo.slack E w) q7)
   have q141 := Tropic.Op.leSub Mist.kit q2 (Tropic.Op.mul Mist.kit (Geo.slack E w) q7)
   have q142 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 (Tropic.Op.mul Mist.kit (Geo.slack E w) q7))) q141 (And.left (Geo.delta_compare E w P))
   have q146 := fun (q137 : Tropic.Good Mist.kit false false q16) => have q139 := (@Iff.mp (Tropic.Good Mist.kit false false q16) (Tropic.Good Mist.kit false false q7) (Tropic.Step.pow_zero_link Mist.kit q7 q16 1 rfl) q137 :);
     have q140 := (Tropic.Step.prod_right Mist.kit (Geo.slack E w) q7 (Tropic.Op.mul Mist.kit (Geo.slack E w) q7) q138 q139 :); have q143 := (Mist.Rule.bridge_nn q2 (Tropic.Op.mul Mist.kit (Geo.slack E w) q7) true q142
     (Tropic.Step.of_zero _ _ true q140) :); have q144 := (Tropic.Step.prod_sign Mist.kit (Geo.slack E w) q2 q88 (@Eq.refl ℝ q88) false true (Classical.byContradiction q86) q143 :);
     (Mist.Rule.bridge_pn q7 q3 false q78 (@And.left _ _ (@Model.rho_basic _ w Q)) (Mist.Rule.bridge_nn q7 q88 true q90 q144) :)
   have q149 := fun (q147 : Tropic.Good Mist.kit false false q18) => Mist.Rule.bridge_np q18 q11 false (Tropic.Op.maxX Mist.kit q11 q17) q128 (Tropic.Step.of_zero Mist.kit q18 true q147)
   have q150 := Tropic.Step.prod_nz Mist.kit q16 q18 (Tropic.Op.mul Mist.kit q16 q18) (@Eq.refl ℝ (Tropic.Op.mul Mist.kit q16 q18)) q146 q149
   have q151 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q16) (Real.log q18)) (Real.log (Tropic.Op.mul Mist.kit q16 q18))) true (Mist.Rule.log_mul _ _ _ rfl q150)
   have q152 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro _ q25 14 _ 51 rfl rfl) q151
   let q154 := DFunLike.coe (World.v w) (q4 - q5)
   have q155 := Tropic.Lin.rzPlus _ _ _ q66 _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ q35 _ _ q38 _ _ (@Tropic.spot_intro _ q25 13 _ 51 rfl rfl) rfl))
   have q156 := Tropic.spot_intro Mist.kit q25 18 (Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q12)) 51 rfl rfl
   have q157 := Tropic.Op.subRow Mist.kit (Real.log q17) (Real.log q12)
   have q158 := Tropic.Lin.radd _ _ _ _ q156 _ _ q106 _ _ q64 q157
   have q159 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.rzNeg _ _ _ q158)
   have q160 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q36 _ q155) _ (Tropic.Lin.rzPlus _ _ _ q112 _ q159)
   have q161 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q108 _ q110) _ q160
   have q165 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ q25 _ q10 _ (@Tropic.Lin.rzPlus _ q25 _ (Tropic.Lin.rzPlus _ _ _ q108 _ q110) _ (@Tropic.Lin.rzPlus _ q25 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q111) _
     (Tropic.Lin.rzPlus _ _ _ q112 _ q159)))) (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q32 q121)
   have q185 := fun (q179 : Tropic.Good Mist.kit true true q3) => have q180 := (Tropic.Step.sign_zero Mist.kit q3 (@And.left _ _ (@Model.rho_basic _ w Q)) q179 :); have q181 := (@Iff.mpr (Tropic.Good Mist.kit false false q9)
     (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q9 1 rfl) q180 :); have q182 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero Mist.kit q9 true q181) q95 :); have q183 := (@Iff.mp
     (Tropic.Good Mist.kit true true q15) (Tropic.Good Mist.kit true true q11) q94 q182 :); (Mist.Rule.bridge_pn q7 q3 false q78 (@And.left _ _ (@Model.rho_basic _ w Q)) (Mist.Rule.bridge_nn q7 q11 true q81 q183) :)
   let q193 : ℝ := Tropic.Op.sub Mist.kit q12 q6
   have q204 := fun (q202 : ¬Tropic.Good Mist.kit true false q10) => Mist.Rule.bridge_s _ _ false q78 q185 (Tropic.Step.sign_cover _ _ q202)
   have q205 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro Mist.kit q25 2 q10 51 rfl rfl) (Classical.byContradiction q204)
   have q206 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 2)) q205 2
   have q208 := Tropic.Step.of_zero Mist.kit (Real.log q11) true Real.log_one
   have q214 := fun (q210 : ¬Tropic.Good Mist.kit true false q9) => have q211 := (Tropic.Step.prod_sign _ _ _ _ rfl true false (Tropic.Step.sign_cover _ _ q210) q95 :); have q212 := (@Iff.mp (Tropic.Good Mist.kit true true q15)
     (Tropic.Good Mist.kit true true q11) q94 q211 :); (Mist.Rule.bridge_pn q7 q3 false q78 (@And.left _ _ (@Model.rho_basic _ w Q)) (Mist.Rule.bridge_nn q7 q11 true q81 q212) :)
   have q215 := Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q2 q19 1 rfl) (Classical.byContradiction q214)
   have q216 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (q4 - q5)
   have q217 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q22) false false q215 (And.left q216)
   have q219 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ q107) _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ q48 q14 _ (Tropic.spot_intro Mist.kit q25 6 q14 51 rfl rfl) _ _
     (@Tropic.spot_intro _ q25 7 _ 51 rfl rfl) rfl))
   have q220 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 9 _ 51 rfl rfl) _ _ q32 (@Mist.Rule.eq_log q15 q11 (@Model.rho_x E.toModel _ qi1 _ hq)))) _
     (@Tropic.Lin.rzNeg _ q25 _ q115)
   have q221 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 8 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 9 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 7 _ 51 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q220
   have q222 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q25 _ q54 _ q62) _ (Tropic.Lin.rzPlus _ _ _ q219 _ q221)
   have q234 := Tropic.spot_intro Mist.kit q25 8 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q14) (Real.log q15)) 51 rfl rfl
   have q235 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q14) (Real.log q15)) true (Mist.Rule.log_mul _ _ _ rfl q131)
   let q239 : ℝ := Tropic.Op.sub Mist.kit q19 q22
   have q245 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q25 _ (@Tropic.Lin.rzNeg _ q25 _ q49) _ q53) _ (@Tropic.Lin.rzPlus _ q25 _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 q21 _
     (Tropic.spot_intro Mist.kit q25 26 q21 51 rfl rfl) _ _ q70 _ _ q58 rfl)) _ (@Tropic.Lin.rzPlus _ q25 _ q60 _ (@Tropic.Lin.rzNeg _ q25 _ q56)))
   have q246 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ q234 _ _ (@Tropic.spot_intro _ q25 9 _ 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 7 _ 51 rfl rfl) (@Tropic.Op.subRow _ _ _))) _
     (@Tropic.Lin.rzPlus _ q25 _ (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 9 _ 51 rfl rfl) _ _ q32 (@Mist.Rule.eq_log q15 q11 (@Model.rho_x E.toModel _ qi1 _ hq))) _ q115)
   have q247 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q25 _ q107 _ (@Tropic.Lin.radd _ q25 _ _ q48 q14 _ (Tropic.spot_intro Mist.kit q25 6 q14 51 rfl rfl) _ _ (@Tropic.spot_intro _ q25 7 _ 51 rfl rfl) rfl)) _ q246
   have q248 := Tropic.Lin.ofZero _ _ true q24 _ (Tropic.Lin.rzPlus _ _ _ q245 _ q247)
   have q249 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q19) (Real.log q9)) q21) true (Mist.Rule.log_mul _ _ _ rfl q100)
   have q266 := fun (q263 : Tropic.Good Mist.kit true true q19) => have q264 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ q263 (Classical.byContradiction q214) :);
     (Tropic.Step.prod_nz Mist.kit q19 q9 q20 (@Eq.refl ℝ q20) q92 q99 (Tropic.Step.sign_zero _ _ q215 q264) :)
   have q276 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro _ q25 14 _ 51 rfl rfl) q151
   have q286 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 11)) q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14))) q152
   have q287 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 8)) q133 _ q286
   have q289 := fun (q1 : (¬q2 ^ 2 = q2 ^ 2 * q3 ^ 2 * q6 :)) => have q281 := (fun (q46 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q13 q11)) => have q122 := (Mist.Rule.bridge_eq _ _
     (Tropic.Op.maxComp Mist.kit q11 q12 q46) :); have q123 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q14 (Real.log q12)) true q122 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 5))
     (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q32 q121) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q105 q123) :); have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 51 16))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q105 q123) (Tropic.Pack.spot (Nat.pow 51 8)) q133 :); have q163 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q161) _ q162 :);
     have q172 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q11 q12 q46) :); have q174 := (fun (q171 : Tropic.Good Mist.kit true true q12) => Mist.Rule.bridge_np q13 q11 false (Tropic.Op.maxX Mist.kit q11 q12) q128
     (Mist.Rule.bridge_nn q13 q12 true q172 q171) :); have q192 := (fun (q153 : ¬DFunLike.coe (World.v w) q5 ≤ q154) => have q169 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ q4 q5 qi1))) q153 :);
     have q170 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q17 q12)) (Tropic.Op.eqSub Mist.kit q17 q12) q169 :); have q175 := (Mist.Rule.bridge_l q17 q12 false (Tropic.Step.of_zero _ _ false q170) q174 :);
     have q176 := (Tropic.Lin.ofGood _ _ true q10 false _ _ q156 q175 :); have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14))) q152 (Tropic.Pack.spot (Nat.pow 51 18)) q176 :); have q187 := (fun
     (q164 : Tropic.Good Mist.kit true true q17) => have q166 := (Tropic.Step.sign_zero Mist.kit q17 (@And.left _ _ (@Mist.Abs.basic _ _ _ q4)) q164 :); have q167 := (Tropic.Step.of_zero Mist.kit (Real.log q17) true
     (Mist.Rule.log_z _ q166) :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 11)) q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q64 q167) :);
     have q178 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q165 _ q162) _ (Tropic.Lin.plus _ _ _ _ _ q168 _ q177) :); (Tropic.Lin.finish Mist.kit q25 true q10 true (Tropic.Pack.spot (Nat.pow 51 2))
     (Tropic.spot_intro Mist.kit q25 2 q10 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 51 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 2))
     (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 17))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 51 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 51 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 2)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14))
     (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 18)) (Tropic.Pack.spot (Nat.pow 51 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))))))))) (Tropic.Pack.spot (Nat.pow 51 5)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16))) (Tropic.Pack.spot (Nat.pow 51 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14))) (Tropic.Pack.spot (Nat.pow 51 18))))) q178 1 (@Tropic.checked _ q25 _ 51 rfl rfl) (Mist.Rule.bridge_s q7 q3 false q78 q185) :) :);
     have q188 := (Mist.Rule.bridge_l q18 q17 false (Tropic.Op.maxY Mist.kit q11 q17) q187 :); have q189 := (Tropic.Lin.ofGood _ _ true q10 false _ _ q63 q188 :); have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 51 20)) q189 _ q177 :); (Tropic.Lin.finish Mist.kit q25 true q10 true (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.spot_intro Mist.kit q25 2 q10 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 51 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 20)) (Tropic.Pack.spot
     (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 51 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 18)) (Tropic.Pack.spot
     (Nat.pow 51 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16))) (Tropic.Pack.spot (Nat.pow 51 8)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 51 20)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14))) (Tropic.Pack.spot (Nat.pow 51 18))))) (Tropic.Lin.plus _ _ _ _ _ q163 _ q190) 1 (@Tropic.checked _ q25 _ 51 rfl rfl)
     (Mist.Rule.bridge_s q7 q3 false q78 q185) :) :); have q194 := (@Iff.mp _ (Tropic.Good Mist.kit true true q193) (Tropic.Op.leSub Mist.kit q12 q6) (Classical.byContradiction q192) :);
     have q195 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q113 (Mist.Rule.bridge_lr q12 q6 false q194 q174) :); have q196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14))) q152 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 51 21))) q195 :); have q199 := (fun (q103 : Tropic.Good Mist.kit false false q6) => have q119 := (Tropic.Step.of_zero Mist.kit (Real.log q6) true (Mist.Rule.log_z _ q103) :);
     have q120 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q118) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q70 q119) :); have q197 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q120 _ q124) _ (Tropic.Lin.plus _ _ _ _ _ q136 _ q196) :); (Tropic.Lin.finish Mist.kit q25 true q10 true (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.spot_intro Mist.kit q25 2 q10 51 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 51 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 51 3))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10))
     (Tropic.Pack.spot (Nat.pow 51 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 15)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 17)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 51 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 51 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))))) q197 1 (@Tropic.checked _ q25 _ 51 rfl rfl) (Mist.Rule.bridge_s q7 q3 false q78 q185) :) :); have q200 := (Tropic.Step.prod_nz Mist.kit q20 q6 q22
     (@Eq.refl ℝ q22) q100 q199 :); have q201 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q21 (Real.log q6)) q23) false (Mist.Rule.log_mul _ _ _ rfl q200) :); have q207 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 51 28)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q57 q201) _ q206 :); have q223 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q50 q101) (Tropic.Pack.spot
     (Nat.pow 51 28)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q57 q201) :); have q224 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q222) _ q223 :); have q225 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q14
     (Real.log q12)) false q122 :); have q226 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q32 q208) (Tropic.Pack.spot (Nat.pow 51 16))
     (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q105 q225) :); have q231 := (fun (q228 : Tropic.Good Mist.kit true true q6) => have q229 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q215 q228 :); (Tropic.Step.prod_nz Mist.kit q20 q6 q22
     (@Eq.refl ℝ q22) q100 q199 (Tropic.Step.sign_zero _ _ q217 q229) :) :); have q243 := (fun (q241 : Tropic.Good Mist.kit true true q22) => Tropic.Step.prod_nz Mist.kit q20 q6 q22 (@Eq.refl ℝ q22) q100 q199
     (Tropic.Step.sign_zero _ _ q217 q241) :); have q250 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q21 (Real.log q6)) q23) true (Mist.Rule.log_mul _ _ _ rfl q200) :);
     have q251 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 25))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q50 q249) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 28)))
     (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q57 q250) :); have q252 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q32 q121) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16)))
     (@Tropic.Lin.ofGood _ q25 _ q24 _ _ _ q105 q123) :); have q253 := (Tropic.Lin.ofGood _ _ true q24 true _ _ q113 (Mist.Rule.bridge_lr q12 q6 false q194 q174) :); have q254 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 51 8))
     (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q234 q132) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))) q253 :); have q255 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q248 _ q251) _ (Tropic.Lin.plus _ _ _ _ _ q252 _ q254) :);
     have q257 := (fun (q244 : ¬Tropic.Good Mist.kit true true q24) => Tropic.Lin.finish Mist.kit q25 true q24 true (Tropic.Pack.spot (Nat.pow 51 30)) (Tropic.spot_intro Mist.kit q25 30 q24 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.Pack.spot (Nat.pow 51 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 51 26)) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 28)) (Tropic.Pack.spot
     (Nat.pow 51 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 27)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 30)) (Tropic.Pack.spot (Nat.pow 51 29))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 51 23)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 51 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 17)))))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 51 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 16)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21)))))) q255 0 (@Tropic.checked _ q25 _ 51 rfl rfl) q244 :); have q259 := (fun (q240 : ¬Tropic.Good Mist.kit true true q239) =>
     Mist.Rule.bridge_s _ _ false q240 q243 (Classical.byContradiction q257) :); have q262 := (fun (q238 : Tropic.Good Mist.kit true false q239) => have q260 := (Tropic.Step.sign_zero _ _ q238 (Classical.byContradiction q259) :);
     have q261 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q239) (Tropic.Op.eqSub Mist.kit q19 q22) q260 :); (q1 q261 :) :); have q268 := (fun (q218 : ¬q154 ≤ DFunLike.coe (World.v w) q4) => have q227 := (@Iff.mp _
     (Tropic.Good Mist.kit false false q193) (Tropic.Op.eqSub Mist.kit q12 q6) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.sub _ _ _ q4 q5 qi1)) q218) :); have q232 := (Mist.Rule.bridge_l q12 q6 false
     (Tropic.Step.of_zero Mist.kit q193 false q227) q231 :); have q233 := (Tropic.Lin.ofGood _ _ true q24 false _ _ q113 q232 :); have q236 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8)))
     (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q234 q235) (Tropic.Pack.spot (Nat.pow 51 21)) q233 :); have q237 := (Tropic.Lin.plus _ _ _ _ _ q224 _ (Tropic.Lin.plus _ _ _ _ _ q226 _ q236) :); (Tropic.Lin.finish Mist.kit q25 true q24 false
     (Tropic.Pack.spot (Nat.pow 51 30)) (Tropic.spot_intro Mist.kit q25 30 q24 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.Pack.spot (Nat.pow 51 26)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 26)) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 51 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 28)) (Tropic.Pack.spot (Nat.pow 51 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 27))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 30)) (Tropic.Pack.spot (Nat.pow 51 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0))
     (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 51 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 17))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.Pack.spot (Nat.pow 51 28))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.spot (Nat.pow 51 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.spot
     (Nat.pow 51 21))))) q237 0 (@Tropic.checked _ q25 _ 51 rfl rfl) (Mist.Rule.bridge_sr q19 q22 false q262 q266) :) :); have q269 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q17))
     (Tropic.Op.leSub Mist.kit q6 q17) (Classical.byContradiction q268) :); have q272 := (fun (q209 : Tropic.Good Mist.kit true true q17) => have q270 := (Tropic.Step.prod_sign _ _ _ _ rfl false true q215
     (Mist.Rule.bridge_nn q6 q17 true q269 q209) :); (Tropic.Step.prod_nz Mist.kit q20 q6 q22 (@Eq.refl ℝ q22) q100 q199 (Tropic.Step.sign_zero _ _ q217 q270) :) :); have q273 := (Mist.Rule.bridge_l q18 q17 false
     (Tropic.Op.maxY Mist.kit q11 q17) q272 :); have q274 := (Tropic.Lin.ofGood _ _ true q24 false _ _ q63 q273 :); have q275 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5)))
     (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q32 q208) (Tropic.Pack.spot (Nat.pow 51 20)) q274 :); have q277 := (Tropic.Lin.ofGood _ _ true q24 true _ _ q69 (Mist.Rule.bridge_lr q6 q17 false q269 q231) :); have q278 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14))) q276 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 31))) q277 :); have q279 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q102 _ q207) _
     (Tropic.Lin.plus _ _ _ _ _ q275 _ q278) :); (Tropic.Lin.finish Mist.kit q25 true q24 false (Tropic.Pack.spot (Nat.pow 51 30)) (Tropic.spot_intro Mist.kit q25 30 q24 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 2))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.spot (Nat.pow 51 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.Pack.spot (Nat.pow 51 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 26)) (Tropic.Pack.spot
     (Nat.pow 51 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 28)) (Tropic.Pack.spot (Nat.pow 51 29))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 51 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 30)) (Tropic.Pack.spot (Nat.pow 51 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))))) 2) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 51 20)) (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10))
     (Tropic.Pack.spot (Nat.pow 51 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 51 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 31))
     (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22)))))))) (Tropic.Pack.spot (Nat.pow 51 25))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 28)) (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 51 2)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.spot (Nat.pow 51 20))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 51 31)))))) q279 0 (@Tropic.checked _ q25 _ 51 rfl rfl) (Mist.Rule.bridge_sr q19 q22 false q262 q266) :) :); have q282 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q281) :);
     have q283 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q14 (Real.log q11)) true q282 :); have q284 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro _ q25 4 _ 51 rfl rfl) q283 :);
     have q285 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))) q284 :);
     (Tropic.Lin.finish Mist.kit q25 true q10 true (Tropic.Pack.spot (Nat.pow 51 2)) (@Tropic.spot_intro _ _ 2 _ 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 1)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.Pack.spot (Nat.pow 51 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 4))
        (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot (Nat.pow 51 6))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 51 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 51 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 51 3)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.spot (Nat.pow 51 5)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 12))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 51 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 14)) (Tropic.Pack.spot (Nat.pow 51 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 51 8)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14)))))) (Tropic.Lin.plus _ _ _ _ _ q285 _ q287) 1 (@Tropic.checked _ q25 _ 51 rfl rfl)
        (Mist.Rule.bridge_s q7 q3 false q78 q185) :)
   exact Classical.byContradiction q289)

lemma delta_add_lt {P Q} (h : E.rho w Q < E.rho w P) :
    E.delta w (P+Q) ≤ E.delta w P := by
  let D := {X | E.rho w X < E.rho w P}
  let S := (fun X => E.delta w (P+X)) '' D
  let M := sSup S
  have bd (X) (hx : X ∈ D) : E.delta w (P+X) ≤ M := by
    have hb : BddAbove S := ⟨E.slack w,by rintro _ ⟨_,_,rfl⟩; exact E.delta_le ..⟩
    exact le_csSup hb ⟨X,hx,rfl⟩
  have hM : M ≤ Real.sqrt (M * E.delta w P) := by
    refine csSup_le ⟨_,Q,h,rfl⟩ ?_
    rintro _ ⟨X,hx,rfl⟩
    change E.rho w X < E.rho w P at hx
    apply Real.le_sqrt_of_sq_le
    rw [delta_mid (Q := X) (by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1
                                let q2 := Model.rho E.toModel w X
                                let q3 := Model.rho E.toModel w (P + X)
                                let q4 := Model.rho E.toModel w P
                                have q5 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q2)
                                let q6 : ℝ := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q2)
                                let q7 : ℝ := Tropic.Op.sup Mist.kit q3 q2
                                have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q9 := World.loss w 2
                                let q10 : ℝ := Tropic.Op.mul Mist.kit q9 q7
                                let q11 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2))
                                                                         (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q6) fun h => Real.log q4)
                                                                         (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) fun h => Real.log q7))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h =>
                                  Real.log q9) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q7)) (Real.log q10)))
                                  (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Real.log
                                  (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)))) }
                                have q12 := Tropic.spot_intro Mist.kit q11 1 (Real.log q2) 27 rfl rfl
                                have q13 := Tropic.spot_intro Mist.kit q11 4 (Real.log q4) 27 rfl rfl
                                have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q11 3 q6 27 rfl rfl) _ _ q12 _ _ q13 q5
                                have q15 := Tropic.spot_intro Mist.kit q11 2 (Real.log q3) 27 rfl rfl
                                have q16 := Tropic.spot_intro Mist.kit q11 5 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) 27 rfl rfl
                                have q17 := Tropic.spot_intro Mist.kit q11 6 (Real.log q7) 27 rfl rfl
                                have q18 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q3)
                                have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q15 _ _ q17 q18)
                                have q20 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q2)
                                have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 0 _ 27 rfl rfl) _ _ q12 _ _ q15 q20
                                have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q11 _ _ (@Tropic.spot_intro _ q11 7 _ 27 rfl rfl) _ _ q17 _ _ (@Tropic.spot_intro _ q11 8 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q11 _
                                  (@Tropic.Lin.radd _ q11 _ _ (@Tropic.spot_intro _ q11 9 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q11 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q11 8 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _)))
                                have q23 := Tropic.spot_intro Mist.kit q11 7 (Real.log q9) 27 rfl rfl
                                have q24 := Tropic.spot_intro Mist.kit q11 12 (Real.log (Tropic.Step.one Mist.kit)) 27 rfl rfl
                                have q25 := Mist.Rule.eq_log _ (Tropic.Step.one Mist.kit) (@World.loss_ultra _ qi1 2)
                                have q26 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q23 _ _ q24 q25)
                                have q27 := Tropic.spot_intro Mist.kit q11 11 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q10)) 27 rfl rfl
                                have q28 := Tropic.spot_intro Mist.kit q11 10 (Real.log q10) 27 rfl rfl
                                have q29 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q10)
                                have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q27 _ _ q28 _ _ q13 q29) _ q26
                                have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q19) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q30)
                                have q39 := fun (q37 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q2)) => have q38 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q2))
                                  (Tropic.Op.leSub Mist.kit q4 q2) q37 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q2 q4) hx q38 :)
                                have q40 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q10)) (Tropic.Op.leSub Mist.kit q4 q10) (@And.left _ _ (@And.right _ _ (@Model.rho_add_rules _ w P X)))
                                have q41 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) false (@World.loss_ultra _ qi1 2)
                                have q43 := Tropic.Op.leSub Mist.kit q4 (Tropic.Step.one Mist.kit)
                                have q44 := @Iff.mp (q4 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 (Tropic.Step.one Mist.kit))) q43 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
                                have q46 := fun (q42 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Mist.Rule.bridge_np q4 (Tropic.Step.one Mist.kit) true q44 q42 (@And.left _ _ (@Model.rho_basic _ w P))
                                have q47 := @Iff.mpr (Tropic.Good Mist.kit true false q9) (Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) q41 (Classical.byContradiction q46)
                                have q49 := Tropic.spot_intro Mist.kit q11 13 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)) 27 rfl rfl
                                have q50 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q2)
                                have q51 := Tropic.Lin.radd _ _ _ _ q23 _ _ q17 _ _ (@Tropic.spot_intro _ q11 8 _ 27 rfl rfl) rfl
                                have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q49 _ _ q12 _ _ q17 q50) _ q51
                                have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q52
                                have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q11 _ (@Tropic.Lin.radd _ q11 _ _ (@Tropic.spot_intro _ q11 9 _ 27 rfl rfl) _ _ q28 _ _ (@Tropic.spot_intro _ q11 8 _ 27 rfl rfl)
                                  (@Tropic.Op.subRow _ _ _))) _ q30
                                have q55 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q53 _ q54)
                                have q56 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
                                have q57 := Tropic.Lin.plus _ _ _ _ _ q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q24 q56)
                                have q61 := Mist.Rule.bridge_nn q7 q3 false (Tropic.Op.maxX Mist.kit q3 q2) (@And.left _ _ (@Model.rho_basic _ w _))
                                have q64 := fun (q60 : Tropic.Good Mist.kit false false q9) => have q62 := (Tropic.Step.prod_sign Mist.kit q9 q7 q10 (@Eq.refl ℝ q10) true false (Tropic.Step.of_zero Mist.kit q9 true q60) q61 :);
                                  (Mist.Rule.bridge_pn q4 q2 false q39 (@And.left _ _ (@Model.rho_basic _ w X)) (Mist.Rule.bridge_nn q4 q10 true q40 q62) :)
                                have q68 := fun (q65 : Tropic.Good Mist.kit false false q7) => have q66 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ q47 (Tropic.Step.of_zero Mist.kit q7 true q65) :);
                                  (Mist.Rule.bridge_pn q4 q2 false q39 (@And.left _ _ (@Model.rho_basic _ w X)) (Mist.Rule.bridge_nn q4 q10 true q40 q66) :)
                                have q69 := Tropic.Step.prod_nz Mist.kit q9 q7 q10 rfl q64 q68
                                have q70 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q7)) (Real.log q10)) false (Mist.Rule.log_mul _ _ _ rfl q69)
                                have q71 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q11 9 _ 27 rfl rfl) q70
                                have q72 := Mist.Rule.bridge_pn q4 q2 false q39 (@And.left _ _ (@Model.rho_basic _ w X))
                                have q73 := Tropic.Lin.ofGood _ _ true q6 true _ _ q27 (Mist.Rule.bridge_lr q4 q10 false q40 q72)
                                have q74 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q73
                                have q82 := fun (q48 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q3)) => have q58 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q3 q2 q48) :);
                                  have q59 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)) true q58 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))
                                  (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q49 q59) _ q74 :); have q77 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q3 q2 q48) :); have q80 := (fun (q76 : Tropic.Good Mist.kit true true q2) =>
                                  have q78 := (Tropic.Step.prod_sign Mist.kit q9 q7 q10 (@Eq.refl ℝ q10) false true q47 (Mist.Rule.bridge_nn q7 q2 true q77 q76) :); (Mist.Rule.bridge_pn q4 q2 false q39 (@And.left _ _
                                  (@Model.rho_basic _ w X)) (Mist.Rule.bridge_nn q4 q10 true q40 q78) :) :); (Tropic.Lin.finish Mist.kit q11 true q6 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro Mist.kit q11 3 q6 27 rfl rfl)
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 1)))
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7))
                                                                                                                (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                                                                                                                (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 27 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q75) 0
                                                                                                                (@Tropic.checked _ q11 _ 27 rfl rfl) (Mist.Rule.bridge_s q4 q2 false q39 q80) :)
                                have q83 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q82)
                                have q86 := fun (q36 : Tropic.Good Mist.kit true true q3) => have q84 := (Tropic.Step.prod_sign Mist.kit q9 q7 q10 (@Eq.refl ℝ q10) false true q47 (Mist.Rule.bridge_nn q7 q3 true q83 q36) :);
                                  (Mist.Rule.bridge_pn q4 q2 false q39 (@And.left _ _ (@Model.rho_basic _ w X)) (Mist.Rule.bridge_nn q4 q10 true q40 q84) :)
                                have q90 := Mist.Rule.bridge_eq _ _ (Classical.byContradiction q82)
                                have q91 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) true q90
                                have q92 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q16 q91) _ q74
                                have q99 := fun (q1 : ¬q2 < q3) => have q34 := (fun (q32 : ¬Tropic.Op.le Mist.kit q3 q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 q3) q32) :); have q35 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                                  (Tropic.Op.sub Mist.kit q3 q2)) (Tropic.Op.leSub Mist.kit q3 q2) (Classical.byContradiction q34) :); have q87 := (Tropic.Lin.ofGood _ _ true q6 true _ _ (@Tropic.spot_intro _ q11 0 _ 27 rfl rfl)
                                  (Mist.Rule.bridge_lr q3 q2 false q35 q86) :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))
                                  (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q24 q56) :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q31) _ q88 :); have q97 := (fun (q93 : Tropic.Good Mist.kit true true q2) =>
                                  have q94 := (Mist.Rule.bridge_nn q7 q3 true q83 (Mist.Rule.bridge_nn q3 q2 true q35 q93) :); have q95 := (Tropic.Step.prod_sign Mist.kit q9 q7 q10 (@Eq.refl ℝ q10) false true q47 q94 :);
                                  (Mist.Rule.bridge_pn q4 q2 false q39 (@And.left _ _ (@Model.rho_basic _ w X)) (Mist.Rule.bridge_nn q4 q10 true q40 q95) :) :);
                                  (Tropic.Lin.finish Mist.kit q11 true q6 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro _ _ 3 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                                     (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q92) 0 (@Tropic.checked _ q11 _ 27 rfl rfl)
                                     (Mist.Rule.bridge_s q4 q2 false q39 q97) :)
                                exact Classical.byContradiction q99)),add_sub_cancel_right,add_assoc]
    exact mul_le_mul_of_nonneg_right
      (bd _ (show E.rho w (X+X) < E.rho w P by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                let q2 := Model.rho E.toModel w (X + X)
                                                let q3 := Model.rho E.toModel w P
                                                let q4 := Model.rho E.toModel w X
                                                have q5 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q4)
                                                let q6 : ℝ := Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)
                                                let q7 : ℝ := Tropic.Op.sup Mist.kit q4 q4
                                                let q8 := Real.log q7
                                                have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q10 := World.loss w 2
                                                let q11 : ℝ := Tropic.Op.mul Mist.kit q10 q7
                                                let q12 : ℝ := Tropic.Step.one Mist.kit
                                                have q13 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                            (Real.log q2)) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4
                                                                                            (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8)
                                                  (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q10) q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) fun h =>
                                                  Real.log q12))) }) 3 q6 27 rfl rfl
                                                have q14 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                            (Real.log q2)) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4
                                                                                            (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8)
                                                  (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q10) q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) fun h =>
                                                  Real.log q12))) }) 4 (Real.log q4) 27 rfl rfl
                                                have q15 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                            (Real.log q2)) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4
                                                                                            (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8)
                                                  (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q10) q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) fun h =>
                                                  Real.log q12))) }) 2 (Real.log q3) 27 rfl rfl
                                                have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q5)
                                                have q17 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                            (Real.log q2)) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4
                                                                                            (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8)
                                                  (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q10) q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) fun h =>
                                                  Real.log q12))) }) 5 (Tropic.Op.sub Mist.kit q8 (Real.log q4)) 27 rfl rfl
                                                have q18 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                            (Real.log q2)) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4
                                                                                            (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8)
                                                  (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q10) q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) fun h =>
                                                  Real.log q12))) }) 6 q8 27 rfl rfl
                                                have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ q14 _ _ q18 (Tropic.Op.subRow Mist.kit q8 (Real.log q4))
                                                have q20 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q2)
                                                have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _ q15 q20
                                                have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q19)
                                                have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 27 rfl rfl) _ _ q18 _ _ (@Tropic.spot_intro _ _ 8 _ 27 rfl rfl) rfl
                                                have q24 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                            (Real.log q2)) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4
                                                                                            (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8)
                                                  (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q10) q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) fun h =>
                                                  Real.log q12))) }) 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) 27 rfl rfl
                                                have q25 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                            (Real.log q2)) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4
                                                                                            (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8)
                                                  (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q10) q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) fun h =>
                                                  Real.log q12))) }) 10 (Real.log q11) 27 rfl rfl
                                                have q26 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                            (Real.log q2)) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4
                                                                                            (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8)
                                                  (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q10) q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) fun h =>
                                                  Real.log q12))) }) 8 (Tropic.Op.add Mist.kit (Real.log q10) q8) 27 rfl rfl
                                                have q27 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)
                                                have q28 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ q26 q27)
                                                have q29 := Mist.Rule.eq_log _ q12 (@World.loss_ultra _ qi1 2)
                                                have q30 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                            (Real.log q2)) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4
                                                                                            (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8)
                                                  (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q10) q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) fun h =>
                                                  Real.log q12))) }) 7 (Real.log q10) 27 rfl rfl
                                                have q31 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                            (Real.log q2)) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4
                                                                                            (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8)
                                                  (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q10) q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) fun h =>
                                                  Real.log q12))) }) 12 (Real.log q12) 27 rfl rfl
                                                have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q30 _ _ q31 q29)
                                                have q33 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                            (Real.log q2)) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4
                                                                                            (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8)
                                                  (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q10) q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) fun h =>
                                                  Real.log q12))) }) 11 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) 27 rfl rfl
                                                have q34 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                            (Real.log q2)) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4
                                                                                            (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8)
                                                  (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q10) q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) fun h =>
                                                  Real.log q12))) }) 1 (Real.log q2) 27 rfl rfl
                                                have q35 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q11)
                                                have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q33 _ _ q25 _ _ q34 q35) _ q32
                                                have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q23 _ q28) _ q36
                                                have q38 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q37)
                                                have q45 := fun (q43 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4)) => have q44 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4))
                                                  (Tropic.Op.leSub Mist.kit q3 q4) q43 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q4 q3) hx q44 :)
                                                have q46 := Mist.Rule.bridge_pn q3 q4 false q45 (@And.left _ _ (@Model.rho_basic _ w X))
                                                have q47 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                            (Real.log q2)) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4
                                                                                            (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8)
                                                  (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q10) q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) fun h =>
                                                  Real.log q12))) }) 0 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2)) 27 rfl rfl
                                                have q49 := Tropic.Step.of_zero Mist.kit (Real.log q12) true Real.log_one
                                                have q52 := fun (q51 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q4)) => q51 (Tropic.Op.maxComp Mist.kit q4 q4 q51)
                                                have q53 := Mist.Rule.bridge_eq _ _ (Classical.byContradiction q52)
                                                have q54 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q8 (Real.log q4)) true q53
                                                have q56 := @Iff.mp (q3 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q12)) (Tropic.Op.leSub Mist.kit q3 q12) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
                                                have q57 := Mist.Rule.eq_sign _ q12 true (@World.loss_ultra _ qi1 2)
                                                have q60 := fun (q55 : Tropic.Good Mist.kit false false q10) => have q58 := (@Iff.mp (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q12) q57
                                                  (Tropic.Step.of_zero Mist.kit q10 true q55) :); (Mist.Rule.bridge_pn q3 q4 false q45 (@And.left _ _ (@Model.rho_basic _ w X)) (Mist.Rule.bridge_nn q3 q12 true q56 q58) :)
                                                have q62 := Mist.Rule.eq_sign _ q12 false (@World.loss_ultra _ qi1 2)
                                                have q64 := @Iff.mp (q4 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q12)) (Tropic.Op.leSub Mist.kit q4 q12) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w X)))
                                                have q66 := fun (q63 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.bridge_np q4 q12 true q64 q63 (@And.left _ _ (@Model.rho_basic _ w X))
                                                have q67 := @Iff.mpr (Tropic.Good Mist.kit true false q10) (Tropic.Good Mist.kit true false q12) q62 (Classical.byContradiction q66)
                                                have q69 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q11)) (Tropic.Op.leSub Mist.kit q2 q11) (@And.left _ _ (@Model.rho_add_rules _ w X X))
                                                have q83 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q52)
                                                have q89 := fun (q1 : ¬q2 < q3) => have q41 := (fun (q39 : ¬Tropic.Op.le Mist.kit q3 q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 q3) q39) :); have q42 := (@Iff.mp _
                                                  (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q2)) (Tropic.Op.leSub Mist.kit q3 q2) (Classical.byContradiction q41) :); have q48 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q47
                                                  (Mist.Rule.bridge_lr q3 q2 false q42 q46) :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q48 (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q31 q49) :); have q72 := (fun (q61 : Tropic.Good Mist.kit false false q7) => have q68 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ q67
                                                  (Tropic.Step.of_zero Mist.kit q7 true q61) :); have q70 := (Mist.Rule.bridge_nn q3 q2 true q42 (Mist.Rule.bridge_nn q2 q11 true q69 q68) :); (Mist.Rule.bridge_pn q3 q4 false q45
                                                  (@And.left _ _ (@Model.rho_basic _ w X)) q70 :) :); have q73 := (Tropic.Step.prod_nz Mist.kit q10 q7 q11 rfl q60 q72 :); have q74 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) false (Mist.Rule.log_mul _ _ _ rfl q73) :); have q77 := (fun (q75 : Tropic.Good Mist.kit true true q2) =>
                                                  Mist.Rule.bridge_pn q3 q4 false q45 (@And.left _ _ (@Model.rho_basic _ w X)) (Mist.Rule.bridge_nn q3 q2 true q42 q75) :); have q78 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q33
                                                  (Mist.Rule.bridge_lr q2 q11 false q69 q77) :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q24 q74) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 27 11))) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q17 q54) _ q79 :);
                                                  have q81 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q38 _ q50) _ q80 :); have q87 := (fun (q82 : Tropic.Good Mist.kit true true q4) =>
                                                  have q84 := (Tropic.Step.prod_sign Mist.kit q10 q7 q11 (@Eq.refl ℝ q11) false true q67 (Mist.Rule.bridge_nn q7 q4 true q83 q82) :); have q85 := (Mist.Rule.bridge_nn q3 q2 true q42
                                                  (Mist.Rule.bridge_nn q2 q11 true q69 q84) :); (Mist.Rule.bridge_pn q3 q4 false q45 (@And.left _ _ (@Model.rho_basic _ w X)) q85 :) :);
                                                  (Tropic.Lin.finish Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2))
                                                                                   (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => q6) (Tropic.fork Mist.kit 4 (fun h => Real.log q4)
                                                                                   fun h => Tropic.Op.sub Mist.kit q8 (Real.log q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                                                     Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q10) q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                     (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) fun h => Real.log q12))) }) true q6 true
                                                     (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro _ _ 3 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 27 11)))))) q81 0 (@Tropic.checked _ _ _ 27 rfl rfl) (Mist.Rule.bridge_s q3 q4 false q45 q87) :)
                                                exact Classical.byContradiction q89)))
      (E.delta_nonneg ..)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := E.delta w (P + Q)
   let q3 := E.delta w P
   let q5 : ℝ := Tropic.Op.sub Mist.kit q2 q3
   let q10 := Geo.slack E w
   have q11 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q10
   have q12 := @Iff.mp (1 ≤ q10) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q10)) q11 (And.left (Geo.slack_basic E w))
   have q14 := fun (q9 : Tropic.Good Mist.kit false false q10) => have q13 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q10 true q12 (Tropic.Step.of_zero Mist.kit q10 true q9) :); (Tropic.Step.pos_one _ q13 :)
   let q16 : ℝ := Tropic.Op.mul Mist.kit q10 q3
   have q17 := Tropic.Op.leSub Mist.kit (Model.rho E.toModel w P) q16
   have q18 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Model.rho E.toModel w P) q16)) q17 (@And.right _ _ (@Geo.delta_compare E w P))
   have q20 := fun (q15 : ¬Tropic.Good Mist.kit true false q16) => Mist.Rule.bridge_np (Model.rho E.toModel w P) q16 true q18 q15 (And.left (Model.rho_basic E.toModel w P))
   let q23 := Model.rho E.toModel w Q
   have q24 := Tropic.Op.leSub Mist.kit q23 (Tropic.Step.one Mist.kit)
   have q25 := @Iff.mp (q23 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q23 (Tropic.Step.one Mist.kit))) q24 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w Q)))
   have q27 := fun (q22 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Mist.Rule.bridge_np q23 (Tropic.Step.one Mist.kit) true q25 q22 (@And.left _ _ (@Model.rho_basic _ w Q))
   have q29 := fun (q21 : ¬Tropic.Good Mist.kit true false q10) => Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) q10 true q12 q21 (Classical.byContradiction q27)
   have q35 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
   let q36 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
   let q37 := sSup S
   let q38 : ℝ := Tropic.Op.mul Mist.kit q37 q3
   let q39 := √q38
   have q40 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q36) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q2))
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q37)) (Tropic.fork Mist.kit 4 (fun h => Real.log q37) fun h => Tropic.Op.add Mist.kit (Real.log q37)
                                               (Real.log q3)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)) (Tropic.fork Mist.kit 7
     (fun h => Real.log q38) fun h => Real.log (Tropic.Op.pow Mist.kit q39 2))) (Tropic.fork Mist.kit 9 (fun h => Real.log q39) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2))
     (Real.log q38)) fun h => Tropic.Op.sub Mist.kit (Real.log q37) (Real.log q39)))) }) 0 q36 31 rfl rfl
   have q41 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q36) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q2))
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q37)) (Tropic.fork Mist.kit 4 (fun h => Real.log q37) fun h => Tropic.Op.add Mist.kit (Real.log q37)
                                               (Real.log q3)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)) (Tropic.fork Mist.kit 7
     (fun h => Real.log q38) fun h => Real.log (Tropic.Op.pow Mist.kit q39 2))) (Tropic.fork Mist.kit 9 (fun h => Real.log q39) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2))
     (Real.log q38)) fun h => Tropic.Op.sub Mist.kit (Real.log q37) (Real.log q39)))) }) 1 (Real.log q3) 31 rfl rfl
   have q42 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q36) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q2))
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q37)) (Tropic.fork Mist.kit 4 (fun h => Real.log q37) fun h => Tropic.Op.add Mist.kit (Real.log q37)
                                               (Real.log q3)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)) (Tropic.fork Mist.kit 7
     (fun h => Real.log q38) fun h => Real.log (Tropic.Op.pow Mist.kit q39 2))) (Tropic.fork Mist.kit 9 (fun h => Real.log q39) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2))
     (Real.log q38)) fun h => Tropic.Op.sub Mist.kit (Real.log q37) (Real.log q39)))) }) 2 (Real.log q2) 31 rfl rfl
   have q43 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q40 _ _ q41 _ _ q42 q35)
   have q44 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q37)
   have q45 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 31 rfl rfl) _ _ q42 q44
   have q46 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 4 _ 31 rfl rfl) _ _ q41 _ _ (@Tropic.spot_intro _ _ 5 _ 31 rfl rfl) rfl
   have q47 := Tropic.Lin.rzPlus _ _ _ q43 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q46)
   have q48 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q36) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q2))
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q37)) (Tropic.fork Mist.kit 4 (fun h => Real.log q37) fun h => Tropic.Op.add Mist.kit (Real.log q37)
                                               (Real.log q3)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)) (Tropic.fork Mist.kit 7
     (fun h => Real.log q38) fun h => Real.log (Tropic.Op.pow Mist.kit q39 2))) (Tropic.fork Mist.kit 9 (fun h => Real.log q39) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2))
     (Real.log q38)) fun h => Tropic.Op.sub Mist.kit (Real.log q37) (Real.log q39)))) }) 6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)) 31 rfl rfl
   have q49 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q36) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q2))
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q37)) (Tropic.fork Mist.kit 4 (fun h => Real.log q37) fun h => Tropic.Op.add Mist.kit (Real.log q37)
                                               (Real.log q3)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)) (Tropic.fork Mist.kit 7
     (fun h => Real.log q38) fun h => Real.log (Tropic.Op.pow Mist.kit q39 2))) (Tropic.fork Mist.kit 9 (fun h => Real.log q39) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2))
     (Real.log q38)) fun h => Tropic.Op.sub Mist.kit (Real.log q37) (Real.log q39)))) }) 7 (Real.log q38) 31 rfl rfl
   have q50 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q36) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q2))
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q37)) (Tropic.fork Mist.kit 4 (fun h => Real.log q37) fun h => Tropic.Op.add Mist.kit (Real.log q37)
                                               (Real.log q3)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)) (Tropic.fork Mist.kit 7
     (fun h => Real.log q38) fun h => Real.log (Tropic.Op.pow Mist.kit q39 2))) (Tropic.fork Mist.kit 9 (fun h => Real.log q39) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2))
     (Real.log q38)) fun h => Tropic.Op.sub Mist.kit (Real.log q37) (Real.log q39)))) }) 5 (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) 31 rfl rfl
   have q51 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)
   have q52 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q49 _ _ q50 q51)
   have q53 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q36) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q2))
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q37)) (Tropic.fork Mist.kit 4 (fun h => Real.log q37) fun h => Tropic.Op.add Mist.kit (Real.log q37)
                                               (Real.log q3)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)) (Tropic.fork Mist.kit 7
     (fun h => Real.log q38) fun h => Real.log (Tropic.Op.pow Mist.kit q39 2))) (Tropic.fork Mist.kit 9 (fun h => Real.log q39) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2))
     (Real.log q38)) fun h => Tropic.Op.sub Mist.kit (Real.log q37) (Real.log q39)))) }) 8 (Real.log (Tropic.Op.pow Mist.kit q39 2)) 31 rfl rfl
   have q54 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q36) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q2))
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q37)) (Tropic.fork Mist.kit 4 (fun h => Real.log q37) fun h => Tropic.Op.add Mist.kit (Real.log q37)
                                               (Real.log q3)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)) (Tropic.fork Mist.kit 7
     (fun h => Real.log q38) fun h => Real.log (Tropic.Op.pow Mist.kit q39 2))) (Tropic.fork Mist.kit 9 (fun h => Real.log q39) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2))
     (Real.log q38)) fun h => Tropic.Op.sub Mist.kit (Real.log q37) (Real.log q39)))) }) 9 (Real.log q39) 31 rfl rfl
   have q55 := Tropic.Lin.rscale _ _ _ _ q53 _ _ q54 _ _ (Mist.Rule.log_pow q39 2)
   have q56 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q36) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q2))
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q37)) (Tropic.fork Mist.kit 4 (fun h => Real.log q37) fun h => Tropic.Op.add Mist.kit (Real.log q37)
                                               (Real.log q3)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)) (Tropic.fork Mist.kit 7
     (fun h => Real.log q38) fun h => Real.log (Tropic.Op.pow Mist.kit q39 2))) (Tropic.fork Mist.kit 9 (fun h => Real.log q39) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2))
     (Real.log q38)) fun h => Tropic.Op.sub Mist.kit (Real.log q37) (Real.log q39)))) }) 10 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2)) (Real.log q38)) 31 rfl rfl
   have q57 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2)) (Real.log q38)
   have q58 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q36) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q2))
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q37)) (Tropic.fork Mist.kit 4 (fun h => Real.log q37) fun h => Tropic.Op.add Mist.kit (Real.log q37)
                                               (Real.log q3)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)) (Tropic.fork Mist.kit 7
     (fun h => Real.log q38) fun h => Real.log (Tropic.Op.pow Mist.kit q39 2))) (Tropic.fork Mist.kit 9 (fun h => Real.log q39) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2))
     (Real.log q38)) fun h => Tropic.Op.sub Mist.kit (Real.log q37) (Real.log q39)))) }) 11 (Tropic.Op.sub Mist.kit (Real.log q37) (Real.log q39)) 31 rfl rfl
   have q59 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q36) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q2))
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q37)) (Tropic.fork Mist.kit 4 (fun h => Real.log q37) fun h => Tropic.Op.add Mist.kit (Real.log q37)
                                               (Real.log q3)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)) (Tropic.fork Mist.kit 7
     (fun h => Real.log q38) fun h => Real.log (Tropic.Op.pow Mist.kit q39 2))) (Tropic.fork Mist.kit 9 (fun h => Real.log q39) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2))
     (Real.log q38)) fun h => Tropic.Op.sub Mist.kit (Real.log q37) (Real.log q39)))) }) 4 (Real.log q37) 31 rfl rfl
   have q60 := Tropic.Op.subRow Mist.kit (Real.log q37) (Real.log q39)
   have q61 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q58 _ _ q54 _ _ q59 q60) 2
   have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q56 _ _ q49 _ _ q53 q57) _ q61
   have q63 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q52 _ q55) _ q62
   have q64 := Tropic.Lin.ofZero _ _ true q36 _ (Tropic.Lin.rzPlus _ _ _ q47 _ q63)
   have q65 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q37)) (Tropic.Op.leSub Mist.kit q2 q37) (bd _ h)
   have q66 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q36) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q2))
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q37)) (Tropic.fork Mist.kit 4 (fun h => Real.log q37) fun h => Tropic.Op.add Mist.kit (Real.log q37)
                                               (Real.log q3)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)) (Tropic.fork Mist.kit 7
     (fun h => Real.log q38) fun h => Real.log (Tropic.Op.pow Mist.kit q39 2))) (Tropic.fork Mist.kit 9 (fun h => Real.log q39) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2))
     (Real.log q38)) fun h => Tropic.Op.sub Mist.kit (Real.log q37) (Real.log q39)))) }) 3 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q37)) 31 rfl rfl
   have q71 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q37 q39)) (Tropic.Op.leSub Mist.kit q37 q39) hM
   have q107 := fun (q1 : ¬q2 ≤ q3) => have q7 := (fun (q4 : Tropic.Good Mist.kit true true q5) => have q6 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q5) (Tropic.Op.leSub Mist.kit q2 q3) q4 :); (q1 q6 :) :); have q33 := (fun
     (q31 : ¬Tropic.Good Mist.kit true false q5) => have q32 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q5) (Tropic.Op.leSub Mist.kit q2 q3) (Tropic.Step.sign_cover _ _ q31) :); (q1 q32 :) :); have q98 := (fun
     (q34 : ¬Tropic.Good Mist.kit true true q2) => have q67 := (Tropic.Lin.ofGood _ _ true q36 true _ _ q66 (Mist.Rule.bridge_lr q2 q37 false q65 q34) :); have q68 := (Tropic.Lin.plus _ _ _ _ _ q64 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 3))) q67 :); have q73 := (fun (q69 : Tropic.Good Mist.kit false false q38) => have q70 := (@Iff.mpr (Tropic.Good Mist.kit false false q39) (Tropic.Good Mist.kit true true q38) (Mist.Rule.sqrtz q38)
     (Tropic.Step.of_zero Mist.kit q38 true q69) :); have q72 := (Mist.Rule.bridge_nn q37 q39 true q71 (Tropic.Step.of_zero Mist.kit q39 true q70) :); (q34 (Mist.Rule.bridge_nn q2 q37 true q65 q72) :) :);
     have q74 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)) false (Mist.Rule.log_mul _ _ _ rfl q73) :); have q78 := (fun
     (q75 : ¬Tropic.Good Mist.kit true false q38) => have q76 := (@Iff.mpr (Tropic.Good Mist.kit false false q39) (Tropic.Good Mist.kit true true q38) (Mist.Rule.sqrtz q38) (Tropic.Step.sign_cover _ _ q75) :);
     have q77 := (Mist.Rule.bridge_nn q37 q39 true q71 (Tropic.Step.of_zero Mist.kit q39 true q76) :); (q34 (Mist.Rule.bridge_nn q2 q37 true q65 q77) :) :); have q79 := (Mist.Rule.sqrt_sq _ (Classical.byContradiction q78) :);
     have q80 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2)) (Real.log q38)) true (Mist.Rule.bridge_eq _ _ q79) :); have q82 := (fun (q81 : Tropic.Good Mist.kit true true q37) => q34
     (Mist.Rule.bridge_nn q2 q37 true q65 q81) :); have q83 := (Tropic.Lin.ofGood _ _ true q36 true _ _ q58 (Mist.Rule.bridge_lr q37 q39 false q71 q82) :); have q84 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 11))) q83 2 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q56 q80) _ q84 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 31 6)) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q48 q74) _ q85 :); have q92 := (fun (q88 : Tropic.Good Mist.kit false false q3) => have q89 := (Tropic.Step.prod_right Mist.kit q37 q3 q38 rfl q88 :); have q90 := (@Iff.mpr
     (Tropic.Good Mist.kit false false q39) (Tropic.Good Mist.kit true true q38) (Mist.Rule.sqrtz q38) (Tropic.Step.of_zero Mist.kit q38 true q89) :); have q91 := (Mist.Rule.bridge_nn q37 q39 true q71
     (Tropic.Step.of_zero Mist.kit q39 true q90) :); (q34 (Mist.Rule.bridge_nn q2 q37 true q65 q91) :) :); have q96 := (fun (q87 : Tropic.Good Mist.kit true true q3) => have q93 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _
     (Classical.byContradiction q29) q87 :); have q94 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q20) q93 :); (Tropic.Step.prod_nz Mist.kit q10 q3 q16 rfl q14 q92 q94 :) :); (Tropic.Lin.finish Mist.kit
     ({ base := 31, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q36) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit
          (Real.log q2) (Real.log q37)) (Tropic.fork Mist.kit 4 (fun h => Real.log q37) fun h => Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q37) (Real.log q3)) (Real.log q38)) (Tropic.fork Mist.kit 7 (fun h => Real.log q38) fun h => Real.log (Tropic.Op.pow Mist.kit q39 2))) (Tropic.fork Mist.kit 9 (fun h => Real.log q39)
     (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q39 2)) (Real.log q38)) fun h => Tropic.Op.sub Mist.kit (Real.log q37) (Real.log q39)))) }) true q36 true (Tropic.Pack.spot (Nat.pow 31 0))
     (@Tropic.spot_intro _ _ 0 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 8)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 9)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 8)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) 2)))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 11))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q86) 0 (@Tropic.checked _ _ _ 31 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q7 q96) :) :); have q100 := (fun (q30 : ¬Tropic.Good Mist.kit true true q3) =>
     Mist.Rule.bridge_np q2 q3 false (Classical.byContradiction q33) q30 (Classical.byContradiction q98) :); have q101 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _ (Classical.byContradiction q29) (Classical.byContradiction q100) :);
     have q102 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q20) q101 :); have q104 := (fun (q8 : ¬Tropic.Good Mist.kit false false q3) => Tropic.Step.prod_nz Mist.kit q10 q3 q16 rfl q14 q8 q102 :);
     have q105 := (Tropic.Step.of_zero Mist.kit q3 false (Classical.byContradiction q104) :); (Mist.Rule.bridge_pn q2 q3 false q7 q105 (Classical.byContradiction q98) :)
   exact Classical.byContradiction q107)

lemma delta_add_le {P Q} (h : E.rho w Q ≤ E.rho w P) (hQ : E.rho w Q < 1) :
    E.delta w (P+Q) ≤ E.delta w P := by
  rcases h.lt_or_eq with h|h
  · exact delta_add_lt h
  · rw [E.delta_small w (by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 _
                             let q2 := Model.rho E.toModel w (P + Q)
                             let q3 := Model.rho E.toModel w Q
                             let q4 := Model.rho E.toModel w P
                             let q5 : ℝ := Tropic.Op.sup Mist.kit q4 q3
                             let q6 := Real.log q5
                             let q7 : ℝ := Tropic.Op.sub Mist.kit q6 (Real.log q3)
                             let q8 : ℝ := Tropic.Step.one Mist.kit
                             let q9 : ℝ := Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)
                             have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q11 := World.loss w 2
                             let q12 : ℝ := Tropic.Op.mul Mist.kit q11 q5
                             let q13 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h =>
                                                                      Tropic.Op.sub Mist.kit q6 (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                      Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q2)) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8
                               (fun h => q9) fun h => Real.log q11)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q11) q6) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                               (Real.log q11) q6) (Real.log q12)) (Tropic.fork Mist.kit 12 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)))) }
                             have q14 := Tropic.spot_intro Mist.kit q13 2 (Tropic.Op.sub Mist.kit q6 (Real.log q4)) 27 rfl rfl
                             have q15 := Tropic.spot_intro Mist.kit q13 1 (Real.log q4) 27 rfl rfl
                             have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro Mist.kit q13 3 q6 27 rfl rfl) (Tropic.Op.subRow Mist.kit q6 (Real.log q4))
                             have q17 := Tropic.spot_intro Mist.kit q13 0 (Real.log q3) 27 rfl rfl
                             have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 4 q7 27 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro Mist.kit q13 3 q6 27 rfl rfl) (Tropic.Op.subRow Mist.kit q6 (Real.log q3))
                             have q19 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzNeg _ _ _ q18)
                             have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) (@Mist.Rule.eq_log _ _ h)) _ q19
                             have q22 := Tropic.spot_intro Mist.kit q13 7 (Real.log q8) 27 rfl rfl
                             have q23 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q3)
                             have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 8 q9 27 rfl rfl) _ _ q17 _ _ q22 q23
                             have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q18
                             have q26 := Tropic.spot_intro Mist.kit q13 6 (Real.log q2) 27 rfl rfl
                             have q27 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q2)
                             have q28 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q13 5 _ 27 rfl rfl) _ _ q26 _ _ q22 q27
                             have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 9 _ 27 rfl rfl) q6 _ (Tropic.spot_intro Mist.kit q13 3 q6 27 rfl rfl) _ _
                               (@Tropic.spot_intro _ q13 10 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q13 12 _ 27 rfl rfl) _ _
                               (@Tropic.spot_intro _ q13 10 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _)))
                             have q30 := Tropic.spot_intro Mist.kit q13 9 (Real.log q11) 27 rfl rfl
                             have q31 := Mist.Rule.eq_log _ q8 (@World.loss_ultra _ qi1 2)
                             have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q30 _ _ q22 q31)
                             have q33 := Tropic.spot_intro Mist.kit q13 13 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) 27 rfl rfl
                             have q34 := Tropic.spot_intro Mist.kit q13 12 (Real.log q12) 27 rfl rfl
                             have q35 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q12)
                             have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q33 _ _ q34 _ _ q26 q35) _ q32
                             have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q28 _ q25) _ (Tropic.Lin.rzPlus _ _ _ q29 _ q36)
                             have q38 := Tropic.Step.of_zero Mist.kit (Real.log q8) true Real.log_one
                             have q46 := fun (q43 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q3)) => have q44 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q3))
                               (Tropic.Op.leSub Mist.kit q8 q3) q43 :); (@Iff.mp (q3 < 1) _ (Tropic.Op.ltNot Mist.kit q3 q8) hQ q44 :)
                             have q47 := Mist.Rule.bridge_pn q8 q3 false q46 (@Iff.mpr _ _ (@Mist.Rule.eq_sign q3 q4 _ h) (@And.left _ _ (@Model.rho_basic _ w P)))
                             have q54 := @Iff.mpr (Tropic.Good Mist.kit true false q3) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ _ false h) (@And.left _ _ (@Model.rho_basic _ w P))
                             have q55 := Mist.Rule.eq_sign _ q8 true (@World.loss_ultra _ qi1 2)
                             have q57 := fun (q53 : Tropic.Good Mist.kit false false q11) => have q56 := (@Iff.mp (Tropic.Good Mist.kit true true q11) (Tropic.Good Mist.kit true true q8) q55 (Tropic.Step.of_zero Mist.kit q11 true q53) :);
                               (Mist.Rule.bridge_pn q8 q3 false q46 q54 q56 :)
                             have q59 := Mist.Rule.eq_sign _ q8 false (@World.loss_ultra _ qi1 2)
                             have q61 := @Iff.mp (q4 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q8)) (Tropic.Op.leSub Mist.kit q4 q8) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
                             have q63 := fun (q60 : ¬Tropic.Good Mist.kit true false q8) => Mist.Rule.bridge_np q4 q8 true q61 q60 (@And.left _ _ (@Model.rho_basic _ w P))
                             have q64 := @Iff.mpr (Tropic.Good Mist.kit true false q11) (Tropic.Good Mist.kit true false q8) q59 (Classical.byContradiction q63)
                             have q66 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q12)) (Tropic.Op.leSub Mist.kit q2 q12) (@And.left _ _ (@Model.rho_add_rules _ w P Q))
                             have q98 := fun (q1 : ¬q2 < 1) => have q41 := (fun (q39 : ¬Tropic.Op.le Mist.kit q8 q2) => have q40 := (@Iff.mpr (q2 < 1) _ (Tropic.Op.ltNot Mist.kit q2 q8) q39 :); (q1 q40 :) :); have q42 := (@Iff.mp _
                               (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q2)) (Tropic.Op.leSub Mist.kit q8 q2) (Classical.byContradiction q41) :); have q48 := (Tropic.Lin.ofGood _ _ true q9 true _ _
                               (@Tropic.spot_intro _ q13 5 _ 27 rfl rfl) (Mist.Rule.bridge_lr q8 q2 false q42 q47) :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))
                               (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q22 q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q37) _ q49 :); have q68 := (fun
                               (q58 : Tropic.Good Mist.kit false false q5) => have q65 := (Tropic.Step.prod_sign _ _ _ q12 rfl _ _ q64 (Tropic.Step.of_zero Mist.kit q5 true q58) :); have q67 := (Mist.Rule.bridge_nn q8 q2 true q42
                               (Mist.Rule.bridge_nn q2 q12 true q66 q65) :); (Mist.Rule.bridge_pn q8 q3 false q46 q54 q67 :) :); have q69 := (Tropic.Step.prod_nz Mist.kit q11 q5 q12 rfl q57 q68 :); have q70 := (Tropic.Step.of_zero Mist.kit
                               (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) q6) (Real.log q12)) false (Mist.Rule.log_mul _ _ _ rfl q69) :); have q71 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
                               (@Tropic.spot_intro _ q13 11 _ 27 rfl rfl) q70 :); have q74 := (fun (q72 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_pn q8 q3 false q46 q54 (Mist.Rule.bridge_nn q8 q2 true q42 q72) :);
                               have q75 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q33 (Mist.Rule.bridge_lr q2 q12 false q66 q74) :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 11)) q71 (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 27 13))) q75 :); have q84 := (fun (q21 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q5 q4)) => have q51 := (Mist.Rule.bridge_eq _ _
                               (Tropic.Op.maxComp Mist.kit q4 q3 q21) :); have q52 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q13 4 q7 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q7 true q51) :);
                               have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) q52 _ q76 :); have q79 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q4 q3 q21) :); have q82 := (fun
                               (q78 : Tropic.Good Mist.kit true true q3) => have q80 := (Tropic.Step.prod_sign Mist.kit q11 q5 q12 (@Eq.refl ℝ q12) false true q64 (Mist.Rule.bridge_nn q5 q3 true q79 q78) :);
                               have q81 := (Mist.Rule.bridge_nn q8 q2 true q42 (Mist.Rule.bridge_nn q2 q12 true q66 q80) :); (Mist.Rule.bridge_pn q8 q3 false q46 q54 q81 :) :); (Tropic.Lin.finish Mist.kit q13 true q9 true (Tropic.Pack.spot
                               (Nat.pow 27 8)) (Tropic.spot_intro Mist.kit q13 8 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5))
                               (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8))
                               (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 0)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 3)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 27 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 27 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q77) 0 (@Tropic.checked _ q13 _ 27 rfl rfl) (Mist.Rule.bridge_s q8 q3 false q46 q82) :) :);
                               have q85 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q84) :); have q86 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q6 (Real.log q4)) true q85 :); have q87 := (Tropic.Lin.plus _ _ _ _ _
                               (Tropic.Lin.ofZero _ _ true q7 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q14 q86) :); have q90 := (Tropic.Step.of_zero _ _ true
                               (Classical.byContradiction q84) :); have q94 := (fun (q89 : Tropic.Good Mist.kit true true q3) => have q91 := (@Iff.mp (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q4)
                               (Mist.Rule.eq_sign _ _ true h) q89 :); have q92 := (Tropic.Step.prod_sign Mist.kit q11 q5 q12 (@Eq.refl ℝ q12) false true q64 (Mist.Rule.bridge_nn q5 q4 true q90 q91) :);
                               have q93 := (Mist.Rule.bridge_nn q8 q2 true q42 (Mist.Rule.bridge_nn q2 q12 true q66 q92) :); (Mist.Rule.bridge_pn q8 q3 false q46 q54 q93 :) :); have q96 := (fun (q88 : Tropic.Good Mist.kit true true q7) =>
                               Tropic.Lin.finish Mist.kit q13 true q9 true (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro Mist.kit q13 8 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13))
                               (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 27 7)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 27 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))))) (@Tropic.Lin.plus _ q13 _ q9 _ q50 _ (@Tropic.Lin.plus _ q13 _ q9 _
                               (@Tropic.Lin.ofGood _ q13 _ q9 _ q7 _ (Tropic.spot_intro Mist.kit q13 4 q7 27 rfl rfl) q88) _ q76)) 0 (@Tropic.checked _ q13 _ 27 rfl rfl) (Mist.Rule.bridge_s q8 q3 false q46 q94) :);
                               (Tropic.Lin.finish Mist.kit q13 true q7 true (Tropic.Pack.spot (Nat.pow 27 4)) (@Tropic.spot_intro _ _ 4 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 27 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) q87 0 (@Tropic.checked _ q13 _ 27 rfl rfl) q96 :)
                             exact Classical.byContradiction q98)), E.delta_small w (by (set_option backward.isDefEq.respectTransparency false in
                                                                                         let q2 := Model.rho E.toModel w P
                                                                                         let q3 : ℝ := Tropic.Step.one Mist.kit
                                                                                         let q4 := Model.rho E.toModel w Q
                                                                                         let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)
                                                                                         have q6 := Tropic.spot_intro Mist.kit ({ base := 11, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit
                                                                                                                                    (Real.log q3) (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log q3)
                                                                                           (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => q5)) }) 3 (Real.log q4) 11 rfl rfl
                                                                                         have q7 := Tropic.spot_intro Mist.kit ({ base := 11, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit
                                                                                                                                    (Real.log q3) (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log q3)
                                                                                           (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => q5)) }) 1 (Real.log q2) 11 rfl rfl
                                                                                         have q8 := Tropic.Lin.req _ _ _ _ q6 _ _ q7 (Mist.Rule.eq_log _ _ h)
                                                                                         have q9 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q4)
                                                                                         have q10 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 4 q5 11 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) q9
                                                                                         have q11 := Tropic.Lin.rzPlus _ _ _ q8 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                                                                         have q12 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q2)
                                                                                         have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) q12
                                                                                         have q14 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q11)
                                                                                         have q22 := fun (q19 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4)) => have q20 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                                                                           (Tropic.Op.sub Mist.kit q3 q4)) (Tropic.Op.leSub Mist.kit q3 q4) q19 :); (@Iff.mp (q4 < 1) _ (Tropic.Op.ltNot Mist.kit q4 q3) hQ q20 :)
                                                                                         have q23 := Mist.Rule.bridge_pn q3 q4 false q22 (@And.left _ _ (@Model.rho_basic _ w Q))
                                                                                         have q24 := Tropic.spot_intro Mist.kit ({ base := 11, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit
                                                                                                                                     (Real.log q3) (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log q3)
                                                                                           (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => q5)) }) 0 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2)) 11 rfl rfl
                                                                                         have q32 := fun (q1 : ¬q2 < 1) => have q17 := (fun (q15 : ¬Tropic.Op.le Mist.kit q3 q2) => have q16 := (@Iff.mpr (q2 < 1) _
                                                                                           (Tropic.Op.ltNot Mist.kit q2 q3) q15 :); (q1 q16 :) :); have q18 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q2))
                                                                                           (Tropic.Op.leSub Mist.kit q3 q2) (Classical.byContradiction q17) :); have q25 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q24
                                                                                           (Mist.Rule.bridge_lr q3 q2 false q18 q23) :); have q26 := (Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q25 :);
                                                                                           have q30 := (fun (q27 : Tropic.Good Mist.kit true true q4) => have q28 := (Mist.Rule.bridge_nn q3 q2 true q18 (@Iff.mp _ _
                                                                                           (@Mist.Rule.eq_sign q4 q2 _ h) q27) :); (Mist.Rule.bridge_pn q3 q4 false q22 (@And.left _ _ (@Model.rho_basic _ w Q)) q28 :) :);
                                                                                           (Tropic.Lin.finish Mist.kit ({ base := 11, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                                                            (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log q3) (Tropic.fork Mist.kit 3
                                                                                              (fun h => Real.log q4) fun h => q5)) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) q26 0
                                                                                              (@Tropic.checked _ _ _ 11 rfl rfl) (Mist.Rule.bridge_s q3 q4 false q22 q30) :)
                                                                                         exact Classical.byContradiction q32))]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := Model.rho E.toModel w (P + Q)
     let q3 := Model.rho E.toModel w P
     have q4 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
     let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
     let q6 := Model.rho E.toModel w Q
     let q7 : ℝ := Tropic.Op.sup Mist.kit q3 q6
     let q8 := Real.log q7
     have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q10 := World.loss w 2
     let q11 : ℝ := Tropic.Op.mul Mist.kit q10 q7
     let q12 : ℝ := Tropic.Step.one Mist.kit
     let q13 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q2))
                                              (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit q8 (Real.log q3)) (Tropic.fork Mist.kit 4 (fun h => q8) fun h => Real.log q10))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6
       (fun h => Tropic.Op.add Mist.kit (Real.log q10) q8) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) fun h => Real.log q11)) (Tropic.fork Mist.kit 10
       (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) fun h => Real.log q12) (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit q8 (Real.log q6)))) }
     have q14 := Tropic.spot_intro Mist.kit q13 1 (Real.log q3) 25 rfl rfl
     have q15 := Tropic.spot_intro Mist.kit q13 2 (Real.log q2) 25 rfl rfl
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 0 q5 25 rfl rfl) _ _ q14 _ _ q15 q4
     have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q13 3 _ 25 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro Mist.kit q13 4 q8 25 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q3))
     have q18 := Tropic.spot_intro Mist.kit q13 5 (Real.log q10) 25 rfl rfl
     have q19 := Tropic.Lin.radd _ _ _ _ q18 _ _ (Tropic.spot_intro Mist.kit q13 4 q8 25 rfl rfl) _ _ (@Tropic.spot_intro _ q13 6 _ 25 rfl rfl) rfl
     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
     have q21 := Tropic.spot_intro Mist.kit q13 10 (Real.log q12) 25 rfl rfl
     have q22 := Mist.Rule.eq_log _ q12 (@World.loss_ultra _ qi1 2)
     have q23 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q18 _ _ q21 q22)
     have q24 := Tropic.spot_intro Mist.kit q13 9 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) 25 rfl rfl
     have q25 := Tropic.spot_intro Mist.kit q13 8 (Real.log q11) 25 rfl rfl
     have q26 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q11)
     have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ q15 q26) _ q23
     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q13 8 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q13 6 _ 25 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q27
     have q29 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q28)
     have q30 := Tropic.Step.of_zero Mist.kit (Real.log q12) true Real.log_one
     have q31 := Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q21 q30)
     have q33 := Tropic.spot_intro Mist.kit q13 11 (Real.log q6) 25 rfl rfl
     have q34 := Tropic.Lin.req _ _ _ _ q33 _ _ q14 (Mist.Rule.eq_log _ _ h)
     have q35 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q13 12 _ 25 rfl rfl) _ _ q33 _ _ (Tropic.spot_intro Mist.kit q13 4 q8 25 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q6))
     have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q34) _ q35
     have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q36
     have q38 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 7 _ 25 rfl rfl) _ _ q25 _ _ (@Tropic.spot_intro _ q13 6 _ 25 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q39 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q27)
     have q40 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q21 q30)
     have q41 := Tropic.spot_intro Mist.kit q13 12 (Tropic.Op.sub Mist.kit q8 (Real.log q6)) 25 rfl rfl
     have q48 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q12)) (Tropic.Op.leSub Mist.kit q2 q12) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
     have q49 := Mist.Rule.eq_sign _ q12 true (@World.loss_ultra _ qi1 2)
     have q54 := Mist.Rule.eq_sign _ q12 false (@World.loss_ultra _ qi1 2)
     have q56 := @Iff.mp (q6 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q12)) (Tropic.Op.leSub Mist.kit q6 q12) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w Q)))
     have q58 := fun (q55 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.bridge_np q6 q12 true q56 q55 (@And.left _ _ (@Model.rho_basic _ w Q))
     have q59 := @Iff.mpr (Tropic.Good Mist.kit true false q10) (Tropic.Good Mist.kit true false q12) q54 (Classical.byContradiction q58)
     have q61 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q11)) (Tropic.Op.leSub Mist.kit q2 q11) (@And.left _ _ (@Model.rho_add_rules _ w P Q))
     have q89 := fun (q1 : ¬q2 ≤ q3) => have q47 := (fun (q45 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => have q46 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3))
       (Tropic.Op.leSub Mist.kit q2 q3) q45 :); (q1 q46 :) :); have q52 := (fun (q44 : Tropic.Good Mist.kit false false q10) => have q50 := (@Iff.mp (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q12) q49
       (Tropic.Step.of_zero Mist.kit q10 true q44) :); (Mist.Rule.bridge_pn q2 q3 false q47 (@Iff.mp _ _ (@Mist.Rule.eq_sign q6 q3 _ h) (@And.left _ _ (@Model.rho_basic _ w Q))) (Mist.Rule.bridge_nn q2 q12 true q48 q50) :) :);
       have q63 := (fun (q53 : Tropic.Good Mist.kit false false q7) => have q60 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ q59 (Tropic.Step.of_zero Mist.kit q7 true q53) :); (Mist.Rule.bridge_pn q2 q3 false q47 (@Iff.mp _ _
       (@Mist.Rule.eq_sign q6 q3 _ h) (@And.left _ _ (@Model.rho_basic _ w Q))) (Mist.Rule.bridge_nn q2 q11 true q61 q60) :) :); have q64 := (Tropic.Step.prod_nz Mist.kit q10 q7 q11 rfl q52 q63 :); have q65 := (Tropic.Step.of_zero Mist.kit
       (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) q8) (Real.log q11)) false (Mist.Rule.log_mul _ _ _ rfl q64) :); have q66 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro _ q13 7 _ 25 rfl rfl) q65 :);
       have q67 := (Mist.Rule.bridge_pn q2 q3 false q47 (@Iff.mp _ _ (@Mist.Rule.eq_sign q6 q3 _ h) (@And.left _ _ (@Model.rho_basic _ w Q))) :); have q68 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q24
       (Mist.Rule.bridge_lr q2 q11 false q61 q67) :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 7)) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q68 :); have q78 := (fun
       (q32 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q3)) => have q42 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q3 q6 q32) :); have q43 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q8
       (Real.log q6)) true q42 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q41 q43) _ q69 :); have q72 := (Tropic.Step.of_zero _ _ true
       (Tropic.Op.maxComp Mist.kit q3 q6 q32) :); have q76 := (fun (q71 : Tropic.Good Mist.kit true true q3) => have q73 := (@Iff.mpr (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q3)
       (Mist.Rule.eq_sign _ _ true h) q71 :); have q74 := (Tropic.Step.prod_sign Mist.kit q10 q7 q11 (@Eq.refl ℝ q11) false true q59 (Mist.Rule.bridge_nn q7 q6 true q72 q73) :); (Mist.Rule.bridge_pn q2 q3 false q47 (@Iff.mp _ _
       (@Mist.Rule.eq_sign q6 q3 _ h) (@And.left _ _ (@Model.rho_basic _ w Q))) (Mist.Rule.bridge_nn q2 q11 true q61 q74) :) :); (Tropic.Lin.finish Mist.kit q13 true q5 true (Tropic.Pack.spot (Nat.pow 25 0))
       (Tropic.spot_intro Mist.kit q13 0 q5 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot
       (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot
       (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q70) 0
       (@Tropic.checked _ q13 _ 25 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q47 q76) :) :); have q79 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q78) :); have q80 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q8
       (Real.log q3)) true q79 :); have q81 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro _ q13 3 _ 25 rfl rfl) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q81 _ q69 :);
       have q84 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q78) :); have q87 := (fun (q83 : Tropic.Good Mist.kit true true q3) => have q85 := (Tropic.Step.prod_sign Mist.kit q10 q7 q11 (@Eq.refl ℝ q11) false true q59
       (Mist.Rule.bridge_nn q7 q3 true q84 q83) :); (Mist.Rule.bridge_pn q2 q3 false q47 (@Iff.mp _ _ (@Mist.Rule.eq_sign q6 q3 _ h) (@And.left _ _ (@Model.rho_basic _ w Q))) (Mist.Rule.bridge_nn q2 q11 true q61 q85) :) :);
       (Tropic.Lin.finish Mist.kit q13 true q5 true (Tropic.Pack.spot (Nat.pow 25 0)) (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
          (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 25 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q82) 0 (@Tropic.checked _ q13 _ 25 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q47 q87) :)
     exact Classical.byContradiction q89)

variable {m d : ℕ} {f g : Pt → ℂ}

omit [Mist.Ultra w.v] in
private lemma ne_of_probe {P Q}
    (hlt : feeS E m d w f P < feeS E m d w f Q) :
    f ≠ 0 := by
  rintro rfl
  simp [feeS] at hlt

lemma Sects.root_near (hf : f ∈ Sects E m d) {P Q}
    (hQ : E.rho w (Q-P) < 1) (hlt : feeS E m d w f P < feeS E m d w f Q) :
    ∃ R, f R = 0 ∧ E.rho w (R-P) < E.rho w (Q-P) := by
  obtain ⟨R,hR,c,hc,e⟩ := Sects.factor hf (ne_of_probe hlt) w
  by_contra! hn
  rw [e,e] at hlt
  apply hlt.not_ge
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => E.delta_nonneg ..)
    (fun i _ => ?_)) hc.le
  rw [show Q-R i = (P-R i) + (Q-P) by abel]
  refine delta_add_le ?_ hQ
  rw [E.rho_sub_swap w P]
  exact hn _ ((hR _).mpr ⟨i,rfl⟩)

lemma probe_of_approx {P Q}
    (hp : feeS E m d w g P < feeS E m d w g Q)
    (h1 : feeS E m d w (f-g) P < feeS E m d w g Q)
    (h2 : feeS E m d w (f-g) Q < feeS E m d w g Q) :
    feeS E m d w f P < feeS E m d w f Q := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := feeS E m d w f P
   let q3 := feeS E m d w f Q
   have q4 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q2)
   let q5 := feeS E m d w g P
   let q6 := feeS E m d w (f - g) P
   let q7 : ℝ := Tropic.Op.sup Mist.kit q5 q6
   let q8 := feeS E m d w (f - g) Q
   let q9 : ℝ := Tropic.Op.sup Mist.kit q3 q8
   let q10 := feeS E m d w g Q
   let q11 := Real.log q10
   let q12 : ℝ := Tropic.Op.sub Mist.kit q11 (Real.log q5)
   let q13 : ℝ := Tropic.Op.sub Mist.kit q11 (Real.log q8)
   let q14 : ℝ := Tropic.Op.sub Mist.kit q11 (Real.log q6)
   let q15 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2)) fun h => Real.log q2)
                                            (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q5) fun h =>
                                            Real.log q7) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q7)) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q3)) fun h =>
                                            Real.log q9)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit q11 (Real.log q9)) fun h => q11) (Tropic.fork Mist.kit 11 (fun h => q12)
     fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q8))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Real.log q8) fun h => q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6))
     (Tropic.fork Mist.kit 16 (fun h => Real.log q6) fun h => q14)))) }
   have q16 := Tropic.spot_intro Mist.kit q15 0 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2)) 25 rfl rfl
   have q17 := Tropic.spot_intro Mist.kit q15 1 (Real.log q2) 25 rfl rfl
   have q18 := Tropic.spot_intro Mist.kit q15 2 (Real.log q3) 25 rfl rfl
   have q19 := Tropic.spot_intro Mist.kit q15 4 (Real.log q5) 25 rfl rfl
   have q20 := Tropic.spot_intro Mist.kit q15 3 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)) 25 rfl rfl
   have q21 := Tropic.spot_intro Mist.kit q15 5 (Real.log q7) 25 rfl rfl
   have q22 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q5)
   have q23 := Tropic.spot_intro Mist.kit q15 6 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q7)) 25 rfl rfl
   have q24 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q7)
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q19 _ _ q21 q22) _ (Tropic.Lin.radd _ _ _ _ q23 _ _ q21 _ _ q17 q24)
   have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q4) _ q25
   have q27 := Tropic.spot_intro Mist.kit q15 9 (Tropic.Op.sub Mist.kit q11 (Real.log q9)) 25 rfl rfl
   have q28 := Tropic.spot_intro Mist.kit q15 8 (Real.log q9) 25 rfl rfl
   have q29 := Tropic.Lin.radd _ _ _ _ q27 _ _ q28 _ _ (Tropic.spot_intro Mist.kit q15 10 q11 25 rfl rfl) (Tropic.Op.subRow Mist.kit q11 (Real.log q9))
   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q15 11 q12 25 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro Mist.kit q15 10 q11 25 rfl rfl) (Tropic.Op.subRow Mist.kit q11 (Real.log q5))
   have q31 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzNeg _ _ _ q30)
   have q32 := Tropic.spot_intro Mist.kit q15 7 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q3)) 25 rfl rfl
   have q33 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q3)
   have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q32 _ _ q18 _ _ q28 q33) _ q31
   have q35 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q34)
   have q43 := fun (q41 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q8)) => have q42 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q8)) (Tropic.Op.leSub Mist.kit q10 q8) q41 :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q8 q10) h2 q42 :)
   have q44 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q9)) (Tropic.Op.leSub Mist.kit q10 q9) (@And.left _ _ (@And.right _ _ (@feeS_ultra E m d w qi1 f g Q)))
   have q46 := Tropic.spot_intro Mist.kit q15 13 (Real.log q8) 25 rfl rfl
   have q47 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q15 14 q13 25 rfl rfl) _ _ q46 _ _ (Tropic.spot_intro Mist.kit q15 10 q11 25 rfl rfl) (Tropic.Op.subRow Mist.kit q11 (Real.log q8))
   have q48 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzNeg _ _ _ q47)
   have q49 := Tropic.spot_intro Mist.kit q15 12 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q8)) 25 rfl rfl
   have q50 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q8)
   have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q49 _ _ q46 _ _ q28 q50) _ q48
   have q54 := Mist.Rule.bridge_pn q10 q8 false q43 (feeS_nonneg E m d w (f - g) Q)
   have q55 := Tropic.Lin.ofGood _ _ true q13 true _ _ q27 (Mist.Rule.bridge_lr q10 q9 false q44 q54)
   have q64 := fun (q45 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q9 q3)) => have q52 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q3 q8 q45) :); have q53 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
     (Real.log q9) (Real.log q8)) true q52 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q49 q53) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 9))) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q51) _ q56 :); have q59 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q3 q8 q45) :); have q62 := (fun
     (q58 : Tropic.Good Mist.kit true true q8) => have q60 := (Mist.Rule.bridge_nn q10 q9 true q44 (Mist.Rule.bridge_nn q9 q8 true q59 q58) :); (Mist.Rule.bridge_pn q10 q8 false q43 (feeS_nonneg E m d w (f - g) Q) q60 :) :);
     (Tropic.Lin.finish Mist.kit q15 true q13 true (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.spot_intro Mist.kit q15 14 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 8)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 25 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) q57 0 (@Tropic.checked _ q15 _ 25 rfl rfl)
        (Mist.Rule.bridge_s q10 q8 false q43 q62) :)
   have q65 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q64)
   have q68 := fun (q40 : Tropic.Good Mist.kit true true q3) => have q66 := (Mist.Rule.bridge_nn q10 q9 true q44 (Mist.Rule.bridge_nn q9 q3 true q65 q40) :); (Mist.Rule.bridge_pn q10 q8 false q43 (feeS_nonneg E m d w (f - g) Q) q66 :)
   have q71 := Tropic.spot_intro Mist.kit q15 15 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) 25 rfl rfl
   have q72 := Tropic.spot_intro Mist.kit q15 16 (Real.log q6) 25 rfl rfl
   have q73 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q6)
   have q74 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q71 _ _ q72 _ _ q21 q73) _ (Tropic.Lin.radd _ _ _ _ q23 _ _ q21 _ _ q17 q24)
   have q75 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q4) _ q74
   have q76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q15 17 q14 25 rfl rfl) _ _ q72 _ _ (Tropic.spot_intro Mist.kit q15 10 q11 25 rfl rfl) (Tropic.Op.subRow Mist.kit q11 (Real.log q6))
   have q77 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzNeg _ _ _ q76)
   have q78 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q32 _ _ q18 _ _ q28 q33) _ q77
   have q79 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q75 _ q78)
   have q88 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q7)) (Tropic.Op.leSub Mist.kit q2 q7) (@And.left _ _ (@feeS_ultra E m d w qi1 f g P))
   have q90 := Mist.Rule.bridge_eq _ _ (Classical.byContradiction q64)
   have q91 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q3)) true q90
   have q92 := Tropic.Lin.ofGood _ _ true q14 true _ _ q27 (Mist.Rule.bridge_lr q10 q9 false q44 q54)
   have q93 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q32 q91) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q92
   have q98 := fun (q96 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q6)) => have q97 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q6)) (Tropic.Op.leSub Mist.kit q10 q6) q96 :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q6 q10) h1 q97 :)
   have q110 := Tropic.Lin.ofGood _ _ true q12 true _ _ q27 (Mist.Rule.bridge_lr q10 q9 false q44 q54)
   have q111 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q32 q91) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q110
   have q117 := fun (q115 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q5)) => have q116 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q5)) (Tropic.Op.leSub Mist.kit q10 q5) q115 :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q5 q10) hp q116 :)
   have q125 := fun (q1 : ¬q2 < q3) => have q38 := (fun (q36 : ¬Tropic.Op.le Mist.kit q3 q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 q3) q36) :); have q39 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q2))
     (Tropic.Op.leSub Mist.kit q3 q2) (Classical.byContradiction q38) :); have q69 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q16 (Mist.Rule.bridge_lr q3 q2 false q39 q68) :); have q82 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q16
     (Mist.Rule.bridge_lr q3 q2 false q39 q68) :); have q87 := (fun (q84 : Tropic.Good Mist.kit true true q2) => have q85 := (Mist.Rule.bridge_nn q9 q3 true q65 (Mist.Rule.bridge_nn q3 q2 true q39 q84) :);
     (Mist.Rule.bridge_pn q10 q8 false q43 (feeS_nonneg E m d w (f - g) Q) (Mist.Rule.bridge_nn q10 q9 true q44 q85) :) :); have q89 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q23 (Mist.Rule.bridge_lr q2 q7 false q88 q87) :);
     have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q89 _ q93 :); have q106 := (fun (q70 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q5)) => have q80 := (Mist.Rule.bridge_eq _ _
     (Tropic.Op.maxComp Mist.kit q5 q6 q70) :); have q81 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q6)) true q80 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 0))) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q71 q81) :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q79 _ q83) _ q94 :);
     have q100 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q5 q6 q70) :); have q104 := (fun (q99 : Tropic.Good Mist.kit true true q6) => have q101 := (Mist.Rule.bridge_nn q2 q7 true q88
     (Mist.Rule.bridge_nn q7 q6 true q100 q99) :); have q102 := (Mist.Rule.bridge_nn q9 q3 true q65 (Mist.Rule.bridge_nn q3 q2 true q39 q101) :); (Mist.Rule.bridge_pn q10 q8 false q43 (feeS_nonneg E m d w (f - g) Q)
     (Mist.Rule.bridge_nn q10 q9 true q44 q102) :) :); (Tropic.Lin.finish Mist.kit q15 true q14 true (Tropic.Pack.spot (Nat.pow 25 17)) (Tropic.spot_intro Mist.kit q15 17 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 17)) (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 9)))))) q95 0 (@Tropic.checked _ q15 _ 25 rfl rfl) (Mist.Rule.bridge_s q10 q6 false q98 q104) :) :); have q107 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q106) :); have q108 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q5)) true q107 :); have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))
     (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q20 q108) :); have q112 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q23 (Mist.Rule.bridge_lr q2 q7 false q88 q87) :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 6))) q112 _ q111 :); have q114 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q35 _ q109) _ q113 :); have q119 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q106) :); have q123 := (fun
     (q118 : Tropic.Good Mist.kit true true q5) => have q120 := (Mist.Rule.bridge_nn q2 q7 true q88 (Mist.Rule.bridge_nn q7 q5 true q119 q118) :); have q121 := (Mist.Rule.bridge_nn q9 q3 true q65
     (Mist.Rule.bridge_nn q3 q2 true q39 q120) :); (Mist.Rule.bridge_pn q10 q8 false q43 (feeS_nonneg E m d w (f - g) Q) (Mist.Rule.bridge_nn q10 q9 true q44 q121) :) :);
     (Tropic.Lin.finish Mist.kit q15 true q12 true (Tropic.Pack.spot (Nat.pow 25 11)) (@Tropic.spot_intro _ _ 11 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot
        (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot
        (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))) q114 0 (@Tropic.checked _ q15 _ 25 rfl rfl)
        (Mist.Rule.bridge_s q10 q5 false q117 q123) :)
   exact Classical.byContradiction q125)

lemma Sects.split_near (hf : f ∈ Sects E m d)
    {ι : Type*} [Fintype ι] [Nonempty ι] (R : ι → Pt) {r : ℝ}
    (hc : Fintype.card ι = m^2*d)
    (hr : r < 1)
    (hsep : Pairwise fun i j => r ≤ E.rho w (R i - R j))
    (probe : ∀ i, ∃ P, E.rho w (P-R i) ≤ r ∧
      feeS E m d w f (R i) < feeS E m d w f P) :
    ∃ S : ι → Pt, SplitS E m d f S ∧
      (∀ i, E.rho w (S i - R i) < r) ∧
      (∀ i X, f X = 0 → E.rho w (X-R i) < r → X = S i) := by
  choose P hP hp using probe
  choose S hz hs using fun i => Sects.root_near hf ((hP i).trans_lt hr) (hp i)
  have close := fun i => (hs i).trans_le (hP i)
  have uniq (i j : ι) (h : E.rho w (S i - R j) < r) : i = j := by
    by_contra ne
    have t := hsep ne
    dsimp only at t
    rw [show R i - R j = (S i - R j) - (S i - R i) by abel] at t
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _
     let q2 := Model.rho E.toModel w (S i - R j)
     let q3 : ℝ := Tropic.Op.sub Mist.kit (Real.log r) (Real.log q2)
     let q4 := Model.rho E.toModel w (S i - R j - (S i - R i))
     let q5 := Model.rho E.toModel w (S i - R i)
     let q6 : ℝ := Tropic.Op.sup Mist.kit q2 q5
     let q7 := Real.log q6
     have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q9 := World.loss w 2
     let q10 : ℝ := Tropic.Op.mul Mist.kit q9 q6
     let q11 : ℝ := Tropic.Step.one Mist.kit
     let q12 : ℝ := Tropic.Op.sub Mist.kit (Real.log r) (Real.log q5)
     let q13 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q3) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log r)
                                              fun h => Tropic.Op.sub Mist.kit (Real.log r) (Real.log q4))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit q7 (Real.log q2))
                                              (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q9) q7) fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q7) (Real.log q10)) (Tropic.fork Mist.kit 10 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q10))) (Tropic.fork Mist.kit 13
       (Tropic.fork Mist.kit 12 (fun h => Real.log q11) fun h => q12) (Tropic.fork Mist.kit 14 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit q7 (Real.log q5)))) }
     have q14 := Tropic.spot_intro Mist.kit q13 1 (Real.log q2) 27 rfl rfl
     have q15 := Tropic.spot_intro Mist.kit q13 2 (Real.log r) 27 rfl rfl
     have q16 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log q2)
     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 0 q3 27 rfl rfl) _ _ q14 _ _ q15 q16
     have q18 := Tropic.spot_intro Mist.kit q13 3 (Tropic.Op.sub Mist.kit (Real.log r) (Real.log q4)) 27 rfl rfl
     have q19 := Tropic.spot_intro Mist.kit q13 4 (Real.log q4) 27 rfl rfl
     have q20 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log q4)
     have q21 := Tropic.spot_intro Mist.kit q13 5 (Tropic.Op.sub Mist.kit q7 (Real.log q2)) 27 rfl rfl
     have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ q14 _ _ (Tropic.spot_intro Mist.kit q13 6 q7 27 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q2))
     have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q15 q20) _ q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q23
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 7 _ 27 rfl rfl) q7 _ (Tropic.spot_intro Mist.kit q13 6 q7 27 rfl rfl) _ _ (@Tropic.spot_intro _ q13 8 _ 27 rfl rfl) rfl) _
       (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 9 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q13 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q13 8 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q26 := Tropic.spot_intro Mist.kit q13 7 (Real.log q9) 27 rfl rfl
     have q27 := Tropic.spot_intro Mist.kit q13 12 (Real.log q11) 27 rfl rfl
     have q28 := Mist.Rule.eq_log _ q11 (@World.loss_ultra _ qi1 2)
     have q29 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q26 _ _ q27 q28)
     have q30 := Tropic.spot_intro Mist.kit q13 11 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q10)) 27 rfl rfl
     have q31 := Tropic.spot_intro Mist.kit q13 10 (Real.log q10) 27 rfl rfl
     have q32 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q10)
     have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q19 q32) _ q29
     have q34 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q33)
     have q38 := fun (q35 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q5)) => have q36 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q5)) (Tropic.Op.leSub Mist.kit r q5) q35 :);
       (Iff.mp (Tropic.Op.ltNot Mist.kit q5 r) (close i) q36 :)
     have q39 := Mist.Rule.bridge_pn r q5 false q38 (@And.left _ _ (@Model.rho_basic _ w _))
     have q40 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q4)) (Tropic.Op.leSub Mist.kit r q4) t
     have q41 := Tropic.Lin.ofGood _ _ true q3 true _ _ q18 (Mist.Rule.bridge_lr r q4 false q40 q39)
     have q42 := Tropic.Step.of_zero Mist.kit (Real.log q11) true Real.log_one
     have q43 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q27 q42)
     have q44 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q34) _ q43
     have q46 := Tropic.spot_intro Mist.kit q13 14 (Real.log q5) 27 rfl rfl
     have q47 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log q5)
     have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 13 q12 27 rfl rfl) _ _ q46 _ _ q15 q47
     have q49 := Tropic.spot_intro Mist.kit q13 15 (Tropic.Op.sub Mist.kit q7 (Real.log q5)) 27 rfl rfl
     have q50 := Tropic.Lin.radd _ _ _ _ q49 _ _ q46 _ _ (Tropic.spot_intro Mist.kit q13 6 q7 27 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q5))
     have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q15 q20) _ q50
     have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q48) _ q51
     have q53 := Tropic.Lin.rzPlus _ _ _ q52 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q33)
     have q54 := Tropic.Lin.ofGood _ _ true q12 true _ _ q18 (Mist.Rule.bridge_lr r q4 false q40 q39)
     have q55 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q27 q42)
     have q56 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q53) _ q55
     have q60 := @Iff.mp (q4 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q11)) (Tropic.Op.leSub Mist.kit q4 q11) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
     have q61 := Mist.Rule.eq_sign _ q11 true (@World.loss_ultra _ qi1 2)
     have q65 := fun (q59 : Tropic.Good Mist.kit false false q9) => have q62 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q11) q61 (Tropic.Step.of_zero Mist.kit q9 true q59) :);
       have q63 := (Mist.Rule.bridge_nn r q4 true q40 (Mist.Rule.bridge_nn q4 q11 true q60 q62) :); (Mist.Rule.bridge_pn r q5 false q38 (@And.left _ _ (@Model.rho_basic _ w _)) q63 :)
     have q67 := Mist.Rule.eq_sign _ q11 false (@World.loss_ultra _ qi1 2)
     let q69 := Model.rho E.toModel w (R i)
     have q70 := @Iff.mp (q69 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q69 q11)) (Tropic.Op.leSub Mist.kit q69 q11) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
     have q72 := fun (q68 : ¬Tropic.Good Mist.kit true false q11) => Mist.Rule.bridge_np q69 q11 true q70 q68 (@And.left _ _ (@Model.rho_basic _ w _))
     have q73 := @Iff.mpr (Tropic.Good Mist.kit true false q9) (Tropic.Good Mist.kit true false q11) q67 (Classical.byContradiction q72)
     have q75 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q10)) (Tropic.Op.leSub Mist.kit q4 q10) (@And.left _ _ (@Model.rho_sub_rules _ w _ _))
     have q78 := fun (q66 : Tropic.Good Mist.kit false false q6) => have q74 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ q73 (Tropic.Step.of_zero Mist.kit q6 true q66) :); have q76 := (Mist.Rule.bridge_nn r q4 true q40
       (Mist.Rule.bridge_nn q4 q10 true q75 q74) :); (Mist.Rule.bridge_pn r q5 false q38 (@And.left _ _ (@Model.rho_basic _ w _)) q76 :)
     have q79 := Tropic.Step.prod_nz Mist.kit q9 q6 q10 rfl q65 q78
     have q80 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q7) (Real.log q10)) false (Mist.Rule.log_mul _ _ _ rfl q79)
     have q81 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro _ q13 9 _ 27 rfl rfl) q80
     have q84 := fun (q82 : Tropic.Good Mist.kit true true q4) => Mist.Rule.bridge_pn r q5 false q38 (@And.left _ _ (@Model.rho_basic _ w _)) (Mist.Rule.bridge_nn r q4 true q40 q82)
     have q85 := Tropic.Lin.ofGood _ _ true q12 true _ _ q30 (Mist.Rule.bridge_lr q4 q10 false q75 q84)
     have q86 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q85
     have q95 := fun (q45 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q6 q2)) => have q57 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q2 q5 q45) :); have q58 := (Tropic.Step.of_zero Mist.kit
       (Tropic.Op.sub Mist.kit q7 (Real.log q5)) true q57 :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q49 q58) _ q86 :);
       have q89 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q2 q5 q45) :); have q93 := (fun (q88 : Tropic.Good Mist.kit true true q5) => have q90 := (Tropic.Step.prod_sign Mist.kit q9 q6 q10 (@Eq.refl ℝ q10) false true q73
       (Mist.Rule.bridge_nn q6 q5 true q89 q88) :); have q91 := (Mist.Rule.bridge_nn r q4 true q40 (Mist.Rule.bridge_nn q4 q10 true q75 q90) :); (Mist.Rule.bridge_pn r q5 false q38 (@And.left _ _ (@Model.rho_basic _ w _)) q91 :) :);
       (Tropic.Lin.finish Mist.kit q13 true q12 true (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.spot_intro Mist.kit q13 13 q12 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 14)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q87) 0
          (@Tropic.checked _ q13 _ 27 rfl rfl) (Mist.Rule.bridge_s r q5 false q38 q93) :)
     have q96 := Mist.Rule.bridge_eq _ _ (Classical.byContradiction q95)
     have q97 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q7 (Real.log q2)) true q96
     have q98 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro _ q13 9 _ 27 rfl rfl) q80
     have q99 := Tropic.Lin.ofGood _ _ true q3 true _ _ q30 (Mist.Rule.bridge_lr q4 q10 false q75 q84)
     have q100 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q99
     have q101 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q21 q97) _ q100
     have q104 := fun (q102 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q2)) => have q103 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q2)) (Tropic.Op.leSub Mist.kit r q2) q102 :);
       (Iff.mp (Tropic.Op.ltNot Mist.kit q2 r) h q103 :)
     have q106 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q95)
     have q110 := fun (q105 : Tropic.Good Mist.kit true true q2) => have q107 := (Tropic.Step.prod_sign Mist.kit q9 q6 q10 (@Eq.refl ℝ q10) false true q73 (Mist.Rule.bridge_nn q6 q2 true q106 q105) :);
       have q108 := (Mist.Rule.bridge_nn r q4 true q40 (Mist.Rule.bridge_nn q4 q10 true q75 q107) :); (Mist.Rule.bridge_pn r q5 false q38 (@And.left _ _ (@Model.rho_basic _ w _)) q108 :)
     have q111 := Tropic.Lin.finish Mist.kit q13 true q3 true (Tropic.Pack.spot (Nat.pow 27 0)) (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q101) 0 (@Tropic.checked _ q13 _ 27 rfl rfl) (Mist.Rule.bridge_s r q2 false q104 q110)
     exact Classical.byContradiction (fun (q1 : ¬False) => q111))
  have split : SplitS E m d f S :=
    ⟨hf,ne_of_probe (hp (Classical.ofNonempty)),hc,
      fun i j h => uniq i j (h.symm ▸ close j),hz⟩
  refine ⟨S,split,close,fun i X hX h => ?_⟩
  obtain ⟨j,rfl⟩ := (split.eq_zero X).mp hX
  rw [uniq j i h]

end OAI.NumberTheory.ShaFiniteness
