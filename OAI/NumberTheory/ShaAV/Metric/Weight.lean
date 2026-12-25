-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Metric.Input

/-!
# Weight construction

We correct the naive metric by solving a contraction-type equation for
duplication. For existence we use monotonicity and a complete lattice.
Compatibility of this metric with other operations follows by showing
that the relevant defect takes fourth powers under duplication, while
remaining bounded above and below, hence identically one.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.AV

set_option maxHeartbeats 4000000 in
private lemma fourth_fix {α : Type*} {C : ℝ} (hC : 1 ≤ C)
    (s : α → α) (d : α → ℝ) (hd : ∀ x, C⁻¹ ≤ d x ∧ d x ≤ C) :
    ∃ f : α → ℝ, (∀ x, C⁻¹ ≤ f x ∧ f x ≤ C) ∧ ∀ x, d x * f x ^ 4 = f (s x) := by
  let I := Set.Icc C⁻¹ C
  have hi (x : I) : C⁻¹ ≤ x.val ∧ x.val ≤ C := x.property
  let F : (α → I) →o (α → I) := {
    toFun := fun f x => ⟨√(√((f (s x)).val / d x)), by
      apply Set.mem_Icc.mpr
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := (f (s x)).val
       let q3 := Tropic.Op.inv Mist.kit C
       let q4 := Tropic.Op.div Mist.kit q2 (d x)
       let q5 := √q4
       let q6 := √q5
       let q7 := Real.log q6
       let q8 := Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q6 2)) (Real.log q5)
       let q9 := Tropic.Op.sub Mist.kit (Real.log q3) q7
       let q10 := Tropic.Step.one Mist.kit
       let q11 := Tropic.Op.sub Mist.kit q7 (Real.log C)
       let q12 : (Tropic.Basis Mist.kit) := { base := 77, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) fun h => Real.log C) (Tropic.fork Mist.kit 2 (fun h =>
                                                Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log (Tropic.Op.inv Mist.kit (d x))) fun h => Real.log (d x)))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                Real.log q2) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.inv Mist.kit (d x)))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                (Real.log q2) (Real.log (Tropic.Op.inv Mist.kit (d x)))) (Real.log q4))) (Tropic.fork Mist.kit 8 (fun h => Real.log q4) (Tropic.fork Mist.kit 9 (fun h => Real.log
                                                (Tropic.Op.pow Mist.kit q5 2)) fun h => Real.log q5)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log
         (Tropic.Op.pow Mist.kit q5 2)) (Real.log q4)) (Tropic.fork Mist.kit 12 (fun h => Real.log (Tropic.Op.pow Mist.kit q6 2)) fun h => q7)) (Tropic.fork Mist.kit 14 (fun h => q8) (Tropic.fork Mist.kit 15 (fun h => q9) fun h =>
         Tropic.Op.sub Mist.kit (Real.log q10) (Real.log C)))) (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (fun h => Real.log q10) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2)) fun h =>
         Tropic.Op.sub Mist.kit (Real.log (d x)) (Real.log C))) (Tropic.fork Mist.kit 20 (fun h => q11) (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log C)) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
         (Real.log (d x)))))) }
       have q13 := Tropic.spot_intro Mist.kit q12 0 (Real.log q3) 77 rfl rfl
       have q14 := Tropic.spot_intro Mist.kit q12 1 (Real.log C) 77 rfl rfl
       have q15 := Tropic.spot_intro Mist.kit q12 2 (Tropic.Step.zero Mist.kit) 77 rfl rfl
       have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Mist.Rule.log_inv C)
       have q17 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) 3
       have q18 := Tropic.spot_intro Mist.kit q12 3 (Real.log (Tropic.Op.inv Mist.kit (d x))) 77 rfl rfl
       have q19 := Tropic.spot_intro Mist.kit q12 4 (Real.log (d x)) 77 rfl rfl
       have q20 := Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q15 (Mist.Rule.log_inv (d x))
       have q21 := Tropic.Lin.rzPlus _ _ _ q20 _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 _ _ (@Tropic.spot_intro _ q12 5 _ 77 rfl rfl) _ _ q18 _ _ (@Tropic.spot_intro _ q12 6 _ 77 rfl rfl) rfl))
       have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ q12 _ _ (@Tropic.spot_intro _ q12 9 _ 77 rfl rfl) _ _ (@Tropic.spot_intro _ q12 10 _ 77 rfl rfl) 1 2 (@Mist.Rule.log_pow q5 2))
       have q23 := Tropic.spot_intro Mist.kit q12 8 (Real.log q4) 77 rfl rfl
       have q24 := Tropic.spot_intro Mist.kit q12 11 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q5 2)) (Real.log q4)) 77 rfl rfl
       have q25 := Tropic.spot_intro Mist.kit q12 9 (Real.log (Tropic.Op.pow Mist.kit q5 2)) 77 rfl rfl
       have q26 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.pow Mist.kit q5 2)) (Real.log q4)
       have q27 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q23 _ _ q25 q26)
       have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q12 _ _ (@Tropic.spot_intro _ q12 7 _ 77 rfl rfl) _ _ (@Tropic.spot_intro _ q12 8 _ 77 rfl rfl) _ _ (@Tropic.spot_intro _ q12 6 _ 77 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
         (Tropic.Lin.rzPlus _ _ _ q22 _ q27)
       have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q21) _ q28
       have q30 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.rscale _ q12 _ _ (@Tropic.spot_intro _ q12 12 _ 77 rfl rfl) q7 _ (@Tropic.spot_intro _ q12 13 q7 77 rfl rfl) 1 2 (@Mist.Rule.log_pow q6 2))) 2
       have q31 := Tropic.spot_intro Mist.kit q12 10 (Real.log q5) 77 rfl rfl
       have q32 := Tropic.spot_intro Mist.kit q12 12 (Real.log (Tropic.Op.pow Mist.kit q6 2)) 77 rfl rfl
       have q33 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.pow Mist.kit q6 2)) (Real.log q5)
       have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 14 q8 77 rfl rfl) _ _ q31 _ _ q32 q33
       have q35 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q34) 2
       have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 15 q9 77 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 13 q7 77 rfl rfl) _ _ q13 (Tropic.Op.subRow Mist.kit (Real.log q3) q7)
       have q37 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q36) 4
       have q38 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q37)
       have q39 := Tropic.spot_intro Mist.kit q12 16 (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log C)) 77 rfl rfl
       have q40 := Tropic.spot_intro Mist.kit q12 17 (Real.log q10) 77 rfl rfl
       have q41 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log C)
       have q42 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q39 _ _ q14 _ _ q40 q41) 2
       have q43 := Tropic.spot_intro Mist.kit q12 19 (Tropic.Op.sub Mist.kit (Real.log (d x)) (Real.log C)) 77 rfl rfl
       have q44 := Tropic.Op.subRow Mist.kit (Real.log (d x)) (Real.log C)
       have q45 := Tropic.spot_intro Mist.kit q12 5 (Real.log q2) 77 rfl rfl
       have q46 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q2)
       have q47 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 18 _ 77 rfl rfl) _ _ q45 _ _ q13 q46
       have q48 := Tropic.Lin.rzPlus _ _ _ q47 _ (Tropic.Lin.radd _ _ _ _ q43 _ _ q14 _ _ q19 q44)
       have q49 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q48)
       have q50 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q49)
       have q51 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
       have q52 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 2))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q15 q51) 2
       have q54 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q2)) (Tropic.Op.leSub Mist.kit q3 q2) (And.left (hi (f (s x))))
       have q58 := fun (q53 : Tropic.Good Mist.kit false false q2) => have q55 := (Mist.Rule.bridge_nn q3 q2 true q54 (Tropic.Step.of_zero Mist.kit q2 true q53) :); have q56 := (Iff.mp
         (Tropic.Step.inv_good Mist.kit C q3 rfl true true) q55 :); have q57 := (Mist.Rule.bridge_nn q10 C true (@Iff.mp _ _ (@Tropic.Op.leSub _ q10 C) hC) q56 :); (Tropic.Step.pos_one _ q57 :)
       have q60 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 (d x))) (Tropic.Op.leSub Mist.kit q3 (d x)) (And.left (hd x))
       have q61 := Tropic.Step.inv_good Mist.kit (d x) (Tropic.Op.inv Mist.kit (d x)) rfl true true
       have q65 := fun (q59 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit (d x))) => have q62 := (Mist.Rule.bridge_nn q3 (d x) true q60 (Iff.mp q61 (Tropic.Step.of_zero _ _ true q59)) :); have q63 := (Iff.mp
         (Tropic.Step.inv_good Mist.kit C q3 rfl true true) q62 :); have q64 := (Mist.Rule.bridge_nn q10 C true (@Iff.mp _ _ (@Tropic.Op.leSub _ q10 C) hC) q63 :); (Tropic.Step.pos_one _ q64 :)
       have q66 := Tropic.Step.prod_nz Mist.kit q2 (Tropic.Op.inv Mist.kit (d x)) q4 (Tropic.Op.divRow Mist.kit q2 (d x)) q58 q65
       have q67 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q2 (d x)) q66
       have q68 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.inv Mist.kit (d x)))) (Real.log q4)) true q67
       have q69 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro _ q12 7 _ 77 rfl rfl) q68
       have q74 := fun (q70 : ¬Tropic.Good Mist.kit true false q2) => have q71 := (Mist.Rule.bridge_nn q3 q2 true q54 (Tropic.Step.sign_cover _ _ q70) :); have q72 := (Iff.mp (Tropic.Step.inv_good Mist.kit C q3 rfl true true) q71 :);
         have q73 := (Mist.Rule.bridge_nn q10 C true (@Iff.mp _ _ (@Tropic.Op.leSub _ q10 C) hC) q72 :); (Tropic.Step.pos_one _ q73 :)
       have q75 := Tropic.Step.inv_good Mist.kit (d x) (Tropic.Op.inv Mist.kit (d x)) rfl true false
       have q77 := Tropic.Step.inv_good Mist.kit C q3 rfl true false
       have q79 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 C)) (Tropic.Op.leSub Mist.kit q2 C) (And.right (hi (f (s x))))
       have q81 := fun (q78 : ¬Tropic.Good Mist.kit true false C) => Mist.Rule.bridge_np q2 C true q79 q78 (Classical.byContradiction q74)
       have q83 := fun (q76 : ¬Tropic.Good Mist.kit true false (d x)) => Mist.Rule.bridge_np q3 (d x) true q60 q76 (Iff.mpr q77 (Classical.byContradiction q81))
       have q84 := Tropic.Step.prod_sign _ _ _ q4 (Tropic.Op.divRow Mist.kit q2 (d x)) _ _ (Classical.byContradiction q74) (Iff.mpr q75 (Classical.byContradiction q83))
       have q85 := Mist.Rule.bridge_eq _ _ (Mist.Rule.sqrt_sq _ q84)
       have q86 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q5 2)) (Real.log q4)) false q85
       have q87 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 7))) q69 (Tropic.Pack.spot (Nat.pow 77 11)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 q86)
       have q88 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q50 _ q52) _ q87
       have q89 := Tropic.Step.of_zero Mist.kit q8 false (@Mist.Rule.bridge_eq _ q5 (@Mist.Rule.sqrt_sq q5 (@Mist.Rule.sqrtn q4)))
       have q90 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q12 14 q8 77 rfl rfl) q89
       have q91 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 77 14)) q90 2
       have q92 := Tropic.Step.of_zero Mist.kit (Real.log q10) false Real.log_one
       have q93 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 77 17)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q40 q92) 2
       have q94 := Mist.Rule.bridge_lr q10 C false (@Iff.mp _ _ (@Tropic.Op.leSub _ q10 C) hC) (Tropic.Step.pos_one Mist.kit)
       have q95 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 16))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q39 q94) 2
       have q99 := fun (q96 : Tropic.Good Mist.kit true true q3) => have q97 := (Iff.mp (Tropic.Step.inv_good Mist.kit C q3 rfl true true) q96 :); have q98 := (Mist.Rule.bridge_nn q10 C true (@Iff.mp _ _
         (@Tropic.Op.leSub _ q10 C) hC) q97 :); (Tropic.Step.pos_one _ q98 :)
       have q100 := Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q12 18 _ 77 rfl rfl) (Mist.Rule.bridge_lr q3 q2 false q54 q99)
       have q104 := fun (q101 : Tropic.Good Mist.kit true true (d x)) => have q102 := (Iff.mp (Tropic.Step.inv_good Mist.kit C q3 rfl true true) (Mist.Rule.bridge_nn q3 (d x) true q60 q101) :); have q103 := (Mist.Rule.bridge_nn q10 C true
         (@Iff.mp _ _ (@Tropic.Op.leSub _ q10 C) hC) q102 :); (Tropic.Step.pos_one _ q103 :)
       have q105 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (d x) C)) (Tropic.Op.leSub Mist.kit (d x) C) (And.right (hd x))
       have q106 := Tropic.Lin.ofGood _ _ true q9 true _ _ q43 (Mist.Rule.bridge_lr (d x) C false q105 q104)
       have q107 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 18))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 19))) q106
       have q108 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q91 _ q93) _ (Tropic.Lin.plus _ _ _ _ _ q95 _ q107)
       let q111 := Tropic.Op.sub Mist.kit q6 C
       have q114 := fun (q112 : Tropic.Good Mist.kit true true C) => have q113 := (Mist.Rule.bridge_nn q10 C true (@Iff.mp _ _ (@Tropic.Op.leSub _ q10 C) hC) q112 :); (Tropic.Step.pos_one _ q113 :)
       have q116 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzPlus _ q12 _ (@Tropic.Lin.rzNeg _ q12 _ q20) _ (@Tropic.Lin.radd _ q12 _ _ q45 _ _ q18 _ _ (@Tropic.spot_intro _ q12 6 _ 77 rfl rfl) rfl))
       have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 _ _ (@Tropic.spot_intro _ q12 7 _ 77 rfl rfl) _ _ q23 _ _ (@Tropic.spot_intro _ q12 6 _ 77 rfl rfl) (@Tropic.Op.subRow _ _ _))) _
         (@Tropic.Lin.rzPlus _ q12 _ (@Tropic.Lin.rscale _ q12 _ _ q25 _ _ q31 1 2 (@Mist.Rule.log_pow q5 2)) _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q23 _ _ q25 q26))
       have q118 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 20 q11 77 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro Mist.kit q12 13 q7 77 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log C))
       have q119 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q118) 4
       have q120 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q12 _ q34 2) _ q119
       have q121 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q12 _ (@Tropic.Lin.rscale _ q12 _ _ q32 q7 _ (Tropic.spot_intro Mist.kit q12 13 q7 77 rfl rfl) 1 2 (@Mist.Rule.log_pow q6 2)) 2) _ q120
       have q122 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log C)
       have q123 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 21 _ 77 rfl rfl) _ _ q14 _ _ q45 q122
       have q124 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log (d x))
       have q125 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 22 _ 77 rfl rfl) _ _ q19 _ _ q13 q124
       have q126 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.rzPlus _ _ _ q123 _ q125)
       have q127 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q116 _ q117) _ (Tropic.Lin.rzPlus _ _ _ q121 _ q126)
       have q128 := Tropic.spot_intro Mist.kit q12 7 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.inv Mist.kit (d x)))) (Real.log q4)) 77 rfl rfl
       have q129 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.inv Mist.kit (d x)))) (Real.log q4)) false q67
       have q130 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q127) (Tropic.Pack.spot (Nat.pow 77 7)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q128 q129)
       have q131 := Tropic.Step.of_zero Mist.kit q8 true (@Mist.Rule.bridge_eq _ q5 (@Mist.Rule.sqrt_sq q5 (@Mist.Rule.sqrtn q4)))
       have q132 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro Mist.kit q12 14 q8 77 rfl rfl) q131
       have q133 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 14))) q132 2
       have q134 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.pow Mist.kit q5 2)) (Real.log q4)) true q85
       have q135 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 11))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q24 q134) _ q133
       have q136 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 77 17)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q40 q92) 2
       have q137 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 16))) (Tropic.Lin.ofGood _ _ true q11 true _ _ q39 q94) 2
       have q141 := fun (q138 : Tropic.Good Mist.kit true true q2) => have q139 := (Iff.mp (Tropic.Step.inv_good Mist.kit C q3 rfl true true) (Mist.Rule.bridge_nn q3 q2 true q54 q138) :); have q140 := (Mist.Rule.bridge_nn q10 C true
         (@Iff.mp _ _ (@Tropic.Op.leSub _ q10 C) hC) q139 :); (Tropic.Step.pos_one _ q140 :)
       have q142 := Tropic.Lin.ofGood _ _ true q11 true _ _ (@Tropic.spot_intro _ q12 21 _ 77 rfl rfl) (Mist.Rule.bridge_lr q2 C false q79 q141)
       have q143 := Tropic.Lin.ofGood _ _ true q11 true _ _ (@Tropic.spot_intro _ q12 22 _ 77 rfl rfl) (Mist.Rule.bridge_lr q3 (d x) false q60 q99)
       have q144 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 21))) q142 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 22))) q143
       have q145 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q136 _ q137) _ q144
       have q146 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q130 _ q135) _ q145
       have q148 := fun (q115 : ¬Tropic.Good Mist.kit true true q11) => Tropic.Lin.finish Mist.kit q12 true q11 true (Tropic.Pack.spot (Nat.pow 77 20)) (Tropic.spot_intro Mist.kit q12 20 q11 77 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 0)) (Tropic.Pack.spot (Nat.pow 77 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 2))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 3)) (Tropic.Pack.spot (Nat.pow 77 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 77 5)) (Tropic.Pack.spot (Nat.pow 77 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 7))
         (Tropic.Pack.spot (Nat.pow 77 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 77 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
         (Tropic.Pack.spot (Nat.pow 77 10)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 11)) (Tropic.Pack.spot (Nat.pow 77 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 9))))))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 77 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 77 13)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.times
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 14)) (Tropic.Pack.spot (Nat.pow 77 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 12)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 20)) (Tropic.Pack.spot (Nat.pow 77 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 13))))) 4))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 77 16)) (Tropic.Pack.spot (Nat.pow 77 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 17)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 21))
         (Tropic.Pack.spot (Nat.pow 77 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 22)) (Tropic.Pack.spot (Nat.pow 77 4))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 77 0)))))))) (Tropic.Pack.spot (Nat.pow 77 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 11))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 14))) 2))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 77 17)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 16))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 21)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 22)))))) q146 3 (@Tropic.checked _ q12 _ 77 rfl rfl) q115
       have q150 := fun (q110 : ¬Tropic.Good Mist.kit true true q111) => Mist.Rule.bridge_s _ _ false q110 q114 (Classical.byContradiction q148)
       have q151 := @Iff.mpr _ (Tropic.Good Mist.kit true true q111) (Tropic.Op.leSub Mist.kit q6 C) (Classical.byContradiction q150)
       have q160 := fun (q154 : Tropic.Good Mist.kit true true q6) => have q155 := (Tropic.Step.sign_zero Mist.kit q6 (Mist.Rule.sqrtn q5) q154 :); have q156 := (@Iff.mp (Tropic.Good Mist.kit false false q6)
         (Tropic.Good Mist.kit true true q5) (Mist.Rule.sqrtz q5) q155 :); have q157 := (Tropic.Step.sign_zero Mist.kit q5 (Mist.Rule.sqrtn q4) q156 :); have q158 := (@Iff.mp (Tropic.Good Mist.kit false false q5)
         (Tropic.Good Mist.kit true true q4) (Mist.Rule.sqrtz q4) q157 :); (Tropic.Step.prod_nz Mist.kit q2 (Tropic.Op.inv Mist.kit (d x)) q4 (Tropic.Op.divRow Mist.kit q2 (d x)) q58 q65 (Tropic.Step.sign_zero _ _ q84 q158) :)
       have q162 := fun (q1 : ¬(C⁻¹ ≤ √√(q2 / d x) ∧ √√(q2 / d x) ≤ C)) => have q153 := (fun (q109 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q6)) => have q152 := (And.intro (@Iff.mpr _ _
         (@Tropic.Op.leSub _ q3 q6) q109) q151 :); (q1 q152 :) :); (Tropic.Lin.finish Mist.kit q12 true q9 true (Tropic.Pack.spot (Nat.pow 77 15)) (@Tropic.spot_intro _ _ 15 _ 77 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 77 0)) (Tropic.Pack.spot (Nat.pow 77 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 2))))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 77 3)) (Tropic.Pack.spot (Nat.pow 77 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 5)) (Tropic.Pack.spot (Nat.pow 77 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 6))))))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 7)) (Tropic.Pack.spot (Nat.pow 77 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 6))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 77 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                      (Nat.pow 77 10)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 11)) (Tropic.Pack.spot (Nat.pow 77 8))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 77 9)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                      (Nat.pow 77 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 77 13)) 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 14)) (Tropic.Pack.spot (Nat.pow 77 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 12))))) 2)
                                                                      (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 15)) (Tropic.Pack.spot (Nat.pow 77 13))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 77 0))))) 4))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 16)) (Tropic.Pack.spot
                                                                      (Nat.pow 77 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 17)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 18))
                                                                      (Tropic.Pack.spot (Nat.pow 77 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 77 19))
                                                                      (Tropic.Pack.spot (Nat.pow 77 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 4)))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 2))) 2))
                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 7))) (Tropic.Pack.spot (Nat.pow 77 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                      (Tropic.Pack.spot (Nat.pow 77 14)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 77 17)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 77 16))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 77 19)))))))
                                                                      (Tropic.Lin.plus _ _ _ _ _ q88 _ q108) 3 (@Tropic.checked _ q12 _ 77 rfl rfl) (Mist.Rule.bridge_s q3 q6 false q153 q160) :)
       exact Classical.byContradiction q162)⟩
    monotone' := fun _ _ h x =>
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (h (s x)) (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q3 := Tropic.Op.leSub Mist.kit (Tropic.Op.inv Mist.kit C) (d x)
                                                   have q4 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Op.inv Mist.kit C) (d x))) q3 (And.left (hd x))
                                                   have q5 := Tropic.Step.inv_good Mist.kit C (Tropic.Op.inv Mist.kit C) rfl true false
                                                   have q8 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) C
                                                   have q9 := @Iff.mp (1 ≤ C) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) C)) q8 hC
                                                   have q12 := fun (q1 : ¬0 ≤ d x) => have q7 := (fun (q2 : Tropic.Good Mist.kit true false C) => Mist.Rule.bridge_np (Tropic.Op.inv Mist.kit C) (d x) true q4 q1 (Iff.mpr q5 q2) :);
                                                     have q10 := (Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) C true q9 q7 :); have q11 := (Tropic.Step.sign_cover Mist.kit (Tropic.Step.one Mist.kit) q10 :); (Tropic.Step.pos_one _ q11 :)
                                                   exact Classical.byContradiction q12)))) }
  have : Fact (C⁻¹ ≤ C) := ⟨by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := Tropic.Op.inv Mist.kit C
                                have q3 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log C)
                                let q4 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log C)
                                let q5 := Tropic.Step.one Mist.kit
                                let q6 : (Tropic.Basis Mist.kit) := { base := 19, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log C) fun h =>
                                                                        Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 3 (fun h => q4) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log C)) fun h =>
                                  Real.log q5)) }
                                have q7 := Tropic.spot_intro Mist.kit q6 1 (Real.log C) 19 rfl rfl
                                have q8 := Tropic.spot_intro Mist.kit q6 0 (Real.log q2) 19 rfl rfl
                                have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q6 3 q4 19 rfl rfl) _ _ q7 _ _ q8 q3
                                have q10 := Tropic.spot_intro Mist.kit q6 4 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log C)) 19 rfl rfl
                                have q11 := Tropic.spot_intro Mist.kit q6 5 (Real.log q5) 19 rfl rfl
                                have q12 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log C)
                                have q13 := Tropic.Lin.rzTimes Mist.kit q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))
                                  (Tropic.Lin.radd _ _ _ _ q10 _ _ q7 _ _ q11 q12) 2
                                have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q13
                                have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) _ _
                                  (@Tropic.spot_intro _ _ 2 _ 19 rfl rfl) (@Mist.Rule.log_inv C))) _ q14
                                have q16 := Tropic.spot_intro Mist.kit q6 2 (Tropic.Step.zero Mist.kit) 19 rfl rfl
                                have q17 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                have q18 := Tropic.Lin.ofGood Mist.kit q6 true q4 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 19 2)) q16 q17
                                have q19 := Tropic.Lin.plus Mist.kit q6 true q4 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 19 5)))) 2))) (Tropic.Lin.ofZero _ _ true q4 _ q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q18
                                have q20 := Tropic.Step.of_zero Mist.kit (Real.log q5) false Real.log_one
                                have q21 := Tropic.Lin.ofGood Mist.kit q6 true q4 false (Real.log q5) (Tropic.Pack.spot (Nat.pow 19 5)) q11 q20
                                have q22 := Tropic.Lin.times Mist.kit q6 true q4 (Tropic.Pack.spot (Nat.pow 19 5)) q21 2
                                have q23 := @Iff.mp (1 ≤ C) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 C)) (Tropic.Op.leSub Mist.kit q5 C) hC
                                have q24 := Mist.Rule.bridge_lr q5 C false q23 (Tropic.Step.pos_one Mist.kit)
                                have q25 := Tropic.Lin.ofGood Mist.kit q6 true q4 true (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log C)) (Tropic.Pack.spot (Nat.pow 19 4)) q10 q24
                                have q26 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q25 2
                                have q27 := Tropic.Lin.plus Mist.kit q6 true q4 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 2) q22 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2) q26
                                have q33 := fun (q31 : Tropic.Good Mist.kit true true C) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q5 C true q23 q31)
                                have q35 := fun (q1 : ¬C⁻¹ ≤ C) => have q30 := (fun (q28 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 C)) => have q29 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                  (Tropic.Op.sub Mist.kit q2 C)) (Tropic.Op.leSub Mist.kit q2 C) q28 :); (q1 q29 :) :);
                                  (Tropic.Lin.finish Mist.kit q6 true q4 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro _ _ 3 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.times (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))
                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q27) 0
                                     (@Tropic.checked _ q6 _ 19 rfl rfl) (Mist.Rule.bridge_s q2 C false q30 q33) :)
                                exact Classical.byContradiction q35)⟩
  let f := OrderHom.lfp F
  refine ⟨fun x => (f x).val, fun x => hi _, fun x => ?_⟩
  have e : √(√((f (s x)).val / d x)) = (f x).val :=
    congrArg Subtype.val (congrFun F.map_lfp x)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (f x).val
   let q3 := (f (s x)).val
   let q4 : ℝ := Tropic.Op.pow Mist.kit q2 4
   let q5 : ℝ := Tropic.Op.add Mist.kit (Real.log (d x)) (Real.log q4)
   let q6 : ℝ := Tropic.Op.mul Mist.kit (d x) q4
   let q7 := Real.log q6
   let q8 : ℝ := Tropic.Op.sub Mist.kit q5 q7
   let q9 := Real.log q3
   let q10 : ℝ := Tropic.Op.sub Mist.kit q7 q9
   let q11 : ℝ := Tropic.Op.inv Mist.kit (d x)
   let q12 : ℝ := Tropic.Op.div Mist.kit q3 (d x)
   let q13 := Real.log q12
   let q14 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q11)) q13
   let q15 := √q12
   let q16 := Real.log (Tropic.Op.pow Mist.kit q15 2)
   let q17 := Real.log q15
   let q18 : ℝ := Tropic.Op.sub Mist.kit q16 q13
   let q19 := √q15
   let q20 := Real.log (Tropic.Op.pow Mist.kit q19 2)
   let q21 : ℝ := Tropic.Op.sub Mist.kit q20 q17
   let q22 : (Tropic.Basis Mist.kit) := { base := 57, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                            Real.log (d x)) fun h => q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q8) fun h => q7) (Tropic.fork Mist.kit 6 (fun h => q10) (Tropic.fork Mist.kit 7 (fun h => q9) fun h =>
                                            Real.log q11)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.zero Mist.kit) fun h => Tropic.Op.add Mist.kit q9 (Real.log q11))
     (Tropic.fork Mist.kit 11 (fun h => q14) (Tropic.fork Mist.kit 12 (fun h => q13) fun h => q16))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => q17) fun h => q18) (Tropic.fork Mist.kit 16 (fun h => q20)
     (Tropic.fork Mist.kit 17 (fun h => Real.log q19) fun h => q21)))) }
   have q23 := Tropic.spot_intro Mist.kit q22 2 (Real.log (d x)) 57 rfl rfl
   have q24 := Tropic.spot_intro Mist.kit q22 0 (Real.log q4) 57 rfl rfl
   have q25 := Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ (Tropic.spot_intro Mist.kit q22 3 q5 57 rfl rfl) (@Eq.refl ℝ q5)
   have q26 := Tropic.Lin.radd Mist.kit q22 q8 (Tropic.Pack.spot (Nat.pow 57 4)) (Tropic.spot_intro Mist.kit q22 4 q8 57 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 57 5)) (Tropic.spot_intro Mist.kit q22 5 q7 57 rfl rfl) q5 (Tropic.Pack.spot
     (Nat.pow 57 3)) (Tropic.spot_intro Mist.kit q22 3 q5 57 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q7)
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 57 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 57 rfl rfl) 1 4 (@Mist.Rule.log_pow q2 4)) _ q27
   have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q22 6 q10 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q22 7 q9 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q22 5 q7 57 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q9)
   have q30 := Tropic.spot_intro Mist.kit q22 8 (Real.log q11) 57 rfl rfl
   have q31 := Tropic.spot_intro Mist.kit q22 9 (Tropic.Step.zero Mist.kit) 57 rfl rfl
   have q32 := Tropic.Lin.radd _ _ _ _ q30 _ _ q23 _ _ q31 (Mist.Rule.log_inv (d x))
   have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.radd _ q22 q9 _ (Tropic.spot_intro Mist.kit q22 7 q9 57 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro _ q22 10 _ 57 rfl rfl) rfl))
   have q34 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q33)
   have q35 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q22 13 q16 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q22 14 q17 57 rfl rfl) _ _ (Mist.Rule.log_pow q15 2)
   have q36 := Tropic.Lin.radd Mist.kit q22 q18 (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.spot_intro Mist.kit q22 15 q18 57 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.spot_intro Mist.kit q22 12 q13 57 rfl rfl) q16
     (Tropic.Pack.spot (Nat.pow 57 13)) (Tropic.spot_intro Mist.kit q22 13 q16 57 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q13)
   have q37 := Tropic.Lin.rzNeg Mist.kit q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.Pack.spot (Nat.pow 57 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 13)))) q36
   have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q35) _ q37
   have q39 := Tropic.spot_intro Mist.kit q22 10 (Tropic.Op.add Mist.kit q9 (Real.log q11)) 57 rfl rfl
   have q40 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q11)) q13
   have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q22 11 q14 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q22 12 q13 57 rfl rfl) _ _ q39 q40
   have q42 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.rscale _ q22 q20 _ (@Tropic.spot_intro _ q22 16 q20 57 rfl rfl) _ _ (@Tropic.spot_intro _ q22 17 _ 57 rfl rfl) 1 2 (@Mist.Rule.log_pow q19 2))) 2
   have q43 := Tropic.Lin.radd Mist.kit q22 q21 (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.spot_intro Mist.kit q22 18 q21 57 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 57 14)) (Tropic.spot_intro Mist.kit q22 14 q17 57 rfl rfl) q20
     (Tropic.Pack.spot (Nat.pow 57 16)) (Tropic.spot_intro Mist.kit q22 16 q20 57 rfl rfl) (Tropic.Op.subRow Mist.kit q20 q17)
   have q44 := Tropic.Lin.rzNeg Mist.kit q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 16)))) q43
   have q45 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.req _ q22 _ _ (@Tropic.spot_intro _ q22 17 _ 57 rfl rfl) _ _ (@Tropic.spot_intro _ q22 1 _ 57 rfl rfl) (@Mist.Rule.eq_log q19 q2 e))) 4
   have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q44 2) _ q45
   have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q41 _ q38) _ (Tropic.Lin.rzPlus _ _ _ q42 _ q46)
   have q48 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q47)
   have q49 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   let q51 : ℝ := Tropic.Op.inv Mist.kit C
   have q52 := Tropic.Step.inv_good Mist.kit C q51 rfl true true
   have q53 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q51 (d x))) (Tropic.Op.leSub Mist.kit q51 (d x)) (And.left (hd x))
   have q54 := Tropic.Step.inv_good Mist.kit (d x) q11 rfl true true
   have q55 := Tropic.Step.inv_good Mist.kit (d x) q11 rfl false false
   let q58 : ℝ := Tropic.Step.one Mist.kit
   have q59 := @Iff.mp (1 ≤ C) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q58 C)) (Tropic.Op.leSub Mist.kit q58 C) hC
   have q61 := fun (q50 : Tropic.Good Mist.kit false false (d x)) => have q56 := (Tropic.Step.of_zero Mist.kit q11 true (Iff.mpr q55 q50) :); have q57 := (Mist.Rule.bridge_nn q51 (d x) true q53 (Iff.mp q54 q56) :);
     have q60 := (Mist.Rule.bridge_nn q58 C true q59 (Iff.mp q52 q57) :); (Tropic.Step.pos_one _ q60 :)
   have q64 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q51 q3)) (Tropic.Op.leSub Mist.kit q51 q3) (And.left (hi (f (s x))))
   have q67 := fun (q63 : Tropic.Good Mist.kit false false q3) => have q65 := (Mist.Rule.bridge_nn q51 q3 true q64 (Tropic.Step.of_zero Mist.kit q3 true q63) :); have q66 := (Mist.Rule.bridge_nn q58 C true q59 (Iff.mp q52 q65) :);
     (Tropic.Step.pos_one _ q66 :)
   have q72 := fun (q68 : Tropic.Good Mist.kit false false q11) => have q69 := (Iff.mp q54 (Tropic.Step.of_zero Mist.kit q11 true q68) :); have q70 := (Iff.mp q52 (Mist.Rule.bridge_nn q51 (d x) true q53 q69) :);
     (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q58 C true q59 q70) :)
   have q76 := fun (q73 : ¬Tropic.Good Mist.kit true false q3) => have q74 := (Mist.Rule.bridge_nn q51 q3 true q64 (Tropic.Step.sign_cover _ _ q73) :); have q75 := (Mist.Rule.bridge_nn q58 C true q59 (Iff.mp q52 q74) :);
     (Tropic.Step.pos_one _ q75 :)
   have q77 := Tropic.Step.inv_good Mist.kit (d x) q11 rfl true false
   have q79 := Tropic.Step.inv_good Mist.kit C q51 rfl true false
   have q81 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 C)) (Tropic.Op.leSub Mist.kit q3 C) (And.right (hi (f (s x))))
   have q83 := fun (q80 : ¬Tropic.Good Mist.kit true false C) => Mist.Rule.bridge_np q3 C true q81 q80 (Classical.byContradiction q76)
   have q85 := fun (q78 : ¬Tropic.Good Mist.kit true false (d x)) => Mist.Rule.bridge_np q51 (d x) true q53 q78 (Iff.mpr q79 (Classical.byContradiction q83))
   have q86 := Tropic.Step.prod_sign _ _ _ q12 (Tropic.Op.divRow Mist.kit q3 (d x)) _ _ (Classical.byContradiction q76) (Iff.mpr q77 (Classical.byContradiction q85))
   have q94 := fun (q62 : Tropic.Good Mist.kit false false q4) => have q87 := (@Iff.mp (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q4 3 rfl) q62 :);
     have q88 := (@Iff.mpr (Tropic.Good Mist.kit true true q19) (Tropic.Good Mist.kit true true q2) (Mist.Rule.eq_sign _ _ true e) (Tropic.Step.of_zero Mist.kit q2 true q87) :); have q89 := (Tropic.Step.sign_zero Mist.kit q19
     (Mist.Rule.sqrtn q15) q88 :); have q90 := (@Iff.mp (Tropic.Good Mist.kit false false q19) (Tropic.Good Mist.kit true true q15) (Mist.Rule.sqrtz q15) q89 :); have q91 := (Tropic.Step.sign_zero Mist.kit q15 (Mist.Rule.sqrtn q12) q90 :);
     have q92 := (@Iff.mp (Tropic.Good Mist.kit false false q15) (Tropic.Good Mist.kit true true q12) (Mist.Rule.sqrtz q12) q91 :);
     (Tropic.Step.prod_nz Mist.kit q3 q11 q12 (Tropic.Op.divRow Mist.kit q3 (d x)) q67 q72 (Tropic.Step.sign_zero _ _ q86 q92) :)
   have q95 := Tropic.Step.prod_nz Mist.kit (d x) q4 q6 rfl q61 q94
   have q96 := Tropic.Step.of_zero Mist.kit q8 true (Mist.Rule.log_mul _ _ _ rfl q95)
   have q97 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro Mist.kit q22 4 q8 57 rfl rfl) q96
   have q98 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 9)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q31 q49) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 4))) q97
   have q99 := Tropic.Step.prod_nz Mist.kit q3 q11 q12 (Tropic.Op.divRow Mist.kit q3 (d x)) q67 q72
   have q100 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q3 (d x)) q99
   have q101 := Tropic.Lin.ofGood Mist.kit q22 true q10 true q14 (Tropic.Pack.spot (Nat.pow 57 11)) (Tropic.spot_intro Mist.kit q22 11 q14 57 rfl rfl) (Tropic.Step.of_zero Mist.kit q14 true q100)
   have q102 := Tropic.Step.of_zero Mist.kit q18 false (@Mist.Rule.bridge_eq _ q12 (@Mist.Rule.sqrt_sq q12 q86))
   have q103 := Tropic.Lin.ofGood Mist.kit q22 true q10 false q18 (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.spot_intro Mist.kit q22 15 q18 57 rfl rfl) q102
   have q104 := Tropic.Step.of_zero Mist.kit q21 false (@Mist.Rule.bridge_eq _ q15 (@Mist.Rule.sqrt_sq q15 (Mist.Rule.sqrtn q12)))
   have q105 := Tropic.Lin.ofGood Mist.kit q22 true q10 false q21 (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.spot_intro Mist.kit q22 18 q21 57 rfl rfl) q104
   have q106 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 18)) q105 2
   have q107 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 15)) q103 _ q106
   have q108 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))) q101 _ q107
   have q109 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q48 _ q98) _ q108
   let q111 : ℝ := Tropic.Op.sub Mist.kit q6 q3
   have q116 := fun (q113 : Tropic.Good Mist.kit true true q3) => have q114 := (Iff.mp q52 (Mist.Rule.bridge_nn q51 q3 true q64 q113) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q58 C true q59 q114) :)
   have q118 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.rscale _ q22 _ _ q24 _ _ (@Tropic.spot_intro _ q22 1 _ 57 rfl rfl) 1 4 (@Mist.Rule.log_pow q2 4))) _ (@Tropic.Lin.rzPlus _ q22 _ q25 _
     (@Tropic.Lin.rzNeg _ q22 _ q26))
   have q119 := Tropic.Lin.rzPlus _ _ _ q118 _ (@Tropic.Lin.rzPlus _ q22 _ (@Tropic.Lin.rzNeg _ q22 _ q29) _ (@Tropic.Lin.rzPlus _ q22 _ (@Tropic.Lin.rzNeg _ q22 _ q32) _ (@Tropic.Lin.radd _ q22 q9 _
     (Tropic.spot_intro Mist.kit q22 7 q9 57 rfl rfl) _ _ q30 _ _ q39 rfl)))
   have q120 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q22 _ q43 2) _ (@Tropic.Lin.rzTimes _ q22 _ (@Tropic.Lin.req _ q22 _ _ (@Tropic.spot_intro _ q22 17 _ 57 rfl rfl) _ _ (@Tropic.spot_intro _ q22 1 _ 57 rfl rfl)
     (@Mist.Rule.eq_log q19 q2 e)) 4)
   have q121 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q22 _ (@Tropic.Lin.rscale _ q22 q20 _ (Tropic.spot_intro Mist.kit q22 16 q20 57 rfl rfl) _ _ (@Tropic.spot_intro _ q22 17 _ 57 rfl rfl) 1 2 (@Mist.Rule.log_pow q19 2)) 2) _ q120
   have q122 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q22 _ (@Tropic.Lin.rzNeg _ q22 _ q41) _ (@Tropic.Lin.rzPlus _ q22 _ q35 _ q36)) _ q121
   have q123 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q119 _ q122)
   have q124 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q125 := Tropic.Step.of_zero Mist.kit q8 false (Mist.Rule.log_mul _ _ _ rfl q95)
   have q126 := Tropic.Lin.ofGood Mist.kit q22 true q10 false q8 (Tropic.Pack.spot (Nat.pow 57 4)) (Tropic.spot_intro Mist.kit q22 4 q8 57 rfl rfl) q125
   have q127 := Tropic.Lin.plus Mist.kit q22 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q31 q124) (Tropic.Pack.spot (Nat.pow 57 4)) q126
   have q128 := Tropic.Lin.ofGood Mist.kit q22 true q10 false q14 (Tropic.Pack.spot (Nat.pow 57 11)) (Tropic.spot_intro Mist.kit q22 11 q14 57 rfl rfl) (Tropic.Step.of_zero Mist.kit q14 false q100)
   have q129 := Tropic.Step.of_zero Mist.kit q18 true (@Mist.Rule.bridge_eq _ q12 (@Mist.Rule.sqrt_sq q12 q86))
   have q130 := Tropic.Lin.ofGood Mist.kit q22 true q10 true q18 (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.spot_intro Mist.kit q22 15 q18 57 rfl rfl) q129
   have q131 := Tropic.Step.of_zero Mist.kit q21 true (@Mist.Rule.bridge_eq _ q15 (@Mist.Rule.sqrt_sq q15 (Mist.Rule.sqrtn q12)))
   have q132 := Tropic.Lin.ofGood Mist.kit q22 true q10 true q21 (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.spot_intro Mist.kit q22 18 q21 57 rfl rfl) q131
   have q133 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 18))) q132 2
   have q134 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 15))) q130 _ q133
   have q135 := Tropic.Lin.plus Mist.kit q22 true q10 (Tropic.Pack.spot (Nat.pow 57 11)) q128 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 15))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 18))) 2)) q134
   have q136 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q123 _ q127) _ q135
   have q138 := fun (q117 : ¬Tropic.Good Mist.kit true true q10) => Tropic.Lin.finish Mist.kit q22 true q10 true (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.spot_intro Mist.kit q22 6 q10 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 1)) 4))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 2)) (Tropic.Pack.spot (Nat.pow 57 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 57 4)) (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6))
     (Tropic.Pack.spot (Nat.pow 57 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 8)) (Tropic.Pack.spot (Nat.pow 57 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 7)) (Tropic.Pack.spot (Nat.pow 57 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 10))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 11)) (Tropic.Pack.spot (Nat.pow 57 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 14)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.Pack.spot
     (Nat.pow 57 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 13)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 57 17)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 16)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1)))) 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9)))
     (Tropic.Pack.spot (Nat.pow 57 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 11)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 15))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 18))) 2)))) q136 0 (@Tropic.checked _ q22 _ 57 rfl rfl) q117
   have q140 := fun (q112 : ¬Tropic.Good Mist.kit true true q111) => Mist.Rule.bridge_s _ _ false q112 q116 (Classical.byContradiction q138)
   have q145 := Tropic.Step.prod_sign Mist.kit (d x) q4 q6 (@Eq.refl ℝ q6) false false (Classical.byContradiction q85) (Tropic.Step.pow_even Mist.kit q2 q4 2 rfl)
   have q147 := fun (q144 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit (d x) q4 q6 rfl q61 q94 (Tropic.Step.sign_zero _ _ q145 q144)
   have q149 := fun (q1 : (¬d x * q2 ^ 4 = q3 :)) => have q143 := (fun (q110 : Tropic.Good Mist.kit true false q111) => have q141 := (Tropic.Step.sign_zero _ _ q110 (Classical.byContradiction q140) :); have q142 := (@Iff.mpr _
     (Tropic.Good Mist.kit false false q111) (Tropic.Op.eqSub Mist.kit q6 q3) q141 :); (q1 q142 :) :);
     (Tropic.Lin.finish Mist.kit q22 true q10 false (Tropic.Pack.spot (Nat.pow 57 6)) (@Tropic.spot_intro _ _ 6 _ 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 1)) 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 57 2)) (Tropic.Pack.spot (Nat.pow 57 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 4)) (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 57 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5)))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 8)) (Tropic.Pack.spot (Nat.pow 57 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 57 7)) (Tropic.Pack.spot (Nat.pow 57 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 10)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 11))
        (Tropic.Pack.spot (Nat.pow 57 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 13)) 1) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 14)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.Pack.spot (Nat.pow 57 12))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 57 13))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 17)) 2)))) 2)
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.Pack.spot (Nat.pow 57 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 16))))) 2)
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1))))) 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 9)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 57 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 18)) 2)))) q109 0
        (@Tropic.checked _ q22 _ 57 rfl rfl) (Mist.Rule.bridge_sr q6 q3 false q143 q147) :)
   exact Classical.byContradiction q149)

private lemma fourth_rigid {α : Type*} (s : α → α) (f : α → ℝ) (B : ℝ)
    (hB : 0 < B) (hb : ∀ x, B⁻¹ ≤ f x ∧ f x ≤ B) (hs : ∀ x, f (s x) = f x ^ 4)
    (x : α) : f x = 1 := by
  have aux (g : α → ℝ) (hu : ∀ x, g x ≤ B) (he : ∀ x, g (s x) = g x ^ 4) :
      g x ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h
    have hi (m : ℕ) : g (s^[m] x) = g x ^ (4 ^ m) := by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', he, ih, ← pow_mul, ← pow_succ]
    apply (hu (s^[n] x)).not_gt
    rw [hi]
    exact hn.trans_le (pow_le_pow_right₀ h.le (Nat.lt_pow_self (by decide : 1 < 4)).le)
  have hf := aux f (fun x => (hb x).2) hs
  have hi : (f x)⁻¹ ≤ 1 := aux (fun x => (f x)⁻¹)
    (fun y => by (set_option backward.isDefEq.respectTransparency false in
                  let q2 := Tropic.Op.inv Mist.kit (f y)
                  let q3 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log B)
                  let q4 := Tropic.Op.inv Mist.kit B
                  let q5 : (Tropic.Basis Mist.kit) := { base := 15, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log (f y)) fun h => Tropic.Step.zero Mist.kit))
                                                          (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q3) fun h => Real.log B) (Tropic.fork Mist.kit 5 (fun h => Real.log q4) fun h => Tropic.Op.sub Mist.kit (Real.log q4)
                    (Real.log (f y)))) }
                  have q6 := Tropic.spot_intro Mist.kit q5 0 (Real.log q2) 15 rfl rfl
                  have q7 := Tropic.spot_intro Mist.kit q5 1 (Real.log (f y)) 15 rfl rfl
                  have q8 := Tropic.spot_intro Mist.kit q5 2 (Tropic.Step.zero Mist.kit) 15 rfl rfl
                  have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Mist.Rule.log_inv (f y))
                  have q10 := Tropic.spot_intro Mist.kit q5 4 (Real.log B) 15 rfl rfl
                  have q11 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log B)
                  have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q5 3 q3 15 rfl rfl) _ _ q10 _ _ q6 q11
                  have q13 := Tropic.Lin.rzNeg Mist.kit q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) q12
                  have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q13
                  have q15 := Tropic.spot_intro Mist.kit q5 5 (Real.log q4) 15 rfl rfl
                  have q16 := Tropic.Lin.radd _ _ _ _ q15 _ _ q10 _ _ q8 (Mist.Rule.log_inv B)
                  have q17 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log (f y))
                  have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q5 6 _ 15 rfl rfl) _ _ q7 _ _ q15 q17
                  have q19 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q18)
                  have q20 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 (f y))) (Tropic.Op.leSub Mist.kit q4 (f y)) (And.left (hb y))
                  have q22 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) B
                  have q25 := fun (q21 : Tropic.Good Mist.kit true true q4) => have q23 := (Iff.mp (Tropic.Step.inv_good Mist.kit B q4 rfl true true) q21 :); (@Iff.mp (0 < B) (¬Tropic.Good Mist.kit true true B) q22 hB q23 :)
                  have q26 := Tropic.spot_intro Mist.kit q5 6 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log (f y))) 15 rfl rfl
                  have q27 := Tropic.Lin.ofGood _ _ true q3 true _ _ q26 (Mist.Rule.bridge_lr q4 (f y) false q20 q25)
                  have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q27
                  have q32 := @Iff.mp (0 < B) (¬Tropic.Good Mist.kit true true B) q22 hB
                  have q34 := fun (q1 : ¬(f y)⁻¹ ≤ B) => have q31 := (fun (q29 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 B)) => have q30 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 B))
                    (Tropic.Op.leSub Mist.kit q2 B) q29 :); (q1 q30 :) :); (Tropic.Lin.finish Mist.kit q5 true q3 true (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro _ _ 3 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot
                                                                              (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot
                                                                              (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) q28 0
                                                                              (@Tropic.checked _ q5 _ 15 rfl rfl) (Mist.Rule.bridge_s q2 B false q31 q32) :)
                  exact Classical.byContradiction q34)) (fun y => by rw [hs, inv_pow])
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Tropic.Step.one Mist.kit
   have q3 := Tropic.Op.subRow Mist.kit (Real.log (f x)) (Real.log q2)
   let q4 := Tropic.Op.sub Mist.kit (Real.log (f x)) (Real.log q2)
   let q5 : (Tropic.Basis Mist.kit) := { base := 15, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h => Real.log (f x))) (Tropic.fork Mist.kit 3 (fun h => Real.log
     (Tropic.Op.inv Mist.kit (f x))) (Tropic.fork Mist.kit 4 (fun h => Tropic.Step.zero Mist.kit) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (f x))) (Real.log q2))) }
   have q6 := Tropic.spot_intro Mist.kit q5 1 (Real.log q2) 15 rfl rfl
   have q7 := Tropic.spot_intro Mist.kit q5 2 (Real.log (f x)) 15 rfl rfl
   have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q5 0 q4 15 rfl rfl) _ _ q6 _ _ q7 q3
   have q9 := Tropic.spot_intro Mist.kit q5 3 (Real.log (Tropic.Op.inv Mist.kit (f x))) 15 rfl rfl
   have q10 := Tropic.spot_intro Mist.kit q5 4 (Tropic.Step.zero Mist.kit) 15 rfl rfl
   have q11 := Tropic.Lin.radd _ _ _ _ q9 _ _ q7 _ _ q10 (Mist.Rule.log_inv (f x))
   have q12 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.inv Mist.kit (f x))) (Real.log q2)
   have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q5 5 _ 15 rfl rfl) _ _ q6 _ _ q9 q12
   have q14 := Tropic.Lin.rzPlus _ _ _ q8 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q13)
   have q15 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q16 := Tropic.Lin.ofGood Mist.kit q5 true q4 false (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 15 4)) q10 q15
   have q17 := Tropic.Lin.plus Mist.kit q5 true q4 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Lin.ofZero _ _ true q4 _ q14) (Tropic.Pack.spot (Nat.pow 15 4)) q16
   have q18 := Tropic.Step.of_zero Mist.kit (Real.log q2) true Real.log_one
   have q19 := Tropic.Lin.times Mist.kit q5 true q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q6 q18) 2
   have q21 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) B
   have q22 := Tropic.Step.inv_good Mist.kit B (Tropic.Op.inv Mist.kit B) rfl true true
   have q23 := Tropic.Op.leSub Mist.kit (Tropic.Op.inv Mist.kit B) (f x)
   have q24 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Op.inv Mist.kit B) (f x))) q23 (And.left (hb x))
   have q27 := fun (q20 : Tropic.Good Mist.kit true true (Tropic.Op.inv Mist.kit (f x))) => have q25 := (Mist.Rule.bridge_nn (Tropic.Op.inv Mist.kit B) (f x) true q24 (@Iff.mp _ _ (@Tropic.Step.inv_good _ _ _ rfl _ _) q20) :);
     (@Iff.mp (0 < B) (¬Tropic.Good Mist.kit true true B) q21 hB (Iff.mp q22 q25) :)
   have q28 := Mist.Rule.bridge_lr (Tropic.Op.inv Mist.kit (f x)) q2 false (@Iff.mp _ _ (@Tropic.Op.leSub _ _ q2) hi) q27
   have q29 := Tropic.spot_intro Mist.kit q5 5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (f x))) (Real.log q2)) 15 rfl rfl
   have q30 := Tropic.Lin.plus Mist.kit q5 true q4 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Lin.ofGood _ _ true q4 true _ _ q29 q28)
   let q32 := Tropic.Op.sub Mist.kit (f x) q2
   have q33 := @Iff.mp (f x ≤ 1) (Tropic.Good Mist.kit true true q32) (Tropic.Op.leSub Mist.kit (f x) q2) hf
   have q39 := fun (q36 : Tropic.Good Mist.kit true true (f x)) => have q37 := (Mist.Rule.bridge_nn (Tropic.Op.inv Mist.kit B) (f x) true q24 q36 :); (@Iff.mp (0 < B) (¬Tropic.Good Mist.kit true true B) q21 hB (Iff.mp q22 q37) :)
   have q41 := fun (q1 : ¬f x = 1) => have q35 := (fun (q31 : Tropic.Good Mist.kit true false q32) => have q34 := (@Iff.mpr (f x = 1) (Tropic.Good Mist.kit false false q32) (Tropic.Op.eqSub Mist.kit (f x) q2)
     (Tropic.Step.sign_zero _ _ q31 q33) :); (q1 q34 :) :); (Tropic.Lin.finish Mist.kit q5 true q4 false (Tropic.Pack.spot (Nat.pow 15 0)) (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Pack.spot (Nat.pow 15 4)))
                                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))
                                                               (Tropic.Lin.plus _ _ _ _ _ q17 _ q30) 0 (@Tropic.checked _ q5 _ 15 rfl rfl) (Mist.Rule.bridge_sr (f x) q2 false q35 q39) :)
   exact Classical.byContradiction q41)

/-- A duplicative metric comparable to the naive one. -/
structure DupWeight (X : AV) (w : World) (C : ℝ) (wt : X → ℝ) : Prop where
  one_le : 1 ≤ C
  bound (x : X) : C⁻¹ ≤ wt x * X.size w x ∧ wt x * X.size w x ≤ C
  dup (x : X) : w.v (X.normer 2 x) * wt x ^ 4 = wt ((2 : ℤ) • x)

variable {X : AV} {w : World} {C : ℝ}

set_option maxHeartbeats 4000000 in
lemma MetricInput.exists_dupWeight (h : X.MetricInput w C) :
    ∃ wt, X.DupWeight w C wt := by
  obtain ⟨f, hb, hf⟩ := fourth_fix h.one_le ((2 : ℤ) • ·) _ h.dupBounds
  refine ⟨fun x => f x / X.size w x, h.one_le, fun x => ?_, fun x => ?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := PV.size X.toPV w x
     let q3 := f x / q2 * q2
     let q4 := Tropic.Op.inv Mist.kit q2
     let q5 := Tropic.Op.add Mist.kit (Real.log (f x)) (Real.log q4)
     let q6 := Tropic.Op.div Mist.kit (f x) q2
     let q7 := Real.log q6
     let q8 := Tropic.Op.sub Mist.kit q5 q7
     let q9 := Tropic.Op.add Mist.kit q7 (Real.log q2)
     let q10 := Tropic.Op.mul Mist.kit q6 q2
     let q11 := Real.log q10
     let q12 := Tropic.Op.sub Mist.kit q9 q11
     let q13 := Tropic.Op.inv Mist.kit C
     let q14 := Real.log q13
     let q15 := Tropic.Op.sub Mist.kit q14 q11
     let q16 := Tropic.Op.sub Mist.kit q11 (Real.log C)
     let q17 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h =>
                                              Tropic.Step.zero Mist.kit) fun h => Real.log (f x))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q5) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => q9)))
                                              (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q12) fun h => q11) (Tropic.fork Mist.kit 10 (fun h => q15) fun h => q14)) (Tropic.fork Mist.kit 13
       (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit q14 (Real.log (f x))) fun h => q16) (Tropic.fork Mist.kit 14 (fun h => Real.log C) fun h => Tropic.Op.sub Mist.kit (Real.log (f x)) (Real.log C)))) }
     have q18 := Tropic.spot_intro Mist.kit q17 3 (Real.log (f x)) 27 rfl rfl
     have q19 := Tropic.spot_intro Mist.kit q17 0 (Real.log q4) 27 rfl rfl
     have q20 := Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ (Tropic.spot_intro Mist.kit q17 4 q5 27 rfl rfl) (@Eq.refl ℝ q5)
     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 5 q8 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 6 q7 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 4 q5 27 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q7)
     have q22 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzNeg _ _ _ q21)
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl)
       (@Mist.Rule.log_inv q2))) _ q22
     have q24 := Tropic.spot_intro Mist.kit q17 1 (Real.log q2) 27 rfl rfl
     have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 6 q7 27 rfl rfl) _ _ q24 _ _ (Tropic.spot_intro Mist.kit q17 7 q9 27 rfl rfl) rfl
     have q26 := Tropic.Lin.radd Mist.kit q17 q12 (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro Mist.kit q17 8 q12 27 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro Mist.kit q17 9 q11 27 rfl rfl) q9
       (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.spot_intro Mist.kit q17 7 q9 27 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q11)
     have q27 := Tropic.Lin.rzNeg Mist.kit q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) q26
     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 10 q15 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 9 q11 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 11 q14 27 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q11)
     have q29 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q17 12 _ 27 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro Mist.kit q17 11 q14 27 rfl rfl) (Tropic.Op.subRow Mist.kit q14 (Real.log (f x)))
     have q30 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzNeg _ _ _ q29)
     have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q27) _ q30
     have q32 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q31)
     have q33 := Tropic.spot_intro Mist.kit q17 2 (Tropic.Step.zero Mist.kit) 27 rfl rfl
     have q34 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q35 := Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q33 q34)
     let q39 := Tropic.Op.sub Mist.kit q10 C
     have q40 := Tropic.spot_intro Mist.kit q17 14 (Real.log C) 27 rfl rfl
     have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 13 q16 27 rfl rfl) _ _ q40 _ _ (Tropic.spot_intro Mist.kit q17 9 q11 27 rfl rfl) (Tropic.Op.subRow Mist.kit q11 (Real.log C))
     have q42 := Tropic.spot_intro Mist.kit q17 15 (Tropic.Op.sub Mist.kit (Real.log (f x)) (Real.log C)) 27 rfl rfl
     have q43 := Tropic.Op.subRow Mist.kit (Real.log (f x)) (Real.log C)
     have q44 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q42 _ _ q40 _ _ q18 q43)
     have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q17 _ (@Tropic.Lin.rzNeg _ q17 _ q25) _ q26) _ (Tropic.Lin.rzPlus _ _ _ q41 _ q44)
     have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q17 _ (@Tropic.Lin.radd _ q17 _ _ q19 _ _ q24 _ _ q33 (@Mist.Rule.log_inv q2)) _ (@Tropic.Lin.rzPlus _ q17 _ (@Tropic.Lin.rzNeg _ q17 _ q20) _ q21)) _ q45
     have q47 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q48 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q46) (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q33 q47)
     have q50 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (f x) C)) (Tropic.Op.leSub Mist.kit (f x) C) (And.right (hb x))
     have q53 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzPlus _ q17 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q27) _ (@Tropic.Lin.rzPlus _ q17 _ (@Tropic.Lin.rzNeg _ q17 _ q41) _ (Tropic.Lin.radd _ _ _ _ q42 _ _ q40 _ _ q18 q43)))
     have q54 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q53) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q33 q34)
     have q59 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q2
     have q60 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q2)) q59 (PV.one_le_size X.toPV w x)
     have q61 := Tropic.Step.inv_good Mist.kit q2 q4 rfl true true
     have q63 := fun (q58 : Tropic.Good Mist.kit false false q4) => have q62 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q2 true q60 (Iff.mp q61 (Tropic.Step.of_zero _ _ true q58)) :); (Tropic.Step.pos_one _ q62 :)
     have q68 := Tropic.Step.inv_good Mist.kit q2 q4 rfl false false
     have q71 := fun (q67 : Tropic.Good Mist.kit false false q2) => have q69 := (Iff.mp q61 (Tropic.Step.of_zero _ _ true (Iff.mpr q68 q67)) :); have q70 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q2 true q60 q69 :);
       (Tropic.Step.pos_one _ q70 :)
     have q83 := fun (q81 : ¬Tropic.Good Mist.kit true false q4) => have q82 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q2 true q60 (@Iff.mp _ _ q61 (@Tropic.Step.sign_cover _ q4 q81)) :); (Tropic.Step.pos_one _ q82 :)
     have q101 := fun (q38 : ¬Tropic.Good Mist.kit true true q39) => have q80 := (fun (q52 : ¬Tropic.Good Mist.kit true true (f x)) => have q57 := (fun (q55 : Tropic.Good Mist.kit false false (f x)) => q52 (Tropic.Step.of_zero Mist.kit
       (f x) true q55) :); have q64 := (Tropic.Step.prod_nz Mist.kit (f x) q4 q6 (Tropic.Op.divRow Mist.kit (f x) q2) q57 q63 :); have q65 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit (f x) q2) q64 :);
       have q66 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro Mist.kit q17 5 q8 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q8 false q65) :); have q72 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q64 q71) :);
       have q73 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro Mist.kit q17 8 q12 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q12 false q72) :); have q74 := (Tropic.Lin.ofGood _ _ true q16 true _ _ q42 (Mist.Rule.bridge_lr
       (f x) C false q50 q52) :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15))) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 27 5)) q66 _ q75 :); have q78 := (fun (q77 : Tropic.Good Mist.kit true true C) => q52 (Mist.Rule.bridge_nn (f x) C true q50 q77) :); (Tropic.Lin.finish Mist.kit q17 true q16 true (Tropic.Pack.spot (Nat.pow 27 13))
       (Tropic.spot_intro Mist.kit q17 13 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot
       (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot
       (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 15)))))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q76) 0 (@Tropic.checked _ q17 _ 27 rfl rfl) (Mist.Rule.bridge_s q10 C false q38 q78) :) :); have q84 := (Tropic.Step.prod_sign _ _ _ q6 (Tropic.Op.divRow Mist.kit (f x) q2) _ _
       (Classical.byContradiction q80) (Classical.byContradiction q83) :); have q85 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q84 (@Iff.mp _ _ (@Tropic.Step.inv_good _ q2 q4 rfl _ _) (Classical.byContradiction q83)) :); have q86 := (fun
       (q51 : Tropic.Good Mist.kit true false C) => Mist.Rule.bridge_pn q10 C false q38 q51 q85 :); have q88 := (fun (q49 : Tropic.Good Mist.kit false false (f x)) => Mist.Rule.bridge_np (f x) C true q50 q86 (Tropic.Step.of_zero Mist.kit
       (f x) false q49) :); have q89 := (Tropic.Step.prod_nz Mist.kit (f x) q4 q6 (Tropic.Op.divRow Mist.kit (f x) q2) q88 q63 :); have q90 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit (f x) q2) q89 :);
       have q91 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro Mist.kit q17 5 q8 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q8 true q90) :); have q92 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q89 q71) :);
       have q93 := (Tropic.Lin.ofGood Mist.kit q17 true q16 true q12 (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro Mist.kit q17 8 q12 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q12 true q92) :);
       have q94 := (Tropic.Lin.ofGood _ _ true q16 false _ _ q42 (Mist.Rule.bridge_l (f x) C true q50 q86) :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q93 (Tropic.Pack.spot
       (Nat.pow 27 15)) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q91 _ q95 :); have q99 := (fun (q97 : Tropic.Good Mist.kit true false q10) => Tropic.Step.prod_nz _ _ _ _ rfl q89 q71
       (Tropic.Step.sign_zero _ _ q97 q85) :); (Tropic.Lin.finish Mist.kit q17 true q16 false (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.spot_intro Mist.kit q17 13 q16 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 27 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 27 3)))))))) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 27 8))) (Tropic.Pack.spot (Nat.pow 27 15))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q96) 0 (@Tropic.checked _ q17 _ 27 rfl rfl) (Mist.Rule.bridge_sr q10 C true q38 q99) :)
     have q102 := @Iff.mpr _ (Tropic.Good Mist.kit true true q39) (Tropic.Op.leSub Mist.kit q10 C) (Classical.byContradiction q101)
     have q108 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q17 _ (@Tropic.Lin.radd _ q17 _ _ q19 _ _ q24 _ _ q33 (@Mist.Rule.log_inv q2)) _ (@Tropic.Lin.rzPlus _ q17 _ (@Tropic.Lin.rzNeg _ q17 _ q20) _ q21)) _
       (@Tropic.Lin.rzPlus _ q17 _ (@Tropic.Lin.rzPlus _ q17 _ (@Tropic.Lin.rzNeg _ q17 _ q25) _ q26) _ (@Tropic.Lin.rzPlus _ q17 _ (@Tropic.Lin.rzNeg _ q17 _ q28) _ q29))
     have q109 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q108) (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q33 q47)
     have q124 := Tropic.Step.inv_good Mist.kit C q13 rfl true false
     have q126 := Tropic.Step.inv_good Mist.kit C q13 rfl true true
     have q155 := fun (q1 : ¬(C⁻¹ ≤ q3 ∧ q3 ≤ C)) => have q104 := (fun (q37 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q10)) => have q103 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub _ q13 q10) q37) q102 :);
       (q1 q103 :) :); have q136 := (fun (q107 : ¬Tropic.Good Mist.kit true true q13) => have q112 := (fun (q110 : Tropic.Good Mist.kit false false (f x)) => have q111 := (Mist.Rule.bridge_nn q13 (f x) true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q13 _) (@And.left _ _ (hb x))) (Tropic.Step.of_zero Mist.kit (f x) true q110) :); (q107 q111 :) :); have q113 := (Tropic.Step.prod_nz Mist.kit (f x) q4 q6 (Tropic.Op.divRow Mist.kit (f x) q2) q112 q63 :);
       have q114 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit (f x) q2) q113 :); have q115 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro Mist.kit q17 5 q8 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q8 true q114) :);
       have q116 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q113 q71) :); have q117 := (Tropic.Lin.ofGood Mist.kit q17 true q15 true q12 (Tropic.Pack.spot (Nat.pow 27 8))
       (Tropic.spot_intro Mist.kit q17 8 q12 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q12 true q116) :); have q118 := (Mist.Rule.bridge_lr q13 (f x) false (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 _) (@And.left _ _ (hb x))) q107 :);
       have q119 := (Tropic.Lin.ofGood _ _ true q15 true _ _ (@Tropic.spot_intro _ q17 12 _ 27 rfl rfl) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q117 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 27 12))) q119 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q115 _ q120 :); have q128 := (fun (q125 : ¬Tropic.Good Mist.kit true false C) => q107
       (Iff.mpr q126 (Tropic.Step.sign_cover _ _ q125)) :); have q130 := (fun (q123 : ¬Tropic.Good Mist.kit true false (f x)) => Mist.Rule.bridge_np q13 (f x) true (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 _) (@And.left _ _ (hb x))) q123
       (Iff.mpr q124 (Classical.byContradiction q128)) :); have q131 := (Tropic.Step.prod_sign _ _ _ q6 (Tropic.Op.divRow Mist.kit (f x) q2) _ _ (Classical.byContradiction q130) (Classical.byContradiction q83) :);
       have q132 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q131 (@Iff.mp _ _ (@Tropic.Step.inv_good _ q2 q4 rfl _ _) (Classical.byContradiction q83)) :); have q134 := (fun (q122 : Tropic.Good Mist.kit true true q10) =>
       Tropic.Step.prod_nz _ _ _ _ rfl q113 q71 (Tropic.Step.sign_zero _ _ q132 q122) :); (Tropic.Lin.finish Mist.kit q17 true q15 true (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro Mist.kit q17 10 q15 27 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6))
       (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))))) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ q109 _ q121) 0
       (@Tropic.checked _ q17 _ 27 rfl rfl) (Mist.Rule.bridge_s q13 q10 false q104 q134) :) :); have q138 := (fun (q36 : Tropic.Good Mist.kit false false (f x)) => have q105 := (Tropic.Step.prod_sign _ _ _ q6 (Tropic.Op.divRow Mist.kit
       (f x) q2) _ _ (Tropic.Step.of_zero Mist.kit (f x) false q36) (Classical.byContradiction q83) :); have q106 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q105 (@Iff.mp _ _ (@Tropic.Step.inv_good _ q2 q4 rfl _ _)
       (Classical.byContradiction q83)) :); (Mist.Rule.bridge_pn q13 q10 false q104 q106 (Classical.byContradiction q136) :) :); have q139 := (Tropic.Step.prod_nz Mist.kit (f x) q4 q6 (Tropic.Op.divRow Mist.kit (f x) q2) q138 q63 :);
       have q140 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit (f x) q2) q139 :); have q141 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro Mist.kit q17 5 q8 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q8 false q140) :);
       have q142 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q139 q71) :); have q143 := (Tropic.Lin.ofGood Mist.kit q17 true q15 false q12 (Tropic.Pack.spot (Nat.pow 27 8))
       (Tropic.spot_intro Mist.kit q17 8 q12 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q12 false q142) :); have q148 := (fun (q144 : Tropic.Good Mist.kit true false (f x)) => have q145 := (Tropic.Step.prod_sign _ _ _ q6
       (Tropic.Op.divRow Mist.kit (f x) q2) _ _ q144 (Classical.byContradiction q83) :); have q146 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q145 (@Iff.mp _ _ (@Tropic.Step.inv_good _ q2 q4 rfl _ _) (Classical.byContradiction q83)) :);
       (Mist.Rule.bridge_pn q13 q10 false q104 q146 (Classical.byContradiction q136) :) :); have q149 := (Mist.Rule.bridge_l q13 (f x) true (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 _) (@And.left _ _ (hb x))) q148 :);
       have q150 := (Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro _ q17 12 _ 27 rfl rfl) q149 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) q143 (Tropic.Pack.spot (Nat.pow 27 12)) q150 :);
       have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 5)) q141 _ q151 :); have q153 := (Mist.Rule.bridge_np q13 (f x) true (@Iff.mp _ _ (@Tropic.Op.leSub _ q13 _) (@And.left _ _ (hb x))) q148 :);
       (Tropic.Lin.finish Mist.kit q17 true q15 false (Tropic.Pack.spot (Nat.pow 27 10)) (@Tropic.spot_intro _ _ 10 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
          (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 27 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 27 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 27 5)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q152) 0 (@Tropic.checked _ q17 _ 27 rfl rfl)
          (Mist.Rule.bridge_sr q13 q10 true q104 q153) :)
     exact Classical.byContradiction q155)
  · have e := hf x
    rw [mulRatio, show (2 : ℤ).natAbs ^ 2 = 4 from rfl] at e
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) (normer X 2 x)
     let q3 := PV.size X.toPV w x
     let q4 := f (@HSMul.hSMul Int X.pts X.pts (@instHSMul Int X.pts (@ZSMul.toSMul X.pts (@SubNegMonoid.toZSMul X.pts (@AddGroup.toSubNegMonoid X.pts (@AddCommGroup.toAddGroup X.pts X.add))))) (@OfNat.ofNat Int (nat_lit 2) (@instOfNat
       (nat_lit 2))) x)
     let q5 := @PV.size X.toPV w (@HSMul.hSMul ℤ X.pts X.pts _ 2 x)
     let q6 : ℝ := Tropic.Op.inv Mist.kit q3
     let q7 : ℝ := Tropic.Op.add Mist.kit (Real.log (f x)) (Real.log q6)
     let q8 : ℝ := Tropic.Op.div Mist.kit (f x) q3
     let q9 : ℝ := Tropic.Op.sub Mist.kit q7 (Real.log q8)
     let q10 : ℝ := Tropic.Op.pow Mist.kit q8 4
     let q11 : ℝ := Tropic.Op.add Mist.kit (Real.log q2) (Real.log q10)
     let q12 : ℝ := Tropic.Op.mul Mist.kit q2 q10
     let q13 := Real.log q12
     let q14 : ℝ := Tropic.Op.sub Mist.kit q11 q13
     let q15 : ℝ := Tropic.Op.inv Mist.kit q5
     let q16 : ℝ := Tropic.Op.add Mist.kit (Real.log q4) (Real.log q15)
     let q17 : ℝ := Tropic.Op.div Mist.kit q4 q5
     let q18 := Real.log q17
     let q19 : ℝ := Tropic.Op.sub Mist.kit q16 q18
     let q20 : ℝ := Tropic.Op.sub Mist.kit q13 q18
     let q21 : ℝ := Tropic.Op.mul Mist.kit q2 q5
     let q22 := Real.log q21
     let q23 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q5)) q22
     let q24 : ℝ := Tropic.Op.pow Mist.kit q3 4
     let q25 : ℝ := Tropic.Op.inv Mist.kit q24
     let q26 : ℝ := Tropic.Op.add Mist.kit q22 (Real.log q25)
     let q27 : ℝ := Tropic.Op.div Mist.kit q21 q24
     let q28 := Real.log q27
     let q29 : ℝ := Tropic.Op.sub Mist.kit q26 q28
     let q30 : ℝ := Tropic.Op.pow Mist.kit (f x) 4
     let q31 : ℝ := Tropic.Op.mul Mist.kit q27 q30
     let q32 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q28 (Real.log q30)) (Real.log q31)
     let q33 : (Tropic.Basis Mist.kit) := { base := 105, env := Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                              Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log (f x)) fun h => q7) (Tropic.fork Mist.kit 5 (fun h => q9) fun h => Real.log q8)))
                                              (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Real.log q2) (Tropic.fork Mist.kit 9 (fun h => q11) fun h => q14))
                                              (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => q13) fun h => Real.log q15) (Tropic.fork Mist.kit 13 (fun h => Real.log q5) fun h => Real.log q4)))) (Tropic.fork Mist.kit 22
       (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => q16) fun h => q19) (Tropic.fork Mist.kit 17 (fun h => q18) fun h => q20)) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 19 (fun h =>
       Tropic.Op.add Mist.kit (Real.log q2) (Real.log q5)) fun h => q23) (Tropic.fork Mist.kit 21 (fun h => q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 23 (fun h => Real.log q25)
       fun h => q26) (Tropic.fork Mist.kit 25 (fun h => q29) fun h => q28)) (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => Real.log q30) fun h => Tropic.Op.add Mist.kit q28 (Real.log q30)) (Tropic.fork Mist.kit 29 (fun h =>
       q32) fun h => Real.log q31)))) }
     have q34 := Tropic.spot_intro Mist.kit q33 3 (Real.log (f x)) 105 rfl rfl
     have q35 := Tropic.spot_intro Mist.kit q33 0 (Real.log q6) 105 rfl rfl
     have q36 := Tropic.Lin.radd _ _ _ _ q34 _ _ q35 _ _ (Tropic.spot_intro Mist.kit q33 4 q7 105 rfl rfl) (@Eq.refl ℝ q7)
     have q37 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q36) 4
     have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 105 rfl rfl)
       (@Mist.Rule.log_inv q3)) 4) _ q37
     have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ q33 _ _ (@Tropic.spot_intro _ q33 7 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 6 _ 105 rfl rfl) 1 4 (@Mist.Rule.log_pow q8 4)) _ (@Tropic.Lin.rzNeg _ q33 _
       (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 8 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 7 _ 105 rfl rfl) q11 _ (@Tropic.spot_intro _ q33 9 q11 105 rfl rfl) rfl))
     have q40 := Tropic.spot_intro Mist.kit q33 6 (Real.log q8) 105 rfl rfl
     have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 5 q9 105 rfl rfl) _ _ q40 _ _ (Tropic.spot_intro Mist.kit q33 4 q7 105 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q8))
     have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q41 4) _ q39
     have q43 := Tropic.spot_intro Mist.kit q33 10 q14 105 rfl rfl
     have q44 := Tropic.spot_intro Mist.kit q33 11 q13 105 rfl rfl
     have q45 := Tropic.Lin.radd Mist.kit q33 q14 (Tropic.Pack.spot (Nat.pow 105 10)) q43 q13 (Tropic.Pack.spot (Nat.pow 105 11)) q44 q11 (Tropic.Pack.spot (Nat.pow 105 9)) (Tropic.spot_intro Mist.kit q33 9 q11 105 rfl rfl)
       (Tropic.Op.subRow Mist.kit q11 q13)
     have q46 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 12 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 13 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 2 _ 105 rfl rfl) (@Mist.Rule.log_inv q5))
     have q47 := Tropic.spot_intro Mist.kit q33 18 q20 105 rfl rfl
     have q48 := Tropic.spot_intro Mist.kit q33 17 q18 105 rfl rfl
     have q49 := Tropic.Lin.radd _ _ _ _ q47 _ _ q48 _ _ q44 (Tropic.Op.subRow Mist.kit q13 q18)
     have q50 := Tropic.spot_intro Mist.kit q33 16 q19 105 rfl rfl
     have q51 := Tropic.spot_intro Mist.kit q33 15 q16 105 rfl rfl
     have q52 := Tropic.Lin.radd Mist.kit q33 q19 (Tropic.Pack.spot (Nat.pow 105 16)) q50 q18 (Tropic.Pack.spot (Nat.pow 105 17)) q48 q16 (Tropic.Pack.spot (Nat.pow 105 15)) q51 (Tropic.Op.subRow Mist.kit q16 q18)
     have q53 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 16)) (Tropic.Pack.spot (Nat.pow 105 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 15)))) q52
     have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 14 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 12 _ 105 rfl rfl) q16 _ (@Tropic.spot_intro _ q33 15 q16 105 rfl rfl) rfl) _
       (Tropic.Lin.rzPlus _ _ _ q53 _ q49)
     have q55 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q45 _ q46) _ q54
     have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q38 _ q42) _ q55
     have q57 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q33 8 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 13 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 19 _ 105 rfl rfl) rfl
     have q58 := Tropic.spot_intro Mist.kit q33 20 q23 105 rfl rfl
     have q59 := Tropic.spot_intro Mist.kit q33 21 q22 105 rfl rfl
     have q60 := Tropic.spot_intro Mist.kit q33 19 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q5)) 105 rfl rfl
     have q61 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q5)) q22
     have q62 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q58 _ _ q59 _ _ q60 q61)
     have q63 := Tropic.spot_intro Mist.kit q33 22 (Real.log q24) 105 rfl rfl
     have q64 := Tropic.spot_intro Mist.kit q33 1 (Real.log q3) 105 rfl rfl
     have q65 := Tropic.Lin.rscale _ _ _ _ q63 _ _ q64 _ _ (Mist.Rule.log_pow q3 4)
     have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 23 _ 105 rfl rfl) _ _ q63 _ _ (@Tropic.spot_intro _ q33 2 _ 105 rfl rfl) (@Mist.Rule.log_inv q24))) _
       (@Tropic.Lin.radd _ q33 q22 _ q59 _ _ (@Tropic.spot_intro _ q33 23 _ 105 rfl rfl) q26 _ (@Tropic.spot_intro _ q33 24 q26 105 rfl rfl) rfl)
     have q67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q57 _ q62) _ (Tropic.Lin.rzPlus _ _ _ q65 _ q66)
     have q68 := Tropic.spot_intro Mist.kit q33 25 q29 105 rfl rfl
     have q69 := Tropic.spot_intro Mist.kit q33 26 q28 105 rfl rfl
     have q70 := Tropic.spot_intro Mist.kit q33 24 q26 105 rfl rfl
     have q71 := Tropic.Lin.radd Mist.kit q33 q29 (Tropic.Pack.spot (Nat.pow 105 25)) q68 q28 (Tropic.Pack.spot (Nat.pow 105 26)) q69 q26 (Tropic.Pack.spot (Nat.pow 105 24)) q70 (Tropic.Op.subRow Mist.kit q26 q28)
     have q72 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 25)) (Tropic.Pack.spot (Nat.pow 105 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 24)))) q71
     have q73 := Tropic.spot_intro Mist.kit q33 27 (Real.log q30) 105 rfl rfl
     have q74 := Tropic.Lin.rscale _ _ _ _ q73 _ _ q34 _ _ (Mist.Rule.log_pow (f x) 4)
     have q75 := Tropic.Lin.rzPlus _ _ _ q72 _ (Tropic.Lin.rzNeg _ _ _ q74)
     have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 q32 _ (@Tropic.spot_intro _ q33 29 q32 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 30 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 28 _ 105 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.req _ q33 _ _ (@Tropic.spot_intro _ q33 30 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 14 _ 105 rfl rfl) (@Mist.Rule.eq_log q31 q4 e))
     have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q33 q28 _ q69 _ _ q73 _ _ (@Tropic.spot_intro _ q33 28 _ 105 rfl rfl) rfl) _ q76
     have q78 := Tropic.Lin.rzPlus _ _ _ q67 _ (Tropic.Lin.rzPlus _ _ _ q75 _ q77)
     have q79 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q56 _ q78)
     have q80 := Tropic.spot_intro Mist.kit q33 2 (Tropic.Step.zero Mist.kit) 105 rfl rfl
     have q81 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q82 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 105 2)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q80 q81) 2
     let q85 : ℝ := Tropic.Op.sub Mist.kit q12 q17
     have q87 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 _ _ q35 _ _ q64 _ _ q80 (@Mist.Rule.log_inv q3))) 4
     have q88 := Tropic.Lin.rzPlus _ _ _ q87 _ (@Tropic.Lin.rzTimes _ q33 _ q36 4)
     have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.rscale _ q33 _ _ (@Tropic.spot_intro _ q33 7 _ 105 rfl rfl) _ _ q40 1 4 (@Mist.Rule.log_pow q8 4))) _ (@Tropic.Lin.radd _ q33 _ _
       (@Tropic.spot_intro _ q33 8 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 7 _ 105 rfl rfl) q11 _ (Tropic.spot_intro Mist.kit q33 9 q11 105 rfl rfl) rfl)
     have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q33 _ (@Tropic.Lin.rzNeg _ q33 _ q41) 4) _ q89
     have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 14 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 12 _ 105 rfl rfl) q16 _ q51 rfl)) _ (@Tropic.Lin.rzPlus _ q33 _ q52 _
       (@Tropic.Lin.rzNeg _ q33 _ q49))
     have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q33 _ (@Tropic.Lin.rzNeg _ q33 _ q45) _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 12 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 13 _ 105 rfl rfl) _ _ q80
       (@Mist.Rule.log_inv q5))) _ q91
     have q93 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q88 _ q90) _ q92
     have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 23 _ 105 rfl rfl) _ _ q63 _ _ q80 (@Mist.Rule.log_inv q24)) _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 q22 _ q59 _ _
       (@Tropic.spot_intro _ q33 23 _ 105 rfl rfl) q26 _ q70 rfl))
     have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q33 _ q65) _ q94
     have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q33 _ (@Tropic.Lin.rzNeg _ q33 _ q57) _ (Tropic.Lin.radd _ _ _ _ q58 _ _ q59 _ _ q60 q61)) _ q95
     have q97 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q33 q32 _ (@Tropic.spot_intro _ q33 29 q32 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 30 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 28 _ 105 rfl rfl)
       (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.req _ q33 _ _ (@Tropic.spot_intro _ q33 30 _ 105 rfl rfl) _ _ (@Tropic.spot_intro _ q33 14 _ 105 rfl rfl) (@Mist.Rule.eq_log q31 q4 e)))
     have q98 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 q28 _ q69 _ _ q73 _ _ (@Tropic.spot_intro _ q33 28 _ 105 rfl rfl) rfl)) _ q97
     have q99 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q33 _ q71 _ q74) _ q98
     have q100 := Tropic.Lin.rzPlus _ _ _ q93 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q99)
     have q101 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q102 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 2))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q80 q101) 2
     have q103 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q100) _ q102
     have q105 := Tropic.Step.inv_good Mist.kit q5 q15 rfl true false
     let q107 : ℝ := Tropic.Step.one Mist.kit
     have q108 := PV.one_le_size X.toPV w (@HSMul.hSMul ℤ X.pts X.pts _ 2 x)
     have q109 := @Iff.mp (1 ≤ q5) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q107 q5)) (Tropic.Op.leSub Mist.kit q107 q5) q108
     have q110 := Tropic.Step.inv_good Mist.kit q5 q15 rfl true true
     have q112 := fun (q106 : ¬Tropic.Good Mist.kit true false q15) => have q111 := (Mist.Rule.bridge_nn q107 q5 true q109 (Iff.mp q110 (Tropic.Step.sign_cover _ _ q106)) :); (Tropic.Step.pos_one _ q111 :)
     have q113 := Tropic.Step.prod_sign _ q2 _ q21 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Iff.mp q105 (Classical.byContradiction q112))
     have q114 := Tropic.Step.inv_good Mist.kit q24 q25 (@Eq.refl ℝ q25) true false
     have q115 := @Iff.mpr (Tropic.Good Mist.kit true false q25) (Tropic.Good Mist.kit true false q24) q114 (Tropic.Step.pow_even Mist.kit q3 q24 2 rfl)
     have q116 := Tropic.Step.prod_sign _ _ _ q27 (Tropic.Op.divRow Mist.kit q21 q24) false _ q113 q115
     have q117 := Tropic.Step.prod_sign _ _ _ _ rfl false false q116 (Tropic.Step.pow_even Mist.kit (f x) q30 2 rfl)
     have q118 := @Iff.mp (Tropic.Good Mist.kit true false q31) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ _ false e) q117
     have q119 := Tropic.Step.prod_sign _ _ _ q17 (Tropic.Op.divRow Mist.kit q4 q5) _ _ q118 (Classical.byContradiction q112)
     have q120 := Tropic.Step.pow_zero_link Mist.kit q8 q10 3 (@Eq.refl ℝ q10)
     have q138 := Tropic.Step.inv_good Mist.kit q5 q15 rfl false false
     have q141 := fun (q137 : Tropic.Good Mist.kit false false q5) => have q139 := (Tropic.Step.of_zero Mist.kit q15 true (Iff.mpr q138 q137) :); have q140 := (Mist.Rule.bridge_nn q107 q5 true q109 (Iff.mp q110 q139) :);
       (Tropic.Step.pos_one _ q140 :)
     have q144 := Tropic.Step.inv_good Mist.kit q3 q6 rfl true true
     have q145 := Tropic.Step.inv_good Mist.kit q3 q6 rfl false false
     have q146 := Tropic.Step.inv_good Mist.kit q24 q25 (@Eq.refl ℝ q25) false false
     have q149 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q107 q3)) (Tropic.Op.leSub Mist.kit q107 q3) (PV.one_le_size X.toPV w x)
     have q151 := fun (q143 : Tropic.Good Mist.kit false false q25) => have q147 := (@Iff.mp (Tropic.Good Mist.kit false false q24) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q24 3 rfl)
       (Iff.mp q146 q143) :); have q148 := (Tropic.Step.of_zero Mist.kit q6 true (Iff.mpr q145 q147) :); have q150 := (Mist.Rule.bridge_nn q107 q3 true q149 (Iff.mp q144 q148) :); (Tropic.Step.pos_one _ q150 :)
     have q154 := Tropic.Step.pow_zero_link Mist.kit (f x) q30 3 rfl
     have q166 := fun (q163 : Tropic.Good Mist.kit false false q15) => have q164 := (Iff.mp q110 (Tropic.Step.of_zero Mist.kit q15 true q163) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q107 q5 true q109 q164) :)
     have q175 := Tropic.spot_intro Mist.kit q33 29 q32 105 rfl rfl
     have q185 := fun (q86 : ¬Tropic.Good Mist.kit true true q85) => have q123 := (fun (q104 : Tropic.Good Mist.kit false false q8) => have q121 := (@Iff.mpr (Tropic.Good Mist.kit false false q10)
       (Tropic.Good Mist.kit false false q8) q120 q104 :); have q122 := (Tropic.Step.prod_sign _ q2 _ q12 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q10 true q121) :);
       (Mist.Rule.bridge_pn q12 q17 false q86 q119 q122 :) :); have q124 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit (f x) q3) q123 :); have q125 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _
       (Tropic.spot_intro Mist.kit q33 5 q9 105 rfl rfl) (Tropic.Step.of_zero Mist.kit q9 false q124) :); have q126 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 105 5)) q125 4 :); have q129 := (fun
       (q127 : Tropic.Good Mist.kit false false q2) => have q128 := (Tropic.Step.prod_sign Mist.kit q2 q10 q12 (@Eq.refl ℝ q12) true false (Tropic.Step.of_zero Mist.kit q2 true q127) (Tropic.Step.pow_even Mist.kit q8 q10 2 rfl) :);
       (Mist.Rule.bridge_pn q12 q17 false q86 q119 q128 :) :); have q132 := (fun (q130 : Tropic.Good Mist.kit false false q10) => have q131 := (Tropic.Step.prod_sign _ q2 _ q12 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
       (Tropic.Step.of_zero Mist.kit q10 true q130) :); (Mist.Rule.bridge_pn q12 q17 false q86 q119 q131 :) :); have q133 := (Tropic.Step.prod_nz Mist.kit q2 q10 q12 rfl q129 q132 :); have q134 := (Tropic.Step.of_zero Mist.kit q14 false
       (Mist.Rule.log_mul _ _ _ rfl q133) :); have q135 := (Tropic.Lin.plus _ _ _ _ _ q126 (Tropic.Pack.spot (Nat.pow 105 10)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q43 q134) :);
       have q142 := (Tropic.Step.prod_nz Mist.kit q2 q5 q21 rfl q129 q141 :); have q152 := (Tropic.Step.prod_nz Mist.kit q21 q25 q27 (Tropic.Op.divRow Mist.kit q21 q24) q142 q151 :); have q159 := (fun
       (q153 : Tropic.Good Mist.kit false false q30) => have q155 := (@Iff.mp (Tropic.Good Mist.kit false false q30) (Tropic.Good Mist.kit false false (f x)) q154 q153 :); have q156 := (Tropic.Step.prod_left Mist.kit (f x) q6 q8
       (Tropic.Op.divRow Mist.kit (f x) q3) q155 :); have q157 := (@Iff.mpr (Tropic.Good Mist.kit false false q10) (Tropic.Good Mist.kit false false q8) q120 q156 :); have q158 := (Tropic.Step.prod_sign _ q2 _ q12 rfl false _ (@And.left _ _
       (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q10 true q157) :); (Mist.Rule.bridge_pn q12 q17 false q86 q119 q158 :) :); have q162 := (fun (q136 : Tropic.Good Mist.kit false false q4) => have q160 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q31) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ _ true e) (Tropic.Step.of_zero Mist.kit q4 true q136) :); (Tropic.Step.prod_nz Mist.kit q27 q30 q31 (@Eq.refl ℝ q31) q152 q159
       (Tropic.Step.sign_zero _ _ q117 q160) :) :); have q167 := (Tropic.Step.prod_nz Mist.kit q4 q15 q17 (Tropic.Op.divRow Mist.kit q4 q5) q162 q166 :); have q168 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q4 q5) q167 :);
       have q169 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q50 (Tropic.Step.of_zero Mist.kit q19 true q168) :); have q170 := (Tropic.Step.of_zero Mist.kit q23 true (Mist.Rule.log_mul _ _ _ rfl q142) :);
       have q171 := (Tropic.Lin.ofGood Mist.kit q33 true q20 true q23 (Tropic.Pack.spot (Nat.pow 105 20)) q58 q170 :); have q172 := (Tropic.Lin.plus Mist.kit q33 true q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 16))) q169
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 20))) q171 :); have q173 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q21 q24) q152 :); have q174 := (Tropic.Lin.ofGood Mist.kit q33 true q20 true q29 (Tropic.Pack.spot
       (Nat.pow 105 25)) q68 (Tropic.Step.of_zero Mist.kit q29 true q173) :); have q176 := (Tropic.Step.prod_nz Mist.kit q27 q30 q31 (@Eq.refl ℝ q31) q152 q159 :); have q177 := (Tropic.Step.of_zero Mist.kit q32 true
       (Mist.Rule.log_mul _ _ _ rfl q176) :); have q178 := (Tropic.Lin.ofGood Mist.kit q33 true q20 true q32 (Tropic.Pack.spot (Nat.pow 105 29)) q175 q177 :); have q179 := (Tropic.Lin.plus Mist.kit q33 true q20 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 105 25))) q174 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 29))) q178 :); have q180 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q103 _ q135) _ (Tropic.Lin.plus _ _ _ _ _ q172 _ q179) :);
       have q183 := (fun (q181 : Tropic.Good Mist.kit true true q17) => Tropic.Step.prod_nz Mist.kit q4 q15 q17 (Tropic.Op.divRow Mist.kit q4 q5) q162 q166 (Tropic.Step.sign_zero _ _ q119 q181) :);
       (Tropic.Lin.finish Mist.kit q33 true q20 true (Tropic.Pack.spot (Nat.pow 105 18)) q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 0)) (Tropic.Pack.spot (Nat.pow 105 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 2))))) 4) (Tropic.Pack.times (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 3)) (Tropic.Pack.spot (Nat.pow 105 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 4)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 5)) (Tropic.Pack.spot (Nat.pow 105 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 4))))) 4) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 105 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 105 6)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 8)) (Tropic.Pack.spot (Nat.pow 105 7)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 10)) (Tropic.Pack.spot (Nat.pow 105 11)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 12)) (Tropic.Pack.spot (Nat.pow 105 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 2)))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 14)) (Tropic.Pack.spot (Nat.pow 105 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 15))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 16)) (Tropic.Pack.spot (Nat.pow 105 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 105 18)) (Tropic.Pack.spot (Nat.pow 105 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 11))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 8)) (Tropic.Pack.spot (Nat.pow 105 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 20))
          (Tropic.Pack.spot (Nat.pow 105 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 105 22)) 1) (Tropic.Pack.swap
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 105 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 23)) (Tropic.Pack.spot (Nat.pow 105 22))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 105 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 21)) (Tropic.Pack.spot (Nat.pow 105 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 24)))))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 25)) (Tropic.Pack.spot (Nat.pow 105 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 24)))) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 105 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 105 3)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 26))
          (Tropic.Pack.spot (Nat.pow 105 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 29)) (Tropic.Pack.spot (Nat.pow 105 30)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 28)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 30)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 14)))))))))) (Tropic.Pack.times (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 105 2))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 105 5)) 4) (Tropic.Pack.spot (Nat.pow 105 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 105 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 29)))))) q180 0
          (@Tropic.checked _ q33 _ 105 rfl rfl) (Mist.Rule.bridge_s q12 q17 false q86 q183) :)
     have q193 := Tropic.Step.prod_sign Mist.kit q2 q10 q12 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.pow_even Mist.kit q8 q10 2 rfl)
     have q198 := fun (q195 : Tropic.Good Mist.kit false false q6) => have q196 := (Iff.mp q144 (Tropic.Step.of_zero Mist.kit q6 true q195) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q107 q3 true q149 q196) :)
     have q244 := fun (q1 : (¬q2 * (f x / q3) ^ 4 = q4 / q5 :)) => have q188 := (fun (q84 : Tropic.Good Mist.kit true false q85) => have q186 := (Tropic.Step.sign_zero _ _ q84 (Classical.byContradiction q185) :); have q187 := (@Iff.mpr _
       (Tropic.Good Mist.kit false false q85) (Tropic.Op.eqSub Mist.kit q12 q17) q186 :); (q1 q187 :) :); have q194 := (fun (q83 : Tropic.Good Mist.kit false false (f x)) => have q189 := (@Iff.mpr (Tropic.Good Mist.kit false false q30)
       (Tropic.Good Mist.kit false false (f x)) q154 q83 :); have q190 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q116 (Tropic.Step.of_zero Mist.kit q30 true q189) :); have q191 := (@Iff.mp (Tropic.Good Mist.kit true true q31)
       (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ _ true e) q190 :); have q192 := (Tropic.Step.prod_sign _ _ _ q17 (Tropic.Op.divRow Mist.kit q4 q5) _ _ q191 (Classical.byContradiction q112) :);
       (Mist.Rule.bridge_pn q12 q17 true q188 q192 q193 :) :); have q199 := (Tropic.Step.prod_nz Mist.kit (f x) q6 q8 (Tropic.Op.divRow Mist.kit (f x) q3) q194 q198 :); have q200 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit
       (f x) q3) q199 :); have q201 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro Mist.kit q33 5 q9 105 rfl rfl) (Tropic.Step.of_zero Mist.kit q9 true q200) :); have q202 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 105 5))) q201 4 :); have q209 := (fun (q203 : Tropic.Good Mist.kit false false q2) => have q204 := (Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q203) (Iff.mp q105
       (Classical.byContradiction q112)) :); have q205 := (Tropic.Step.prod_sign _ _ _ q27 (Tropic.Op.divRow Mist.kit q21 q24) true _ q204 q115 :); have q206 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q31) true false q205
       (Tropic.Step.pow_even Mist.kit (f x) q30 2 rfl) :); have q207 := (@Iff.mp (Tropic.Good Mist.kit true true q31) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ _ true e) q206 :); have q208 := (Tropic.Step.prod_sign _ _ _ q17
       (Tropic.Op.divRow Mist.kit q4 q5) _ _ q207 (Classical.byContradiction q112) :); (Mist.Rule.bridge_pn q12 q17 true q188 q208 q193 :) :); have q213 := (fun (q210 : Tropic.Good Mist.kit false false q10) => have q211 := (@Iff.mp
       (Tropic.Good Mist.kit false false q10) (Tropic.Good Mist.kit false false q8) q120 q210 :); (Tropic.Step.prod_nz Mist.kit (f x) q6 q8 (Tropic.Op.divRow Mist.kit (f x) q3) q194 q198 q211 :) :);
       have q214 := (Tropic.Step.prod_nz Mist.kit q2 q10 q12 rfl q209 q213 :); have q215 := (Tropic.Step.of_zero Mist.kit q14 true (Mist.Rule.log_mul _ _ _ rfl q214) :); have q216 := (Tropic.Lin.plus _ _ _ _ _ q202 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 105 10))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q43 q215) :); have q217 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q79 _ q82) _ q216 :); have q220 := (fun
       (q218 : Tropic.Good Mist.kit false false q4) => have q219 := (Tropic.Step.prod_sign _ _ _ q17 (Tropic.Op.divRow Mist.kit q4 q5) _ _ (Tropic.Step.of_zero Mist.kit q4 true q218) (Classical.byContradiction q112) :);
       (Mist.Rule.bridge_pn q12 q17 true q188 q219 q193 :) :); have q221 := (Tropic.Step.prod_nz Mist.kit q4 q15 q17 (Tropic.Op.divRow Mist.kit q4 q5) q220 q166 :); have q222 := (Mist.Rule.log_mul _ _ _
       (Tropic.Op.divRow Mist.kit q4 q5) q221 :); have q223 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q50 (Tropic.Step.of_zero Mist.kit q19 false q222) :); have q224 := (Tropic.Step.prod_nz Mist.kit q2 q5 q21 rfl q209 q141 :);
       have q225 := (Tropic.Step.of_zero Mist.kit q23 false (Mist.Rule.log_mul _ _ _ rfl q224) :); have q226 := (Tropic.Lin.ofGood Mist.kit q33 true q20 false q23 (Tropic.Pack.spot (Nat.pow 105 20)) q58 q225 :);
       have q227 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 105 16)) q223 (Tropic.Pack.spot (Nat.pow 105 20)) q226 :); have q228 := (Tropic.Step.prod_nz Mist.kit q21 q25 q27 (Tropic.Op.divRow Mist.kit q21 q24) q224 q151 :);
       have q229 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q21 q24) q228 :); have q230 := (Tropic.Lin.ofGood Mist.kit q33 true q20 false q29 (Tropic.Pack.spot (Nat.pow 105 25)) q68
       (Tropic.Step.of_zero Mist.kit q29 false q229) :); have q235 := (fun (q231 : Tropic.Good Mist.kit false false q30) => have q232 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q116 (Tropic.Step.of_zero Mist.kit q30 true q231) :);
       have q233 := (@Iff.mp (Tropic.Good Mist.kit true true q31) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ _ true e) q232 :); have q234 := (Tropic.Step.prod_sign _ _ _ q17 (Tropic.Op.divRow Mist.kit q4 q5) _ _ q233
       (Classical.byContradiction q112) :); (Mist.Rule.bridge_pn q12 q17 true q188 q234 q193 :) :); have q236 := (Tropic.Step.prod_nz Mist.kit q27 q30 q31 (@Eq.refl ℝ q31) q228 q235 :); have q237 := (Tropic.Step.of_zero Mist.kit q32 false
       (Mist.Rule.log_mul _ _ _ rfl q236) :); have q238 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 105 25)) q230 (Tropic.Pack.spot (Nat.pow 105 29)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q175 q237) :);
       have q239 := (Tropic.Lin.plus _ _ _ _ _ q217 _ (Tropic.Lin.plus _ _ _ _ _ q227 _ q238) :); have q242 := (fun (q240 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz Mist.kit q2 q10 q12 rfl q209 q213
       (Tropic.Step.sign_zero _ _ q193 q240) :); (Tropic.Lin.finish Mist.kit q33 true q20 false (Tropic.Pack.spot (Nat.pow 105 18)) (@Tropic.spot_intro _ _ 18 _ 105 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 0)) (Tropic.Pack.spot
                                                    (Nat.pow 105 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 2)))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 3))
                                                    (Tropic.Pack.spot (Nat.pow 105 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 4))))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 105 5)) (Tropic.Pack.spot (Nat.pow 105 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 4)))) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                    (Nat.pow 105 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 105 6)) 4))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 8))
                                                    (Tropic.Pack.spot (Nat.pow 105 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 9)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 105 10)) (Tropic.Pack.spot (Nat.pow 105 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 105 12)) (Tropic.Pack.spot (Nat.pow 105 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 105 14)) (Tropic.Pack.spot (Nat.pow 105 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 105 16)) (Tropic.Pack.spot (Nat.pow 105 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 105 18)) (Tropic.Pack.spot (Nat.pow 105 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 11)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 8)) (Tropic.Pack.spot (Nat.pow 105 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 19)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 20)) (Tropic.Pack.spot (Nat.pow 105 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 105 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 105 1)) 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 23)) (Tropic.Pack.spot (Nat.pow 105 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 105 21)) (Tropic.Pack.spot (Nat.pow 105 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 24))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 25)) (Tropic.Pack.spot (Nat.pow 105 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 24))))) (Tropic.Pack.swap
                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 105 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 105 3)) 4))))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 26)) (Tropic.Pack.spot (Nat.pow 105 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 28)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 29)) (Tropic.Pack.spot (Nat.pow 105 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 28)))))
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 30)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 14))))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 105 2)) 2))
                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 5))) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 105 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 105 16)) (Tropic.Pack.spot (Nat.pow 105 20))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 105 25)) (Tropic.Pack.spot (Nat.pow 105 29))))) q239 0
                                                    (@Tropic.checked _ q33 _ 105 rfl rfl) (Mist.Rule.bridge_sr q12 q17 false q188 q242) :)
     exact Classical.byContradiction q244)

namespace DupWeight

variable {wt : X → ℝ} (H : X.DupWeight w C wt)
include H

lemma pos (x : X) : 0 < wt x := by
  (set_option backward.isDefEq.respectTransparency false in
   let q3 := PV.size X.toPV w x
   have q4 := Tropic.Step.inv_good Mist.kit C (Tropic.Op.inv Mist.kit C) rfl true true
   have q6 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (wt x)
   have q11 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) C
   have q12 := @Iff.mp (1 ≤ C) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) C)) q11 (one_le H)
   have q17 := fun (q1 : ¬0 < wt x) => have q8 := (fun (q5 : ¬Tropic.Good Mist.kit true true (wt x)) => have q7 := (@Iff.mpr (0 < wt x) (¬Tropic.Good Mist.kit true true (wt x)) q6 q5 :); (q1 q7 :) :); have q14 := (fun
     (q2 : Tropic.Good Mist.kit true false q3) => have q9 := (Tropic.Step.prod_sign _ _ _ (Tropic.Op.mul Mist.kit (wt x) q3) rfl _ _ (Classical.byContradiction q8) q2 :); have q10 := (Mist.Rule.bridge_nn (Tropic.Op.inv Mist.kit C)
     (Tropic.Op.mul Mist.kit (wt x) q3) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) (@And.left _ _ (@bound X w C wt H x))) q9 :); have q13 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) C true q12 (Iff.mp q4 q10) :);
     (Tropic.Step.pos_one _ q13 :) :); have q15 := (Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) q3 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) (@PV.one_le_size _ w x)) q14 :); have q16 := (Tropic.Step.sign_cover Mist.kit
     (Tropic.Step.one Mist.kit) q15 :); (Tropic.Step.pos_one _ q16 :)
   exact Classical.byContradiction q17)

lemma corr_dup (x : X) :
    X.mulRatio w 2 x * (wt x * X.size w x) ^ 4 =
      wt ((2 : ℤ) • x) * X.size w ((2 : ℤ) • x) := by
  rw [mulRatio, show (2 : ℤ).natAbs ^ 2 = 4 from rfl]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (normer X 2 x)
   let q3 := @PV.size X.toPV w (@HSMul.hSMul ℤ X.pts X.pts _ 2 x)
   let q4 := PV.size X.toPV w x
   let q5 := wt (@HSMul.hSMul Int X.pts X.pts (@instHSMul Int X.pts (@ZSMul.toSMul X.pts (@SubNegMonoid.toZSMul X.pts (@AddGroup.toSubNegMonoid X.pts (@AddCommGroup.toAddGroup X.pts X.add))))) (@OfNat.ofNat Int (nat_lit 2) (@instOfNat
     (nat_lit 2))) x)
   let q6 := Real.log q2
   let q7 := Real.log q3
   let q8 : ℝ := Tropic.Op.add Mist.kit q6 q7
   let q9 : ℝ := Tropic.Op.mul Mist.kit q2 q3
   let q10 := Real.log q9
   let q11 : ℝ := Tropic.Op.sub Mist.kit q8 q10
   let q12 : ℝ := Tropic.Op.pow Mist.kit q4 4
   let q13 : ℝ := Tropic.Op.inv Mist.kit q12
   let q14 : ℝ := Tropic.Op.add Mist.kit q10 (Real.log q13)
   let q15 : ℝ := Tropic.Op.div Mist.kit q9 q12
   let q16 := Real.log q15
   let q17 : ℝ := Tropic.Op.sub Mist.kit q14 q16
   let q18 : ℝ := Tropic.Op.mul Mist.kit (wt x) q4
   let q19 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (wt x)) (Real.log q4)) (Real.log q18)
   let q20 : ℝ := Tropic.Op.pow Mist.kit q18 4
   let q21 : ℝ := Tropic.Op.add Mist.kit q16 (Real.log q20)
   let q22 : ℝ := Tropic.Op.mul Mist.kit q15 q20
   let q23 := Real.log q22
   let q24 : ℝ := Tropic.Op.sub Mist.kit q21 q23
   let q25 : ℝ := Tropic.Op.add Mist.kit (Real.log q5) q7
   let q26 : ℝ := Tropic.Op.mul Mist.kit q5 q3
   let q27 := Real.log q26
   let q28 : ℝ := Tropic.Op.sub Mist.kit q25 q27
   let q29 : ℝ := Tropic.Op.sub Mist.kit q23 q27
   let q30 : ℝ := Tropic.Op.pow Mist.kit (wt x) 4
   let q31 : ℝ := Tropic.Op.mul Mist.kit q2 q30
   let q32 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q30)) (Real.log q31)
   let q33 : (Tropic.Basis Mist.kit) := { base := 89, env := Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => q7) fun h => q8))
                                            (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q11) fun h => q10) (Tropic.fork Mist.kit 5 (fun h => Real.log q12) fun h => Real.log q4))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7
                                            (fun h => Real.log q13) (Tropic.fork Mist.kit 8 (fun h => Tropic.Step.zero Mist.kit) fun h => q14)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q17) fun h => q16)
                                            (Tropic.fork Mist.kit 12 (fun h => Real.log (wt x)) fun h => Tropic.Op.add Mist.kit (Real.log (wt x)) (Real.log q4))))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14
     (fun h => q19) (Tropic.fork Mist.kit 15 (fun h => Real.log q18) fun h => Real.log q20)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => q21) fun h => q24) (Tropic.fork Mist.kit 19 (fun h => q23) fun h => Real.log q5)))
     (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => q25) fun h => q28) (Tropic.fork Mist.kit 23 (fun h => q27) fun h => q29)) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q30)
     fun h => Tropic.Op.add Mist.kit q6 (Real.log q30)) (Tropic.fork Mist.kit 27 (fun h => q32) fun h => Real.log q31)))) }
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 0 q6 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 1 q7 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 2 q8 89 rfl rfl) (@Eq.refl ℝ q8)
   have q35 := Tropic.Lin.radd Mist.kit q33 q11 (Tropic.Pack.spot (Nat.pow 89 3)) (Tropic.spot_intro Mist.kit q33 3 q11 89 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 89 4)) (Tropic.spot_intro Mist.kit q33 4 q10 89 rfl rfl) q8 (Tropic.Pack.spot
     (Nat.pow 89 2)) (Tropic.spot_intro Mist.kit q33 2 q8 89 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
   have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q34) _ q35
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.rscale _ q33 _ _ (@Tropic.spot_intro _ q33 5 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 6 _ 89 rfl rfl) 1 4 (@Mist.Rule.log_pow q4 4))) _
     (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 7 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 5 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 8 _ 89 rfl rfl) (@Mist.Rule.log_inv q12))
   have q38 := Tropic.Lin.radd Mist.kit q33 q17 (Tropic.Pack.spot (Nat.pow 89 10)) (Tropic.spot_intro Mist.kit q33 10 q17 89 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 89 11)) (Tropic.spot_intro Mist.kit q33 11 q16 89 rfl rfl) q14
     (Tropic.Pack.spot (Nat.pow 89 9)) (Tropic.spot_intro Mist.kit q33 9 q14 89 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q16)
   have q39 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q33 q10 _ (Tropic.spot_intro Mist.kit q33 4 q10 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 7 _ 89 rfl rfl) q14 _ (Tropic.spot_intro Mist.kit q33 9 q14 89 rfl rfl) rfl)
   have q40 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 12 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 6 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 13 _ 89 rfl rfl) rfl)) 4
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q33 _ (@Tropic.Lin.radd _ q33 q19 _ (@Tropic.spot_intro _ q33 14 q19 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 15 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 13 _ 89 rfl rfl)
     (@Tropic.Op.subRow _ _ _)) 4) _ (@Tropic.Lin.rscale _ q33 _ _ (@Tropic.spot_intro _ q33 16 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 15 _ 89 rfl rfl) 1 4 (@Mist.Rule.log_pow q18 4))
   have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q39 _ q38) _ (Tropic.Lin.rzPlus _ _ _ q40 _ q41)
   have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q36 _ q37) _ q42
   have q44 := Tropic.Lin.radd Mist.kit q33 q24 (Tropic.Pack.spot (Nat.pow 89 18)) (Tropic.spot_intro Mist.kit q33 18 q24 89 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 89 19)) (Tropic.spot_intro Mist.kit q33 19 q23 89 rfl rfl) q21
     (Tropic.Pack.spot (Nat.pow 89 17)) (Tropic.spot_intro Mist.kit q33 17 q21 89 rfl rfl) (Tropic.Op.subRow Mist.kit q21 q23)
   have q45 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q33 q16 _ (Tropic.spot_intro Mist.kit q33 11 q16 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 16 _ 89 rfl rfl) q21 _ (Tropic.spot_intro Mist.kit q33 17 q21 89 rfl rfl) rfl)
   have q46 := Tropic.spot_intro Mist.kit q33 20 (Real.log q5) 89 rfl rfl
   have q47 := Tropic.Lin.radd _ _ _ _ q46 _ _ (Tropic.spot_intro Mist.kit q33 1 q7 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 21 q25 89 rfl rfl) rfl
   have q48 := Tropic.Lin.radd Mist.kit q33 q28 (Tropic.Pack.spot (Nat.pow 89 22)) (Tropic.spot_intro Mist.kit q33 22 q28 89 rfl rfl) q27 (Tropic.Pack.spot (Nat.pow 89 23)) (Tropic.spot_intro Mist.kit q33 23 q27 89 rfl rfl) q25
     (Tropic.Pack.spot (Nat.pow 89 21)) (Tropic.spot_intro Mist.kit q33 21 q25 89 rfl rfl) (Tropic.Op.subRow Mist.kit q25 q27)
   have q49 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 22)) (Tropic.Pack.spot (Nat.pow 89 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 21)))) q48
   have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q45 _ q44) _ (Tropic.Lin.rzPlus _ _ _ q47 _ q49)
   have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 24 q29 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 23 q27 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 19 q23 89 rfl rfl) (Tropic.Op.subRow Mist.kit q23 q27)
   have q52 := Tropic.Lin.rzPlus _ _ _ q51 _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.rscale _ q33 _ _ (@Tropic.spot_intro _ q33 25 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 12 _ 89 rfl rfl) 1 4 (@Mist.Rule.log_pow _ 4)))
   have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 q32 _ (@Tropic.spot_intro _ q33 27 q32 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 28 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 26 _ 89 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.req _ q33 _ _ (@Tropic.spot_intro _ q33 28 _ 89 rfl rfl) _ _ q46 (@Mist.Rule.eq_log q31 q5 (@dup X w C wt H x)))
   have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q33 q6 _ (Tropic.spot_intro Mist.kit q33 0 q6 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 25 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 26 _ 89 rfl rfl) rfl) _ q53
   have q55 := Tropic.Lin.rzPlus _ _ _ q50 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q54)
   have q56 := Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q55)
   have q57 := Tropic.spot_intro Mist.kit q33 8 (Tropic.Step.zero Mist.kit) 89 rfl rfl
   have q58 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q59 := Tropic.Lin.plus _ _ _ _ _ q56 (Tropic.Pack.spot (Nat.pow 89 8)) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q57 q58)
   let q62 : ℝ := Tropic.Op.sub Mist.kit q22 q26
   have q64 := Tropic.spot_intro Mist.kit q33 5 (Real.log q12) 89 rfl rfl
   have q65 := Tropic.spot_intro Mist.kit q33 6 (Real.log q4) 89 rfl rfl
   have q66 := Tropic.Lin.rscale _ _ _ _ q64 _ _ q65 _ _ (Mist.Rule.log_pow q4 4)
   have q67 := Tropic.Lin.rzPlus _ _ _ q66 _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 7 _ 89 rfl rfl) _ _ q64 _ _ q57 (@Mist.Rule.log_inv q12)))
   have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q33 _ q34 _ (@Tropic.Lin.rzNeg _ q33 _ q35)) _ q67
   have q69 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 q19 _ (@Tropic.spot_intro _ q33 14 q19 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 15 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 13 _ 89 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) 4
   have q70 := Tropic.Lin.rzPlus _ _ _ q69 _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.rscale _ q33 _ _ (@Tropic.spot_intro _ q33 16 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 15 _ 89 rfl rfl) 1 4 (@Mist.Rule.log_pow q18 4)))
   have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q33 _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 12 _ 89 rfl rfl) _ _ q65 _ _ (@Tropic.spot_intro _ q33 13 _ 89 rfl rfl) rfl) 4) _ q70
   have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q33 _ (@Tropic.Lin.radd _ q33 q10 _ (Tropic.spot_intro Mist.kit q33 4 q10 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 7 _ 89 rfl rfl) q14 _
     (Tropic.spot_intro Mist.kit q33 9 q14 89 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q33 _ q38)) _ q71
   have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q33 _ (@Tropic.Lin.radd _ q33 q16 _ (Tropic.spot_intro Mist.kit q33 11 q16 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 16 _ 89 rfl rfl) q21 _
     (Tropic.spot_intro Mist.kit q33 17 q21 89 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q33 _ q44)) _ (@Tropic.Lin.rzPlus _ q33 _ (@Tropic.Lin.rzNeg _ q33 _ q47) _ q48)
   have q74 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q33 _ _ (@Tropic.spot_intro _ q33 28 _ 89 rfl rfl) _ _ q46 (@Mist.Rule.eq_log q31 q5 (@dup X w C wt H x)))
   have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q33 q32 _ (@Tropic.spot_intro _ q33 27 q32 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 28 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 26 _ 89 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q74
   have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 q6 _ (Tropic.spot_intro Mist.kit q33 0 q6 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 25 _ 89 rfl rfl) _ _
     (@Tropic.spot_intro _ q33 26 _ 89 rfl rfl) rfl)) _ q75
   have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q33 _ (@Tropic.Lin.rzNeg _ q33 _ q51) _ (@Tropic.Lin.rscale _ q33 _ _ (@Tropic.spot_intro _ q33 25 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q33 12 _ 89 rfl rfl) 1 4
     (@Mist.Rule.log_pow _ 4))) _ q76
   have q78 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q68 _ q72) _ (Tropic.Lin.rzPlus _ _ _ q73 _ q77)
   have q79 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q80 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q78) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 8))) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q57 q79)
   have q82 := Tropic.Step.prod_sign Mist.kit q2 q30 q31 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.pow_even Mist.kit (wt x) q30 2 rfl)
   have q83 := @Iff.mp (Tropic.Good Mist.kit true false q31) (Tropic.Good Mist.kit true false q5) (Mist.Rule.eq_sign _ _ false (dup H x)) q82
   let q85 : ℝ := Tropic.Step.one Mist.kit
   have q86 := PV.one_le_size X.toPV w (@HSMul.hSMul ℤ X.pts X.pts _ 2 x)
   have q87 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q85 q3)) (Tropic.Op.leSub Mist.kit q85 q3) q86
   have q89 := fun (q84 : ¬Tropic.Good Mist.kit true false q3) => have q88 := (Mist.Rule.bridge_nn q85 q3 true q87 (Tropic.Step.sign_cover _ _ q84) :); (Tropic.Step.pos_one _ q88 :)
   have q90 := Tropic.Step.prod_sign _ _ _ q26 rfl _ _ q83 (Classical.byContradiction q89)
   have q92 := Tropic.Step.inv_good Mist.kit q12 q13 (@Eq.refl ℝ q13) true false
   have q93 := @Iff.mpr (Tropic.Good Mist.kit true false q13) (Tropic.Good Mist.kit true false q12) q92 (Tropic.Step.pow_even Mist.kit q4 q12 2 rfl)
   have q99 := fun (q97 : Tropic.Good Mist.kit false false q3) => have q98 := (Mist.Rule.bridge_nn q85 q3 true q87 (Tropic.Step.of_zero Mist.kit q3 true q97) :); (Tropic.Step.pos_one _ q98 :)
   have q104 := Tropic.Step.inv_good Mist.kit q12 q13 (@Eq.refl ℝ q13) false false
   have q106 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q85 q4)) (Tropic.Op.leSub Mist.kit q85 q4) (PV.one_le_size X.toPV w x)
   have q108 := fun (q103 : Tropic.Good Mist.kit false false q13) => have q105 := (@Iff.mp (Tropic.Good Mist.kit false false q12) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q12 3 rfl) (Iff.mp q104 q103) :);
     have q107 := (Mist.Rule.bridge_nn q85 q4 true q106 (Tropic.Step.of_zero Mist.kit q4 true q105) :); (Tropic.Step.pos_one _ q107 :)
   have q114 := Tropic.Step.prod_sign _ q2 _ q9 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q89)
   have q115 := Tropic.Step.prod_sign _ _ _ q15 (Tropic.Op.divRow Mist.kit q9 q12) false _ q114 q93
   have q116 := Tropic.Step.pow_zero_link Mist.kit q18 q20 3 (@Eq.refl ℝ q20)
   have q132 := Tropic.Step.pow_zero_link Mist.kit (wt x) q30 3 rfl
   have q153 := fun (q63 : ¬Tropic.Good Mist.kit true true q62) => have q96 := (fun (q81 : Tropic.Good Mist.kit false false q2) => have q91 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q81)
     (Classical.byContradiction q89) :); have q94 := (Tropic.Step.prod_sign _ _ _ q15 (Tropic.Op.divRow Mist.kit q9 q12) true _ q91 q93 :); have q95 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q22) true false q94
     (Tropic.Step.pow_even Mist.kit q18 q20 2 rfl) :); (Mist.Rule.bridge_pn q22 q26 false q63 q90 q95 :) :); have q100 := (Tropic.Step.prod_nz Mist.kit q2 q3 q9 rfl q96 q99 :); have q101 := (Tropic.Step.of_zero Mist.kit q11 false
     (Mist.Rule.log_mul _ _ _ rfl q100) :); have q102 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro Mist.kit q33 3 q11 89 rfl rfl) q101 :); have q109 := (Tropic.Step.prod_nz Mist.kit q9 q13 q15
     (Tropic.Op.divRow Mist.kit q9 q12) q100 q108 :); have q110 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q9 q12) q109 :); have q111 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro Mist.kit q33 10 q17 89 rfl rfl)
     (Tropic.Step.of_zero Mist.kit q17 false q110) :); have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 89 3)) q102 (Tropic.Pack.spot (Nat.pow 89 10)) q111 :); have q119 := (fun
     (q113 : Tropic.Good Mist.kit false false q18) => have q117 := (@Iff.mpr (Tropic.Good Mist.kit false false q20) (Tropic.Good Mist.kit false false q18) q116 q113 :); have q118 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q115
     (Tropic.Step.of_zero Mist.kit q20 true q117) :); (Mist.Rule.bridge_pn q22 q26 false q63 q90 q118 :) :); have q120 := (Tropic.Step.of_zero Mist.kit q19 false (Mist.Rule.log_mul _ _ _ rfl q119) :);
     have q121 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro Mist.kit q33 14 q19 89 rfl rfl) q120 :); have q122 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 89 14)) q121 4 :); have q125 := (fun
     (q123 : Tropic.Good Mist.kit false false q20) => have q124 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q115 (Tropic.Step.of_zero Mist.kit q20 true q123) :); (Mist.Rule.bridge_pn q22 q26 false q63 q90 q124 :) :);
     have q126 := (Tropic.Step.prod_nz Mist.kit q15 q20 q22 (@Eq.refl ℝ q22) q109 q125 :); have q127 := (Tropic.Step.of_zero Mist.kit q24 false (Mist.Rule.log_mul _ _ _ rfl q126) :); have q128 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _
     (Tropic.spot_intro Mist.kit q33 18 q24 89 rfl rfl) q127 :); have q129 := (Tropic.Lin.plus _ _ _ _ _ q122 (Tropic.Pack.spot (Nat.pow 89 18)) q128 :); have q137 := (fun (q131 : Tropic.Good Mist.kit false false q30) =>
     have q133 := (@Iff.mp (Tropic.Good Mist.kit false false q30) (Tropic.Good Mist.kit false false (wt x)) q132 q131 :); have q134 := (Tropic.Step.prod_left Mist.kit (wt x) q4 q18 (@Eq.refl ℝ q18) q133 :); have q135 := (@Iff.mpr
     (Tropic.Good Mist.kit false false q20) (Tropic.Good Mist.kit false false q18) q116 q134 :); have q136 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q115 (Tropic.Step.of_zero Mist.kit q20 true q135) :);
     (Mist.Rule.bridge_pn q22 q26 false q63 q90 q136 :) :); have q140 := (fun (q130 : Tropic.Good Mist.kit false false q5) => have q138 := (@Iff.mpr (Tropic.Good Mist.kit true true q31) (Tropic.Good Mist.kit true true q5)
     (Mist.Rule.eq_sign _ _ true (dup H x)) (Tropic.Step.of_zero Mist.kit q5 true q130) :); (Tropic.Step.prod_nz Mist.kit q2 q30 q31 (@Eq.refl ℝ q31) q96 q137 (Tropic.Step.sign_zero _ _ q82 q138) :) :);
     have q141 := (Tropic.Step.prod_nz Mist.kit q5 q3 q26 rfl q140 q99 :); have q142 := (Tropic.Step.of_zero Mist.kit q28 true (Mist.Rule.log_mul _ _ _ rfl q141) :); have q143 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _
     (Tropic.spot_intro Mist.kit q33 22 q28 89 rfl rfl) q142 :); have q144 := (Tropic.Step.prod_nz Mist.kit q2 q30 q31 (@Eq.refl ℝ q31) q96 q137 :); have q145 := (Tropic.Step.of_zero Mist.kit q32 true (Mist.Rule.log_mul _ _ _ rfl q144) :);
     have q146 := (Tropic.Lin.ofGood Mist.kit q33 true q29 true q32 (Tropic.Pack.spot (Nat.pow 89 27)) (Tropic.spot_intro Mist.kit q33 27 q32 89 rfl rfl) q145 :); have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 89 22))) q143 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 27))) q146 :); have q148 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q80 _ q112) _ (Tropic.Lin.plus _ _ _ _ _ q129 _ q147) :); have q151 := (fun
     (q149 : Tropic.Good Mist.kit true true q26) => Tropic.Step.prod_nz Mist.kit q5 q3 q26 rfl q140 q99 (Tropic.Step.sign_zero _ _ q90 q149) :);
     (Tropic.Lin.finish Mist.kit q33 true q29 true (Tropic.Pack.spot (Nat.pow 89 24)) (Tropic.spot_intro Mist.kit q33 24 q29 89 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 0)) (Tropic.Pack.spot (Nat.pow 89 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 3)) (Tropic.Pack.spot (Nat.pow 89 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 89 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 6)) 4))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 7)) (Tropic.Pack.spot (Nat.pow 89 5)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 4)) (Tropic.Pack.spot (Nat.pow 89 7))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 89 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 10)) (Tropic.Pack.spot (Nat.pow 89 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 9))))))
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 12)) (Tropic.Pack.spot (Nat.pow 89 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 13)))) 4) (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 14)) (Tropic.Pack.spot (Nat.pow 89 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 13))))) 4) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 15)) 4)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 11)) (Tropic.Pack.spot (Nat.pow 89 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 18))
        (Tropic.Pack.spot (Nat.pow 89 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 17)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 20)) (Tropic.Pack.spot
        (Nat.pow 89 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 22)) (Tropic.Pack.spot (Nat.pow 89 23))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 89 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 24)) (Tropic.Pack.spot (Nat.pow 89 23))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 89 19))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 12)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 0)) (Tropic.Pack.spot (Nat.pow 89 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 27))
        (Tropic.Pack.spot (Nat.pow 89 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 20))))))))))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 3)) (Tropic.Pack.spot (Nat.pow 89 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 89 14)) 4) (Tropic.Pack.spot (Nat.pow 89 18))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 27)))))) q148 0 (@Tropic.checked _ q33 _ 89 rfl rfl)
        (Mist.Rule.bridge_s q22 q26 false q63 q151) :)
   have q160 := Tropic.Step.prod_sign _ _ _ _ rfl false false q115 (Tropic.Step.pow_even Mist.kit q18 q20 2 rfl)
   have q177 := fun (q175 : Tropic.Good Mist.kit false false q4) => have q176 := (Mist.Rule.bridge_nn q85 q4 true q106 (Tropic.Step.of_zero Mist.kit q4 true q175) :); (Tropic.Step.pos_one _ q176 :)
   have q210 := fun (q1 : (¬q2 * q3 / q4 ^ 4 * (wt x * q4) ^ 4 = q5 * q3 :)) => have q156 := (fun (q61 : Tropic.Good Mist.kit true false q62) => have q154 := (Tropic.Step.sign_zero _ _ q61 (Classical.byContradiction q153) :);
     have q155 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q62) (Tropic.Op.eqSub Mist.kit q22 q26) q154 :); (q1 q155 :) :); have q161 := (fun (q60 : Tropic.Good Mist.kit false false q2) =>
     have q157 := (Tropic.Step.prod_sign Mist.kit q2 q30 q31 (@Eq.refl ℝ q31) true false (Tropic.Step.of_zero Mist.kit q2 true q60) (Tropic.Step.pow_even Mist.kit (wt x) q30 2 rfl) :); have q158 := (@Iff.mp
     (Tropic.Good Mist.kit true true q31) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign _ _ true (dup H x)) q157 :); have q159 := (Tropic.Step.prod_sign _ _ _ q26 (@Eq.refl ℝ q26) _ _ q158 (Classical.byContradiction q89) :);
     (Mist.Rule.bridge_pn q22 q26 true q156 q159 q160 :) :); have q162 := (Tropic.Step.prod_nz Mist.kit q2 q3 q9 rfl q161 q99 :); have q163 := (Tropic.Step.of_zero Mist.kit q11 true (Mist.Rule.log_mul _ _ _ rfl q162) :);
     have q164 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro Mist.kit q33 3 q11 89 rfl rfl) q163 :); have q165 := (Tropic.Step.prod_nz Mist.kit q9 q13 q15 (Tropic.Op.divRow Mist.kit q9 q12) q162 q108 :);
     have q166 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q9 q12) q165 :); have q167 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro Mist.kit q33 10 q17 89 rfl rfl) (Tropic.Step.of_zero Mist.kit q17 true q166) :);
     have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 3))) q164 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 10))) q167 :); have q174 := (fun (q169 : Tropic.Good Mist.kit false false (wt x)) =>
     have q170 := (@Iff.mpr (Tropic.Good Mist.kit false false q30) (Tropic.Good Mist.kit false false (wt x)) q132 q169 :); have q171 := (Tropic.Step.prod_sign _ q2 _ q31 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     (Tropic.Step.of_zero Mist.kit q30 true q170) :); have q172 := (@Iff.mp (Tropic.Good Mist.kit true true q31) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign _ _ true (dup H x)) q171 :);
     have q173 := (Tropic.Step.prod_sign _ _ _ q26 rfl _ _ q172 (Classical.byContradiction q89) :); (Mist.Rule.bridge_pn q22 q26 true q156 q173 q160 :) :); have q178 := (Tropic.Step.prod_nz Mist.kit (wt x) q4 q18 rfl q174 q177 :);
     have q179 := (Tropic.Step.of_zero Mist.kit q19 true (Mist.Rule.log_mul _ _ _ rfl q178) :); have q180 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro Mist.kit q33 14 q19 89 rfl rfl) q179 :);
     have q181 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 14))) q180 4 :); have q185 := (fun (q182 : Tropic.Good Mist.kit false false q20) => have q183 := (@Iff.mp (Tropic.Good Mist.kit false false q20)
     (Tropic.Good Mist.kit false false q18) q116 q182 :); (Tropic.Step.prod_nz Mist.kit (wt x) q4 q18 (@Eq.refl ℝ q18) q174 q177 q183 :) :); have q186 := (Tropic.Step.prod_nz Mist.kit q15 q20 q22 (@Eq.refl ℝ q22) q165 q185 :);
     have q187 := (Tropic.Step.of_zero Mist.kit q24 true (Mist.Rule.log_mul _ _ _ rfl q186) :); have q188 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro Mist.kit q33 18 q24 89 rfl rfl) q187 :);
     have q189 := (Tropic.Lin.plus _ _ _ _ _ q181 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 18))) q188 :); have q192 := (fun (q190 : Tropic.Good Mist.kit false false q5) => have q191 := (Tropic.Step.prod_sign _ _ _ q26 rfl _ _
     (Tropic.Step.of_zero Mist.kit q5 true q190) (Classical.byContradiction q89) :); (Mist.Rule.bridge_pn q22 q26 true q156 q191 q160 :) :); have q193 := (Tropic.Step.prod_nz Mist.kit q5 q3 q26 rfl q192 q99 :);
     have q194 := (Tropic.Step.of_zero Mist.kit q28 false (Mist.Rule.log_mul _ _ _ rfl q193) :); have q195 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro Mist.kit q33 22 q28 89 rfl rfl) q194 :); have q200 := (fun
     (q196 : Tropic.Good Mist.kit false false q30) => have q197 := (Tropic.Step.prod_sign _ q2 _ q31 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q30 true q196) :); have q198 := (@Iff.mp
     (Tropic.Good Mist.kit true true q31) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign _ _ true (dup H x)) q197 :); have q199 := (Tropic.Step.prod_sign _ _ _ q26 rfl _ _ q198 (Classical.byContradiction q89) :);
     (Mist.Rule.bridge_pn q22 q26 true q156 q199 q160 :) :); have q201 := (Tropic.Step.prod_nz Mist.kit q2 q30 q31 (@Eq.refl ℝ q31) q161 q200 :); have q202 := (Tropic.Step.of_zero Mist.kit q32 false (Mist.Rule.log_mul _ _ _ rfl q201) :);
     have q203 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro Mist.kit q33 27 q32 89 rfl rfl) q202 :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 89 22)) q195 (Tropic.Pack.spot (Nat.pow 89 27)) q203 :);
     have q205 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q59 _ q168) _ (Tropic.Lin.plus _ _ _ _ _ q189 _ q204) :); have q208 := (fun (q206 : Tropic.Good Mist.kit true true q22) => Tropic.Step.prod_nz Mist.kit q15 q20 q22
     (@Eq.refl ℝ q22) q165 q185 (Tropic.Step.sign_zero _ _ q160 q206) :); (Tropic.Lin.finish Mist.kit q33 true q29 false (Tropic.Pack.spot (Nat.pow 89 24)) (@Tropic.spot_intro _ _ 24 _ 89 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 89 0)) (Tropic.Pack.spot (Nat.pow 89 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 89 3)) (Tropic.Pack.spot (Nat.pow 89 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 6)) 4)))) (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 7)) (Tropic.Pack.spot (Nat.pow 89 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 8)))))) (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 4)) (Tropic.Pack.spot (Nat.pow 89 7))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 89 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 10)) (Tropic.Pack.spot (Nat.pow 89 11))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 89 9))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 12))
                                                                             (Tropic.Pack.spot (Nat.pow 89 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 13))))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 14)) (Tropic.Pack.spot (Nat.pow 89 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 13)))) 4)
                                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 15)) 4)))))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 11)) (Tropic.Pack.spot
                                                                             (Nat.pow 89 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 18)) (Tropic.Pack.spot
                                                                             (Nat.pow 89 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 20))
                                                                             (Tropic.Pack.spot (Nat.pow 89 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                             (Nat.pow 89 22)) (Tropic.Pack.spot (Nat.pow 89 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 21))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 24)) (Tropic.Pack.spot (Nat.pow 89 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 19))))
                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                             (Nat.pow 89 12)) 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 0)) (Tropic.Pack.spot (Nat.pow 89 25)))
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 27))
                                                                             (Tropic.Pack.spot (Nat.pow 89 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 26))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 28)) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 89 20))))))))) (Tropic.Pack.spot (Nat.pow 89 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 3)))
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 89 14))) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 22)) (Tropic.Pack.spot
                                                                             (Nat.pow 89 27))))) q205 0 (@Tropic.checked _ q33 _ 89 rfl rfl) (Mist.Rule.bridge_sr q22 q26 false q156 q208) :)
   exact Classical.byContradiction q210)

set_option maxHeartbeats 4000000 in
lemma const (h : X.MetricInput w C) [Mist.Ultra w.v] {x y : X}
    (hc : X.chord w x y < (C ^ 2)⁻¹) :
    wt x * X.size w x = wt y * X.size w y := by
  let A := {p : X × X // X.gap w p.1 p.2 < C⁻¹}
  let s (p : A) : A :=
    ⟨((2 : ℤ) • p.val.1, (2 : ℤ) • p.val.2),
      (X.gap_zsmul w 2 _ _).trans_lt p.property⟩
  have hxy : X.gap w x y < C⁻¹ := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := gap X w x y
     let q3 := Tropic.Op.inv Mist.kit C
     let q4 := Real.log q2
     let q5 := PV.chord X.toPV w x y
     let q6 := Real.log q5
     let q7 := Tropic.Op.add Mist.kit (Real.log C) q6
     let q8 := Tropic.Op.mul Mist.kit C q5
     let q9 := Real.log q8
     let q10 := Tropic.Op.sub Mist.kit q7 q9
     let q11 := Tropic.Op.pow Mist.kit C 2
     let q12 := Tropic.Op.inv Mist.kit q11
     let q13 := Real.log q12
     let q14 := Tropic.Op.sub Mist.kit q13 q6
     let q15 : (Tropic.Basis Mist.kit) := { base := 29, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log C) fun h => Tropic.Step.zero Mist.kit))
                                              (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) q4) (Tropic.fork Mist.kit 4 (fun h => q4) fun h => q6))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q7)
       (Tropic.fork Mist.kit 7 (fun h => q10) fun h => q9)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit q4 q9) fun h => Real.log q11) (Tropic.fork Mist.kit 11 (fun h => q13) fun h => q14))) }
     have q16 := Tropic.spot_intro Mist.kit q15 1 (Real.log C) 29 rfl rfl
     have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro Mist.kit q15 5 q6 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q15 6 q7 29 rfl rfl) (@Eq.refl ℝ q7)
     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q15 7 q10 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q15 8 q9 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q15 6 q7 29 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q9)
     have q19 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q18)
     have q20 := Tropic.spot_intro Mist.kit q15 0 (Real.log q3) 29 rfl rfl
     have q21 := Tropic.spot_intro Mist.kit q15 2 (Tropic.Step.zero Mist.kit) 29 rfl rfl
     have q22 := Tropic.Lin.radd _ _ _ _ q20 _ _ q16 _ _ q21 (Mist.Rule.log_inv C)
     have q23 := Tropic.spot_intro Mist.kit q15 3 (Tropic.Op.sub Mist.kit (Real.log q3) q4) 29 rfl rfl
     have q24 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro Mist.kit q15 4 q4 29 rfl rfl) _ _ q20 (Tropic.Op.subRow Mist.kit (Real.log q3) q4)
     have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24) _ q19
     have q26 := Tropic.spot_intro Mist.kit q15 10 (Real.log q11) 29 rfl rfl
     have q27 := Tropic.Lin.radd Mist.kit q15 q13 (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.spot_intro Mist.kit q15 11 q13 29 rfl rfl) (Real.log q11) (Tropic.Pack.spot (Nat.pow 29 10)) q26 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot
       (Nat.pow 29 2)) q21 (Mist.Rule.log_inv q11)
     have q28 := Tropic.Lin.rzNeg Mist.kit q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) q27
     have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q15 12 q14 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q15 5 q6 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q15 11 q13 29 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q6)
     have q30 := Tropic.Lin.rzNeg Mist.kit q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) q29
     have q31 := Tropic.Lin.rscale _ _ _ _ q26 _ _ q16 _ _ (Mist.Rule.log_pow C 2)
     have q32 := Tropic.spot_intro Mist.kit q15 9 (Tropic.Op.sub Mist.kit q4 q9) 29 rfl rfl
     have q33 := Tropic.Lin.radd _ _ _ _ q32 _ _ (Tropic.spot_intro Mist.kit q15 8 q9 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q15 4 q4 29 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q9)
     have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q33 _ q31) _ (Tropic.Lin.rzPlus _ _ _ q28 _ q30)
     have q35 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q34)
     have q42 := fun (q40 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q5)) => Iff.mp (Tropic.Op.ltNot Mist.kit q5 q12) hc (@Iff.mpr _ _ (@Tropic.Op.leSub _ q12 q5) q40)
     have q43 := Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q12) true true
     have q44 := Tropic.Step.inv_good Mist.kit C q3 rfl false false
     have q45 := Tropic.Step.inv_good Mist.kit C q3 rfl true false
     have q47 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q48 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) false (@World.loss_ultra _ qi1 2)
     let q50 := World.loss w 2
     have q51 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q50)) (Tropic.Op.leSub Mist.kit q5 q50) (PV.chord_le X.toPV w x y)
     have q53 := fun (q49 : ¬Tropic.Good Mist.kit true false q50) => Mist.Rule.bridge_np q5 q50 true q51 q49 (PV.chord_nonneg X.toPV w x y)
     have q54 := @Iff.mp (Tropic.Good Mist.kit true false q50) (Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) q48 (Classical.byContradiction q53)
     have q55 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) C
     have q56 := @Iff.mp (1 ≤ C) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) C)) q55 (MetricInput.one_le h)
     have q58 := fun (q46 : ¬Tropic.Good Mist.kit true false C) => Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) C true q56 q46 q54
     have q62 := fun (q39 : Tropic.Good Mist.kit true true q3) => have q59 := (Tropic.Step.sign_zero _ _ (Iff.mpr q45 (Classical.byContradiction q58)) q39 :); have q60 := (@Iff.mpr (Tropic.Good Mist.kit false false q11)
       (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q11 1 rfl) (Iff.mp q44 q59) :); (Mist.Rule.bridge_pn q12 q5 false q42 (PV.chord_nonneg X.toPV w x y) (Iff.mpr q43 (Tropic.Step.of_zero _ _ true q60)) :)
     have q67 := fun (q65 : Tropic.Good Mist.kit false false C) => Mist.Rule.bridge_pn q12 q5 false q42 (PV.chord_nonneg X.toPV w x y) (@Iff.mpr _ _ q43 (@Tropic.Step.of_zero _ q11 _ (@Iff.mpr _ _
       (Tropic.Step.pow_zero_link Mist.kit C q11 1 rfl) q65)))
     have q92 := fun (q1 : ¬q2 < C⁻¹) => have q37 := (fun (q36 : ¬Tropic.Op.le Mist.kit q3 q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q2 q3) q36) :); have q38 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q2))
       (Tropic.Op.leSub Mist.kit q3 q2) (Classical.byContradiction q37) :); have q63 := (Tropic.Lin.ofGood _ _ true q14 true _ _ q23 (Mist.Rule.bridge_lr q3 q2 false q38 q62) :); have q64 := (Tropic.Lin.plus _ _ _ _ _ q35 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 3))) q63 :); have q74 := (fun (q68 : Tropic.Good Mist.kit false false q5) => have q69 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ (Classical.byContradiction q58)
       (Tropic.Step.of_zero Mist.kit q5 true q68) :); have q70 := (Mist.Rule.bridge_nn q2 q8 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q8) (@MetricInput.gap_le X w C h x y)) q69 :); have q71 := (Tropic.Step.sign_zero _ _ (Iff.mpr q45
       (Classical.byContradiction q58)) (Mist.Rule.bridge_nn q3 q2 true q38 q70) :); have q72 := (@Iff.mpr (Tropic.Good Mist.kit false false q11) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q11 1 rfl)
       (Iff.mp q44 q71) :); (Mist.Rule.bridge_pn q12 q5 false q42 (PV.chord_nonneg X.toPV w x y) (Iff.mpr q43 (Tropic.Step.of_zero _ _ true q72)) :) :); have q75 := (Mist.Rule.log_mul _ _ _ rfl
       (Tropic.Step.prod_nz Mist.kit C q5 q8 rfl q67 q74) :); have q76 := (Tropic.Lin.ofGood Mist.kit q15 true q14 false q10 (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.spot_intro Mist.kit q15 7 q10 29 rfl rfl)
       (Tropic.Step.of_zero Mist.kit q10 false q75) :); have q81 := (fun (q77 : Tropic.Good Mist.kit true true q2) => have q78 := (Tropic.Step.sign_zero _ _ (Iff.mpr q45 (Classical.byContradiction q58))
       (Mist.Rule.bridge_nn q3 q2 true q38 q77) :); have q79 := (@Iff.mpr (Tropic.Good Mist.kit false false q11) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q11 1 rfl) (Iff.mp q44 q78) :);
       (Mist.Rule.bridge_pn q12 q5 false q42 (PV.chord_nonneg X.toPV w x y) (Iff.mpr q43 (Tropic.Step.of_zero _ _ true q79)) :) :); have q82 := (Mist.Rule.bridge_lr q2 q8 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q8)
       (@MetricInput.gap_le X w C h x y)) q81 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 7)) q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Lin.ofGood _ _ true q14 true _ _ q32 q82) :);
       have q90 := (fun (q84 : Tropic.Good Mist.kit true true q5) => have q85 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ (Classical.byContradiction q58) q84 :); have q86 := (Mist.Rule.bridge_nn q2 q8 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q2 q8) (@MetricInput.gap_le X w C h x y)) q85 :); have q87 := (Tropic.Step.sign_zero _ _ (Iff.mpr q45 (Classical.byContradiction q58)) (Mist.Rule.bridge_nn q3 q2 true q38 q86) :); have q88 := (@Iff.mpr
       (Tropic.Good Mist.kit false false q11) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q11 1 rfl) (Iff.mp q44 q87) :); (Mist.Rule.bridge_pn q12 q5 false q42 (PV.chord_nonneg X.toPV w x y) (Iff.mpr q43
       (Tropic.Step.of_zero _ _ true q88)) :) :); (Tropic.Lin.finish Mist.kit q15 true q14 true (Tropic.Pack.spot (Nat.pow 29 12)) (@Tropic.spot_intro _ _ 12 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))))))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))))))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))
                                                     (Tropic.Lin.plus _ _ _ _ _ q64 _ q83) 0 (@Tropic.checked _ q15 _ 29 rfl rfl) (Mist.Rule.bridge_s q12 q5 false q42 q90) :)
     exact Classical.byContradiction q92)
  apply (div_eq_one_iff_eq (mul_pos (H.pos y) (X.size_pos ..)).ne').mp
  refine fourth_rigid s
    (fun p => wt p.val.1 * X.size w p.val.1 / (wt p.val.2 * X.size w p.val.2))
    (C ^ 2) (by (set_option backward.isDefEq.respectTransparency false in
                 have q2 := Tropic.Step.pow_zero_link Mist.kit C (Tropic.Op.pow Mist.kit C 2) 1 rfl
                 have q3 := Tropic.Step.pow_even Mist.kit C (Tropic.Op.pow Mist.kit C 2) 1 rfl
                 have q5 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (Tropic.Op.pow Mist.kit C 2)
                 have q10 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) C
                 have q11 := @Iff.mp (1 ≤ C) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) C)) q10 (MetricInput.one_le h)
                 have q13 := fun (q1 : (¬0 < C ^ 2 :)) => have q7 := (fun (q4 : ¬Tropic.Good Mist.kit true true (Tropic.Op.pow Mist.kit C 2)) => have q6 := (@Iff.mpr (0 < C ^ 2 :) (¬Tropic.Good Mist.kit true true
                   (Tropic.Op.pow Mist.kit C 2)) q5 q4 :); (q1 q6 :) :); have q8 := (Tropic.Step.sign_zero _ _ q3 (Classical.byContradiction q7) :); have q9 := (@Iff.mp (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit C 2))
                   (Tropic.Good Mist.kit false false C) q2 q8 :); have q12 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) C true q11 (Tropic.Step.of_zero Mist.kit C true q9) :); (Tropic.Step.pos_one _ q12 :)
                 exact Classical.byContradiction q13)) ?_ ?_ ⟨(x,y), hxy⟩
  · rintro ⟨⟨x', y'⟩, -⟩
    simp only
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := wt x' * PV.size X.toPV w x' / (wt y' * PV.size X.toPV w y')
     let q3 : ℝ := Tropic.Op.pow Mist.kit C 2
     let q4 : ℝ := Tropic.Op.inv Mist.kit q3
     let q5 : ℝ := Tropic.Op.mul Mist.kit (wt y') (PV.size X.toPV w y')
     let q6 : ℝ := Tropic.Op.inv Mist.kit q5
     let q7 : ℝ := Tropic.Op.mul Mist.kit (wt x') (PV.size X.toPV w x')
     let q8 : ℝ := Tropic.Op.div Mist.kit q7 q5
     let q9 := Real.log q8
     let q10 : ℝ := Tropic.Op.sub Mist.kit (Real.log q4) q9
     let q11 : ℝ := Tropic.Op.inv Mist.kit C
     let q12 : ℝ := Tropic.Op.sub Mist.kit q9 (Real.log q3)
     let q13 : (Tropic.Basis Mist.kit) := { base := 33, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) fun h => Real.log C) (Tropic.fork Mist.kit 2 (fun h =>
                                              Real.log q4) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h => Real.log q5) (Tropic.fork Mist.kit 6 (fun h => Real.log q7)
                                              fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6)))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q7) (Real.log q6)) q9) fun h => q9) (Tropic.fork Mist.kit 10 (fun h => q10) fun h => Real.log q11)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) fun h =>
       Tropic.Op.sub Mist.kit (Real.log q5) (Real.log C)) (Tropic.fork Mist.kit 14 (fun h => q12) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log C)) fun h => Tropic.Op.sub Mist.kit (Real.log q11)
       (Real.log q5))))) }
     have q14 := Tropic.spot_intro Mist.kit q13 0 (Real.log q3) 33 rfl rfl
     have q15 := Tropic.spot_intro Mist.kit q13 1 (Real.log C) 33 rfl rfl
     have q16 := Tropic.Lin.rscale _ _ _ _ q14 _ _ q15 _ _ (Mist.Rule.log_pow C 2)
     have q17 := Tropic.spot_intro Mist.kit q13 2 (Real.log q4) 33 rfl rfl
     have q18 := Tropic.spot_intro Mist.kit q13 3 (Tropic.Step.zero Mist.kit) 33 rfl rfl
     have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ q14 _ _ q18 (Mist.Rule.log_inv q3)
     have q20 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzNeg _ _ _ q19)
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 4 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q13 5 _ 33 rfl rfl) _ _ q18 (@Mist.Rule.log_inv q5)) _ (@Tropic.Lin.rzNeg _ q13 _
       (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 6 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q13 4 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q13 7 _ 33 rfl rfl) rfl))
     have q22 := Tropic.spot_intro Mist.kit q13 8 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6)) q9) 33 rfl rfl
     have q23 := Tropic.spot_intro Mist.kit q13 7 (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6)) 33 rfl rfl
     have q24 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6)) q9
     have q25 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro Mist.kit q13 9 q9 33 rfl rfl) _ _ q23 q24
     have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 10 q10 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 9 q9 33 rfl rfl) _ _ q17 (Tropic.Op.subRow Mist.kit (Real.log q4) q9)
     have q27 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzNeg _ _ _ q26)
     have q28 := Tropic.spot_intro Mist.kit q13 11 (Real.log q11) 33 rfl rfl
     have q29 := Tropic.Lin.radd _ _ _ _ q28 _ _ q15 _ _ q18 (Mist.Rule.log_inv C)
     have q30 := Tropic.spot_intro Mist.kit q13 6 (Real.log q7) 33 rfl rfl
     have q31 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q7)
     have q32 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q13 12 _ 33 rfl rfl) _ _ q30 _ _ q28 q31
     have q33 := Tropic.spot_intro Mist.kit q13 5 (Real.log q5) 33 rfl rfl
     have q34 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log C)
     have q35 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q13 13 _ 33 rfl rfl) _ _ q15 _ _ q33 q34
     have q36 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q35)
     have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21) _ (Tropic.Lin.rzPlus _ _ _ q27 _ q36)
     have q38 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q39 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q37) (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q18 q38)
     have q41 := Tropic.Step.inv_good Mist.kit C q11 rfl true true
     have q42 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q7)) (Tropic.Op.leSub Mist.kit q11 q7) (@And.left _ _ (@bound X w C wt H x'))
     let q44 : ℝ := Tropic.Step.one Mist.kit
     have q45 := @Iff.mp (1 ≤ C) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q44 C)) (Tropic.Op.leSub Mist.kit q44 C) (one_le H)
     have q47 := fun (q40 : Tropic.Good Mist.kit false false q7) => have q43 := (Mist.Rule.bridge_nn q11 q7 true q42 (Tropic.Step.of_zero Mist.kit q7 true q40) :); have q46 := (Mist.Rule.bridge_nn q44 C true q45 (Iff.mp q41 q43) :);
       (Tropic.Step.pos_one _ q46 :)
     have q49 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q5)) (Tropic.Op.leSub Mist.kit q11 q5) (@And.left _ _ (@bound X w C wt H y'))
     have q50 := Tropic.Step.inv_good Mist.kit q5 q6 (@Eq.refl ℝ q6) true true
     have q54 := fun (q48 : Tropic.Good Mist.kit false false q6) => have q51 := (Iff.mp q50 (Tropic.Step.of_zero Mist.kit q6 true q48) :); have q52 := (Iff.mp q41 (Mist.Rule.bridge_nn q11 q5 true q49 q51) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q44 C true q45 q52) :)
     have q55 := Tropic.Step.prod_nz Mist.kit q7 q6 q8 (Tropic.Op.divRow Mist.kit q7 q5) q47 q54
     have q56 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q7 q5) q55
     have q57 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6)) q9) true q56
     have q60 := fun (q58 : Tropic.Good Mist.kit true true q11) => have q59 := (Mist.Rule.bridge_nn q44 C true q45 (Iff.mp q41 q58) :); (Tropic.Step.pos_one _ q59 :)
     have q61 := Tropic.Lin.ofGood _ _ true q10 true _ _ (@Tropic.spot_intro _ q13 12 _ 33 rfl rfl) (Mist.Rule.bridge_lr q11 q7 false q42 q60)
     have q65 := fun (q62 : Tropic.Good Mist.kit true true q5) => have q63 := (Iff.mp q41 (Mist.Rule.bridge_nn q11 q5 true q49 q62) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q44 C true q45 q63) :)
     have q66 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 C)) (Tropic.Op.leSub Mist.kit q5 C) (@And.right _ _ (@bound X w C wt H y'))
     have q67 := Tropic.Lin.ofGood _ _ true q10 true _ _ (@Tropic.spot_intro _ q13 13 _ 33 rfl rfl) (Mist.Rule.bridge_lr q5 C false q66 q65)
     have q68 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))) q67
     have q69 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q22 q57) _ q68
     let q72 : ℝ := Tropic.Op.sub Mist.kit q8 q3
     have q74 := Tropic.Step.inv_good Mist.kit C q11 rfl false false
     have q75 := Tropic.Step.inv_good Mist.kit q3 q4 (@Eq.refl ℝ q4) false false
     have q76 := Tropic.Step.inv_good Mist.kit q3 q4 (@Eq.refl ℝ q4) true false
     have q77 := Iff.mpr q76 (Tropic.Step.pow_even Mist.kit C q3 1 rfl)
     have q78 := Tropic.Step.inv_good Mist.kit q3 q4 (@Eq.refl ℝ q4) true true
     have q83 := fun (q73 : Tropic.Good Mist.kit true true q3) => have q79 := (Iff.mp q75 (Tropic.Step.sign_zero _ _ q77 (Iff.mpr q78 q73)) :); have q80 := (@Iff.mp (Tropic.Good Mist.kit false false q3) (Tropic.Good Mist.kit false false C)
       (Tropic.Step.pow_zero_link Mist.kit C q3 1 rfl) q79 :); have q81 := (Tropic.Step.of_zero Mist.kit q11 true (Iff.mpr q74 q80) :); have q82 := (Mist.Rule.bridge_nn q44 C true q45 (Iff.mp q41 q81) :); (Tropic.Step.pos_one _ q82 :)
     have q85 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 4 _ 33 rfl rfl) _ _ q33 _ _ q18 (@Mist.Rule.log_inv q5)))
     have q86 := Tropic.Lin.rzPlus _ _ _ q85 _ (@Tropic.Lin.rzPlus _ q13 _ (@Tropic.Lin.radd _ q13 _ _ q30 _ _ (@Tropic.spot_intro _ q13 4 _ 33 rfl rfl) _ _ q23 rfl) _ (@Tropic.Lin.rzNeg _ q13 _ q25))
     have q87 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 14 q12 33 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro Mist.kit q13 9 q9 33 rfl rfl) (Tropic.Op.subRow Mist.kit q9 (Real.log q3))
     have q88 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q87) _ q29
     have q89 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log C)
     have q90 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q13 15 _ 33 rfl rfl) _ _ q15 _ _ q30 q89
     have q91 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q5)
     have q92 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q13 16 _ 33 rfl rfl) _ _ q33 _ _ q28 q91
     have q93 := Tropic.Lin.rzPlus _ _ _ q88 _ (Tropic.Lin.rzPlus _ _ _ q90 _ q92)
     have q94 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q86 _ q93)
     have q95 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q6)) q9) false q56
     have q96 := Tropic.Lin.plus _ _ _ _ _ q94 (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q22 q95)
     have q100 := fun (q97 : Tropic.Good Mist.kit true true q7) => have q98 := (Iff.mp q41 (Mist.Rule.bridge_nn q11 q7 true q42 q97) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q44 C true q45 q98) :)
     have q101 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 C)) (Tropic.Op.leSub Mist.kit q7 C) (@And.right _ _ (@bound X w C wt H x'))
     have q102 := Tropic.Lin.ofGood _ _ true q12 true _ _ (@Tropic.spot_intro _ q13 15 _ 33 rfl rfl) (Mist.Rule.bridge_lr q7 C false q101 q100)
     have q103 := Tropic.Lin.ofGood _ _ true q12 true _ _ (@Tropic.spot_intro _ q13 16 _ 33 rfl rfl) (Mist.Rule.bridge_lr q11 q5 false q49 q60)
     have q104 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))) q102 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) q103
     have q106 := fun (q84 : ¬Tropic.Good Mist.kit true true q12) => Tropic.Lin.finish Mist.kit q13 true q12 true (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.spot_intro Mist.kit q13 14 q12 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 2))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 9)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 0)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16))
       (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))))) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 16))))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q104) 0 (@Tropic.checked _ q13 _ 33 rfl rfl) q84
     have q108 := fun (q71 : ¬Tropic.Good Mist.kit true true q72) => Mist.Rule.bridge_s _ _ false q71 q83 (Classical.byContradiction q106)
     have q109 := @Iff.mpr _ (Tropic.Good Mist.kit true true q72) (Tropic.Op.leSub Mist.kit q8 q3) (Classical.byContradiction q108)
     have q116 := fun (q113 : ¬Tropic.Good Mist.kit true false q7) => have q114 := (Mist.Rule.bridge_nn q11 q7 true q42 (Tropic.Step.sign_cover _ _ q113) :); have q115 := (Mist.Rule.bridge_nn q44 C true q45 (Iff.mp q41 q114) :);
       (Tropic.Step.pos_one _ q115 :)
     have q117 := Tropic.Step.inv_good Mist.kit q5 q6 (@Eq.refl ℝ q6) true false
     have q119 := Tropic.Step.inv_good Mist.kit C q11 rfl true false
     have q122 := fun (q120 : ¬Tropic.Good Mist.kit true false C) => Mist.Rule.bridge_np q7 C true q101 q120 (Classical.byContradiction q116)
     have q124 := fun (q118 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np q11 q5 true q49 q118 (Iff.mpr q119 (Classical.byContradiction q122))
     have q125 := Tropic.Step.prod_sign _ _ _ q8 (Tropic.Op.divRow Mist.kit q7 q5) _ _ (Classical.byContradiction q116) (Iff.mpr q117 (Classical.byContradiction q124))
     have q127 := fun (q112 : Tropic.Good Mist.kit true true q8) => Tropic.Step.prod_nz Mist.kit q7 q6 q8 (Tropic.Op.divRow Mist.kit q7 q5) q47 q54 (Tropic.Step.sign_zero _ _ q125 q112)
     have q129 := fun (q1 : (¬((C ^ 2)⁻¹ ≤ q2 ∧ q2 ≤ C ^ 2) :)) => have q111 := (fun (q70 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q8)) => have q110 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
       (Tropic.Op.sub Mist.kit q4 q8)) (Tropic.Op.leSub Mist.kit q4 q8) q70 :); (q1 (And.intro q110 q109) :) :);
       (Tropic.Lin.finish Mist.kit q13 true q10 true (Tropic.Pack.spot (Nat.pow 33 10)) (@Tropic.spot_intro _ _ 10 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2))
          (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 33 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12))
          (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 33 5)))))))) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q69) 0 (@Tropic.checked _ q13 _ 33 rfl rfl) (Mist.Rule.bridge_s q4 q8 false q111 q127) :)
     exact Classical.byContradiction q129)
  · rintro ⟨⟨x', y'⟩, hp⟩
    have he := h.const x' y' ((X.chord_le_gap w x' y').trans_lt hp)
    simp only [s]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := wt (@HSMul.hSMul Int X.pts X.pts (@instHSMul Int X.pts (@ZSMul.toSMul X.pts (@SubNegMonoid.toZSMul X.pts (@AddGroup.toSubNegMonoid X.pts (@AddCommGroup.toAddGroup X.pts X.add))))) (@OfNat.ofNat Int (nat_lit 2) (@instOfNat
       (nat_lit 2))) x')
     let q3 := @PV.size X.toPV w (@HSMul.hSMul ℤ X.pts X.pts _ 2 x')
     let q4 := wt (@HSMul.hSMul Int X.pts X.pts (@instHSMul Int X.pts (@ZSMul.toSMul X.pts (@SubNegMonoid.toZSMul X.pts (@AddGroup.toSubNegMonoid X.pts (@AddCommGroup.toAddGroup X.pts X.add))))) (@OfNat.ofNat Int (nat_lit 2) (@instOfNat
       (nat_lit 2))) y')
     let q5 := @PV.size X.toPV w (@HSMul.hSMul ℤ X.pts X.pts _ 2 y')
     let q6 : ℝ := Tropic.Op.mul Mist.kit q4 q5
     let q7 : ℝ := Tropic.Op.inv Mist.kit q6
     let q8 : ℝ := Tropic.Op.mul Mist.kit q2 q3
     let q9 : ℝ := Tropic.Op.div Mist.kit q8 q6
     let q10 := Real.log q9
     let q11 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q7)) q10
     let q12 : ℝ := Tropic.Op.mul Mist.kit (wt y') (PV.size X.toPV w y')
     let q13 : ℝ := Tropic.Op.inv Mist.kit q12
     let q14 : ℝ := Tropic.Op.mul Mist.kit (wt x') (PV.size X.toPV w x')
     let q15 : ℝ := Tropic.Op.div Mist.kit q14 q12
     let q16 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q14) (Real.log q13)) (Real.log q15)
     let q17 : ℝ := Tropic.Op.pow Mist.kit q15 4
     let q18 : ℝ := Tropic.Op.sub Mist.kit q10 (Real.log q17)
     let q19 : ℝ := Tropic.Op.pow Mist.kit q14 4
     let q20 := mulRatio X w 2 x'
     let q21 : ℝ := Tropic.Op.mul Mist.kit q20 q19
     let q22 : ℝ := Tropic.Op.pow Mist.kit q12 4
     let q23 := mulRatio X w 2 y'
     let q24 : ℝ := Tropic.Op.mul Mist.kit q23 q22
     let q25 : (Tropic.Basis Mist.kit) := { base := 93, env := Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q7) (Tropic.fork Mist.kit 1 (fun h => Real.log q6) fun h =>
                                              Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 3 (fun h => Real.log q8) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q7)) fun h => q11)))
                                              (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q10) (Tropic.fork Mist.kit 7 (fun h => Real.log q13) fun h => Real.log q12)) (Tropic.fork Mist.kit 9 (fun h => Real.log q14)
                                              (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q14) (Real.log q13)) fun h => q16)))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 12 (fun h =>
       Real.log q15) (Tropic.fork Mist.kit 13 (fun h => Real.log q17) fun h => q18)) (Tropic.fork Mist.kit 15 (fun h => Real.log q19) (Tropic.fork Mist.kit 16 (fun h => Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q20)
       (Real.log q19)))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q19)) (Real.log q21)) (Tropic.fork Mist.kit 19 (fun h => Real.log q21) fun h =>
       Real.log q22)) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => Real.log q23) fun h => Tropic.Op.add Mist.kit (Real.log q23) (Real.log q22)) (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q23) (Real.log q22)) (Real.log q24)) fun h => Real.log q24)))) }
     have q26 := Tropic.spot_intro Mist.kit q25 0 (Real.log q7) 93 rfl rfl
     have q27 := Tropic.spot_intro Mist.kit q25 1 (Real.log q6) 93 rfl rfl
     have q28 := Tropic.spot_intro Mist.kit q25 2 (Tropic.Step.zero Mist.kit) 93 rfl rfl
     have q29 := Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q28 (Mist.Rule.log_inv q6)
     have q30 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 3 _ 93 rfl rfl) _ _ q26 _ _ (@Tropic.spot_intro _ q25 4 _ 93 rfl rfl) rfl)
     have q31 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 7 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 8 _ 93 rfl rfl) _ _ q28 (@Mist.Rule.log_inv q12))) 4
     have q32 := Tropic.spot_intro Mist.kit q25 4 (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q7)) 93 rfl rfl
     have q33 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q7)) q10
     have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 5 q11 93 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 6 q10 93 rfl rfl) _ _ q32 q33
     have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30) _ (Tropic.Lin.rzPlus _ _ _ q34 _ q31)
     have q36 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 q16 _ (@Tropic.spot_intro _ q25 11 q16 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 12 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 10 _ 93 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) 4
     have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 9 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 7 _ 93 rfl rfl) _ _
       (@Tropic.spot_intro _ q25 10 _ 93 rfl rfl) rfl) 4) _ q36
     have q38 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ q25 _ _ (@Tropic.spot_intro _ q25 13 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 12 _ 93 rfl rfl) 1 4 (@Mist.Rule.log_pow q15 4))
     have q39 := Tropic.spot_intro Mist.kit q25 13 (Real.log q17) 93 rfl rfl
     have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 14 q18 93 rfl rfl) _ _ q39 _ _ (Tropic.spot_intro Mist.kit q25 6 q10 93 rfl rfl) (Tropic.Op.subRow Mist.kit q10 (Real.log q17))
     have q41 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q40)
     have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ q25 _ _ (@Tropic.spot_intro _ q25 15 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 9 _ 93 rfl rfl) 1 4 (@Mist.Rule.log_pow q14 4)) _ (@Tropic.Lin.rzNeg _ q25 _
       (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 16 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 15 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 17 _ 93 rfl rfl) rfl))
     have q43 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 19 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 3 _ 93 rfl rfl) (@Mist.Rule.eq_log q21 q8 (@corr_dup X w C wt H x')))
     have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 18 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 19 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 17 _ 93 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q43
     have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.rscale _ q25 _ _ (@Tropic.spot_intro _ q25 20 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 8 _ 93 rfl rfl) 1 4 (@Mist.Rule.log_pow q12 4))) _
       (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 21 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 20 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 22 _ 93 rfl rfl) rfl)
     have q46 := Tropic.spot_intro Mist.kit q25 16 (Real.log q20) 93 rfl rfl
     have q47 := Tropic.spot_intro Mist.kit q25 21 (Real.log q23) 93 rfl rfl
     have q48 := Tropic.Lin.req _ _ _ _ q46 _ _ q47 (Mist.Rule.eq_log _ _ he)
     have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 24 _ 93 rfl rfl) _ _ q27 (@Mist.Rule.eq_log q24 q6 (@corr_dup X w C wt H y'))) _ q48
     have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 23 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 24 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 22 _ 93 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q49
     have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q42 _ q44) _ (Tropic.Lin.rzPlus _ _ _ q45 _ q50)
     have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q35 _ q41) _ q51
     have q53 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q54 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 2))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q28 q53) 3
     have q57 := Tropic.Step.inv_good Mist.kit C (Tropic.Op.inv Mist.kit C) rfl true true
     have q58 := Tropic.Op.leSub Mist.kit (Tropic.Op.inv Mist.kit C) q23
     have q59 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Op.inv Mist.kit C) q23)) q58 (And.left (MetricInput.dupBounds h y'))
     let q62 : ℝ := Tropic.Step.one Mist.kit
     have q63 := @Iff.mp (1 ≤ C) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q62 C)) (Tropic.Op.leSub Mist.kit q62 C) (MetricInput.one_le h)
     have q65 := fun (q56 : Tropic.Good Mist.kit false false q20) => have q60 := (@Iff.mp (Tropic.Good Mist.kit true true q20) (Tropic.Good Mist.kit true true q23) (Mist.Rule.eq_sign _ _ true he)
       (Tropic.Step.of_zero Mist.kit q20 true q56) :); have q61 := (Mist.Rule.bridge_nn (Tropic.Op.inv Mist.kit C) q23 true q59 q60 :); have q64 := (Mist.Rule.bridge_nn q62 C true q63 (Iff.mp q57 q61) :); (Tropic.Step.pos_one _ q64 :)
     let q68 : ℝ := Tropic.Op.sub Mist.kit q9 q17
     have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ q34) _ (@Tropic.Lin.rzTimes _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 7 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 8 _ 93 rfl rfl) _ _ q28
       (@Mist.Rule.log_inv q12)) 4)
     have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q25 _ (@Tropic.Lin.rzNeg _ q25 _ q29) _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 3 _ 93 rfl rfl) _ _ q26 _ _ q32 rfl)) _ q70
     have q72 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 9 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 7 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 10 _ 93 rfl rfl) rfl)) 4
     have q73 := Tropic.Lin.rzPlus _ _ _ q72 _ (@Tropic.Lin.rzTimes _ q25 _ (@Tropic.Lin.radd _ q25 q16 _ (@Tropic.spot_intro _ q25 11 q16 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 12 _ 93 rfl rfl) _ _
       (@Tropic.spot_intro _ q25 10 _ 93 rfl rfl) (@Tropic.Op.subRow _ _ _)) 4)
     have q74 := Tropic.Lin.rzPlus _ _ _ q73 _ (@Tropic.Lin.rzPlus _ q25 _ (@Tropic.Lin.rscale _ q25 _ _ q39 _ _ (@Tropic.spot_intro _ q25 12 _ 93 rfl rfl) 1 4 (@Mist.Rule.log_pow q15 4)) _ (@Tropic.Lin.rzNeg _ q25 _ q40))
     have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.rscale _ q25 _ _ (@Tropic.spot_intro _ q25 15 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 9 _ 93 rfl rfl) 1 4 (@Mist.Rule.log_pow q14 4))) _
       (@Tropic.Lin.radd _ q25 _ _ q46 _ _ (@Tropic.spot_intro _ q25 15 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 17 _ 93 rfl rfl) rfl)
     have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 18 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 19 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 17 _ 93 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 19 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 3 _ 93 rfl rfl) (@Mist.Rule.eq_log q21 q8 (@corr_dup X w C wt H x')))
     have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ q25 _ _ (@Tropic.spot_intro _ q25 20 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 8 _ 93 rfl rfl) 1 4 (@Mist.Rule.log_pow q12 4)) _ (@Tropic.Lin.rzNeg _ q25 _
       (@Tropic.Lin.radd _ q25 _ _ q47 _ _ (@Tropic.spot_intro _ q25 20 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 22 _ 93 rfl rfl) rfl))
     have q78 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 24 _ 93 rfl rfl) _ _ q27 (@Mist.Rule.eq_log q24 q6 (@corr_dup X w C wt H y')))
     have q79 := Tropic.Lin.rzPlus _ _ _ q78 _ (@Tropic.Lin.rzNeg _ q25 _ q48)
     have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 23 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 24 _ 93 rfl rfl) _ _ (@Tropic.spot_intro _ q25 22 _ 93 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q79
     have q81 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q75 _ q76) _ (Tropic.Lin.rzPlus _ _ _ q77 _ q80)
     have q82 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q71 _ q74) _ q81
     have q83 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q84 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 2)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q28 q83) 3
     have q87 := PV.one_le_size X.toPV w (@HSMul.hSMul ℤ X.pts X.pts _ 2 x')
     have q88 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q62 q3)) (Tropic.Op.leSub Mist.kit q62 q3) q87
     have q90 := fun (q86 : ¬Tropic.Good Mist.kit true false q3) => have q89 := (Mist.Rule.bridge_nn q62 q3 true q88 (Tropic.Step.sign_cover _ _ q86) :); (Tropic.Step.pos_one _ q89 :)
     have q92 := Tropic.Step.inv_good Mist.kit q6 q7 (@Eq.refl ℝ q7) true false
     have q97 := fun (q93 : ¬Tropic.Good Mist.kit true false q20) => have q94 := (@Iff.mp (Tropic.Good Mist.kit true true q20) (Tropic.Good Mist.kit true true q23) (Mist.Rule.eq_sign _ _ true he) (Tropic.Step.sign_cover _ _ q93) :);
       have q95 := (Mist.Rule.bridge_nn (Tropic.Op.inv Mist.kit C) q23 true q59 q94 :); have q96 := (Mist.Rule.bridge_nn q62 C true q63 (Iff.mp q57 q95) :); (Tropic.Step.pos_one _ q96 :)
     have q98 := @Iff.mp (Tropic.Good Mist.kit true false q20) (Tropic.Good Mist.kit true false q23) (Mist.Rule.eq_sign _ _ false he) (Classical.byContradiction q97)
     have q99 := Tropic.Step.prod_sign Mist.kit q23 q22 q24 (@Eq.refl ℝ q24) false false q98 (Tropic.Step.pow_even Mist.kit q12 q22 2 rfl)
     have q100 := @Iff.mp (Tropic.Good Mist.kit true false q24) (Tropic.Good Mist.kit true false q6) (Mist.Rule.eq_sign _ _ false (corr_dup H y')) q99
     have q106 := fun (q104 : Tropic.Good Mist.kit false false q3) => have q105 := (Mist.Rule.bridge_nn q62 q3 true q88 (Tropic.Step.of_zero Mist.kit q3 true q104) :); (Tropic.Step.pos_one _ q105 :)
     have q110 := Tropic.Step.inv_good Mist.kit q6 q7 (@Eq.refl ℝ q7) true true
     have q112 := PV.one_le_size X.toPV w (@HSMul.hSMul ℤ X.pts X.pts _ 2 y')
     have q113 := @Iff.mp (1 ≤ q5) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q62 q5)) (Tropic.Op.leSub Mist.kit q62 q5) q112
     have q115 := fun (q111 : ¬Tropic.Good Mist.kit true false q5) => have q114 := (Mist.Rule.bridge_nn q62 q5 true q113 (Tropic.Step.sign_cover _ _ q111) :); (Tropic.Step.pos_one _ q114 :)
     have q117 := Tropic.Step.prod_sign Mist.kit q20 q19 q21 (@Eq.refl ℝ q21) false false (Classical.byContradiction q97) (Tropic.Step.pow_even Mist.kit q14 q19 2 rfl)
     have q118 := @Iff.mp (Tropic.Good Mist.kit true false q21) (Tropic.Good Mist.kit true false q8) (Mist.Rule.eq_sign _ _ false (corr_dup H x')) q117
     have q124 := fun (q122 : Tropic.Good Mist.kit false false q5) => have q123 := (Mist.Rule.bridge_nn q62 q5 true q113 (Tropic.Step.of_zero Mist.kit q5 true q122) :); (Tropic.Step.pos_one _ q123 :)
     have q125 := Tropic.Step.inv_good Mist.kit q6 q7 (@Eq.refl ℝ q7) false false
     have q134 := Tropic.Step.pow_zero_link Mist.kit q14 q19 3 (@Eq.refl ℝ q19)
     have q142 := Tropic.Step.pow_zero_link Mist.kit q12 q22 3 (@Eq.refl ℝ q22)
     have q143 := Tropic.Step.inv_good Mist.kit q12 q13 (@Eq.refl ℝ q13) false false
     have q166 := fun (q163 : Tropic.Good Mist.kit false false q23) => have q164 := (Mist.Rule.bridge_nn (Tropic.Op.inv Mist.kit C) q23 true q59 (Tropic.Step.of_zero Mist.kit q23 true q163) :);
       have q165 := (Mist.Rule.bridge_nn q62 C true q63 (Iff.mp q57 q164) :); (Tropic.Step.pos_one _ q165 :)
     have q179 := Tropic.Step.pow_zero_link Mist.kit q15 q17 3 (@Eq.refl ℝ q17)
     have q185 := fun (q69 : ¬Tropic.Good Mist.kit true true q68) => have q103 := (fun (q85 : Tropic.Good Mist.kit false false q2) => have q91 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q85)
       (Classical.byContradiction q90) :); have q101 := (Tropic.Step.prod_sign _ _ _ q9 (Tropic.Op.divRow Mist.kit q8 q6) true _ q91 (Iff.mpr q92 q100) :); (Mist.Rule.bridge_pn q9 q17 false q69
       (Tropic.Step.pow_even Mist.kit q15 q17 2 rfl) q101 :) :); have q107 := (Tropic.Step.prod_nz Mist.kit q2 q3 q8 rfl q103 q106 :); have q121 := (fun (q109 : Tropic.Good Mist.kit false false q4) =>
       have q116 := (Tropic.Step.prod_sign _ _ _ q6 rfl _ _ (Tropic.Step.of_zero Mist.kit q4 true q109) (Classical.byContradiction q115) :); have q119 := (Tropic.Step.prod_sign _ _ _ q9 (Tropic.Op.divRow Mist.kit q8 q6) _ _ q118
       (Iff.mpr q110 q116) :); (Mist.Rule.bridge_pn q9 q17 false q69 (Tropic.Step.pow_even Mist.kit q15 q17 2 rfl) q119 :) :); have q127 := (fun (q108 : Tropic.Good Mist.kit false false q7) => Tropic.Step.prod_nz Mist.kit q4 q5 q6
       (@Eq.refl ℝ q6) q121 q124 (Iff.mp q125 q108) :); have q128 := (Tropic.Step.prod_nz Mist.kit q8 q7 q9 (Tropic.Op.divRow Mist.kit q8 q6) q107 q127 :); have q129 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q8 q6) q128 :);
       have q130 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro Mist.kit q25 5 q11 93 rfl rfl) (Tropic.Step.of_zero Mist.kit q11 false q129) :); have q131 := (Tropic.Lin.plus _ _ _ _ _ q84 (Tropic.Pack.spot
       (Nat.pow 93 5)) q130 :); have q132 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q82) _ q131 :); have q140 := (fun (q133 : Tropic.Good Mist.kit false false q14) => have q135 := (@Iff.mpr
       (Tropic.Good Mist.kit false false q19) (Tropic.Good Mist.kit false false q14) q134 q133 :); have q136 := (Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (Classical.byContradiction q97) (Tropic.Step.of_zero Mist.kit q19 true q135) :);
       have q137 := (@Iff.mp (Tropic.Good Mist.kit true true q21) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true (corr_dup H x')) q136 :); have q138 := (Tropic.Step.prod_sign _ _ _ q9
       (Tropic.Op.divRow Mist.kit q8 q6) _ _ q137 (Iff.mpr q92 q100) :); (Mist.Rule.bridge_pn q9 q17 false q69 (Tropic.Step.pow_even Mist.kit q15 q17 2 rfl) q138 :) :); have q149 := (fun (q141 : Tropic.Good Mist.kit false false q13) =>
       have q144 := (@Iff.mpr (Tropic.Good Mist.kit false false q22) (Tropic.Good Mist.kit false false q12) q142 (Iff.mp q143 q141) :); have q145 := (Tropic.Step.prod_sign _ _ _ q24 rfl _ _ q98
       (Tropic.Step.of_zero Mist.kit q22 true q144) :); have q146 := (@Iff.mp (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ _ true (corr_dup H y')) q145 :);
       have q147 := (Tropic.Step.prod_sign _ _ _ q9 (Tropic.Op.divRow Mist.kit q8 q6) _ _ q118 (Iff.mpr q110 q146) :); (Mist.Rule.bridge_pn q9 q17 false q69 (Tropic.Step.pow_even Mist.kit q15 q17 2 rfl) q147 :) :);
       have q150 := (Tropic.Step.prod_nz Mist.kit q14 q13 q15 (Tropic.Op.divRow Mist.kit q14 q12) q140 q149 :); have q151 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q14 q12) q150 :);
       have q152 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro Mist.kit q25 11 q16 93 rfl rfl) (Tropic.Step.of_zero Mist.kit q16 true q151) :); have q153 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 93 11))) q152 4 :); have q159 := (fun (q154 : Tropic.Good Mist.kit false false q19) => have q155 := (Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (Classical.byContradiction q97) (Tropic.Step.of_zero Mist.kit q19 true q154) :);
       have q156 := (@Iff.mp (Tropic.Good Mist.kit true true q21) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true (corr_dup H x')) q155 :); have q157 := (Tropic.Step.prod_sign _ _ _ q9
       (Tropic.Op.divRow Mist.kit q8 q6) _ _ q156 (Iff.mpr q92 q100) :); (Mist.Rule.bridge_pn q9 q17 false q69 (Tropic.Step.pow_even Mist.kit q15 q17 2 rfl) q157 :) :); have q160 := (Tropic.Step.prod_nz Mist.kit q20 q19 q21 rfl q65 q159 :);
       have q161 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q19)) (Real.log q21)) false (Mist.Rule.log_mul _ _ _ rfl q160) :); have q162 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
       (@Tropic.spot_intro _ q25 18 _ 93 rfl rfl) q161 :); have q172 := (fun (q167 : Tropic.Good Mist.kit false false q22) => have q168 := (Tropic.Step.prod_sign _ _ _ q24 rfl _ _ q98 (Tropic.Step.of_zero Mist.kit q22 true q167) :);
       have q169 := (@Iff.mp (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ _ true (corr_dup H y')) q168 :); have q170 := (Tropic.Step.prod_sign _ _ _ q9
       (Tropic.Op.divRow Mist.kit q8 q6) _ _ q118 (Iff.mpr q110 q169) :); (Mist.Rule.bridge_pn q9 q17 false q69 (Tropic.Step.pow_even Mist.kit q15 q17 2 rfl) q170 :) :);
       have q173 := (Tropic.Step.prod_nz Mist.kit q23 q22 q24 rfl q166 q172 :); have q174 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q23) (Real.log q22)) (Real.log q24)) true
       (Mist.Rule.log_mul _ _ _ rfl q173) :); have q175 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro _ q25 23 _ 93 rfl rfl) q174 :); have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 18)) q162
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 23))) q175 :); have q177 := (Tropic.Lin.plus _ _ _ _ _ q132 _ (Tropic.Lin.plus _ _ _ _ _ q153 _ q176) :); have q183 := (fun (q178 : Tropic.Good Mist.kit true true q17) =>
       have q180 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit q15 q17 2 rfl) q178 :); have q181 := (@Iff.mp (Tropic.Good Mist.kit false false q17) (Tropic.Good Mist.kit false false q15) q179 q180 :);
       (Tropic.Step.prod_nz Mist.kit q14 q13 q15 (Tropic.Op.divRow Mist.kit q14 q12) q140 q149 q181 :) :);
       (Tropic.Lin.finish Mist.kit q25 true q18 true (Tropic.Pack.spot (Nat.pow 93 14)) (Tropic.spot_intro Mist.kit q25 14 q18 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 2))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 3)) (Tropic.Pack.spot (Nat.pow 93 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 93 5)) (Tropic.Pack.spot (Nat.pow 93 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 4))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.spot
          (Nat.pow 93 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 2)))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 9))
          (Tropic.Pack.spot (Nat.pow 93 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 10))))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 11)) (Tropic.Pack.spot (Nat.pow 93 12)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 10)))) 4)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 12)) 4)))
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 14)) (Tropic.Pack.spot (Nat.pow 93 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 9)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 93 16)) (Tropic.Pack.spot (Nat.pow 93 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 93 18)) (Tropic.Pack.spot (Nat.pow 93 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 17))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 3))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 8)) 4))) (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 21)) (Tropic.Pack.spot (Nat.pow 93 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 22)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 93 23)) (Tropic.Pack.spot (Nat.pow 93 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 24)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 93 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21)))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 93 2)) 3) (Tropic.Pack.spot (Nat.pow 93 5)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 11))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 18)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 93 23)))))) q177 0 (@Tropic.checked _ q25 _ 93 rfl rfl) (Mist.Rule.bridge_s q9 q17 false q69 q183) :)
     have q192 := Tropic.Step.prod_sign _ _ _ q9 (Tropic.Op.divRow Mist.kit q8 q6) _ _ q118 (Iff.mpr q92 q100)
     have q225 := Tropic.spot_intro Mist.kit q25 18 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q19)) (Real.log q21)) 93 rfl rfl
     have q228 := Tropic.spot_intro Mist.kit q25 23 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q23) (Real.log q22)) (Real.log q24)) 93 rfl rfl
     have q237 := fun (q1 : (¬q2 * q3 / (q4 * q5) = (wt x' * PV.size X.toPV w x' / (wt y' * PV.size X.toPV w y')) ^ 4 :)) => have q188 := (fun (q67 : Tropic.Good Mist.kit true false q68) => have q186 := (Tropic.Step.sign_zero _ _ q67
       (Classical.byContradiction q185) :); have q187 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q68) (Tropic.Op.eqSub Mist.kit q9 q17) q186 :); (q1 q187 :) :); have q194 := (fun (q66 : Tropic.Good Mist.kit false false q19) =>
       have q189 := (@Iff.mp (Tropic.Good Mist.kit false false q19) (Tropic.Good Mist.kit false false q14) q134 q66 :); have q190 := (Tropic.Step.prod_left Mist.kit q14 q13 q15 (Tropic.Op.divRow Mist.kit q14 q12) q189 :);
       have q191 := (@Iff.mpr (Tropic.Good Mist.kit false false q17) (Tropic.Good Mist.kit false false q15) q179 q190 :); (Mist.Rule.bridge_pn q9 q17 true q188 (Tropic.Step.of_zero Mist.kit q17 true q191) q192 :) :); have q198 := (fun
       (q55 : Tropic.Good Mist.kit false false q2) => have q195 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q55) (Classical.byContradiction q90) :); have q196 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q21) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true (corr_dup H x')) q195 :); (Tropic.Step.prod_nz Mist.kit q20 q19 q21 rfl q65 q194 (Tropic.Step.sign_zero _ _ q117 q196) :) :);
       have q199 := (Tropic.Step.prod_nz Mist.kit q2 q3 q8 rfl q198 q106 :); have q206 := (fun (q202 : Tropic.Good Mist.kit false false q22) => have q203 := (Tropic.Step.prod_right Mist.kit q14 q13 q15 (Tropic.Op.divRow Mist.kit q14 q12)
       (Iff.mpr q143 (@Iff.mp _ _ q142 q202)) :); have q204 := (@Iff.mpr (Tropic.Good Mist.kit false false q17) (Tropic.Good Mist.kit false false q15) q179 q203 :); (Mist.Rule.bridge_pn q9 q17 true q188
       (Tropic.Step.of_zero Mist.kit q17 true q204) q192 :) :); have q210 := (fun (q201 : Tropic.Good Mist.kit false false q4) => have q207 := (Tropic.Step.prod_sign _ _ _ q6 rfl _ _ (Tropic.Step.of_zero Mist.kit q4 true q201)
       (Classical.byContradiction q115) :); have q208 := (@Iff.mpr (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ _ true (corr_dup H y')) q207 :);
       (Tropic.Step.prod_nz Mist.kit q23 q22 q24 rfl q166 q206 (Tropic.Step.sign_zero _ _ q99 q208) :) :); have q212 := (fun (q200 : Tropic.Good Mist.kit false false q7) => Tropic.Step.prod_nz Mist.kit q4 q5 q6 (@Eq.refl ℝ q6) q210 q124
       (Iff.mp q125 q200) :); have q213 := (Tropic.Step.prod_nz Mist.kit q8 q7 q9 (Tropic.Op.divRow Mist.kit q8 q6) q199 q212 :); have q214 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q8 q6) q213 :);
       have q215 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro Mist.kit q25 5 q11 93 rfl rfl) (Tropic.Step.of_zero Mist.kit q11 true q214) :); have q216 := (Tropic.Lin.plus _ _ _ _ _ q54 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 93 5))) q215 :); have q217 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q52) _ q216 :); have q221 := (fun (q218 : Tropic.Good Mist.kit false false q15) => have q219 := (@Iff.mpr
       (Tropic.Good Mist.kit false false q17) (Tropic.Good Mist.kit false false q15) q179 q218 :); (Mist.Rule.bridge_pn q9 q17 true q188 (Tropic.Step.of_zero Mist.kit q17 true q219) q192 :) :); have q222 := (Mist.Rule.log_mul _ _ _
       (Tropic.Op.divRow Mist.kit q14 q12) q221 :); have q223 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro Mist.kit q25 11 q16 93 rfl rfl) (Tropic.Step.of_zero Mist.kit q16 false q222) :); have q224 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.spot (Nat.pow 93 11)) q223 4 :); have q226 := (Tropic.Step.prod_nz Mist.kit q20 q19 q21 rfl q65 q194 :); have q227 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20)
       (Real.log q19)) (Real.log q21)) true (Mist.Rule.log_mul _ _ _ rfl q226) :); have q229 := (Tropic.Step.prod_nz Mist.kit q23 q22 q24 rfl q166 q206 :); have q230 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q23) (Real.log q22)) (Real.log q24)) false (Mist.Rule.log_mul _ _ _ rfl q229) :); have q231 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 18)))
       (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q225 q227) (Tropic.Pack.spot (Nat.pow 93 23)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q228 q230) :); have q232 := (Tropic.Lin.plus _ _ _ _ _ q217 _ (Tropic.Lin.plus _ _ _ _ _ q224 _ q231) :);
       have q235 := (fun (q233 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit q8 q7 q9 (Tropic.Op.divRow Mist.kit q8 q6) q199 q212 (Tropic.Step.sign_zero _ _ q192 q233) :);
       (Tropic.Lin.finish Mist.kit q25 true q18 false (Tropic.Pack.spot (Nat.pow 93 14)) (@Tropic.spot_intro _ _ 14 _ 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 93 3)) (Tropic.Pack.spot (Nat.pow 93 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 5)) (Tropic.Pack.spot (Nat.pow 93 6)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 4)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.spot (Nat.pow 93 8))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 93 2))))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 9)) (Tropic.Pack.spot (Nat.pow 93 7))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 93 10)))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 11)) (Tropic.Pack.spot (Nat.pow 93 12))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 93 10))))) 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 12)) 4)))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 14)) (Tropic.Pack.spot (Nat.pow 93 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 9)) 4))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 16))
          (Tropic.Pack.spot (Nat.pow 93 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 18)) (Tropic.Pack.spot (Nat.pow 93 19)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 8)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 93 21)) (Tropic.Pack.spot (Nat.pow 93 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 23))
          (Tropic.Pack.spot (Nat.pow 93 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1))))
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 2))) 3) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 93 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 11)) 4) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 18))) (Tropic.Pack.spot (Nat.pow 93 23))))) q232 0
          (@Tropic.checked _ q25 _ 93 rfl rfl) (Mist.Rule.bridge_sr q9 q17 false q188 q235) :)
     exact Classical.byContradiction q237)

variable [X.Standard]

lemma zero : wt 0 = 1 := by
  have e := H.dup 0
  rw [X.normer_zero, smul_zero] at e
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := wt 0
   let q3 := Tropic.Step.one Mist.kit
   let q4 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
   let q5 := Tropic.Op.pow Mist.kit q2 4
   let q6 := DFunLike.coe (World.v w) 1
   let q7 := Tropic.Op.mul Mist.kit q6 q5
   let q8 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q5)) (Real.log q7)
   let q9 : (Tropic.Basis Mist.kit) := { base := 33, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h => Real.log q5))
                                           (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q5)) (Tropic.fork Mist.kit 6 (fun h => q8) fun h => Real.log q7)) }
   have q10 := Tropic.spot_intro Mist.kit q9 3 (Real.log q5) 33 rfl rfl
   have q11 := Tropic.spot_intro Mist.kit q9 2 (Real.log q2) 33 rfl rfl
   have q12 := Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ (Mist.Rule.log_pow q2 4)
   have q13 := Tropic.spot_intro Mist.kit q9 4 (Real.log q6) 33 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ q10 _ _ (@Tropic.spot_intro _ q9 5 _ 33 rfl rfl) rfl
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q14
   have q16 := Tropic.spot_intro Mist.kit q9 1 (Real.log q3) 33 rfl rfl
   have q17 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 0 q4 33 rfl rfl) _ _ q16 _ _ q11 q17
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q18 3) _ q15
   have q20 := Mist.Rule.eq_log _ q3 (@Mist.Abs.one ℂ Complex.instField (World.v w))
   have q21 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q13 _ _ q16 q20)
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q9 _ _ (@Tropic.spot_intro _ q9 7 _ 33 rfl rfl) _ _ q11 (@Mist.Rule.eq_log q7 q2 e)) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q9 _ (@Tropic.Lin.radd _ q9 q8 _ (@Tropic.spot_intro _ q9 6 q8 33 rfl rfl) _ _ (@Tropic.spot_intro _ q9 7 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q9 5 _ 33 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q22
   have q24 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q23)
   have q25 := Tropic.Step.of_zero Mist.kit (Real.log q3) true Real.log_one
   have q26 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q16 q25) 4
   have q28 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
   have q33 := fun (q29 : ¬Tropic.Good Mist.kit true false q5) => have q30 := (Tropic.Step.prod_sign Mist.kit q6 q5 q7 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q29) :); have q31 := (@Iff.mp
     (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q2) (Mist.Rule.eq_sign _ _ true e) q30 :); (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q28 (pos H 0) q31 :)
   have q37 := fun (q27 : Tropic.Good Mist.kit false false q6) => have q34 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ _ (Tropic.Step.of_zero Mist.kit q6 true q27) (Classical.byContradiction q33) :); have q35 := (@Iff.mp
     (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q2) (Mist.Rule.eq_sign _ _ true e) q34 :); (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q28 (pos H 0) q35 :)
   have q42 := fun (q38 : Tropic.Good Mist.kit false false q5) => have q39 := (Tropic.Step.prod_sign _ q6 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero _ _ true q38) :); have q40 := (@Iff.mp
     (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q2) (Mist.Rule.eq_sign _ _ true e) q39 :); (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q28 (pos H 0) q40 :)
   have q43 := Tropic.Step.prod_nz Mist.kit q6 q5 q7 (@Eq.refl ℝ q7) q37 q42
   have q44 := Tropic.Step.of_zero Mist.kit q8 false (Mist.Rule.log_mul _ _ _ rfl q43)
   have q45 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro Mist.kit q9 6 q8 33 rfl rfl) q44
   have q46 := Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.spot (Nat.pow 33 6)) q45
   let q48 := Tropic.Op.sub Mist.kit q2 q3
   have q51 := Mist.Rule.eq_sign _ q3 true (@Mist.Abs.one ℂ Complex.instField (World.v w))
   have q56 := fun (q50 : Tropic.Good Mist.kit true true q3) => have q52 := (@Iff.mpr (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q3) q51 q50 :); have q53 := (Tropic.Step.prod_sign _ _ _ q7 (@Eq.refl ℝ q7) _ _ q52
     (Classical.byContradiction q33) :); have q54 := (@Iff.mp (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q2) (Mist.Rule.eq_sign _ _ true e) q53 :);
     (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q28 (pos H 0) q54 :)
   have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q9 _ (@Tropic.Lin.req _ q9 _ _ (@Tropic.spot_intro _ q9 7 _ 33 rfl rfl) _ _ q11 (@Mist.Rule.eq_log q7 q2 e))) _ (Tropic.Lin.req _ _ _ _ q13 _ _ q16 q20)
   have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q9 q8 _ (Tropic.spot_intro Mist.kit q9 6 q8 33 rfl rfl) _ _ (@Tropic.spot_intro _ q9 7 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q9 5 _ 33 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q58
   have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q9 _ (@Tropic.Lin.rzTimes _ q9 _ (@Tropic.Lin.rzNeg _ q9 _ q18) 3) _ (@Tropic.Lin.rzPlus _ q9 _ q12 _ (@Tropic.Lin.rzNeg _ q9 _ q14))) _ q59
   have q61 := Tropic.Step.of_zero Mist.kit (Real.log q3) false Real.log_one
   have q62 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q16 q61) 4
   have q63 := Tropic.Step.of_zero Mist.kit q8 true (Mist.Rule.log_mul _ _ _ rfl q43)
   have q64 := Tropic.Lin.ofGood Mist.kit q9 true q4 true q8 (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.spot_intro Mist.kit q9 6 q8 33 rfl rfl) q63
   have q65 := Tropic.Lin.plus Mist.kit q9 true q4 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 4) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) q64
   have q66 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q60) _ q65
   have q68 := fun (q57 : ¬Tropic.Good Mist.kit true true q4) => Tropic.Lin.finish Mist.kit q9 true q4 true (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro Mist.kit q9 0 q4 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) 3) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 4))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) q66 2
     (@Tropic.checked _ q9 _ 33 rfl rfl) q57
   have q70 := fun (q49 : ¬Tropic.Good Mist.kit true true q48) => Mist.Rule.bridge_s _ _ false q49 q56 (Classical.byContradiction q68)
   have q76 := fun (q1 : ¬q2 = 1) => have q73 := (fun (q47 : Tropic.Good Mist.kit true false q48) => have q71 := (Tropic.Step.sign_zero _ _ q47 (Classical.byContradiction q70) :); have q72 := (@Iff.mpr (q2 = 1)
     (Tropic.Good Mist.kit false false q48) (Tropic.Op.eqSub Mist.kit q2 q3) q71 :); (q1 q72 :) :); have q74 := (Mist.Rule.bridge_sr q2 q3 false q73 (@Iff.mp _ _ q28 (pos H 0)) :);
     (Tropic.Lin.finish Mist.kit q9 true q4 false (Tropic.Pack.spot (Nat.pow 33 0)) (@Tropic.spot_intro _ _ 0 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) 3) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 33 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 33 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 33 1)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) 4) (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q46) 2
        (@Tropic.checked _ q9 _ 33 rfl rfl) q74 :)
   exact Classical.byContradiction q76)

set_option maxHeartbeats 4000000 in
lemma para (h : X.MetricInput w C) (x y : X) :
    w.v (X.para x y) * wt x ^ 2 * wt y ^ 2 = wt (x+y) * wt (x-y) := by
  apply (div_eq_one_iff_eq (mul_pos (H.pos _) (H.pos _)).ne').mp
  refine fourth_rigid (fun p : X × X => ((2 : ℤ) • p.1, (2 : ℤ) • p.2))
    (fun p => w.v (X.para p.1 p.2) * wt p.1 ^ 2 * wt p.2 ^ 2 /
      (wt (p.1+p.2) * wt (p.1-p.2)))
    (C ^ 7) (by (set_option backward.isDefEq.respectTransparency false in
                 have q2 := Tropic.Step.pow_odd Mist.kit C (Tropic.Op.pow Mist.kit C 7) 3 rfl true
                 have q4 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (Tropic.Op.pow Mist.kit C 7)
                 have q7 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) C
                 have q8 := @Iff.mp (1 ≤ C) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) C)) q7 (one_le H)
                 have q10 := fun (q1 : (¬0 < C ^ 7 :)) => have q6 := (fun (q3 : ¬Tropic.Good Mist.kit true true (Tropic.Op.pow Mist.kit C 7)) => have q5 := (@Iff.mpr (0 < C ^ 7 :) (¬Tropic.Good Mist.kit true true
                   (Tropic.Op.pow Mist.kit C 7)) q4 q3 :); (q1 q5 :) :); have q9 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) C true q8 (Iff.mp q2 (Classical.byContradiction q6)) :); (Tropic.Step.pos_one _ q9 :)
                 exact Classical.byContradiction q10)) ?_ ?_ (x,y)
  · rintro ⟨a, b⟩
    have hb := h.addBounds a b
    unfold addRatio at hb
    simp only
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) (AV.para X a b)
     let q3 := wt (a + b)
     let q4 := wt (a - b)
     let q5 := q2 * wt a ^ 2 * wt b ^ 2 / (q3 * q4)
     let q6 : ℝ := Tropic.Op.pow Mist.kit C 7
     let q7 : ℝ := Tropic.Op.inv Mist.kit q6
     let q8 := Real.log q7
     let q9 : ℝ := Tropic.Op.pow Mist.kit (wt a) 2
     let q10 : ℝ := Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)
     let q11 : ℝ := Tropic.Op.mul Mist.kit q2 q9
     let q12 := Real.log q11
     let q13 : ℝ := Tropic.Op.sub Mist.kit q10 q12
     let q14 : ℝ := Tropic.Op.pow Mist.kit (wt b) 2
     let q15 : ℝ := Tropic.Op.add Mist.kit q12 (Real.log q14)
     let q16 : ℝ := Tropic.Op.mul Mist.kit q11 q14
     let q17 := Real.log q16
     let q18 : ℝ := Tropic.Op.sub Mist.kit q15 q17
     let q19 : ℝ := Tropic.Op.mul Mist.kit q3 q4
     let q20 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) (Real.log q19)
     let q21 : ℝ := Tropic.Op.inv Mist.kit q19
     let q22 : ℝ := Tropic.Op.add Mist.kit q17 (Real.log q21)
     let q23 : ℝ := Tropic.Op.div Mist.kit q16 q19
     let q24 := Real.log q23
     let q25 : ℝ := Tropic.Op.sub Mist.kit q22 q24
     let q26 : ℝ := Tropic.Op.sub Mist.kit q8 q24
     let q27 : ℝ := Tropic.Op.inv Mist.kit C
     let q28 := Real.log q27
     let q29 := PV.size X.toPV w (a + b)
     let q30 := Real.log q29
     let q31 := PV.size X.toPV w (a - b)
     let q32 := Real.log q31
     let q33 : ℝ := Tropic.Op.mul Mist.kit q29 q31
     let q34 := Real.log q33
     let q35 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q30 q32) q34
     let q36 : ℝ := Tropic.Op.mul Mist.kit q2 q33
     let q37 := Real.log q36
     let q38 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q34) q37
     let q39 := PV.size X.toPV w a
     let q40 := PV.size X.toPV w b
     let q41 : ℝ := Tropic.Op.mul Mist.kit q39 q40
     let q42 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q39) (Real.log q40)) (Real.log q41)
     let q43 : ℝ := Tropic.Op.pow Mist.kit q41 2
     let q44 : ℝ := Tropic.Op.inv Mist.kit q43
     let q45 : ℝ := Tropic.Op.div Mist.kit q36 q43
     let q46 := Real.log q45
     let q47 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q37 (Real.log q44)) q46
     let q48 : ℝ := Tropic.Op.mul Mist.kit (wt a) q39
     let q49 := Real.log q48
     let q50 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (wt a)) (Real.log q39)) q49
     let q51 : ℝ := Tropic.Op.mul Mist.kit (wt b) q40
     let q52 := Real.log q51
     let q53 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (wt b)) (Real.log q40)) q52
     let q54 : ℝ := Tropic.Op.mul Mist.kit q3 q29
     let q55 := Real.log q54
     let q56 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q30) q55
     let q57 : ℝ := Tropic.Op.mul Mist.kit q4 q31
     let q58 := Real.log q57
     let q59 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) q32) q58
     let q60 : ℝ := Tropic.Op.sub Mist.kit q24 (Real.log q6)
     let q61 : (Tropic.Basis Mist.kit) := { base := 183, env := Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) fun h =>
                                              Real.log C) (Tropic.fork Mist.kit 2 (fun h => q8) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q9) fun h => Real.log (wt a))
                                              (Tropic.fork Mist.kit 6 (fun h => Real.log q2) fun h => q10))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q13) fun h => q12) (Tropic.fork Mist.kit 10
                                              (fun h => Real.log q14) fun h => Real.log (wt b))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q15) fun h => q18) (Tropic.fork Mist.kit 14 (fun h => q17) fun h => Real.log q3))))
                                              (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))
                                              (Tropic.fork Mist.kit 18 (fun h => q20) fun h => Real.log q19)) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Real.log q21) fun h => q22) (Tropic.fork Mist.kit 22 (fun h => q25)
                                              fun h => q24))) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q26) fun h => q28) (Tropic.fork Mist.kit 26 (fun h => q30) fun h => q32))
                                              (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.add Mist.kit q30 q32) fun h => q35) (Tropic.fork Mist.kit 30 (fun h => q34) (Tropic.fork Mist.kit 31 (fun h =>
                                              Tropic.Op.add Mist.kit (Real.log q2) q34) fun h => q38)))))) (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 40 (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 33
       (fun h => q37) fun h => Real.log q39) (Tropic.fork Mist.kit 35 (fun h => Real.log q40) fun h => Tropic.Op.add Mist.kit (Real.log q39) (Real.log q40))) (Tropic.fork Mist.kit 38 (Tropic.fork Mist.kit 37 (fun h => q42) fun h =>
       Real.log q41) (Tropic.fork Mist.kit 39 (fun h => Real.log q43) fun h => Real.log q44))) (Tropic.fork Mist.kit 44 (Tropic.fork Mist.kit 42 (Tropic.fork Mist.kit 41 (fun h => Tropic.Op.add Mist.kit q37 (Real.log q44)) fun h => q47)
       (Tropic.fork Mist.kit 43 (fun h => q46) fun h => Tropic.Op.sub Mist.kit q28 q46)) (Tropic.fork Mist.kit 46 (Tropic.fork Mist.kit 45 (fun h => Tropic.Op.add Mist.kit (Real.log (wt a)) (Real.log q39)) fun h => q50)
       (Tropic.fork Mist.kit 47 (fun h => q49) (Tropic.fork Mist.kit 48 (fun h => Tropic.Op.sub Mist.kit q28 q49) fun h => Tropic.Op.add Mist.kit (Real.log (wt b)) (Real.log q40)))))) (Tropic.fork Mist.kit 57 (Tropic.fork Mist.kit 53
       (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 50 (fun h => q53) fun h => q52) (Tropic.fork Mist.kit 52 (fun h => Tropic.Op.sub Mist.kit q28 q52) fun h => Tropic.Op.add Mist.kit (Real.log q3) q30)) (Tropic.fork Mist.kit 55
       (Tropic.fork Mist.kit 54 (fun h => q56) fun h => q55) (Tropic.fork Mist.kit 56 (fun h => Tropic.Op.sub Mist.kit q55 (Real.log C)) fun h => Tropic.Op.add Mist.kit (Real.log q4) q32))) (Tropic.fork Mist.kit 61 (Tropic.fork Mist.kit 59
       (Tropic.fork Mist.kit 58 (fun h => q59) fun h => q58) (Tropic.fork Mist.kit 60 (fun h => Tropic.Op.sub Mist.kit q58 (Real.log C)) fun h => q60)) (Tropic.fork Mist.kit 63 (Tropic.fork Mist.kit 62 (fun h => Tropic.Op.sub Mist.kit q46
       (Real.log C)) fun h => Tropic.Op.sub Mist.kit q49 (Real.log C)) (Tropic.fork Mist.kit 64 (fun h => Tropic.Op.sub Mist.kit q52 (Real.log C)) (Tropic.fork Mist.kit 65 (fun h => Tropic.Op.sub Mist.kit q28 q55) fun h =>
       Tropic.Op.sub Mist.kit q28 q58)))))) }
     have q62 := Tropic.spot_intro Mist.kit q61 0 (Real.log q6) 183 rfl rfl
     have q63 := Tropic.spot_intro Mist.kit q61 1 (Real.log C) 183 rfl rfl
     have q64 := Tropic.Lin.rscale _ _ _ _ q62 _ _ q63 _ _ (Mist.Rule.log_pow C 7)
     have q65 := Tropic.spot_intro Mist.kit q61 3 (Tropic.Step.zero Mist.kit) 183 rfl rfl
     have q66 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q61 2 q8 183 rfl rfl) _ _ q62 _ _ q65 (Mist.Rule.log_inv q6)
     have q67 := Tropic.Lin.rzPlus _ _ _ q64 _ (Tropic.Lin.rzNeg _ _ _ q66)
     have q68 := Tropic.spot_intro Mist.kit q61 4 (Real.log q9) 183 rfl rfl
     have q69 := Tropic.spot_intro Mist.kit q61 5 (Real.log (wt a)) 183 rfl rfl
     have q70 := Tropic.Lin.rscale _ _ _ _ q68 _ _ q69 _ _ (Mist.Rule.log_pow (wt a) 2)
     have q71 := Tropic.Lin.rzPlus _ _ _ q70 _ (@Tropic.Lin.rzNeg _ q61 _ (@Tropic.Lin.radd _ q61 _ _ (@Tropic.spot_intro _ q61 6 _ 183 rfl rfl) _ _ q68 q10 _ (@Tropic.spot_intro _ q61 7 q10 183 rfl rfl) rfl))
     have q72 := Tropic.spot_intro Mist.kit q61 10 (Real.log q14) 183 rfl rfl
     have q73 := Tropic.spot_intro Mist.kit q61 12 q15 183 rfl rfl
     have q74 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q61 9 q12 183 rfl rfl) _ _ q72 _ _ q73 rfl
     have q75 := Tropic.spot_intro Mist.kit q61 13 q18 183 rfl rfl
     have q76 := Tropic.spot_intro Mist.kit q61 14 q17 183 rfl rfl
     have q77 := Tropic.Lin.radd Mist.kit q61 q18 (Tropic.Pack.spot (Nat.pow 183 13)) q75 q17 (Tropic.Pack.spot (Nat.pow 183 14)) q76 q15 (Tropic.Pack.spot (Nat.pow 183 12)) q73 (Tropic.Op.subRow Mist.kit q15 q17)
     have q78 := Tropic.spot_intro Mist.kit q61 15 (Real.log q3) 183 rfl rfl
     have q79 := Tropic.spot_intro Mist.kit q61 16 (Real.log q4) 183 rfl rfl
     have q80 := Tropic.Lin.radd _ _ _ _ q78 _ _ q79 _ _ (@Tropic.spot_intro _ q61 17 _ 183 rfl rfl) rfl
     have q81 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q74) _ (Tropic.Lin.rzPlus _ _ _ q77 _ q80)
     have q82 := Tropic.Lin.radd Mist.kit q61 q13 (Tropic.Pack.spot (Nat.pow 183 8)) (Tropic.spot_intro Mist.kit q61 8 q13 183 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 183 9)) (Tropic.spot_intro Mist.kit q61 9 q12 183 rfl rfl) q10
       (Tropic.Pack.spot (Nat.pow 183 7)) (Tropic.spot_intro Mist.kit q61 7 q10 183 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q12)
     have q83 := Tropic.spot_intro Mist.kit q61 11 (Real.log (wt b)) 183 rfl rfl
     have q84 := Tropic.Lin.rscale _ _ _ _ q72 _ _ q83 _ _ (Mist.Rule.log_pow (wt b) 2)
     have q85 := Tropic.Lin.rzPlus Mist.kit q61 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 8)) (Tropic.Pack.spot (Nat.pow 183 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 7)))) q82 (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 11)) 2))) q84
     have q86 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q67 _ q71) _ (Tropic.Lin.rzPlus _ _ _ q85 _ q81)
     have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q61 _ (@Tropic.Lin.radd _ q61 q20 _ (@Tropic.spot_intro _ q61 18 q20 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 19 _ 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 17 _ 183 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.radd _ q61 _ _ (@Tropic.spot_intro _ q61 20 _ 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 19 _ 183 rfl rfl) _ _ q65 (@Mist.Rule.log_inv q19))
     have q88 := Tropic.spot_intro Mist.kit q61 22 q25 183 rfl rfl
     have q89 := Tropic.spot_intro Mist.kit q61 23 q24 183 rfl rfl
     have q90 := Tropic.spot_intro Mist.kit q61 21 q22 183 rfl rfl
     have q91 := Tropic.Lin.radd Mist.kit q61 q25 (Tropic.Pack.spot (Nat.pow 183 22)) q88 q24 (Tropic.Pack.spot (Nat.pow 183 23)) q89 q22 (Tropic.Pack.spot (Nat.pow 183 21)) q90 (Tropic.Op.subRow Mist.kit q22 q24)
     have q92 := Tropic.spot_intro Mist.kit q61 24 q26 183 rfl rfl
     have q93 := Tropic.Lin.radd _ _ _ _ q92 _ _ q89 _ _ (Tropic.spot_intro Mist.kit q61 2 q8 183 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q24)
     have q94 := Tropic.Lin.rzPlus _ _ _ q91 _ (Tropic.Lin.rzNeg _ _ _ q93)
     have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q61 _ (@Tropic.Lin.radd _ q61 q17 _ q76 _ _ (@Tropic.spot_intro _ q61 20 _ 183 rfl rfl) q22 _ (@Tropic.spot_intro _ q61 21 q22 183 rfl rfl) rfl)) _ q94
     have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q61 _ (@Tropic.Lin.radd _ q61 q28 _ (@Tropic.spot_intro _ q61 25 q28 183 rfl rfl) _ _ q63 _ _ q65 (@Mist.Rule.log_inv C)) 5) _ (@Tropic.Lin.radd _ q61 q30 _
       (@Tropic.spot_intro _ q61 26 q30 183 rfl rfl) q32 _ (@Tropic.spot_intro _ q61 27 q32 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 28 _ 183 rfl rfl) rfl)
     have q97 := Tropic.spot_intro Mist.kit q61 6 (Real.log q2) 183 rfl rfl
     have q98 := Tropic.spot_intro Mist.kit q61 30 q34 183 rfl rfl
     have q99 := Tropic.Lin.radd _ _ _ _ q97 _ _ q98 _ _ (@Tropic.spot_intro _ q61 31 _ 183 rfl rfl) rfl
     have q100 := Tropic.spot_intro Mist.kit q61 32 q38 183 rfl rfl
     have q101 := Tropic.spot_intro Mist.kit q61 33 q37 183 rfl rfl
     have q102 := Tropic.spot_intro Mist.kit q61 31 (Tropic.Op.add Mist.kit (Real.log q2) q34) 183 rfl rfl
     have q103 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q34) q37
     have q104 := Tropic.Lin.radd _ _ _ _ q100 _ _ q101 _ _ q102 q103
     have q105 := Tropic.Lin.rzPlus _ _ _ q99 _ (Tropic.Lin.rzNeg _ _ _ q104)
     have q106 := Tropic.spot_intro Mist.kit q61 29 q35 183 rfl rfl
     have q107 := Tropic.spot_intro Mist.kit q61 28 (Tropic.Op.add Mist.kit q30 q32) 183 rfl rfl
     have q108 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q30 q32) q34
     have q109 := Tropic.Lin.radd _ _ _ _ q106 _ _ q98 _ _ q107 q108
     have q110 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q109) _ q105
     have q111 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q87 _ q95) _ (Tropic.Lin.rzPlus _ _ _ q96 _ q110)
     have q112 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q61 _ (@Tropic.Lin.radd _ q61 _ _ (@Tropic.spot_intro _ q61 34 _ 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 35 _ 183 rfl rfl) _ _
       (@Tropic.spot_intro _ q61 36 _ 183 rfl rfl) rfl)) 2
     have q113 := Tropic.Lin.rzPlus _ _ _ q112 _ (@Tropic.Lin.rzTimes _ q61 _ (@Tropic.Lin.radd _ q61 q42 _ (@Tropic.spot_intro _ q61 37 q42 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 38 _ 183 rfl rfl) _ _
       (@Tropic.spot_intro _ q61 36 _ 183 rfl rfl) (@Tropic.Op.subRow _ _ _)) 2)
     have q114 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ q61 _ _ (@Tropic.spot_intro _ q61 39 _ 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 38 _ 183 rfl rfl) 1 2 (@Mist.Rule.log_pow q41 2)) _ (@Tropic.Lin.rzNeg _ q61 _
       (@Tropic.Lin.radd _ q61 _ _ (@Tropic.spot_intro _ q61 40 _ 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 39 _ 183 rfl rfl) _ _ q65 (@Mist.Rule.log_inv q43)))
     have q115 := Tropic.Lin.radd _ _ _ _ q101 _ _ (@Tropic.spot_intro _ q61 40 _ 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 41 _ 183 rfl rfl) rfl
     have q116 := Tropic.spot_intro Mist.kit q61 42 q47 183 rfl rfl
     have q117 := Tropic.spot_intro Mist.kit q61 43 q46 183 rfl rfl
     have q118 := Tropic.spot_intro Mist.kit q61 41 (Tropic.Op.add Mist.kit q37 (Real.log q44)) 183 rfl rfl
     have q119 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q37 (Real.log q44)) q46
     have q120 := Tropic.Lin.radd _ _ _ _ q116 _ _ q117 _ _ q118 q119
     have q121 := Tropic.Lin.rzPlus _ _ _ q115 _ (Tropic.Lin.rzNeg _ _ _ q120)
     have q122 := Tropic.spot_intro Mist.kit q61 46 q50 183 rfl rfl
     have q123 := Tropic.spot_intro Mist.kit q61 47 q49 183 rfl rfl
     have q124 := Tropic.spot_intro Mist.kit q61 45 (Tropic.Op.add Mist.kit (Real.log (wt a)) (Real.log q39)) 183 rfl rfl
     have q125 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (wt a)) (Real.log q39)) q49
     have q126 := Tropic.Lin.radd _ _ _ _ q122 _ _ q123 _ _ q124 q125
     have q127 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q126) 2
     have q128 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q61 _ (@Tropic.Lin.radd _ q61 _ _ q69 _ _ (@Tropic.spot_intro _ q61 34 _ 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 45 _ 183 rfl rfl) rfl) 2) _ q127
     have q129 := Tropic.spot_intro Mist.kit q61 25 q28 183 rfl rfl
     have q130 := Tropic.spot_intro Mist.kit q61 44 (Tropic.Op.sub Mist.kit q28 q46) 183 rfl rfl
     have q131 := Tropic.Lin.radd _ _ _ _ q130 _ _ q117 _ _ q129 (Tropic.Op.subRow Mist.kit q28 q46)
     have q132 := Tropic.Lin.rzPlus _ _ _ q121 _ (Tropic.Lin.rzPlus _ _ _ q131 _ q128)
     have q133 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q113 _ q114) _ q132
     have q134 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q61 48 _ 183 rfl rfl) _ _ q123 _ _ q129 (Tropic.Op.subRow Mist.kit q28 q49)
     have q135 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ q61 _ _ q83 _ _ (@Tropic.spot_intro _ q61 35 _ 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 49 _ 183 rfl rfl) rfl) 2
     have q136 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q134 2) _ q135
     have q137 := Tropic.spot_intro Mist.kit q61 50 q53 183 rfl rfl
     have q138 := Tropic.spot_intro Mist.kit q61 51 q52 183 rfl rfl
     have q139 := Tropic.spot_intro Mist.kit q61 49 (Tropic.Op.add Mist.kit (Real.log (wt b)) (Real.log q40)) 183 rfl rfl
     have q140 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (wt b)) (Real.log q40)) q52
     have q141 := Tropic.Lin.radd _ _ _ _ q137 _ _ q138 _ _ q139 q140
     have q142 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q141) 2
     have q143 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q61 52 _ 183 rfl rfl) _ _ q138 _ _ q129 (Tropic.Op.subRow Mist.kit q28 q52)
     have q144 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q61 _ _ q78 q30 _ (@Tropic.spot_intro _ q61 26 q30 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 53 _ 183 rfl rfl) rfl)
     have q145 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q143 2) _ q144
     have q146 := Tropic.Lin.rzPlus _ _ _ q136 _ (Tropic.Lin.rzPlus _ _ _ q142 _ q145)
     have q147 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q61 _ _ q79 q32 _ (@Tropic.spot_intro _ q61 27 q32 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 57 _ 183 rfl rfl) rfl)
     have q148 := Tropic.spot_intro Mist.kit q61 58 q59 183 rfl rfl
     have q149 := Tropic.spot_intro Mist.kit q61 59 q58 183 rfl rfl
     have q150 := Tropic.spot_intro Mist.kit q61 57 (Tropic.Op.add Mist.kit (Real.log q4) q32) 183 rfl rfl
     have q151 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) q32) q58
     have q152 := Tropic.Lin.radd _ _ _ _ q148 _ _ q149 _ _ q150 q151
     have q153 := Tropic.spot_intro Mist.kit q61 60 (Tropic.Op.sub Mist.kit q58 (Real.log C)) 183 rfl rfl
     have q154 := Tropic.Lin.radd _ _ _ _ q153 _ _ q63 _ _ q149 (Tropic.Op.subRow Mist.kit q58 (Real.log C))
     have q155 := Tropic.Lin.rzPlus _ _ _ q147 _ (Tropic.Lin.rzPlus _ _ _ q152 _ q154)
     have q156 := Tropic.spot_intro Mist.kit q61 54 q56 183 rfl rfl
     have q157 := Tropic.spot_intro Mist.kit q61 55 q55 183 rfl rfl
     have q158 := Tropic.spot_intro Mist.kit q61 53 (Tropic.Op.add Mist.kit (Real.log q3) q30) 183 rfl rfl
     have q159 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q30) q55
     have q160 := Tropic.Lin.radd _ _ _ _ q156 _ _ q157 _ _ q158 q159
     have q161 := Tropic.spot_intro Mist.kit q61 56 (Tropic.Op.sub Mist.kit q55 (Real.log C)) 183 rfl rfl
     have q162 := Tropic.Lin.radd _ _ _ _ q161 _ _ q63 _ _ q157 (Tropic.Op.subRow Mist.kit q55 (Real.log C))
     have q163 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q160 _ q162) _ q155
     have q164 := Tropic.Lin.rzPlus _ _ _ q133 _ (Tropic.Lin.rzPlus _ _ _ q146 _ q163)
     have q165 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q86 _ q111) _ q164
     have q166 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q167 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 183 3)) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q65 q166) 4
     have q168 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q165) _ q167
     have q170 := Tropic.Step.inv_good Mist.kit q6 q7 (@Eq.refl ℝ q7) true true
     have q171 := Tropic.Step.inv_good Mist.kit q6 q7 (@Eq.refl ℝ q7) false false
     have q172 := Tropic.Step.inv_good Mist.kit C q27 rfl false false
     have q173 := Tropic.Step.inv_good Mist.kit C q27 rfl true false
     have q174 := Tropic.Step.inv_good Mist.kit q6 q7 (@Eq.refl ℝ q7) true false
     let q176 : ℝ := Tropic.Step.one Mist.kit
     have q177 := @Iff.mp (1 ≤ C) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q176 C)) (Tropic.Op.leSub Mist.kit q176 C) (one_le H)
     have q180 := fun (q175 : ¬Tropic.Good Mist.kit true false q7) => have q178 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 (Tropic.Step.sign_cover _ _ q175)) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q178) :)
     have q181 := Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl false) (Iff.mp q174 (Classical.byContradiction q180))
     have q184 := Tropic.Step.inv_good Mist.kit q43 q44 (@Eq.refl ℝ q44) true false
     have q185 := Iff.mpr q184 (Tropic.Step.pow_even Mist.kit q41 q43 1 rfl)
     have q187 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q27 q45)) (Tropic.Op.leSub Mist.kit q27 q45) (@And.left _ _ hb)
     have q193 := fun (q182 : ¬Tropic.Good Mist.kit true false q33) => have q183 := (Tropic.Step.prod_sign Mist.kit q2 q33 q36 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q182) :);
       have q186 := (Tropic.Step.prod_sign _ _ _ q45 (Tropic.Op.divRow Mist.kit q36 q43) true _ q183 q185 :); have q188 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) (Mist.Rule.bridge_nn q27 q45 true q187 q186) :);
       have q189 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q188) :); have q190 := (Tropic.Step.of_zero Mist.kit q7 true
       (Iff.mpr q171 q189) :); have q191 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q190) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q191) :)
     have q201 := fun (q169 : Tropic.Good Mist.kit false false q2) => have q194 := (Tropic.Step.prod_sign _ _ _ q36 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q169) (Classical.byContradiction q193) :);
       have q195 := (Tropic.Step.prod_sign _ _ _ q45 (Tropic.Op.divRow Mist.kit q36 q43) true _ q194 q185 :); have q196 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) (Mist.Rule.bridge_nn q27 q45 true q187 q195) :);
       have q197 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q196) :); have q198 := (Tropic.Step.of_zero Mist.kit q7 true
       (Iff.mpr q171 q197) :); have q199 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q198) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q199) :)
     have q203 := Tropic.Step.pow_zero_link Mist.kit (wt a) q9 1 rfl
     have q206 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q27 q48)) (Tropic.Op.leSub Mist.kit q27 q48) (@And.left _ _ (@bound X w C wt H a))
     have q213 := fun (q202 : Tropic.Good Mist.kit false false q9) => have q204 := (@Iff.mp (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false (wt a)) q203 q202 :); have q205 := (Tropic.Step.prod_left Mist.kit
       (wt a) q39 q48 (@Eq.refl ℝ q48) q204 :); have q207 := (Mist.Rule.bridge_nn q27 q48 true q206 (Tropic.Step.of_zero Mist.kit q48 true q205) :); have q208 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) q207 :); have q209 := (@Iff.mpr
       (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q208) :); have q210 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q171 q209) :);
       have q211 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q210) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q211) :)
     have q214 := Tropic.Step.prod_nz Mist.kit q2 q9 q11 (@Eq.refl ℝ q11) q201 q213
     have q215 := Tropic.Step.of_zero Mist.kit q13 true (Mist.Rule.log_mul _ _ _ rfl q214)
     have q216 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro Mist.kit q61 8 q13 183 rfl rfl) q215
     have q218 := Tropic.Step.pow_zero_link Mist.kit (wt b) q14 1 rfl
     have q221 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q27 q51)) (Tropic.Op.leSub Mist.kit q27 q51) (@And.left _ _ (@bound X w C wt H b))
     have q228 := fun (q217 : Tropic.Good Mist.kit false false q14) => have q219 := (@Iff.mp (Tropic.Good Mist.kit false false q14) (Tropic.Good Mist.kit false false (wt b)) q218 q217 :); have q220 := (Tropic.Step.prod_left Mist.kit
       (wt b) q40 q51 (@Eq.refl ℝ q51) q219 :); have q222 := (Mist.Rule.bridge_nn q27 q51 true q221 (Tropic.Step.of_zero Mist.kit q51 true q220) :); have q223 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) q222 :); have q224 := (@Iff.mpr
       (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q223) :); have q225 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q171 q224) :);
       have q226 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q225) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q226) :)
     have q229 := Tropic.Step.prod_nz Mist.kit q11 q14 q16 (@Eq.refl ℝ q16) q214 q228
     have q230 := Tropic.Step.of_zero Mist.kit q18 true (Mist.Rule.log_mul _ _ _ rfl q229)
     have q231 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 8))) q216 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 13))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q75 q230)
     have q232 := Tropic.spot_intro Mist.kit q61 18 q20 183 rfl rfl
     have q235 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q27 q54)) (Tropic.Op.leSub Mist.kit q27 q54) (@And.left _ _ (@bound X w C wt H _))
     have q242 := fun (q233 : Tropic.Good Mist.kit false false q3) => have q234 := (Tropic.Step.prod_left Mist.kit q3 q29 q54 rfl q233 :); have q236 := (Mist.Rule.bridge_nn q27 q54 true q235 (Tropic.Step.of_zero Mist.kit q54 true q234) :);
       have q237 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) q236 :); have q238 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl)
       (Iff.mp q172 q237) :); have q239 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q171 q238) :); have q240 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q239) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q240) :)
     have q245 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q27 q57)) (Tropic.Op.leSub Mist.kit q27 q57) (@And.left _ _ (@bound X w C wt H _))
     have q252 := fun (q243 : Tropic.Good Mist.kit false false q4) => have q244 := (Tropic.Step.prod_left Mist.kit q4 q31 q57 rfl q243 :); have q246 := (Mist.Rule.bridge_nn q27 q57 true q245 (Tropic.Step.of_zero Mist.kit q57 true q244) :);
       have q247 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) q246 :); have q248 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl)
       (Iff.mp q172 q247) :); have q249 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q171 q248) :); have q250 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q249) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q250) :)
     have q253 := Tropic.Step.prod_nz Mist.kit q3 q4 q19 rfl q242 q252
     have q254 := Tropic.Step.of_zero Mist.kit q20 false (Mist.Rule.log_mul _ _ _ rfl q253)
     have q256 := Tropic.Step.inv_good Mist.kit q19 q21 (@Eq.refl ℝ q21) false false
     have q258 := fun (q255 : Tropic.Good Mist.kit false false q21) => Tropic.Step.prod_nz Mist.kit q3 q4 q19 (@Eq.refl ℝ q19) q242 q252 (Iff.mp q256 q255)
     have q259 := Tropic.Step.prod_nz Mist.kit q16 q21 q23 (Tropic.Op.divRow Mist.kit q16 q19) q229 q258
     have q260 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q16 q19) q259
     have q261 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ q88 (Tropic.Step.of_zero Mist.kit q25 true q260)
     have q262 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 183 18)) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q232 q254) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 22))) q261
     have q271 := fun (q263 : Tropic.Good Mist.kit false false q33) => have q264 := (Tropic.Step.prod_sign _ q2 _ q36 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q33 true q263) :);
       have q265 := (Tropic.Step.prod_sign _ _ _ q45 (Tropic.Op.divRow Mist.kit q36 q43) true _ q264 q185 :); have q266 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) (Mist.Rule.bridge_nn q27 q45 true q187 q265) :);
       have q267 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q266) :); have q268 := (Tropic.Step.of_zero Mist.kit q7 true
       (Iff.mpr q171 q267) :); have q269 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q268) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q269) :)
     have q272 := Tropic.Step.of_zero Mist.kit q35 false (Mist.Rule.log_mul _ _ _ rfl q271)
     have q273 := Tropic.Step.prod_nz Mist.kit q2 q33 q36 rfl q201 q271
     have q274 := Tropic.Step.of_zero Mist.kit q38 false (Mist.Rule.log_mul _ _ _ rfl q273)
     have q275 := Tropic.Lin.ofGood Mist.kit q61 true q26 false q38 (Tropic.Pack.spot (Nat.pow 183 32)) q100 q274
     have q276 := Tropic.spot_intro Mist.kit q61 37 q42 183 rfl rfl
     have q278 := Tropic.Step.prod_sign _ q2 _ q36 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q193)
     have q279 := Tropic.Step.inv_good Mist.kit q43 q44 (@Eq.refl ℝ q44) true true
     have q280 := Tropic.Step.pow_zero_link Mist.kit q41 q43 1 (@Eq.refl ℝ q43)
     have q289 := fun (q277 : Tropic.Good Mist.kit false false q41) => have q281 := (@Iff.mpr (Tropic.Good Mist.kit false false q43) (Tropic.Good Mist.kit false false q41) q280 q277 :); have q282 := (Iff.mpr q279
       (Tropic.Step.of_zero Mist.kit q43 true q281) :); have q283 := (Tropic.Step.prod_sign _ _ _ q45 (Tropic.Op.divRow Mist.kit q36 q43) false _ q278 q282 :); have q284 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181)
       (Mist.Rule.bridge_nn q27 q45 true q187 q283) :); have q285 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q284) :);
       have q286 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q171 q285) :); have q287 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q286) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q287) :)
     have q290 := Tropic.Step.of_zero Mist.kit q42 true (Mist.Rule.log_mul _ _ _ rfl q289)
     have q291 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 37))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q276 q290) 2
     have q292 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 183 32)) q275 _ q291
     have q293 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 183 29)) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q106 q272) _ q292
     have q294 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q168 _ q231) _ (Tropic.Lin.plus _ _ _ _ _ q262 _ q293)
     have q296 := Tropic.Step.inv_good Mist.kit q43 q44 (@Eq.refl ℝ q44) false false
     have q304 := fun (q295 : Tropic.Good Mist.kit false false q44) => have q297 := (Tropic.Step.of_zero Mist.kit q43 true (Iff.mp q296 q295) :); have q298 := (Tropic.Step.prod_sign _ _ _ q45 (Tropic.Op.divRow Mist.kit q36 q43) false _ q278
       (Iff.mpr q279 q297) :); have q299 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) (Mist.Rule.bridge_nn q27 q45 true q187 q298) :); have q300 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C)
       (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q299) :); have q301 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q171 q300) :); have q302 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true)
       (Iff.mp q170 q301) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q302) :)
     have q305 := Tropic.Step.prod_nz Mist.kit q36 q44 q45 (Tropic.Op.divRow Mist.kit q36 q43) q273 q304
     have q306 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q36 q43) q305
     have q307 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ q116 (Tropic.Step.of_zero Mist.kit q47 false q306)
     have q314 := fun (q308 : Tropic.Good Mist.kit true true q27) => have q309 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) q308 :); have q310 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C)
       (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q309) :); have q311 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q171 q310) :); have q312 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true)
       (Iff.mp q170 q311) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q312) :)
     have q315 := Tropic.Lin.ofGood _ _ true q26 true _ _ q130 (Mist.Rule.bridge_lr q27 q45 false q187 q314)
     have q316 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 183 42)) q307 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 44))) q315
     have q324 := fun (q317 : Tropic.Good Mist.kit false false q48) => have q318 := (Mist.Rule.bridge_nn q27 q48 true q206 (Tropic.Step.of_zero Mist.kit q48 true q317) :); have q319 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) q318 :);
       have q320 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q319) :); have q321 := (Tropic.Step.of_zero Mist.kit q7 true
       (Iff.mpr q171 q320) :); have q322 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q321) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q322) :)
     have q325 := Tropic.Step.of_zero Mist.kit q50 false (Mist.Rule.log_mul _ _ _ rfl q324)
     have q326 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 183 46)) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q122 q325) 2
     have q327 := Tropic.Lin.ofGood _ _ true q26 true _ _ (@Tropic.spot_intro _ q61 48 _ 183 rfl rfl) (Mist.Rule.bridge_lr q27 q48 false q206 q314)
     have q328 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 48))) q327 2
     have q336 := fun (q329 : Tropic.Good Mist.kit false false q51) => have q330 := (Mist.Rule.bridge_nn q27 q51 true q221 (Tropic.Step.of_zero Mist.kit q51 true q329) :); have q331 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) q330 :);
       have q332 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q331) :); have q333 := (Tropic.Step.of_zero Mist.kit q7 true
       (Iff.mpr q171 q332) :); have q334 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q333) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q334) :)
     have q337 := Tropic.Step.of_zero Mist.kit q53 false (Mist.Rule.log_mul _ _ _ rfl q336)
     have q338 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 183 50)) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q137 q337) 2
     have q339 := Tropic.Lin.plus _ _ _ _ _ q326 _ (Tropic.Lin.plus _ _ _ _ _ q328 _ q338)
     have q340 := Tropic.Lin.ofGood _ _ true q26 true _ _ (@Tropic.spot_intro _ q61 52 _ 183 rfl rfl) (Mist.Rule.bridge_lr q27 q51 false q221 q314)
     have q341 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 52))) q340 2
     have q349 := fun (q342 : Tropic.Good Mist.kit false false q54) => have q343 := (Mist.Rule.bridge_nn q27 q54 true q235 (Tropic.Step.of_zero Mist.kit q54 true q342) :); have q344 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) q343 :);
       have q345 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q344) :); have q346 := (Tropic.Step.of_zero Mist.kit q7 true
       (Iff.mpr q171 q345) :); have q347 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q346) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q347) :)
     have q350 := Tropic.Step.of_zero Mist.kit q56 true (Mist.Rule.log_mul _ _ _ rfl q349)
     have q351 := Tropic.Lin.plus _ _ _ _ _ q341 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 54))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q156 q350)
     have q358 := fun (q352 : Tropic.Good Mist.kit true true q54) => have q353 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) (Mist.Rule.bridge_nn q27 q54 true q235 q352) :); have q354 := (@Iff.mpr (Tropic.Good Mist.kit false false q6)
       (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q353) :); have q355 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q171 q354) :); have q356 := (Iff.mp
       (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q355) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q356) :)
     have q359 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q54 C)) (Tropic.Op.leSub Mist.kit q54 C) (@And.right _ _ (@bound X w C wt H _))
     have q360 := Tropic.Lin.ofGood _ _ true q26 true _ _ q161 (Mist.Rule.bridge_lr q54 C false q359 q358)
     have q368 := fun (q361 : Tropic.Good Mist.kit false false q57) => have q362 := (Mist.Rule.bridge_nn q27 q57 true q245 (Tropic.Step.of_zero Mist.kit q57 true q361) :); have q363 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) q362 :);
       have q364 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q363) :); have q365 := (Tropic.Step.of_zero Mist.kit q7 true
       (Iff.mpr q171 q364) :); have q366 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q365) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q366) :)
     have q369 := Tropic.Step.of_zero Mist.kit q59 true (Mist.Rule.log_mul _ _ _ rfl q368)
     have q376 := fun (q370 : Tropic.Good Mist.kit true true q57) => have q371 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) (Mist.Rule.bridge_nn q27 q57 true q245 q370) :); have q372 := (@Iff.mpr (Tropic.Good Mist.kit false false q6)
       (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q371) :); have q373 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q171 q372) :); have q374 := (Iff.mp
       (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q373) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q374) :)
     have q377 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q57 C)) (Tropic.Op.leSub Mist.kit q57 C) (@And.right _ _ (@bound X w C wt H _))
     have q378 := Tropic.Lin.ofGood _ _ true q26 true _ _ q153 (Mist.Rule.bridge_lr q57 C false q377 q376)
     have q379 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 58))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q148 q369) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 60))) q378
     have q380 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 56))) q360 _ q379
     have q381 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q316 _ q339) _ (Tropic.Lin.plus _ _ _ _ _ q351 _ q380)
     let q383 : ℝ := Tropic.Op.sub Mist.kit q7 q23
     let q385 : ℝ := Tropic.Op.sub Mist.kit q23 q6
     have q388 := fun (q386 : Tropic.Good Mist.kit true true q6) => have q387 := (Mist.Rule.bridge_nn q176 C true q177 (@Iff.mp _ _ (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) q386) :); (Tropic.Step.pos_one _ q387 :)
     have q390 := Tropic.spot_intro Mist.kit q61 61 q60 183 rfl rfl
     have q391 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q61 _ q77) _ (@Tropic.Lin.rzPlus _ q61 _ (@Tropic.Lin.rzNeg _ q61 _ q80) _ (@Tropic.Lin.radd _ q61 q20 _ q232 _ _ (@Tropic.spot_intro _ q61 19 _ 183 rfl rfl) _ _
       (@Tropic.spot_intro _ q61 17 _ 183 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q392 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q61 _ (@Tropic.Lin.rzNeg _ q61 _ q84) _ q74) _ q391
     have q393 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q61 _ (@Tropic.Lin.rzPlus _ q61 _ q64 _ (@Tropic.Lin.rzNeg _ q61 _ q70)) _ (@Tropic.Lin.rzPlus _ q61 _ (@Tropic.Lin.radd _ q61 _ _ q97 _ _ q68 q10 _
       (Tropic.spot_intro Mist.kit q61 7 q10 183 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q61 _ q82))) _ q392
     have q394 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q61 _ (@Tropic.Lin.radd _ q61 _ _ (@Tropic.spot_intro _ q61 20 _ 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 19 _ 183 rfl rfl) _ _ q65 (@Mist.Rule.log_inv q19))) _
       (@Tropic.Lin.radd _ q61 q17 _ q76 _ _ (@Tropic.spot_intro _ q61 20 _ 183 rfl rfl) q22 _ q90 rfl)
     have q395 := Tropic.Lin.radd _ _ _ _ q390 _ _ q62 _ _ q89 (Tropic.Op.subRow Mist.kit q24 (Real.log q6))
     have q396 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q91) _ (Tropic.Lin.rzNeg _ _ _ q395)
     have q397 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q61 _ (@Tropic.Lin.radd _ q61 q28 _ q129 _ _ q63 _ _ q65 (@Mist.Rule.log_inv C)) 2) _ (@Tropic.Lin.rzNeg _ q61 _ (@Tropic.Lin.radd _ q61 q30 _
       (@Tropic.spot_intro _ q61 26 q30 183 rfl rfl) q32 _ (@Tropic.spot_intro _ q61 27 q32 183 rfl rfl) _ _ q107 rfl))
     have q398 := Tropic.Lin.rzPlus _ _ _ q397 _ (@Tropic.Lin.rzPlus _ q61 _ q109 _ (@Tropic.Lin.rzPlus _ q61 _ (@Tropic.Lin.rzNeg _ q61 _ q99) _ q104))
     have q399 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q394 _ q396) _ q398
     have q400 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q61 _ (@Tropic.Lin.radd _ q61 q42 _ q276 _ _ (@Tropic.spot_intro _ q61 38 _ 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 36 _ 183 rfl rfl) (@Tropic.Op.subRow _ _ _))) 2
     have q401 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q61 _ (@Tropic.Lin.radd _ q61 _ _ (@Tropic.spot_intro _ q61 34 _ 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 35 _ 183 rfl rfl) _ _
       (@Tropic.spot_intro _ q61 36 _ 183 rfl rfl) rfl) 2) _ q400
     have q402 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q61 _ (@Tropic.Lin.rscale _ q61 _ _ (@Tropic.spot_intro _ q61 39 _ 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 38 _ 183 rfl rfl) 1 2 (@Mist.Rule.log_pow q41 2))) _
       (@Tropic.Lin.radd _ q61 _ _ (@Tropic.spot_intro _ q61 40 _ 183 rfl rfl) _ _ (@Tropic.spot_intro _ q61 39 _ 183 rfl rfl) _ _ q65 (@Mist.Rule.log_inv q43))
     have q403 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q61 _ (@Tropic.Lin.radd _ q61 _ _ q69 _ _ (@Tropic.spot_intro _ q61 34 _ 183 rfl rfl) _ _ q124 rfl)) 2
     have q404 := Tropic.Lin.rzPlus _ _ _ q403 _ (@Tropic.Lin.rzTimes _ q61 _ q126 2)
     have q405 := Tropic.spot_intro Mist.kit q61 62 (Tropic.Op.sub Mist.kit q46 (Real.log C)) 183 rfl rfl
     have q406 := Tropic.Lin.radd _ _ _ _ q405 _ _ q63 _ _ q117 (Tropic.Op.subRow Mist.kit q46 (Real.log C))
     have q407 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q61 _ (@Tropic.Lin.rzNeg _ q61 _ q115) _ q120) _ (Tropic.Lin.rzPlus _ _ _ q406 _ q404)
     have q408 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q401 _ q402) _ q407
     have q409 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q61 _ (@Tropic.Lin.radd _ q61 _ _ q83 _ _ (@Tropic.spot_intro _ q61 35 _ 183 rfl rfl) _ _ q139 rfl)) 2
     have q410 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q61 63 _ 183 rfl rfl) _ _ q63 _ _ q123 (Tropic.Op.subRow Mist.kit q49 (Real.log C))
     have q411 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q410 2) _ q409
     have q412 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q61 64 _ 183 rfl rfl) _ _ q63 _ _ q138 (Tropic.Op.subRow Mist.kit q52 (Real.log C))
     have q413 := Tropic.spot_intro Mist.kit q61 26 q30 183 rfl rfl
     have q414 := Tropic.Lin.radd _ _ _ _ q78 _ _ q413 _ _ q158 rfl
     have q415 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q412 2) _ q414
     have q416 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q61 _ q141 2) _ q415
     have q417 := Tropic.spot_intro Mist.kit q61 27 q32 183 rfl rfl
     have q418 := Tropic.Lin.radd _ _ _ _ q79 _ _ q417 _ _ q150 rfl
     have q419 := Tropic.spot_intro Mist.kit q61 66 (Tropic.Op.sub Mist.kit q28 q58) 183 rfl rfl
     have q420 := Tropic.Lin.radd _ _ _ _ q419 _ _ q149 _ _ q129 (Tropic.Op.subRow Mist.kit q28 q58)
     have q421 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q152) _ q420
     have q422 := Tropic.spot_intro Mist.kit q61 65 (Tropic.Op.sub Mist.kit q28 q55) 183 rfl rfl
     have q423 := Tropic.Lin.radd _ _ _ _ q422 _ _ q157 _ _ q129 (Tropic.Op.subRow Mist.kit q28 q55)
     have q424 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q160) _ q423
     have q425 := Tropic.Lin.rzPlus _ _ _ q424 _ (Tropic.Lin.rzPlus _ _ _ q418 _ q421)
     have q426 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q411 _ q416) _ q425
     have q427 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q393 _ q399) _ (Tropic.Lin.rzPlus _ _ _ q408 _ q426)
     have q428 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 183 3)) (Tropic.Lin.ofGood _ _ _ q60 _ _ _ q65 q166) 2
     have q429 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q60 _ q427) _ q428
     have q430 := Tropic.Step.of_zero Mist.kit q13 false (Mist.Rule.log_mul _ _ _ rfl q214)
     have q431 := Tropic.Lin.ofGood Mist.kit q61 true q60 false q13 (Tropic.Pack.spot (Nat.pow 183 8)) (Tropic.spot_intro Mist.kit q61 8 q13 183 rfl rfl) q430
     have q432 := Tropic.Step.of_zero Mist.kit q18 false (Mist.Rule.log_mul _ _ _ rfl q229)
     have q433 := Tropic.Lin.ofGood Mist.kit q61 true q60 false q18 (Tropic.Pack.spot (Nat.pow 183 13)) q75 q432
     have q434 := Tropic.Lin.plus Mist.kit q61 true q60 (Tropic.Pack.spot (Nat.pow 183 8)) q431 (Tropic.Pack.spot (Nat.pow 183 13)) q433
     have q435 := Tropic.Step.of_zero Mist.kit q20 true (Mist.Rule.log_mul _ _ _ rfl q253)
     have q436 := Tropic.Lin.ofGood Mist.kit q61 true q60 true q20 (Tropic.Pack.spot (Nat.pow 183 18)) q232 q435
     have q437 := Tropic.Lin.ofGood Mist.kit q61 true q60 false q25 (Tropic.Pack.spot (Nat.pow 183 22)) q88 (Tropic.Step.of_zero Mist.kit q25 false q260)
     have q438 := Tropic.Lin.plus Mist.kit q61 true q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 18))) q436 (Tropic.Pack.spot (Nat.pow 183 22)) q437
     have q439 := Tropic.Step.of_zero Mist.kit q35 true (Mist.Rule.log_mul _ _ _ rfl q271)
     have q440 := Tropic.Lin.ofGood Mist.kit q61 true q60 true q35 (Tropic.Pack.spot (Nat.pow 183 29)) q106 q439
     have q441 := Tropic.Step.of_zero Mist.kit q38 true (Mist.Rule.log_mul _ _ _ rfl q273)
     have q442 := Tropic.Lin.ofGood Mist.kit q61 true q60 true q38 (Tropic.Pack.spot (Nat.pow 183 32)) q100 q441
     have q443 := Tropic.Step.of_zero Mist.kit q42 false (Mist.Rule.log_mul _ _ _ rfl q289)
     have q444 := Tropic.Lin.ofGood Mist.kit q61 true q60 false q42 (Tropic.Pack.spot (Nat.pow 183 37)) q276 q443
     have q445 := Tropic.Lin.times Mist.kit q61 true q60 (Tropic.Pack.spot (Nat.pow 183 37)) q444 2
     have q446 := Tropic.Lin.plus Mist.kit q61 true q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 32))) q442 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 37)) 2) q445
     have q447 := Tropic.Lin.plus Mist.kit q61 true q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 29))) q440 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 32))) (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 183 37)) 2)) q446
     have q448 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q429 _ q434) _ (Tropic.Lin.plus _ _ _ _ _ q438 _ q447)
     have q449 := Tropic.Lin.ofGood Mist.kit q61 true q60 true q47 (Tropic.Pack.spot (Nat.pow 183 42)) q116 (Tropic.Step.of_zero Mist.kit q47 true q306)
     have q456 := fun (q450 : Tropic.Good Mist.kit true true q45) => have q451 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) (Mist.Rule.bridge_nn q27 q45 true q187 q450) :); have q452 := (@Iff.mpr (Tropic.Good Mist.kit false false q6)
       (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q451) :); have q453 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q171 q452) :); have q454 := (Iff.mp
       (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q453) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q454) :)
     have q457 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q45 C)) (Tropic.Op.leSub Mist.kit q45 C) (@And.right _ _ hb)
     have q458 := Tropic.Lin.ofGood _ _ true q60 true _ _ q405 (Mist.Rule.bridge_lr q45 C false q457 q456)
     have q459 := Tropic.Lin.plus Mist.kit q61 true q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 42))) q449 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 62))) q458
     have q460 := Tropic.Step.of_zero Mist.kit q50 true (Mist.Rule.log_mul _ _ _ rfl q324)
     have q461 := Tropic.Lin.ofGood Mist.kit q61 true q60 true q50 (Tropic.Pack.spot (Nat.pow 183 46)) q122 q460
     have q462 := Tropic.Lin.times Mist.kit q61 true q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 46))) q461 2
     have q469 := fun (q463 : Tropic.Good Mist.kit true true q48) => have q464 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) (Mist.Rule.bridge_nn q27 q48 true q206 q463) :); have q465 := (@Iff.mpr (Tropic.Good Mist.kit false false q6)
       (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q464) :); have q466 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q171 q465) :); have q467 := (Iff.mp
       (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q466) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q467) :)
     have q470 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q48 C)) (Tropic.Op.leSub Mist.kit q48 C) (@And.right _ _ (@bound X w C wt H a))
     have q471 := Tropic.Lin.ofGood _ _ true q60 true _ _ (@Tropic.spot_intro _ q61 63 _ 183 rfl rfl) (Mist.Rule.bridge_lr q48 C false q470 q469)
     have q472 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 63))) q471 2
     have q473 := Tropic.Step.of_zero Mist.kit q53 true (Mist.Rule.log_mul _ _ _ rfl q336)
     have q474 := Tropic.Lin.ofGood Mist.kit q61 true q60 true q53 (Tropic.Pack.spot (Nat.pow 183 50)) q137 q473
     have q475 := Tropic.Lin.times Mist.kit q61 true q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 50))) q474 2
     have q476 := Tropic.Lin.plus _ _ _ _ _ q462 _ (Tropic.Lin.plus _ _ _ _ _ q472 _ q475)
     have q483 := fun (q477 : Tropic.Good Mist.kit true true q51) => have q478 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) (Mist.Rule.bridge_nn q27 q51 true q221 q477) :); have q479 := (@Iff.mpr (Tropic.Good Mist.kit false false q6)
       (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q478) :); have q480 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q171 q479) :); have q481 := (Iff.mp
       (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q480) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q481) :)
     have q484 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q51 C)) (Tropic.Op.leSub Mist.kit q51 C) (@And.right _ _ (@bound X w C wt H b))
     have q485 := Tropic.Lin.ofGood _ _ true q60 true _ _ (@Tropic.spot_intro _ q61 64 _ 183 rfl rfl) (Mist.Rule.bridge_lr q51 C false q484 q483)
     have q486 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 64))) q485 2
     have q487 := Tropic.Step.of_zero Mist.kit q56 false (Mist.Rule.log_mul _ _ _ rfl q349)
     have q488 := Tropic.Lin.ofGood Mist.kit q61 true q60 false q56 (Tropic.Pack.spot (Nat.pow 183 54)) q156 q487
     have q489 := Tropic.Lin.plus Mist.kit q61 true q60 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 64))) 2) q486 (Tropic.Pack.spot (Nat.pow 183 54)) q488
     have q490 := Tropic.Step.of_zero Mist.kit q59 false (Mist.Rule.log_mul _ _ _ rfl q368)
     have q491 := Tropic.Lin.ofGood Mist.kit q61 true q60 false q59 (Tropic.Pack.spot (Nat.pow 183 58)) q148 q490
     have q492 := Tropic.Lin.ofGood _ _ true q60 true _ _ q419 (Mist.Rule.bridge_lr q27 q57 false q245 q314)
     have q493 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 183 58)) q491 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 66))) q492
     have q494 := Tropic.Lin.ofGood _ _ true q60 true _ _ q422 (Mist.Rule.bridge_lr q27 q54 false q235 q314)
     have q495 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 65))) q494 _ q493
     have q496 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q459 _ q476) _ (Tropic.Lin.plus _ _ _ _ _ q489 _ q495)
     have q498 := fun (q389 : ¬Tropic.Good Mist.kit true true q60) => Tropic.Lin.finish Mist.kit q61 true q60 true (Tropic.Pack.spot (Nat.pow 183 61)) q390 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 183 1)) 7))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 5)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 6)) (Tropic.Pack.spot (Nat.pow 183 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 8))
       (Tropic.Pack.spot (Nat.pow 183 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 10)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 11)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 9)) (Tropic.Pack.spot (Nat.pow 183 10))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 183 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 13)) (Tropic.Pack.spot (Nat.pow 183 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 12)))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 15)) (Tropic.Pack.spot (Nat.pow 183 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 17))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 18)) (Tropic.Pack.spot (Nat.pow 183 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 17)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 20)) (Tropic.Pack.spot (Nat.pow 183 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 183 14)) (Tropic.Pack.spot (Nat.pow 183 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 22))
       (Tropic.Pack.spot (Nat.pow 183 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 21))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 61)) (Tropic.Pack.spot (Nat.pow 183 0)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 23))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 25)) (Tropic.Pack.spot (Nat.pow 183 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 3)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 26)) (Tropic.Pack.spot (Nat.pow 183 27))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 183 28)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 29)) (Tropic.Pack.spot (Nat.pow 183 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 28)))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 6)) (Tropic.Pack.spot (Nat.pow 183 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 31))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 183 32)) (Tropic.Pack.spot (Nat.pow 183 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 31))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 34)) (Tropic.Pack.spot (Nat.pow 183 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 36)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 37)) (Tropic.Pack.spot (Nat.pow 183 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 36))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 183 39)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 38)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 40)) (Tropic.Pack.spot (Nat.pow 183 39)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 33)) (Tropic.Pack.spot (Nat.pow 183 40)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 41))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 42)) (Tropic.Pack.spot (Nat.pow 183 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 41)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 62)) (Tropic.Pack.spot (Nat.pow 183 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 43)))) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 5)) (Tropic.Pack.spot (Nat.pow 183 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 45))))) 2) (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 46)) (Tropic.Pack.spot (Nat.pow 183 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 45)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 63)) (Tropic.Pack.spot (Nat.pow 183 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 47)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 11)) (Tropic.Pack.spot (Nat.pow 183 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 49))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 183 50)) (Tropic.Pack.spot (Nat.pow 183 51))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 49)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 183 64)) (Tropic.Pack.spot (Nat.pow 183 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 51)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 15)) (Tropic.Pack.spot (Nat.pow 183 26)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 53))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 54)) (Tropic.Pack.spot (Nat.pow 183 55)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 53))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 65)) (Tropic.Pack.spot (Nat.pow 183 55))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 25)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 16)) (Tropic.Pack.spot (Nat.pow 183 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 57)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 58)) (Tropic.Pack.spot (Nat.pow 183 59))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 57))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 183 66)) (Tropic.Pack.spot (Nat.pow 183 59))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 25)))))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 3)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 8))
       (Tropic.Pack.spot (Nat.pow 183 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 18))) (Tropic.Pack.spot (Nat.pow 183 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 183 29))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 32))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 37)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 183 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 62)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 46))) 2) (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 63))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 50))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 183 64))) 2) (Tropic.Pack.spot (Nat.pow 183 54))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 65))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 58)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 183 66)))))))) (Tropic.Lin.plus _ _ _ _ _ q448 _ q496) 0 (@Tropic.checked _ q61 _ 183 rfl rfl) q389
     have q500 := fun (q384 : ¬Tropic.Good Mist.kit true true q385) => Mist.Rule.bridge_s _ _ false q384 q388 (Classical.byContradiction q498)
     have q501 := @Iff.mpr _ (Tropic.Good Mist.kit true true q385) (Tropic.Op.leSub Mist.kit q23 q6) (Classical.byContradiction q500)
     have q505 := Tropic.Step.prod_sign Mist.kit q2 q9 q11 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.pow_even Mist.kit (wt a) q9 1 rfl)
     have q506 := Tropic.Step.prod_sign _ _ _ _ rfl false false q505 (Tropic.Step.pow_even Mist.kit (wt b) q14 1 rfl)
     have q507 := Tropic.Step.inv_good Mist.kit q19 q21 (@Eq.refl ℝ q21) true false
     have q510 := @Iff.mp (1 ≤ q29) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q176 q29)) (Tropic.Op.leSub Mist.kit q176 q29) (PV.one_le_size X.toPV w (a + b))
     have q512 := fun (q509 : ¬Tropic.Good Mist.kit true false q29) => have q511 := (Mist.Rule.bridge_nn q176 q29 true q510 (Tropic.Step.sign_cover _ _ q509) :); (Tropic.Step.pos_one _ q511 :)
     have q519 := fun (q508 : ¬Tropic.Good Mist.kit true false q3) => have q513 := (Tropic.Step.prod_sign _ q3 _ q54 rfl true _ (Tropic.Step.sign_cover _ _ q508) (Classical.byContradiction q512) :); have q514 := (Tropic.Step.sign_zero _ _
       (Iff.mpr q173 q181) (Mist.Rule.bridge_nn q27 q54 true q235 q513) :); have q515 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl)
       (Iff.mp q172 q514) :); have q516 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q171 q515) :); have q517 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q516) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q517) :)
     have q530 := fun (q521 : ¬Tropic.Good Mist.kit true false q31) => have q522 := (Tropic.Step.prod_sign _ _ q31 q33 rfl _ true (Classical.byContradiction q512) (Tropic.Step.sign_cover _ _ q521) :);
       have q523 := (Tropic.Step.prod_sign _ q2 _ q36 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q522 :); have q524 := (Tropic.Step.prod_sign _ _ _ q45 (Tropic.Op.divRow Mist.kit q36 q43) true _ q523 q185 :);
       have q525 := (Tropic.Step.sign_zero _ _ (Iff.mpr q173 q181) (Mist.Rule.bridge_nn q27 q45 true q187 q524) :); have q526 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C)
       (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl) (Iff.mp q172 q525) :); have q527 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q171 q526) :); have q528 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true)
       (Iff.mp q170 q527) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q528) :)
     have q537 := fun (q520 : ¬Tropic.Good Mist.kit true false q4) => have q531 := (Tropic.Step.prod_sign _ q4 _ q57 rfl true _ (Tropic.Step.sign_cover _ _ q520) (Classical.byContradiction q530) :); have q532 := (Tropic.Step.sign_zero _ _
       (Iff.mpr q173 q181) (Mist.Rule.bridge_nn q27 q57 true q245 q531) :); have q533 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q6 6 rfl)
       (Iff.mp q172 q532) :); have q534 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q171 q533) :); have q535 := (Iff.mp (Tropic.Step.pow_odd Mist.kit C q6 3 rfl true) (Iff.mp q170 q534) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q176 C true q177 q535) :)
     have q538 := Tropic.Step.prod_sign _ _ _ q19 rfl _ _ (Classical.byContradiction q519) (Classical.byContradiction q537)
     have q539 := Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q16 q19) false _ q506 (Iff.mpr q507 q538)
     have q541 := fun (q504 : Tropic.Good Mist.kit true true q23) => Tropic.Step.prod_nz Mist.kit q16 q21 q23 (Tropic.Op.divRow Mist.kit q16 q19) q229 q258 (Tropic.Step.sign_zero _ _ q539 q504)
     have q543 := fun (q1 : (¬((C ^ 7)⁻¹ ≤ q5 ∧ q5 ≤ C ^ 7) :)) => have q503 := (fun (q382 : Tropic.Good Mist.kit true true q383) => have q502 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q383) (Tropic.Op.leSub Mist.kit q7 q23) q382 :);
       (q1 (And.intro q502 q501) :) :); (Tropic.Lin.finish Mist.kit q61 true q26 true (Tropic.Pack.spot (Nat.pow 183 24)) (@Tropic.spot_intro _ _ 24 _ 183 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 0)) 1) (Tropic.Pack.swap
                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 1)) 7))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 2)) (Tropic.Pack.spot (Nat.pow 183 0)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 183 5)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 6)) (Tropic.Pack.spot (Nat.pow 183 4))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 183 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 8)) (Tropic.Pack.spot (Nat.pow 183 9)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 7)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                           (Nat.pow 183 11)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 9)) (Tropic.Pack.spot (Nat.pow 183 10))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 183 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 13)) (Tropic.Pack.spot (Nat.pow 183 14))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 183 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 15)) (Tropic.Pack.spot (Nat.pow 183 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 183 17)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 18)) (Tropic.Pack.spot
                                           (Nat.pow 183 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 20)) (Tropic.Pack.spot (Nat.pow 183 19)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 14)) (Tropic.Pack.spot
                                           (Nat.pow 183 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 22)) (Tropic.Pack.spot
                                           (Nat.pow 183 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 24)) (Tropic.Pack.spot
                                           (Nat.pow 183 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 2)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 183 25)) (Tropic.Pack.spot (Nat.pow 183 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 3)))) 5) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 26))
                                           (Tropic.Pack.spot (Nat.pow 183 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 28))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 183 29)) (Tropic.Pack.spot (Nat.pow 183 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 183 6)) (Tropic.Pack.spot (Nat.pow 183 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 31)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 183 32)) (Tropic.Pack.spot (Nat.pow 183 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 31)))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 34)) (Tropic.Pack.spot (Nat.pow 183 35))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 183 36))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 37)) (Tropic.Pack.spot (Nat.pow 183 38))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 183 36)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 39)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 38)) 2)))
                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 40)) (Tropic.Pack.spot (Nat.pow 183 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 3)))))))
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 33)) (Tropic.Pack.spot (Nat.pow 183 40))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 183 41)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 42)) (Tropic.Pack.spot (Nat.pow 183 43))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 183 41)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 44)) (Tropic.Pack.spot (Nat.pow 183 43))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 183 25)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 5)) (Tropic.Pack.spot (Nat.pow 183 34))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 183 45)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 46)) (Tropic.Pack.spot (Nat.pow 183 47)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 45))))) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 183 48)) (Tropic.Pack.spot (Nat.pow 183 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 25)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 183 11)) (Tropic.Pack.spot (Nat.pow 183 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 49)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 50)) (Tropic.Pack.spot (Nat.pow 183 51))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 49))))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 52)) (Tropic.Pack.spot (Nat.pow 183 51))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 25)))) 2) (Tropic.Pack.swap
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 15)) (Tropic.Pack.spot (Nat.pow 183 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 53)))))))) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 54)) (Tropic.Pack.spot (Nat.pow 183 55))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 53))))
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 56)) (Tropic.Pack.spot (Nat.pow 183 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 55))))) (Tropic.Pack.plus
                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 16)) (Tropic.Pack.spot (Nat.pow 183 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 57)))))
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 58)) (Tropic.Pack.spot (Nat.pow 183 59))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 57))))
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 60)) (Tropic.Pack.spot (Nat.pow 183 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 59)))))))))) (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 183 3)) 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 13))))) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 183 29)) (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 183 32)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 37))) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 183 42)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 44)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 46)) 2) (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 48))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 183 50)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 183 52))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 54)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 56))) (Tropic.Pack.plus
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 58))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 183 60)))))))) (Tropic.Lin.plus _ _ _ _ _ q294 _ q381) 0 (@Tropic.checked _ q61 _ 183 rfl rfl)
                                           (Mist.Rule.bridge_s q7 q23 false q503 q541) :)
     exact Classical.byContradiction q543)
  · rintro ⟨a, b⟩
    simp only [← smul_add, ← smul_sub]
    have e := congrArg w.v (X.para_zsmul 2 a b)
    rw [show (2 : ℤ).natAbs ^ 2 = 4 from rfl] at e
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := @AV.para X (@HSMul.hSMul ℤ X.pts X.pts _ 2 a) (@HSMul.hSMul ℤ X.pts X.pts _ 2 b)
     let q3 := DFunLike.coe (World.v w) q2
     let q4 := @wt (@HSMul.hSMul ℤ X.pts X.pts _ 2 a)
     let q5 := @wt (@HSMul.hSMul ℤ X.pts X.pts _ 2 b)
     let q6 := @wt (@HSMul.hSMul ℤ X.pts X.pts _ 2 (a + b))
     let q7 := a - b
     let q8 := @wt (@HSMul.hSMul ℤ X.pts X.pts _ 2 q7)
     let q9 := DFunLike.coe (World.v w) (AV.para X a b)
     let q10 := wt (a + b)
     let q11 := wt q7
     let q12 : ℝ := Tropic.Op.pow Mist.kit q4 2
     let q13 := Real.log q3
     let q14 : ℝ := Tropic.Op.mul Mist.kit q3 q12
     let q15 := Real.log q14
     let q16 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13 (Real.log q12)) q15
     let q17 : ℝ := Tropic.Op.pow Mist.kit q5 2
     let q18 : ℝ := Tropic.Op.mul Mist.kit q14 q17
     let q19 := Real.log q18
     let q20 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q15 (Real.log q17)) q19
     let q21 : ℝ := Tropic.Op.mul Mist.kit q6 q8
     let q22 : ℝ := Tropic.Op.inv Mist.kit q21
     let q23 : ℝ := Tropic.Op.div Mist.kit q18 q21
     let q24 := Real.log q23
     let q25 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q19 (Real.log q22)) q24
     let q26 : ℝ := Tropic.Op.mul Mist.kit q9 (Tropic.Op.pow Mist.kit (wt a) 2)
     let q27 := Real.log q26
     let q28 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.pow Mist.kit (wt a) 2))) q27
     let q29 : ℝ := Tropic.Op.mul Mist.kit q26 (Tropic.Op.pow Mist.kit (wt b) 2)
     let q30 := Real.log q29
     let q31 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q27 (Real.log (Tropic.Op.pow Mist.kit (wt b) 2))) q30
     let q32 : ℝ := Tropic.Op.mul Mist.kit q10 q11
     let q33 : ℝ := Tropic.Op.inv Mist.kit q32
     let q34 : ℝ := Tropic.Op.div Mist.kit q29 q32
     let q35 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q30 (Real.log q33)) (Real.log q34)
     let q36 : ℝ := Tropic.Op.pow Mist.kit q34 4
     let q37 : ℝ := Tropic.Op.sub Mist.kit q24 (Real.log q36)
     let q38 := q2 * normer X 2 a ^ 2
     let q39 := DFunLike.coe (World.v w) (q38 * normer X 2 b ^ 2)
     let q40 := AV.para X a b ^ 4 * normer X 2 (a + b)
     let q41 := DFunLike.coe (World.v w) (q40 * normer X 2 q7)
     let q42 : ℝ := Tropic.Op.pow Mist.kit (wt a) 4
     let q43 := DFunLike.coe (World.v w) (normer X 2 a)
     let q44 : ℝ := Tropic.Op.mul Mist.kit q43 q42
     let q45 : ℝ := Tropic.Op.pow Mist.kit (wt b) 4
     let q46 := DFunLike.coe (World.v w) (normer X 2 b)
     let q47 : ℝ := Tropic.Op.mul Mist.kit q46 q45
     let q48 : ℝ := Tropic.Op.pow Mist.kit q10 4
     let q49 := DFunLike.coe (World.v w) (normer X 2 (a + b))
     let q50 := Real.log q49
     let q51 : ℝ := Tropic.Op.mul Mist.kit q49 q48
     let q52 : ℝ := Tropic.Op.pow Mist.kit q11 4
     let q53 := DFunLike.coe (World.v w) (normer X 2 q7)
     let q54 := Real.log q53
     let q55 : ℝ := Tropic.Op.mul Mist.kit q53 q52
     let q56 := DFunLike.coe (World.v w) q38
     let q57 := DFunLike.coe (World.v w) (normer X 2 b ^ 2)
     let q58 : ℝ := Tropic.Op.mul Mist.kit q56 q57
     let q59 := DFunLike.coe (World.v w) q40
     let q60 : ℝ := Tropic.Op.mul Mist.kit q59 q53
     let q61 := DFunLike.coe (World.v w) (normer X 2 a ^ 2)
     let q62 : ℝ := Tropic.Op.mul Mist.kit q3 q61
     let q63 : ℝ := Tropic.Op.pow Mist.kit q46 2
     let q64 := DFunLike.coe (World.v w) (AV.para X a b ^ 4)
     let q65 : ℝ := Tropic.Op.mul Mist.kit q64 q49
     let q66 : ℝ := Tropic.Op.pow Mist.kit q43 2
     let q67 : (Tropic.Basis Mist.kit) := { base := 337, env := Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q12)
                                              fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q13) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q13 (Real.log q12)) fun h => q16))) (Tropic.fork Mist.kit 6
                                              (Tropic.fork Mist.kit 5 (fun h => q15) fun h => Real.log q17) (Tropic.fork Mist.kit 7 (fun h => Real.log q5) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit q15 (Real.log q17)) fun h =>
                                              q20)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q19) fun h => Real.log q6) (Tropic.fork Mist.kit 12 (fun h => Real.log q8) (Tropic.fork Mist.kit 13
                                              (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q8)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q8)) (Real.log q21)))) (Tropic.fork Mist.kit 17
                                              (Tropic.fork Mist.kit 15 (fun h => Real.log q21) (Tropic.fork Mist.kit 16 (fun h => Real.log q22) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 18 (fun h =>
                                              Tropic.Op.add Mist.kit q19 (Real.log q22)) (Tropic.fork Mist.kit 19 (fun h => q25) fun h => q24))))) (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 22
                                              (Tropic.fork Mist.kit 21 (fun h => Real.log (Tropic.Op.pow Mist.kit (wt a) 2)) fun h => Real.log (wt a)) (Tropic.fork Mist.kit 23 (fun h => Real.log q9) (Tropic.fork Mist.kit 24 (fun h =>
                                              Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.pow Mist.kit (wt a) 2))) fun h => q28))) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 26 (fun h => q27) fun h => Real.log
                                              (Tropic.Op.pow Mist.kit (wt b) 2)) (Tropic.fork Mist.kit 28 (fun h => Real.log (wt b)) (Tropic.fork Mist.kit 29 (fun h => Tropic.Op.add Mist.kit q27 (Real.log (Tropic.Op.pow Mist.kit (wt b) 2)))
                                              fun h => q31)))) (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => q30) fun h => Real.log q10) (Tropic.fork Mist.kit 33 (fun h => Real.log q11)
                                              (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) (Real.log q32))))
                                              (Tropic.fork Mist.kit 38 (Tropic.fork Mist.kit 36 (fun h => Real.log q32) (Tropic.fork Mist.kit 37 (fun h => Real.log q33) fun h => Tropic.Op.add Mist.kit q30 (Real.log q33)))
                                              (Tropic.fork Mist.kit 39 (fun h => q35) (Tropic.fork Mist.kit 40 (fun h => Real.log q34) fun h => Real.log q36)))))) (Tropic.fork Mist.kit 62 (Tropic.fork Mist.kit 51 (Tropic.fork Mist.kit 46
       (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 42 (fun h => q37) fun h => Real.log q39) (Tropic.fork Mist.kit 44 (fun h => Real.log q41) (Tropic.fork Mist.kit 45 (fun h => Real.log q42) fun h => Real.log q43)))
       (Tropic.fork Mist.kit 48 (Tropic.fork Mist.kit 47 (fun h => Tropic.Op.add Mist.kit (Real.log q43) (Real.log q42)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q43) (Real.log q42)) (Real.log q44))
       (Tropic.fork Mist.kit 49 (fun h => Real.log q44) (Tropic.fork Mist.kit 50 (fun h => Real.log q45) fun h => Real.log q46)))) (Tropic.fork Mist.kit 56 (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => Tropic.Op.add Mist.kit
       (Real.log q46) (Real.log q45)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q46) (Real.log q45)) (Real.log q47)) (Tropic.fork Mist.kit 54 (fun h => Real.log q47) (Tropic.fork Mist.kit 55 (fun h => Real.log q48)
       fun h => q50))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 57 (fun h => Tropic.Op.add Mist.kit q50 (Real.log q48)) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q50 (Real.log q48))
       (Real.log q51)) fun h => Real.log q51)) (Tropic.fork Mist.kit 60 (fun h => Real.log q52) (Tropic.fork Mist.kit 61 (fun h => q54) fun h => Tropic.Op.add Mist.kit q54 (Real.log q52)))))) (Tropic.fork Mist.kit 73
       (Tropic.fork Mist.kit 67 (Tropic.fork Mist.kit 64 (Tropic.fork Mist.kit 63 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q54 (Real.log q52)) (Real.log q55)) fun h => Real.log q55) (Tropic.fork Mist.kit 65 (fun h =>
       Real.log q56) (Tropic.fork Mist.kit 66 (fun h => Real.log q57) fun h => Tropic.Op.add Mist.kit (Real.log q56) (Real.log q57)))) (Tropic.fork Mist.kit 70 (Tropic.fork Mist.kit 68 (fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q56) (Real.log q57)) (Real.log q58)) (Tropic.fork Mist.kit 69 (fun h => Real.log q58) fun h => Real.log q59)) (Tropic.fork Mist.kit 71 (fun h => Tropic.Op.add Mist.kit (Real.log q59) q54)
       (Tropic.fork Mist.kit 72 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q59) q54) (Real.log q60)) fun h => Real.log q60)))) (Tropic.fork Mist.kit 78 (Tropic.fork Mist.kit 75 (Tropic.fork Mist.kit 74 (fun h =>
       Real.log q61) fun h => Tropic.Op.add Mist.kit q13 (Real.log q61)) (Tropic.fork Mist.kit 76 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13 (Real.log q61)) (Real.log q62)) (Tropic.fork Mist.kit 77 (fun h => Real.log q62)
       fun h => Real.log q63))) (Tropic.fork Mist.kit 81 (Tropic.fork Mist.kit 79 (fun h => Real.log q64) (Tropic.fork Mist.kit 80 (fun h => Tropic.Op.add Mist.kit (Real.log q64) q50) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q64) q50) (Real.log q65))) (Tropic.fork Mist.kit 82 (fun h => Real.log q65) (Tropic.fork Mist.kit 83 (fun h => Real.log q66) fun h => Real.log (Tropic.Op.pow Mist.kit q9 4))))))) }
     have q68 := Tropic.spot_intro Mist.kit q67 0 (Real.log q12) 337 rfl rfl
     have q69 := Tropic.spot_intro Mist.kit q67 3 (Tropic.Op.add Mist.kit q13 (Real.log q12)) 337 rfl rfl
     have q70 := @Eq.refl ℝ (Tropic.Op.add Mist.kit q13 (Real.log q12))
     have q71 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q67 2 q13 337 rfl rfl) _ _ q68 _ _ q69 q70
     have q72 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q13 (Real.log q12)) q15
     have q73 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q67 4 q16 337 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q67 5 q15 337 rfl rfl) _ _ q69 q72
     have q74 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q71) _ q73
     have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 337 rfl rfl) 1 2 (@Mist.Rule.log_pow q4 2)) _ q74
     have q76 := Tropic.spot_intro Mist.kit q67 6 (Real.log q17) 337 rfl rfl
     have q77 := Tropic.spot_intro Mist.kit q67 7 (Real.log q5) 337 rfl rfl
     have q78 := Tropic.Lin.rscale _ _ _ _ q76 _ _ q77 _ _ (Mist.Rule.log_pow q5 2)
     have q79 := Tropic.Lin.rzPlus _ _ _ q78 _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 q15 _ (Tropic.spot_intro Mist.kit q67 5 q15 337 rfl rfl) _ _ q76 _ _ (@Tropic.spot_intro _ q67 8 _ 337 rfl rfl) rfl))
     have q80 := Tropic.spot_intro Mist.kit q67 10 q19 337 rfl rfl
     have q81 := Tropic.spot_intro Mist.kit q67 8 (Tropic.Op.add Mist.kit q15 (Real.log q17)) 337 rfl rfl
     have q82 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q15 (Real.log q17)) q19
     have q83 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q67 9 q20 337 rfl rfl) _ _ q80 _ _ q81 q82
     have q84 := Tropic.spot_intro Mist.kit q67 11 (Real.log q6) 337 rfl rfl
     have q85 := Tropic.spot_intro Mist.kit q67 12 (Real.log q8) 337 rfl rfl
     have q86 := Tropic.Lin.radd _ _ _ _ q84 _ _ q85 _ _ (@Tropic.spot_intro _ q67 13 _ 337 rfl rfl) rfl
     have q87 := Tropic.Lin.rzPlus _ _ _ q79 _ (Tropic.Lin.rzPlus _ _ _ q83 _ q86)
     have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 16 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 15 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 17 _ 337 rfl rfl) (@Mist.Rule.log_inv q21)) _
       (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 q19 _ q80 _ _ (@Tropic.spot_intro _ q67 16 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 18 _ 337 rfl rfl) rfl))
     have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 14 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 15 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 13 _ 337 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q88
     have q90 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 21 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 22 _ 337 rfl rfl) 1 2 (@Mist.Rule.log_pow _ 2))) 4
     have q91 := Tropic.spot_intro Mist.kit q67 19 q25 337 rfl rfl
     have q92 := Tropic.spot_intro Mist.kit q67 20 q24 337 rfl rfl
     have q93 := Tropic.spot_intro Mist.kit q67 18 (Tropic.Op.add Mist.kit q19 (Real.log q22)) 337 rfl rfl
     have q94 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q19 (Real.log q22)) q24
     have q95 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q91 _ _ q92 _ _ q93 q94) _ q90
     have q96 := Tropic.spot_intro Mist.kit q67 25 q28 337 rfl rfl
     have q97 := Tropic.spot_intro Mist.kit q67 26 q27 337 rfl rfl
     have q98 := Tropic.spot_intro Mist.kit q67 24 (Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.pow Mist.kit (wt a) 2))) 337 rfl rfl
     have q99 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.pow Mist.kit (wt a) 2))) q27
     have q100 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q96 _ _ q97 _ _ q98 q99)
     have q101 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 23 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 21 _ 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 24 _ 337 rfl rfl) rfl) 4) _ (Tropic.Lin.rzTimes _ _ _ q100 4)
     have q102 := Tropic.Lin.rzPlus _ _ _ q89 _ (Tropic.Lin.rzPlus _ _ _ q95 _ q101)
     have q103 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q75 _ q87) _ q102
     have q104 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 27 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 28 _ 337 rfl rfl) 1 2 (@Mist.Rule.log_pow _ 2))) 4
     have q105 := Tropic.spot_intro Mist.kit q67 30 q31 337 rfl rfl
     have q106 := Tropic.spot_intro Mist.kit q67 31 q30 337 rfl rfl
     have q107 := Tropic.spot_intro Mist.kit q67 29 (Tropic.Op.add Mist.kit q27 (Real.log (Tropic.Op.pow Mist.kit (wt b) 2))) 337 rfl rfl
     have q108 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q27 (Real.log (Tropic.Op.pow Mist.kit (wt b) 2))) q30
     have q109 := Tropic.Lin.radd _ _ _ _ q105 _ _ q106 _ _ q107 q108
     have q110 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q109) 4
     have q111 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q67 _ (@Tropic.Lin.radd _ q67 q27 _ q97 _ _ (@Tropic.spot_intro _ q67 27 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 29 _ 337 rfl rfl) rfl) 4) _ q110
     have q112 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 32 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 33 _ 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 34 _ 337 rfl rfl) rfl)) 4
     have q113 := Tropic.Lin.rzPlus _ _ _ q112 _ (@Tropic.Lin.rzTimes _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 35 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 36 _ 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 34 _ 337 rfl rfl) (@Tropic.Op.subRow _ _ _)) 4)
     have q114 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 37 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 36 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 17 _ 337 rfl rfl)
       (@Mist.Rule.log_inv q32))) 4
     have q115 := Tropic.Lin.rzPlus _ _ _ q114 _ (@Tropic.Lin.rzTimes _ q67 _ (@Tropic.Lin.radd _ q67 q30 _ q106 _ _ (@Tropic.spot_intro _ q67 37 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 38 _ 337 rfl rfl) rfl) 4)
     have q116 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q104 _ q111) _ (Tropic.Lin.rzPlus _ _ _ q113 _ q115)
     have q117 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 q35 _ (@Tropic.spot_intro _ q67 39 q35 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 40 _ 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 38 _ 337 rfl rfl) (@Tropic.Op.subRow _ _ _))) 4
     have q118 := Tropic.Lin.rzPlus _ _ _ q117 _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 41 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 40 _ 337 rfl rfl) 1 4 (@Mist.Rule.log_pow q34 4)))
     have q119 := Tropic.spot_intro Mist.kit q67 42 q37 337 rfl rfl
     have q120 := Tropic.spot_intro Mist.kit q67 41 (Real.log q36) 337 rfl rfl
     have q121 := Tropic.Lin.radd _ _ _ _ q119 _ _ q120 _ _ q92 (Tropic.Op.subRow Mist.kit q24 (Real.log q36))
     have q122 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q67 43 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 44 _ 337 rfl rfl) (Mist.Rule.eq_log _ _ e)
     have q123 := Tropic.Lin.rzPlus _ _ _ q118 _ (Tropic.Lin.rzPlus _ _ _ q121 _ q122)
     have q124 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 46 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 45 _ 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 47 _ 337 rfl rfl) rfl)) 2
     have q125 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q67 _ (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 45 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 22 _ 337 rfl rfl) 1 4 (@Mist.Rule.log_pow _ 4)) 2) _ q124
     have q126 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 49 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 1 _ 337 rfl rfl) (@Mist.Rule.eq_log q44 q4 (@dup X w C wt H a)))
     have q127 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 48 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 49 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 47 _ 337 rfl rfl)
       (@Tropic.Op.subRow _ _ _)) 2) _ (Tropic.Lin.rzTimes _ _ _ q126 2)
     have q128 := Tropic.Lin.rzPlus _ _ _ q123 _ (Tropic.Lin.rzPlus _ _ _ q125 _ q127)
     have q129 := Tropic.Lin.rzPlus _ _ _ q103 _ (Tropic.Lin.rzPlus _ _ _ q116 _ q128)
     have q130 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 51 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 50 _ 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 52 _ 337 rfl rfl) rfl)) 2
     have q131 := Tropic.Lin.rzPlus _ _ _ q130 _ (@Tropic.Lin.rzTimes _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 53 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 54 _ 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 52 _ 337 rfl rfl) (@Tropic.Op.subRow _ _ _)) 2)
     have q132 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q67 _ (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 50 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 28 _ 337 rfl rfl) 1 4 (@Mist.Rule.log_pow _ 4)) 2) _ q131
     have q133 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 54 _ 337 rfl rfl) _ _ q77 (@Mist.Rule.eq_log q47 q5 (@dup X w C wt H b)))
     have q134 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q133 2) _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 55 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 32 _ 337 rfl rfl) 1 4
       (@Mist.Rule.log_pow q10 4)))
     have q135 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q67 q50 _ (@Tropic.spot_intro _ q67 56 q50 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 55 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 57 _ 337 rfl rfl) rfl) _
       (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 58 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 59 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 57 _ 337 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q136 := Tropic.Lin.rzPlus _ _ _ q132 _ (Tropic.Lin.rzPlus _ _ _ q134 _ q135)
     have q137 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 59 _ 337 rfl rfl) _ _ q84 (@Mist.Rule.eq_log q51 q6 (@dup X w C wt H _))) _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.rscale _ q67 _ _
       (@Tropic.spot_intro _ q67 60 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 33 _ 337 rfl rfl) 1 4 (@Mist.Rule.log_pow q11 4)))
     have q138 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q67 q54 _ (@Tropic.spot_intro _ q67 61 q54 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 60 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 62 _ 337 rfl rfl) rfl) _
       (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 63 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 64 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 62 _ 337 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q139 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 64 _ 337 rfl rfl) _ _ q85 (@Mist.Rule.eq_log q55 q8 (@dup X w C wt H q7))) _ (@Tropic.Lin.radd _ q67 _ _
       (@Tropic.spot_intro _ q67 65 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 66 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 67 _ 337 rfl rfl) rfl)
     have q140 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 43 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 69 _ 337 rfl rfl) (@Mist.Rule.eq_log q39 q58 (@Mist.Abs.mul _ _ _ q38 _)))
     have q141 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 68 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 69 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 67 _ 337 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q140
     have q142 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q137 _ q138) _ (Tropic.Lin.rzPlus _ _ _ q139 _ q141)
     have q143 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 72 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 73 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 71 _ 337 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
       (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 44 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 73 _ 337 rfl rfl) (@Mist.Rule.eq_log q41 q60 (@Mist.Abs.mul _ _ _ q40 _)))
     have q144 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 70 _ 337 rfl rfl) q54 _ (@Tropic.spot_intro _ q67 61 q54 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 71 _ 337 rfl rfl) rfl)) _ q143
     have q145 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q67 q13 _ (Tropic.spot_intro Mist.kit q67 2 q13 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 74 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 75 _ 337 rfl rfl) rfl) _
       (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 76 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 77 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 75 _ 337 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q146 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 65 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 77 _ 337 rfl rfl) (@Mist.Rule.eq_log q56 q62 (@Mist.Abs.mul _ _ _ q2 _)))
     have q147 := Tropic.Lin.rzPlus _ _ _ q146 _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 78 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 51 _ 337 rfl rfl) 1 2 (@Mist.Rule.log_pow q46 2)))
     have q148 := Tropic.Lin.rzPlus _ _ _ q144 _ (Tropic.Lin.rzPlus _ _ _ q145 _ q147)
     have q149 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 66 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 78 _ 337 rfl rfl) (@Mist.Rule.eq_log q57 q63 (@Mist.Abs.pow _ _ _ _ _)))
     have q150 := Tropic.Lin.rzPlus _ _ _ q149 _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 79 _ 337 rfl rfl) q50 _ (@Tropic.spot_intro _ q67 56 q50 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 80 _ 337 rfl rfl) rfl))
     have q151 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 81 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 82 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 80 _ 337 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
       (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 70 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 82 _ 337 rfl rfl) (@Mist.Rule.eq_log q59 q65 (@Mist.Abs.mul _ _ _ _ _)))
     have q152 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 74 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 83 _ 337 rfl rfl) (@Mist.Rule.eq_log q61 q66 (@Mist.Abs.pow _ _ _ _ _)))
     have q153 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 83 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 46 _ 337 rfl rfl) 1 2 (@Mist.Rule.log_pow q43 2))) _ q152
     have q154 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 84 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 23 _ 337 rfl rfl) 1 4 (@Mist.Rule.log_pow q9 4)) _ (@Tropic.Lin.req _ q67 _ _
       (@Tropic.spot_intro _ q67 79 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 84 _ 337 rfl rfl) (@Mist.Rule.eq_log q64 _ (@Mist.Abs.pow _ _ _ _ _)))
     have q155 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q150 _ q151) _ (Tropic.Lin.rzPlus _ _ _ q153 _ q154)
     have q156 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q136 _ q142) _ (Tropic.Lin.rzPlus _ _ _ q148 _ q155)
     have q157 := Tropic.Lin.ofZero _ _ true q37 _ (Tropic.Lin.rzPlus _ _ _ q129 _ q156)
     have q158 := Tropic.spot_intro Mist.kit q67 17 (Tropic.Step.zero Mist.kit) 337 rfl rfl
     have q159 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q160 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 17))) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q158 q159) 3
     let q165 : ℝ := Tropic.Op.sub Mist.kit q23 q36
     have q167 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.rscale _ q67 _ _ q68 _ _ (@Tropic.spot_intro _ q67 1 _ 337 rfl rfl) 1 2 (@Mist.Rule.log_pow q4 2))) _ (@Tropic.Lin.rzPlus _ q67 _ q71 _
       (@Tropic.Lin.rzNeg _ q67 _ q73))
     have q168 := Tropic.Lin.rzPlus _ _ _ q167 _ (@Tropic.Lin.rzPlus _ q67 _ (@Tropic.Lin.rzPlus _ q67 _ (@Tropic.Lin.rzNeg _ q67 _ q78) _ (@Tropic.Lin.radd _ q67 q15 _
       (Tropic.spot_intro Mist.kit q67 5 q15 337 rfl rfl) _ _ q76 _ _ q81 rfl)) _ (@Tropic.Lin.rzPlus _ q67 _ (@Tropic.Lin.rzNeg _ q67 _ q83) _ (@Tropic.Lin.rzNeg _ q67 _ q86)))
     have q169 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 16 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 15 _ 337 rfl rfl) _ _ q158 (@Mist.Rule.log_inv q21))) _
       (@Tropic.Lin.radd _ q67 q19 _ q80 _ _ (@Tropic.spot_intro _ q67 16 _ 337 rfl rfl) _ _ q93 rfl)
     have q170 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 14 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 15 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 13 _ 337 rfl rfl)
       (@Tropic.Op.subRow _ _ _)) _ q169
     have q171 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (Tropic.Lin.radd _ _ _ _ q91 _ _ q92 _ _ q93 q94)) _ (@Tropic.Lin.rzTimes _ q67 _ (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 21 _ 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 22 _ 337 rfl rfl) 1 2 (@Mist.Rule.log_pow _ 2)) 4)
     have q172 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 23 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 21 _ 337 rfl rfl) _ _ q98 rfl)) 4
     have q173 := Tropic.Lin.rzPlus _ _ _ q172 _ (@Tropic.Lin.rzTimes _ q67 _ (Tropic.Lin.radd _ _ _ _ q96 _ _ q97 _ _ q98 q99) 4)
     have q174 := Tropic.Lin.rzPlus _ _ _ q170 _ (Tropic.Lin.rzPlus _ _ _ q171 _ q173)
     have q175 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 q27 _ q97 _ _ (@Tropic.spot_intro _ q67 27 _ 337 rfl rfl) _ _ q107 rfl)) 4
     have q176 := Tropic.Lin.rzPlus _ _ _ q175 _ (@Tropic.Lin.rzTimes _ q67 _ q109 4)
     have q177 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q67 _ (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 27 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 28 _ 337 rfl rfl) 1 2 (@Mist.Rule.log_pow _ 2)) 4) _ q176
     have q178 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 35 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 36 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 34 _ 337 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) 4
     have q179 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 32 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 33 _ 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 34 _ 337 rfl rfl) rfl) 4) _ q178
     have q180 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 q30 _ q106 _ _ (@Tropic.spot_intro _ q67 37 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 38 _ 337 rfl rfl) rfl)) 4
     have q181 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 37 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 36 _ 337 rfl rfl) _ _ q158 (@Mist.Rule.log_inv q32)) 4) _ q180
     have q182 := Tropic.Lin.rzPlus _ _ _ q177 _ (Tropic.Lin.rzPlus _ _ _ q179 _ q181)
     have q183 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q67 _ (@Tropic.Lin.radd _ q67 q35 _ (@Tropic.spot_intro _ q67 39 q35 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 40 _ 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 38 _ 337 rfl rfl) (@Tropic.Op.subRow _ _ _)) 4) _ (@Tropic.Lin.rscale _ q67 _ _ q120 _ _ (@Tropic.spot_intro _ q67 40 _ 337 rfl rfl) 1 4 (@Mist.Rule.log_pow q34 4))
     have q184 := Tropic.Lin.rzPlus _ _ _ q183 _ (@Tropic.Lin.rzPlus _ q67 _ (@Tropic.Lin.rzNeg _ q67 _ q121) _ (@Tropic.Lin.rzNeg _ q67 _ q122))
     have q185 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 45 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 22 _ 337 rfl rfl) 1 4 (@Mist.Rule.log_pow _ 4))) 2
     have q186 := Tropic.Lin.rzPlus _ _ _ q185 _ (@Tropic.Lin.rzTimes _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 46 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 45 _ 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 47 _ 337 rfl rfl) rfl) 2)
     have q187 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 48 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 49 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 47 _ 337 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) 2
     have q188 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 49 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 1 _ 337 rfl rfl) (@Mist.Rule.eq_log q44 q4 (@dup X w C wt H a))) 2
     have q189 := Tropic.Lin.rzPlus _ _ _ q186 _ (Tropic.Lin.rzPlus _ _ _ q187 _ q188)
     have q190 := Tropic.Lin.rzPlus _ _ _ q182 _ (Tropic.Lin.rzPlus _ _ _ q184 _ q189)
     have q191 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q168 _ q174) _ q190
     have q192 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 50 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 28 _ 337 rfl rfl) 1 4 (@Mist.Rule.log_pow _ 4))) 2
     have q193 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 53 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 54 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 52 _ 337 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) 2
     have q194 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 51 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 50 _ 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 52 _ 337 rfl rfl) rfl) 2) _ q193
     have q195 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 54 _ 337 rfl rfl) _ _ q77 (@Mist.Rule.eq_log q47 q5 (@dup X w C wt H b))) 2
     have q196 := Tropic.spot_intro Mist.kit q67 55 (Real.log q48) 337 rfl rfl
     have q197 := Tropic.spot_intro Mist.kit q67 32 (Real.log q10) 337 rfl rfl
     have q198 := Tropic.Lin.rscale _ _ _ _ q196 _ _ q197 _ _ (Mist.Rule.log_pow q10 4)
     have q199 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 q50 _ (@Tropic.spot_intro _ q67 56 q50 337 rfl rfl) _ _ q196 _ _ (@Tropic.spot_intro _ q67 57 _ 337 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q67 _ _
       (@Tropic.spot_intro _ q67 58 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 59 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 57 _ 337 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q200 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q195 _ q198) _ q199
     have q201 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q192 _ q194) _ q200
     have q202 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 59 _ 337 rfl rfl) _ _ q84 (@Mist.Rule.eq_log q51 q6 (@dup X w C wt H _)))
     have q203 := Tropic.spot_intro Mist.kit q67 60 (Real.log q52) 337 rfl rfl
     have q204 := Tropic.spot_intro Mist.kit q67 33 (Real.log q11) 337 rfl rfl
     have q205 := Tropic.Lin.rscale _ _ _ _ q203 _ _ q204 _ _ (Mist.Rule.log_pow q11 4)
     have q206 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 q54 _ (@Tropic.spot_intro _ q67 61 q54 337 rfl rfl) _ _ q203 _ _ (@Tropic.spot_intro _ q67 62 _ 337 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q67 _ _
       (@Tropic.spot_intro _ q67 63 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 64 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 62 _ 337 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q207 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q202 _ q205) _ q206
     have q208 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 64 _ 337 rfl rfl) _ _ q85 (@Mist.Rule.eq_log q55 q8 (@dup X w C wt H q7)))
     have q209 := Tropic.Lin.rzPlus _ _ _ q208 _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 65 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 66 _ 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 67 _ 337 rfl rfl) rfl))
     have q210 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 68 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 69 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 67 _ 337 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
       (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 43 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 69 _ 337 rfl rfl) (@Mist.Rule.eq_log q39 q58 (@Mist.Abs.mul _ _ _ q38 _)))
     have q211 := Tropic.Lin.rzPlus _ _ _ q207 _ (Tropic.Lin.rzPlus _ _ _ q209 _ q210)
     have q212 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 44 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 73 _ 337 rfl rfl) (@Mist.Rule.eq_log q41 q60 (@Mist.Abs.mul _ _ _ q40 _)))
     have q213 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 72 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 73 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 71 _ 337 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q212
     have q214 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 70 _ 337 rfl rfl) q54 _ (@Tropic.spot_intro _ q67 61 q54 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 71 _ 337 rfl rfl) rfl) _ q213
     have q215 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 q13 _ (Tropic.spot_intro Mist.kit q67 2 q13 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 74 _ 337 rfl rfl) _ _
       (@Tropic.spot_intro _ q67 75 _ 337 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 76 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 77 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 75 _ 337 rfl rfl)
       (@Tropic.Op.subRow _ _ _))
     have q216 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 65 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 77 _ 337 rfl rfl) (@Mist.Rule.eq_log q56 q62 (@Mist.Abs.mul _ _ _ q2 _))) _
       (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 78 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 51 _ 337 rfl rfl) 1 2 (@Mist.Rule.log_pow q46 2))
     have q217 := Tropic.Lin.rzPlus _ _ _ q214 _ (Tropic.Lin.rzPlus _ _ _ q215 _ q216)
     have q218 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 66 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 78 _ 337 rfl rfl) (@Mist.Rule.eq_log q57 q63 (@Mist.Abs.pow _ _ _ _ _))) _
       (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 79 _ 337 rfl rfl) q50 _ (@Tropic.spot_intro _ q67 56 q50 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 80 _ 337 rfl rfl) rfl)
     have q219 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 70 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 82 _ 337 rfl rfl) (@Mist.Rule.eq_log q59 q65 (@Mist.Abs.mul _ _ _ _ _)))
     have q220 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.radd _ q67 _ _ (@Tropic.spot_intro _ q67 81 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 82 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 80 _ 337 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q219
     have q221 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 83 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 46 _ 337 rfl rfl) 1 2 (@Mist.Rule.log_pow q43 2)) _ (@Tropic.Lin.req _ q67 _ _
       (@Tropic.spot_intro _ q67 74 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 83 _ 337 rfl rfl) (@Mist.Rule.eq_log q61 q66 (@Mist.Abs.pow _ _ _ _ _)))
     have q222 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q67 _ _ (@Tropic.spot_intro _ q67 79 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 84 _ 337 rfl rfl) (@Mist.Rule.eq_log q64 _ (@Mist.Abs.pow _ _ _ _ _)))
     have q223 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q67 _ (@Tropic.Lin.rscale _ q67 _ _ (@Tropic.spot_intro _ q67 84 _ 337 rfl rfl) _ _ (@Tropic.spot_intro _ q67 23 _ 337 rfl rfl) 1 4 (@Mist.Rule.log_pow q9 4))) _ q222
     have q224 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q218 _ q220) _ (Tropic.Lin.rzPlus _ _ _ q221 _ q223)
     have q225 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q201 _ q211) _ (Tropic.Lin.rzPlus _ _ _ q217 _ q224)
     have q226 := Tropic.Lin.ofZero _ _ true q37 _ (Tropic.Lin.rzPlus _ _ _ q191 _ q225)
     have q227 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q228 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 337 17)) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q158 q227) 3
     have q232 := Tropic.Step.inv_good Mist.kit q21 q22 (@Eq.refl ℝ q22) true false
     have q234 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q6
     let q237 := @wt (@HSMul.hSMul ℤ X.pts X.pts _ 2 (a + b))
     have q239 := fun (q233 : ¬Tropic.Good Mist.kit true false q48) => have q235 := (Tropic.Step.prod_sign Mist.kit q49 q48 q51 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q233) :);
       have q236 := (@Iff.mp (Tropic.Good Mist.kit true true q51) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ _ true (dup H (a + b))) q235 :);
       (@Iff.mp (0 < q237) (¬Tropic.Good Mist.kit true true q6) q234 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 (a + b))) q236 :)
     have q240 := Tropic.Step.prod_sign _ q49 _ q51 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q239)
     have q241 := @Iff.mp (Tropic.Good Mist.kit true false q51) (Tropic.Good Mist.kit true false q6) (Mist.Rule.eq_sign _ _ false (dup H (a + b))) q240
     have q243 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q8
     let q246 := @wt (@HSMul.hSMul ℤ X.pts X.pts _ 2 q7)
     have q248 := fun (q242 : ¬Tropic.Good Mist.kit true false q52) => have q244 := (Tropic.Step.prod_sign Mist.kit q53 q52 q55 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q242) :);
       have q245 := (@Iff.mp (Tropic.Good Mist.kit true true q55) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true (dup H q7)) q244 :);
       (@Iff.mp (0 < q246) (¬Tropic.Good Mist.kit true true q8) q243 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 q7)) q245 :)
     have q249 := Tropic.Step.prod_sign _ q53 _ q55 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q248)
     have q250 := @Iff.mp (Tropic.Good Mist.kit true false q55) (Tropic.Good Mist.kit true false q8) (Mist.Rule.eq_sign _ _ false (dup H q7)) q249
     have q251 := Tropic.Step.prod_sign _ _ _ q21 rfl _ _ q241 q250
     have q265 := Tropic.Step.prod_sign Mist.kit q3 q12 q14 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) (Tropic.Step.pow_even Mist.kit q4 q12 1 rfl)
     have q277 := fun (q275 : Tropic.Good Mist.kit false false q6) => @Iff.mp (0 < q237) (¬Tropic.Good Mist.kit true true q6) q234 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 (a + b))) (Tropic.Step.of_zero Mist.kit q6 true q275)
     have q280 := fun (q278 : Tropic.Good Mist.kit false false q8) => @Iff.mp (0 < q246) (¬Tropic.Good Mist.kit true true q8) q243 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 q7)) (Tropic.Step.of_zero Mist.kit q8 true q278)
     have q281 := Tropic.Step.prod_nz Mist.kit q6 q8 q21 rfl q277 q280
     have q282 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q8)) (Real.log q21)) true (Mist.Rule.log_mul _ _ _ rfl q281)
     have q283 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (@Tropic.spot_intro _ q67 14 _ 337 rfl rfl) q282
     have q285 := Tropic.Step.inv_good Mist.kit q21 q22 (@Eq.refl ℝ q22) false false
     have q287 := fun (q284 : Tropic.Good Mist.kit false false q22) => Tropic.Step.prod_nz Mist.kit q6 q8 q21 (@Eq.refl ℝ q21) q277 q280 (Iff.mp q285 q284)
     have q295 := Tropic.Step.prod_sign Mist.kit q43 q42 q44 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.pow_even Mist.kit (wt a) q42 2 rfl)
     have q296 := @Iff.mp (Tropic.Good Mist.kit true false q44) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ _ false (dup H a)) q295
     have q297 := @Mist.Abs.pow ℂ Complex.instField (World.v w) (normer X 2 a) 2
     have q309 := @Mist.Abs.mul ℂ Complex.instField (World.v w) q2 (normer X 2 a ^ 2 :)
     have q310 := @Iff.mp (Tropic.Good Mist.kit true false q56) (Tropic.Good Mist.kit true false q62) (Mist.Rule.eq_sign _ _ false q309) (@And.left _ _ (@Mist.Abs.basic _ _ _ q38))
     have q315 := Tropic.Step.prod_sign Mist.kit q46 q45 q47 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.pow_even Mist.kit (wt b) q45 2 rfl)
     have q316 := @Iff.mp (Tropic.Good Mist.kit true false q47) (Tropic.Good Mist.kit true false q5) (Mist.Rule.eq_sign _ _ false (dup H b)) q315
     have q317 := @Mist.Abs.pow ℂ Complex.instField (World.v w) (normer X 2 b) 2
     have q328 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q38
     have q329 := @Iff.mpr (Tropic.Good Mist.kit true false q57) (Tropic.Good Mist.kit true false q63) (Mist.Rule.eq_sign _ _ false q317) (Tropic.Step.pow_even Mist.kit q46 q63 1 rfl)
     have q330 := Tropic.Step.prod_sign Mist.kit q56 q57 q58 (@Eq.refl ℝ q58) false false (And.left q328) q329
     have q331 := @Mist.Abs.mul ℂ Complex.instField (World.v w) q38 (normer X 2 b ^ 2 :)
     have q332 := @Mist.Abs.mul ℂ Complex.instField (World.v w) q40 (normer X 2 q7)
     have q333 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (AV.para X a b ^ 4 :) (normer X 2 (a + b))
     have q334 := @Mist.Abs.pow ℂ Complex.instField (World.v w) (AV.para X a b) 4
     have q335 := Tropic.Step.pow_zero_link Mist.kit q9 (Tropic.Op.pow Mist.kit q9 4) 3 rfl
     have q347 := Tropic.Step.pow_zero_link Mist.kit (wt a) q42 3 rfl
     have q348 := Tropic.Step.pow_zero_link Mist.kit (wt a) (Tropic.Op.pow Mist.kit (wt a) 2) 1 rfl
     have q363 := Tropic.Step.pow_zero_link Mist.kit (wt b) q45 3 rfl
     have q364 := Tropic.Step.pow_zero_link Mist.kit (wt b) (Tropic.Op.pow Mist.kit (wt b) 2) 1 rfl
     have q382 := fun (q377 : Tropic.Good Mist.kit false false q10) => have q378 := (@Iff.mpr (Tropic.Good Mist.kit false false q48) (Tropic.Good Mist.kit false false q10) (Tropic.Step.pow_zero_link Mist.kit q10 q48 3 rfl) q377 :);
       have q379 := (Tropic.Step.prod_sign _ q49 _ q51 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q48 true q378) :); have q380 := (@Iff.mp (Tropic.Good Mist.kit true true q51)
       (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ _ true (dup H (a + b))) q379 :); (@Iff.mp (0 < q237) (¬Tropic.Good Mist.kit true true q6) q234 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 (a + b))) q380 :)
     have q388 := fun (q383 : Tropic.Good Mist.kit false false q11) => have q384 := (@Iff.mpr (Tropic.Good Mist.kit false false q52) (Tropic.Good Mist.kit false false q11) (Tropic.Step.pow_zero_link Mist.kit q11 q52 3 rfl) q383 :);
       have q385 := (Tropic.Step.prod_sign _ q53 _ q55 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q52 true q384) :); have q386 := (@Iff.mp (Tropic.Good Mist.kit true true q55)
       (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true (dup H q7)) q385 :); (@Iff.mp (0 < q246) (¬Tropic.Good Mist.kit true true q8) q243 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 q7)) q386 :)
     have q389 := Tropic.Step.prod_nz Mist.kit q10 q11 q32 rfl q382 q388
     have q390 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) (Real.log q32)) false (Mist.Rule.log_mul _ _ _ rfl q389)
     have q391 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (@Tropic.spot_intro _ q67 35 _ 337 rfl rfl) q390
     have q392 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 337 35)) q391 4
     have q395 := Tropic.spot_intro Mist.kit q67 39 q35 337 rfl rfl
     have q397 := Tropic.Step.inv_good Mist.kit q32 q33 (@Eq.refl ℝ q33) false false
     have q399 := fun (q396 : Tropic.Good Mist.kit false false q33) => Tropic.Step.prod_nz Mist.kit q10 q11 q32 (@Eq.refl ℝ q32) q382 q388 (Iff.mp q397 q396)
     have q450 := fun (q446 : Tropic.Good Mist.kit false false q49) => have q447 := (Tropic.Step.prod_sign _ _ _ q51 rfl _ _ (Tropic.Step.of_zero Mist.kit q49 true q446) (Classical.byContradiction q239) :); have q448 := (@Iff.mp
       (Tropic.Good Mist.kit true true q51) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ _ true (dup H (a + b))) q447 :);
       (@Iff.mp (0 < q237) (¬Tropic.Good Mist.kit true true q6) q234 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 (a + b))) q448 :)
     have q455 := fun (q451 : Tropic.Good Mist.kit false false q48) => have q452 := (Tropic.Step.prod_sign _ q49 _ q51 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q48 true q451) :);
       have q453 := (@Iff.mp (Tropic.Good Mist.kit true true q51) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ _ true (dup H (a + b))) q452 :);
       (@Iff.mp (0 < q237) (¬Tropic.Good Mist.kit true true q6) q234 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 (a + b))) q453 :)
     have q456 := Tropic.Step.prod_nz Mist.kit q49 q48 q51 rfl q450 q455
     have q457 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q50 (Real.log q48)) (Real.log q51)) true (Mist.Rule.log_mul _ _ _ rfl q456)
     have q458 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (@Tropic.spot_intro _ q67 58 _ 337 rfl rfl) q457
     have q465 := fun (q461 : Tropic.Good Mist.kit false false q53) => have q462 := (Tropic.Step.prod_sign _ _ _ q55 rfl _ _ (Tropic.Step.of_zero Mist.kit q53 true q461) (Classical.byContradiction q248) :); have q463 := (@Iff.mp
       (Tropic.Good Mist.kit true true q55) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true (dup H q7)) q462 :);
       (@Iff.mp (0 < q246) (¬Tropic.Good Mist.kit true true q8) q243 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 q7)) q463 :)
     have q470 := fun (q466 : Tropic.Good Mist.kit false false q52) => have q467 := (Tropic.Step.prod_sign _ q53 _ q55 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q52 true q466) :);
       have q468 := (@Iff.mp (Tropic.Good Mist.kit true true q55) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true (dup H q7)) q467 :);
       (@Iff.mp (0 < q246) (¬Tropic.Good Mist.kit true true q8) q243 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 q7)) q468 :)
     have q471 := Tropic.Step.prod_nz Mist.kit q53 q52 q55 rfl q465 q470
     have q472 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q54 (Real.log q52)) (Real.log q55)) true (Mist.Rule.log_mul _ _ _ rfl q471)
     have q473 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (@Tropic.spot_intro _ q67 63 _ 337 rfl rfl) q472
     have q474 := Tropic.spot_intro Mist.kit q67 68 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q56) (Real.log q57)) (Real.log q58)) 337 rfl rfl
     have q488 := Tropic.spot_intro Mist.kit q67 76 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13 (Real.log q61)) (Real.log q62)) 337 rfl rfl
     have q507 := Tropic.Step.pow_zero_link Mist.kit q34 q36 3 (@Eq.refl ℝ q36)
     have q513 := fun (q166 : ¬Tropic.Good Mist.kit true true q165) => have q254 := (fun (q229 : Tropic.Good Mist.kit false false q3) => have q230 := (Tropic.Step.prod_sign Mist.kit q3 q12 q14 (@Eq.refl ℝ q14) true false
       (Tropic.Step.of_zero Mist.kit q3 true q229) (Tropic.Step.pow_even Mist.kit q4 q12 1 rfl) :); have q231 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q230 (Tropic.Step.pow_even Mist.kit q5 q17 1 rfl) :);
       have q252 := (Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q18 q21) true _ q231 (Iff.mpr q232 q251) :); (Mist.Rule.bridge_pn q23 q36 false q166 (Tropic.Step.pow_even Mist.kit q34 q36 2 rfl) q252 :) :); have q260 := (fun
       (q255 : Tropic.Good Mist.kit false false q12) => have q256 := (Tropic.Step.prod_sign _ q3 _ q14 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) (Tropic.Step.of_zero Mist.kit q12 true q255) :);
       have q257 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q256 (Tropic.Step.pow_even Mist.kit q5 q17 1 rfl) :); have q258 := (Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q18 q21) true _ q257 (Iff.mpr q232 q251) :);
       (Mist.Rule.bridge_pn q23 q36 false q166 (Tropic.Step.pow_even Mist.kit q34 q36 2 rfl) q258 :) :); have q261 := (Tropic.Step.prod_nz Mist.kit q3 q12 q14 rfl q254 q260 :); have q262 := (Tropic.Step.of_zero Mist.kit q16 false
       (Mist.Rule.log_mul _ _ _ rfl q261) :); have q263 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _ (Tropic.spot_intro Mist.kit q67 4 q16 337 rfl rfl) q262 :); have q269 := (fun (q264 : Tropic.Good Mist.kit false false q17) =>
       have q266 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q265 (Tropic.Step.of_zero Mist.kit q17 true q264) :); have q267 := (Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q18 q21) true _ q266 (Iff.mpr q232 q251) :);
       (Mist.Rule.bridge_pn q23 q36 false q166 (Tropic.Step.pow_even Mist.kit q34 q36 2 rfl) q267 :) :); have q270 := (Tropic.Step.prod_nz Mist.kit q14 q17 q18 (@Eq.refl ℝ q18) q261 q269 :);
       have q271 := (Tropic.Step.of_zero Mist.kit q20 false (Mist.Rule.log_mul _ _ _ rfl q270) :); have q272 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _ (Tropic.spot_intro Mist.kit q67 9 q20 337 rfl rfl) q271 :);
       have q273 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 337 4)) q263 (Tropic.Pack.spot (Nat.pow 337 9)) q272 :); have q274 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q226 _ q228) _ q273 :);
       have q288 := (Tropic.Step.prod_nz Mist.kit q18 q22 q23 (Tropic.Op.divRow Mist.kit q18 q21) q270 q287 :); have q289 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q18 q21) q288 :);
       have q290 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q91 (Tropic.Step.of_zero Mist.kit q25 false q289) :); have q291 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 14))) q283 (Tropic.Pack.spot
       (Nat.pow 337 19)) q290 :); have q308 := (fun (q294 : Tropic.Good Mist.kit false false q61) => have q298 := (@Iff.mp (Tropic.Good Mist.kit true true q61) (Tropic.Good Mist.kit true true q66) (Mist.Rule.eq_sign _ _ true q297)
       (Tropic.Step.of_zero Mist.kit q61 true q294) :); have q299 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit q43 q66 1 rfl) q298 :); have q300 := (@Iff.mp (Tropic.Good Mist.kit false false q66)
       (Tropic.Good Mist.kit false false q43) (Tropic.Step.pow_zero_link Mist.kit q43 q66 1 rfl) q299 :); have q301 := (Tropic.Step.prod_sign Mist.kit q43 q42 q44 (@Eq.refl ℝ q44) true false (Tropic.Step.of_zero Mist.kit q43 true q300)
       (Tropic.Step.pow_even Mist.kit (wt a) q42 2 rfl) :); have q302 := (@Iff.mp (Tropic.Good Mist.kit true true q44) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ _ true (dup H a)) q301 :); have q303 := (@Iff.mpr
       (Tropic.Good Mist.kit false false q12) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q12 1 rfl) (Tropic.Step.sign_zero _ _ q296 q302) :); have q304 := (Tropic.Step.prod_sign _ q3 _ q14 rfl false _
       (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) (Tropic.Step.of_zero Mist.kit q12 true q303) :); have q305 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q304 (Tropic.Step.pow_even Mist.kit q5 q17 1 rfl) :);
       have q306 := (Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q18 q21) true _ q305 (Iff.mpr q232 q251) :); (Mist.Rule.bridge_pn q23 q36 false q166 (Tropic.Step.pow_even Mist.kit q34 q36 2 rfl) q306 :) :); have q313 := (fun
       (q293 : Tropic.Good Mist.kit false false q56) => have q311 := (@Iff.mp (Tropic.Good Mist.kit true true q56) (Tropic.Good Mist.kit true true q62) (Mist.Rule.eq_sign _ _ true q309) (Tropic.Step.of_zero Mist.kit q56 true q293) :);
       (Tropic.Step.prod_nz Mist.kit q3 q61 q62 rfl q254 q308 (Tropic.Step.sign_zero _ _ q310 q311) :) :); have q327 := (fun (q314 : Tropic.Good Mist.kit false false q57) => have q318 := (@Iff.mp (Tropic.Good Mist.kit true true q57)
       (Tropic.Good Mist.kit true true q63) (Mist.Rule.eq_sign _ _ true q317) (Tropic.Step.of_zero Mist.kit q57 true q314) :); have q319 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit q46 q63 1 rfl) q318 :);
       have q320 := (@Iff.mp (Tropic.Good Mist.kit false false q63) (Tropic.Good Mist.kit false false q46) (Tropic.Step.pow_zero_link Mist.kit q46 q63 1 rfl) q319 :); have q321 := (Tropic.Step.prod_sign Mist.kit q46 q45 q47
       (@Eq.refl ℝ q47) true false (Tropic.Step.of_zero Mist.kit q46 true q320) (Tropic.Step.pow_even Mist.kit (wt b) q45 2 rfl) :); have q322 := (@Iff.mp (Tropic.Good Mist.kit true true q47) (Tropic.Good Mist.kit true true q5)
       (Mist.Rule.eq_sign _ _ true (dup H b)) q321 :); have q323 := (@Iff.mpr (Tropic.Good Mist.kit false false q17) (Tropic.Good Mist.kit false false q5) (Tropic.Step.pow_zero_link Mist.kit q5 q17 1 rfl)
       (Tropic.Step.sign_zero _ _ q316 q322) :); have q324 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q265 (Tropic.Step.of_zero Mist.kit q17 true q323) :); have q325 := (Tropic.Step.prod_sign _ _ _ q23
       (Tropic.Op.divRow Mist.kit q18 q21) true _ q324 (Iff.mpr q232 q251) :); (Mist.Rule.bridge_pn q23 q36 false q166 (Tropic.Step.pow_even Mist.kit q34 q36 2 rfl) q325 :) :); have q345 := (fun
       (q292 : Tropic.Good Mist.kit false false q9) => have q336 := (@Iff.mpr (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit q9 4)) (Tropic.Good Mist.kit false false q9) q335 q292 :); have q337 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q64) (Tropic.Good Mist.kit true true (Tropic.Op.pow Mist.kit q9 4)) (Mist.Rule.eq_sign _ _ true q334) (Tropic.Step.of_zero _ _ true q336) :);
       have q338 := (Tropic.Step.prod_sign _ _ q49 q65 rfl _ false q337 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q339 := (@Iff.mpr (Tropic.Good Mist.kit true true q59) (Tropic.Good Mist.kit true true q65)
       (Mist.Rule.eq_sign _ _ true q333) q338 :); have q340 := (Tropic.Step.prod_sign _ _ q53 q60 rfl _ false q339 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q341 := (@Iff.mpr (Tropic.Good Mist.kit true true q41)
       (Tropic.Good Mist.kit true true q60) (Mist.Rule.eq_sign _ _ true q332) q340 :); have q342 := (@Iff.mpr (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q41) (Mist.Rule.eq_sign _ _ true e) q341 :);
       have q343 := (@Iff.mp (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true q331) q342 :); (Tropic.Step.prod_nz Mist.kit q56 q57 q58 rfl q313 q327
       (Tropic.Step.sign_zero _ _ q330 q343) :) :); have q358 := (fun (q346 : Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit (wt a) 2)) => have q349 := (@Iff.mp (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit (wt a) 2))
       (Tropic.Good Mist.kit false false (wt a)) q348 q346 :); have q350 := (@Iff.mpr (Tropic.Good Mist.kit false false q42) (Tropic.Good Mist.kit false false (wt a)) q347 q349 :); have q351 := (Tropic.Step.prod_sign _ q43 _ q44 rfl false _
       (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q42 true q350) :); have q352 := (@Iff.mp (Tropic.Good Mist.kit true true q44) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ _ true (dup H a)) q351 :);
       have q353 := (@Iff.mpr (Tropic.Good Mist.kit false false q12) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q12 1 rfl) (Tropic.Step.sign_zero _ _ q296 q352) :);
       have q354 := (Tropic.Step.prod_sign _ q3 _ q14 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) (Tropic.Step.of_zero Mist.kit q12 true q353) :); have q355 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q354
       (Tropic.Step.pow_even Mist.kit q5 q17 1 rfl) :); have q356 := (Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q18 q21) true _ q355 (Iff.mpr q232 q251) :); (Mist.Rule.bridge_pn q23 q36 false q166
       (Tropic.Step.pow_even Mist.kit q34 q36 2 rfl) q356 :) :); have q359 := (Tropic.Step.prod_nz Mist.kit q9 (Tropic.Op.pow Mist.kit (wt a) 2) q26 (@Eq.refl ℝ q26) q345 q358 :); have q360 := (Tropic.Step.of_zero Mist.kit q28 true
       (Mist.Rule.log_mul _ _ _ rfl q359) :); have q361 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 25))) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q96 q360) 4 :); have q373 := (fun
       (q362 : Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit (wt b) 2)) => have q365 := (@Iff.mp (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit (wt b) 2)) (Tropic.Good Mist.kit false false (wt b)) q364 q362 :);
       have q366 := (@Iff.mpr (Tropic.Good Mist.kit false false q45) (Tropic.Good Mist.kit false false (wt b)) q363 q365 :); have q367 := (Tropic.Step.prod_sign _ q46 _ q47 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
       (Tropic.Step.of_zero Mist.kit q45 true q366) :); have q368 := (@Iff.mp (Tropic.Good Mist.kit true true q47) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign _ _ true (dup H b)) q367 :); have q369 := (@Iff.mpr
       (Tropic.Good Mist.kit false false q17) (Tropic.Good Mist.kit false false q5) (Tropic.Step.pow_zero_link Mist.kit q5 q17 1 rfl) (Tropic.Step.sign_zero _ _ q316 q368) :); have q370 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q265
       (Tropic.Step.of_zero Mist.kit q17 true q369) :); have q371 := (Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q18 q21) true _ q370 (Iff.mpr q232 q251) :); (Mist.Rule.bridge_pn q23 q36 false q166
       (Tropic.Step.pow_even Mist.kit q34 q36 2 rfl) q371 :) :); have q374 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q359 q373) :); have q375 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q105
       (Tropic.Step.of_zero Mist.kit q31 true q374) :); have q376 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 30))) q375 4 :); have q393 := (Tropic.Lin.plus _ _ _ _ _ q361 _
       (Tropic.Lin.plus _ _ _ _ _ q376 _ q392) :); have q394 := (Tropic.Lin.plus _ _ _ _ _ q274 _ (Tropic.Lin.plus _ _ _ _ _ q291 _ q393) :); have q400 := (Tropic.Step.prod_nz _ _ _ q34 (Tropic.Op.divRow Mist.kit q29 q32)
       (Tropic.Step.prod_nz _ _ _ _ rfl q359 q373) q399 :); have q401 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q29 q32) q400 :); have q402 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q395
       (Tropic.Step.of_zero Mist.kit q35 true q401) :); have q403 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 39))) q402 4 :); have q412 := (fun (q404 : Tropic.Good Mist.kit false false q43) =>
       have q405 := (Tropic.Step.prod_sign Mist.kit q43 q42 q44 (@Eq.refl ℝ q44) true false (Tropic.Step.of_zero Mist.kit q43 true q404) (Tropic.Step.pow_even Mist.kit (wt a) q42 2 rfl) :); have q406 := (@Iff.mp
       (Tropic.Good Mist.kit true true q44) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ _ true (dup H a)) q405 :); have q407 := (@Iff.mpr (Tropic.Good Mist.kit false false q12) (Tropic.Good Mist.kit false false q4)
       (Tropic.Step.pow_zero_link Mist.kit q4 q12 1 rfl) (Tropic.Step.sign_zero _ _ q296 q406) :); have q408 := (Tropic.Step.prod_sign _ q3 _ q14 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ q2))
       (Tropic.Step.of_zero Mist.kit q12 true q407) :); have q409 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q408 (Tropic.Step.pow_even Mist.kit q5 q17 1 rfl) :); have q410 := (Tropic.Step.prod_sign _ _ _ q23
       (Tropic.Op.divRow Mist.kit q18 q21) true _ q409 (Iff.mpr q232 q251) :); (Mist.Rule.bridge_pn q23 q36 false q166 (Tropic.Step.pow_even Mist.kit q34 q36 2 rfl) q410 :) :); have q421 := (fun
       (q413 : Tropic.Good Mist.kit false false q42) => have q414 := (Tropic.Step.prod_sign _ q43 _ q44 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q42 true q413) :); have q415 := (@Iff.mp
       (Tropic.Good Mist.kit true true q44) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ _ true (dup H a)) q414 :); have q416 := (@Iff.mpr (Tropic.Good Mist.kit false false q12) (Tropic.Good Mist.kit false false q4)
       (Tropic.Step.pow_zero_link Mist.kit q4 q12 1 rfl) (Tropic.Step.sign_zero _ _ q296 q415) :); have q417 := (Tropic.Step.prod_sign _ q3 _ q14 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ q2))
       (Tropic.Step.of_zero Mist.kit q12 true q416) :); have q418 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q417 (Tropic.Step.pow_even Mist.kit q5 q17 1 rfl) :); have q419 := (Tropic.Step.prod_sign _ _ _ q23
       (Tropic.Op.divRow Mist.kit q18 q21) true _ q418 (Iff.mpr q232 q251) :); (Mist.Rule.bridge_pn q23 q36 false q166 (Tropic.Step.pow_even Mist.kit q34 q36 2 rfl) q419 :) :);
       have q422 := (Tropic.Step.prod_nz Mist.kit q43 q42 q44 rfl q412 q421 :); have q423 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q43) (Real.log q42)) (Real.log q44)) false
       (Mist.Rule.log_mul _ _ _ rfl q422) :); have q424 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _ (@Tropic.spot_intro _ q67 48 _ 337 rfl rfl) q423 :); have q425 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 337 48)) q424 2 :);
       have q433 := (fun (q426 : Tropic.Good Mist.kit false false q46) => have q427 := (Tropic.Step.prod_sign Mist.kit q46 q45 q47 (@Eq.refl ℝ q47) true false (Tropic.Step.of_zero Mist.kit q46 true q426) (Tropic.Step.pow_even Mist.kit
       (wt b) q45 2 rfl) :); have q428 := (@Iff.mp (Tropic.Good Mist.kit true true q47) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign _ _ true (dup H b)) q427 :); have q429 := (@Iff.mpr (Tropic.Good Mist.kit false false q17)
       (Tropic.Good Mist.kit false false q5) (Tropic.Step.pow_zero_link Mist.kit q5 q17 1 rfl) (Tropic.Step.sign_zero _ _ q316 q428) :); have q430 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q265
       (Tropic.Step.of_zero Mist.kit q17 true q429) :); have q431 := (Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q18 q21) true _ q430 (Iff.mpr q232 q251) :); (Mist.Rule.bridge_pn q23 q36 false q166
       (Tropic.Step.pow_even Mist.kit q34 q36 2 rfl) q431 :) :); have q441 := (fun (q434 : Tropic.Good Mist.kit false false q45) => have q435 := (Tropic.Step.prod_sign _ q46 _ q47 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
       (Tropic.Step.of_zero Mist.kit q45 true q434) :); have q436 := (@Iff.mp (Tropic.Good Mist.kit true true q47) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign _ _ true (dup H b)) q435 :); have q437 := (@Iff.mpr
       (Tropic.Good Mist.kit false false q17) (Tropic.Good Mist.kit false false q5) (Tropic.Step.pow_zero_link Mist.kit q5 q17 1 rfl) (Tropic.Step.sign_zero _ _ q316 q436) :); have q438 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q265
       (Tropic.Step.of_zero Mist.kit q17 true q437) :); have q439 := (Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q18 q21) true _ q438 (Iff.mpr q232 q251) :); (Mist.Rule.bridge_pn q23 q36 false q166
       (Tropic.Step.pow_even Mist.kit q34 q36 2 rfl) q439 :) :); have q442 := (Tropic.Step.prod_nz Mist.kit q46 q45 q47 rfl q433 q441 :); have q443 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q46) (Real.log q45)) (Real.log q47)) false (Mist.Rule.log_mul _ _ _ rfl q442) :); have q444 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _ (@Tropic.spot_intro _ q67 53 _ 337 rfl rfl) q443 :); have q445 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.spot (Nat.pow 337 53)) q444 2 :); have q459 := (Tropic.Lin.plus _ _ _ _ _ q445 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 58))) q458 :); have q460 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q403 _ q425) _ q459 :); have q475 := (Tropic.Step.prod_nz Mist.kit q56 q57 q58 rfl q313 q327 :); have q476 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q56)
       (Real.log q57)) (Real.log q58)) true (Mist.Rule.log_mul _ _ _ rfl q475) :); have q477 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 63))) q473 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 68)))
       (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q474 q476) :); have q484 := (fun (q478 : Tropic.Good Mist.kit false false q59) => have q479 := (Tropic.Step.prod_sign _ _ q53 q60 rfl _ false (Tropic.Step.of_zero Mist.kit q59 true q478)
       (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q480 := (@Iff.mpr (Tropic.Good Mist.kit true true q41) (Tropic.Good Mist.kit true true q60) (Mist.Rule.eq_sign _ _ true q332) q479 :); have q481 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q41) (Mist.Rule.eq_sign _ _ true e) q480 :); have q482 := (@Iff.mp (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q58)
       (Mist.Rule.eq_sign _ _ true q331) q481 :); (Tropic.Step.prod_nz Mist.kit q56 q57 q58 rfl q313 q327 (Tropic.Step.sign_zero _ _ q330 q482) :) :); have q485 := (Tropic.Step.prod_nz Mist.kit q59 q53 q60 rfl q484 q465 :);
       have q486 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q59) q54) (Real.log q60)) false (Mist.Rule.log_mul _ _ _ rfl q485) :); have q487 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _
       (@Tropic.spot_intro _ q67 72 _ 337 rfl rfl) q486 :); have q489 := (Tropic.Step.prod_nz Mist.kit q3 q61 q62 rfl q254 q308 :); have q490 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13
       (Real.log q61)) (Real.log q62)) true (Mist.Rule.log_mul _ _ _ rfl q489) :); have q499 := (fun (q491 : Tropic.Good Mist.kit false false q64) => have q492 := (Tropic.Step.prod_sign _ _ q49 q65 rfl _ false
       (Tropic.Step.of_zero Mist.kit q64 true q491) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q493 := (@Iff.mpr (Tropic.Good Mist.kit true true q59) (Tropic.Good Mist.kit true true q65) (Mist.Rule.eq_sign _ _ true q333) q492 :);
       have q494 := (Tropic.Step.prod_sign _ _ q53 q60 rfl _ false q493 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q495 := (@Iff.mpr (Tropic.Good Mist.kit true true q41) (Tropic.Good Mist.kit true true q60)
       (Mist.Rule.eq_sign _ _ true q332) q494 :); have q496 := (@Iff.mpr (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q41) (Mist.Rule.eq_sign _ _ true e) q495 :); have q497 := (@Iff.mp
       (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true q331) q496 :); (Tropic.Step.prod_nz Mist.kit q56 q57 q58 rfl q313 q327 (Tropic.Step.sign_zero _ _ q330 q497) :) :);
       have q500 := (Tropic.Step.prod_nz Mist.kit q64 q49 q65 rfl q499 q450 :); have q501 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q64) q50) (Real.log q65)) false
       (Mist.Rule.log_mul _ _ _ rfl q500) :); have q502 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _ (@Tropic.spot_intro _ q67 81 _ 337 rfl rfl) q501 :); have q503 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 76)))
       (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q488 q490) (Tropic.Pack.spot (Nat.pow 337 81)) q502 :); have q504 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 337 72)) q487 _ q503 :); have q505 := (Tropic.Lin.plus _ _ _ _ _ q460 _
       (Tropic.Lin.plus _ _ _ _ _ q477 _ q504) :); have q511 := (fun (q506 : Tropic.Good Mist.kit true true q36) => have q508 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit q34 q36 2 rfl) q506 :); have q509 := (@Iff.mp
       (Tropic.Good Mist.kit false false q36) (Tropic.Good Mist.kit false false q34) q507 q508 :); (Tropic.Step.prod_nz Mist.kit q29 q33 q34 (Tropic.Op.divRow Mist.kit q29 q32) (Tropic.Step.prod_nz _ _ _ _ rfl q359 q373) q399 q509 :) :);
       (Tropic.Lin.finish Mist.kit q67 true q37 true (Tropic.Pack.spot (Nat.pow 337 42)) q119 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 2)) (Tropic.Pack.spot (Nat.pow 337 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 337 4)) (Tropic.Pack.spot (Nat.pow 337 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 337 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 5)) (Tropic.Pack.spot (Nat.pow 337 6))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 337 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 9)) (Tropic.Pack.spot (Nat.pow 337 10))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 337 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 11)) (Tropic.Pack.spot (Nat.pow 337 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 13)))))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 14)) (Tropic.Pack.spot (Nat.pow 337 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 13)))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 16)) (Tropic.Pack.spot (Nat.pow 337 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 337 10)) (Tropic.Pack.spot (Nat.pow 337 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 337 19)) (Tropic.Pack.spot (Nat.pow 337 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 18))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 21)) 1) (Tropic.Pack.swap
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 22)) 2))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 23)) (Tropic.Pack.spot (Nat.pow 337 21)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 24))))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 25)) (Tropic.Pack.spot (Nat.pow 337 26))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 337 24)))) 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 337 28)) 2))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 26)) (Tropic.Pack.spot (Nat.pow 337 27))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 337 29))))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 30)) (Tropic.Pack.spot (Nat.pow 337 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 29)))) 4))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 32)) (Tropic.Pack.spot (Nat.pow 337 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 34)))) 4) (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 35)) (Tropic.Pack.spot (Nat.pow 337 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 34))))) 4)) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 37)) (Tropic.Pack.spot (Nat.pow 337 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 17)))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 31)) (Tropic.Pack.spot (Nat.pow 337 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 38))))) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 39)) (Tropic.Pack.spot (Nat.pow 337 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 38)))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 337 41)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 40)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 42)) (Tropic.Pack.spot
          (Nat.pow 337 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 20))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 43)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 44))))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 45)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 22)) 4)))) 2)
          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 46)) (Tropic.Pack.spot (Nat.pow 337 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 47)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 48)) (Tropic.Pack.spot (Nat.pow 337 49))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 47))))) 2) (Tropic.Pack.times (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 337 49)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 1)))) 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 50)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 28)) 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 337 51)) (Tropic.Pack.spot (Nat.pow 337 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 52)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 53))
          (Tropic.Pack.spot (Nat.pow 337 54))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 52))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 54)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 337 7)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 55)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 32)) 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 56)) (Tropic.Pack.spot (Nat.pow 337 55))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 57))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 337 58)) (Tropic.Pack.spot (Nat.pow 337 59))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 57))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 337 59)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 11))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 60)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 33)) 4))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 61)) (Tropic.Pack.spot (Nat.pow 337 60))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 62))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 63)) (Tropic.Pack.spot (Nat.pow 337 64))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 62)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 337 64)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 65)) (Tropic.Pack.spot (Nat.pow 337 66)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 67)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 68)) (Tropic.Pack.spot (Nat.pow 337 69))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 337 67)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 43)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 69)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 337 70)) (Tropic.Pack.spot (Nat.pow 337 61))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 71)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 337 72)) (Tropic.Pack.spot (Nat.pow 337 73))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 71))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 44)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 337 73))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 2)) (Tropic.Pack.spot (Nat.pow 337 74))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 337 75))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 76)) (Tropic.Pack.spot (Nat.pow 337 77))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 75))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 337 65)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 77)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 78)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 337 51)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 66)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 78)))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 337 79)) (Tropic.Pack.spot (Nat.pow 337 56))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 80))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 337 81)) (Tropic.Pack.spot (Nat.pow 337 82))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 80))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 70)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 337 82))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 83)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 46)) 2))) (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 337 74)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 83))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 84)) 1) (Tropic.Pack.swap
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 23)) 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 79)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 84))))))))))) (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 337 17)) 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 4)) (Tropic.Pack.spot (Nat.pow 337 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 14)))
          (Tropic.Pack.spot (Nat.pow 337 19))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 25))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 30))) 4)
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 35)) 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 39))) 4) (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 337 48)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 53)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 58))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 337 63))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 68)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 72)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 76))) (Tropic.Pack.spot
          (Nat.pow 337 81))))))) (Tropic.Lin.plus _ _ _ _ _ q394 _ q505) 0 (@Tropic.checked _ q67 _ 337 rfl rfl) (Mist.Rule.bridge_s q23 q36 false q166 q511) :)
     have q517 := Tropic.Step.pow_even Mist.kit q9 (Tropic.Op.pow Mist.kit q9 4) 2 rfl
     have q524 := Tropic.Step.prod_sign _ _ _ _ rfl false false q265 (Tropic.Step.pow_even Mist.kit q5 q17 1 rfl)
     have q525 := Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q18 q21) false _ q524 (Iff.mpr q232 q251)
     have q528 := @Iff.mp (Tropic.Good Mist.kit true false q59) (Tropic.Good Mist.kit true false q65) (Mist.Rule.eq_sign _ _ false q333) (@And.left _ _ (@Mist.Abs.basic _ _ _ q40))
     have q532 := @Iff.mpr (Tropic.Good Mist.kit true false q39) (Tropic.Good Mist.kit true false q58) (Mist.Rule.eq_sign _ _ false q331) q330
     have q533 := @Iff.mp (Tropic.Good Mist.kit true false q39) (Tropic.Good Mist.kit true false q41) (Mist.Rule.eq_sign _ _ false e) q532
     have q534 := @Iff.mp (Tropic.Good Mist.kit true false q41) (Tropic.Good Mist.kit true false q60) (Mist.Rule.eq_sign _ _ false q332) q533
     have q535 := @Iff.mpr (Tropic.Good Mist.kit true false q61) (Tropic.Good Mist.kit true false q66) (Mist.Rule.eq_sign _ _ false q297) (Tropic.Step.pow_even Mist.kit q43 q66 1 rfl)
     have q546 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q2
     have q600 := Tropic.spot_intro Mist.kit q67 14 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q8)) (Real.log q21)) 337 rfl rfl
     have q601 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q8)) (Real.log q21)) false (Mist.Rule.log_mul _ _ _ rfl q281)
     have q618 := Tropic.spot_intro Mist.kit q67 35 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) (Real.log q32)) 337 rfl rfl
     have q619 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) (Real.log q32)) true (Mist.Rule.log_mul _ _ _ rfl q389)
     have q620 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 35))) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q618 q619) 4
     have q630 := Tropic.spot_intro Mist.kit q67 48 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q43) (Real.log q42)) (Real.log q44)) 337 rfl rfl
     have q634 := Tropic.spot_intro Mist.kit q67 53 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q46) (Real.log q45)) (Real.log q47)) 337 rfl rfl
     have q638 := Tropic.spot_intro Mist.kit q67 58 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q50 (Real.log q48)) (Real.log q51)) 337 rfl rfl
     have q639 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q50 (Real.log q48)) (Real.log q51)) false (Mist.Rule.log_mul _ _ _ rfl q456)
     have q658 := Tropic.spot_intro Mist.kit q67 63 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q54 (Real.log q52)) (Real.log q55)) 337 rfl rfl
     have q659 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q54 (Real.log q52)) (Real.log q55)) false (Mist.Rule.log_mul _ _ _ rfl q471)
     have q661 := Tropic.spot_intro Mist.kit q67 72 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q59) q54) (Real.log q60)) 337 rfl rfl
     have q675 := Tropic.spot_intro Mist.kit q67 81 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q64) q50) (Real.log q65)) 337 rfl rfl
     have q685 := fun (q1 : (¬q3 * q4 ^ 2 * q5 ^ 2 / (q6 * q8) = (q9 * wt a ^ 2 * wt b ^ 2 / (q10 * q11)) ^ 4 :)) => have q516 := (fun (q164 : Tropic.Good Mist.kit true false q165) => have q514 := (Tropic.Step.sign_zero _ _ q164
       (Classical.byContradiction q513) :); have q515 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q165) (Tropic.Op.eqSub Mist.kit q23 q36) q514 :); (q1 q515 :) :); have q527 := (fun (q163 : Tropic.Good Mist.kit false false q64) =>
       have q518 := (@Iff.mp (Tropic.Good Mist.kit true true q64) (Tropic.Good Mist.kit true true (Tropic.Op.pow Mist.kit q9 4)) (Mist.Rule.eq_sign _ _ true q334) (Tropic.Step.of_zero Mist.kit q64 true q163) :); have q519 := (@Iff.mp
       (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit q9 4)) (Tropic.Good Mist.kit false false q9) q335 (Tropic.Step.sign_zero _ _ q517 q518) :); have q520 := (Tropic.Step.prod_left Mist.kit q9 (Tropic.Op.pow Mist.kit
       (wt a) 2) q26 rfl q519 :); have q521 := (Tropic.Step.prod_left Mist.kit q26 (Tropic.Op.pow Mist.kit (wt b) 2) q29 (@Eq.refl ℝ q29) q520 :); have q522 := (Tropic.Step.prod_left Mist.kit q29 q33 q34
       (Tropic.Op.divRow Mist.kit q29 q32) q521 :); have q523 := (@Iff.mpr (Tropic.Good Mist.kit false false q36) (Tropic.Good Mist.kit false false q34) q507 q522 :); (Mist.Rule.bridge_pn q23 q36 true q516
       (Tropic.Step.of_zero Mist.kit q36 true q523) q525 :) :); have q531 := (fun (q162 : Tropic.Good Mist.kit false false q59) => have q529 := (@Iff.mp (Tropic.Good Mist.kit true true q59) (Tropic.Good Mist.kit true true q65)
       (Mist.Rule.eq_sign _ _ true q333) (Tropic.Step.of_zero Mist.kit q59 true q162) :); (Tropic.Step.prod_nz Mist.kit q64 q49 q65 rfl q527 q450 (Tropic.Step.sign_zero _ _ q528 q529) :) :); have q543 := (fun
       (q161 : Tropic.Good Mist.kit false false q3) => have q536 := (Tropic.Step.prod_sign _ _ _ q62 (@Eq.refl ℝ q62) _ _ (Tropic.Step.of_zero Mist.kit q3 true q161) q535 :); have q537 := (@Iff.mpr (Tropic.Good Mist.kit true true q56)
       (Tropic.Good Mist.kit true true q62) (Mist.Rule.eq_sign _ _ true q309) q536 :); have q538 := (Tropic.Step.prod_sign _ _ _ q58 rfl _ _ q537 q329 :); have q539 := (@Iff.mpr (Tropic.Good Mist.kit true true q39)
       (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true q331) q538 :); have q540 := (@Iff.mp (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q41) (Mist.Rule.eq_sign _ _ true e) q539 :);
       have q541 := (@Iff.mp (Tropic.Good Mist.kit true true q41) (Tropic.Good Mist.kit true true q60) (Mist.Rule.eq_sign _ _ true q332) q540 :); (Tropic.Step.prod_nz Mist.kit q59 q53 q60 rfl q531 q465
       (Tropic.Step.sign_zero _ _ q534 q541) :) :); have q556 := (fun (q545 : Tropic.Good Mist.kit false false q43) => have q547 := (@Iff.mpr (Tropic.Good Mist.kit false false q66) (Tropic.Good Mist.kit false false q43)
       (Tropic.Step.pow_zero_link Mist.kit q43 q66 1 rfl) q545 :); have q548 := (@Iff.mpr (Tropic.Good Mist.kit true true q61) (Tropic.Good Mist.kit true true q66) (Mist.Rule.eq_sign _ _ true q297)
       (Tropic.Step.of_zero Mist.kit q66 true q547) :); have q549 := (Tropic.Step.prod_sign Mist.kit q3 q61 q62 (@Eq.refl ℝ q62) false true (And.left q546) q548 :); have q550 := (@Iff.mpr (Tropic.Good Mist.kit true true q56)
       (Tropic.Good Mist.kit true true q62) (Mist.Rule.eq_sign _ _ true q309) q549 :); have q551 := (Tropic.Step.prod_sign _ _ _ q58 rfl _ _ q550 q329 :); have q552 := (@Iff.mpr (Tropic.Good Mist.kit true true q39)
       (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true q331) q551 :); have q553 := (@Iff.mp (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q41) (Mist.Rule.eq_sign _ _ true e) q552 :);
       have q554 := (@Iff.mp (Tropic.Good Mist.kit true true q41) (Tropic.Good Mist.kit true true q60) (Mist.Rule.eq_sign _ _ true q332) q553 :); (Tropic.Step.prod_nz Mist.kit q59 q53 q60 rfl q531 q465
       (Tropic.Step.sign_zero _ _ q534 q554) :) :); have q563 := (fun (q557 : Tropic.Good Mist.kit false false q42) => have q558 := (Tropic.Step.prod_right _ q9 _ q26 rfl (@Iff.mpr _ _ q348 (@Iff.mp _ _ q347 q557)) :);
       have q559 := (Tropic.Step.prod_left Mist.kit q26 (Tropic.Op.pow Mist.kit (wt b) 2) q29 (@Eq.refl ℝ q29) q558 :); have q560 := (Tropic.Step.prod_left Mist.kit q29 q33 q34 (Tropic.Op.divRow Mist.kit q29 q32) q559 :);
       have q561 := (@Iff.mpr (Tropic.Good Mist.kit false false q36) (Tropic.Good Mist.kit false false q34) q507 q560 :); (Mist.Rule.bridge_pn q23 q36 true q516 (Tropic.Step.of_zero Mist.kit q36 true q561) q525 :) :); have q567 := (fun
       (q544 : Tropic.Good Mist.kit false false q12) => have q564 := (Tropic.Step.of_zero Mist.kit q4 true (@Iff.mp _ _ (Tropic.Step.pow_zero_link Mist.kit q4 q12 1 rfl) q544) :); have q565 := (@Iff.mpr (Tropic.Good Mist.kit true true q44)
       (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ _ true (dup H a)) q564 :); (Tropic.Step.prod_nz Mist.kit q43 q42 q44 rfl q556 q563 (Tropic.Step.sign_zero _ _ q295 q565) :) :);
       have q568 := (Tropic.Step.prod_nz Mist.kit q3 q12 q14 rfl q543 q567 :); have q569 := (Tropic.Step.of_zero Mist.kit q16 true (Mist.Rule.log_mul _ _ _ rfl q568) :); have q570 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _
       (Tropic.spot_intro Mist.kit q67 4 q16 337 rfl rfl) q569 :); have q580 := (fun (q572 : Tropic.Good Mist.kit false false q46) => have q573 := (@Iff.mpr (Tropic.Good Mist.kit false false q63) (Tropic.Good Mist.kit false false q46)
       (Tropic.Step.pow_zero_link Mist.kit q46 q63 1 rfl) q572 :); have q574 := (@Iff.mpr (Tropic.Good Mist.kit true true q57) (Tropic.Good Mist.kit true true q63) (Mist.Rule.eq_sign _ _ true q317)
       (Tropic.Step.of_zero Mist.kit q63 true q573) :); have q575 := (Tropic.Step.prod_sign Mist.kit q56 q57 q58 (@Eq.refl ℝ q58) false true (And.left q328) q574 :); have q576 := (@Iff.mpr (Tropic.Good Mist.kit true true q39)
       (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true q331) q575 :); have q577 := (@Iff.mp (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q41) (Mist.Rule.eq_sign _ _ true e) q576 :);
       have q578 := (@Iff.mp (Tropic.Good Mist.kit true true q41) (Tropic.Good Mist.kit true true q60) (Mist.Rule.eq_sign _ _ true q332) q577 :); (Tropic.Step.prod_nz Mist.kit q59 q53 q60 rfl q531 q465
       (Tropic.Step.sign_zero _ _ q534 q578) :) :); have q587 := (fun (q581 : Tropic.Good Mist.kit false false q45) => have q582 := (@Iff.mpr (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit (wt b) 2))
       (Tropic.Good Mist.kit false false (wt b)) q364 (@Iff.mp _ _ q363 q581) :); have q583 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl ℝ q29) q582 :); have q584 := (Tropic.Step.prod_left Mist.kit q29 q33 q34
       (Tropic.Op.divRow Mist.kit q29 q32) q583 :); have q585 := (@Iff.mpr (Tropic.Good Mist.kit false false q36) (Tropic.Good Mist.kit false false q34) q507 q584 :); (Mist.Rule.bridge_pn q23 q36 true q516
       (Tropic.Step.of_zero Mist.kit q36 true q585) q525 :) :); have q591 := (fun (q571 : Tropic.Good Mist.kit false false q17) => have q588 := (Tropic.Step.of_zero Mist.kit q5 true (@Iff.mp _ _
       (Tropic.Step.pow_zero_link Mist.kit q5 q17 1 rfl) q571) :); have q589 := (@Iff.mpr (Tropic.Good Mist.kit true true q47) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign _ _ true (dup H b)) q588 :);
       (Tropic.Step.prod_nz Mist.kit q46 q45 q47 rfl q580 q587 (Tropic.Step.sign_zero _ _ q315 q589) :) :); have q592 := (Tropic.Step.prod_nz Mist.kit q14 q17 q18 (@Eq.refl ℝ q18) q568 q591 :);
       have q593 := (Tropic.Step.of_zero Mist.kit q20 true (Mist.Rule.log_mul _ _ _ rfl q592) :); have q594 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _ (Tropic.spot_intro Mist.kit q67 9 q20 337 rfl rfl) q593 :);
       have q595 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 4))) q570 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 9))) q594 :); have q596 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q157 _ q160) _ q595 :); have q597 := (Tropic.Step.prod_nz Mist.kit q18 q22 q23 (Tropic.Op.divRow Mist.kit q18 q21) q592 q287 :); have q598 := (Mist.Rule.log_mul _ _ _
       (Tropic.Op.divRow Mist.kit q18 q21) q597 :); have q599 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q91 (Tropic.Step.of_zero Mist.kit q25 true q598) :); have q602 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 337 14))
       (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q600 q601) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 19))) q599 :); have q608 := (fun (q603 : Tropic.Good Mist.kit false false q26) => have q604 := (Tropic.Step.prod_left Mist.kit q26
       (Tropic.Op.pow Mist.kit (wt b) 2) q29 (@Eq.refl ℝ q29) q603 :); have q605 := (Tropic.Step.prod_left Mist.kit q29 q33 q34 (Tropic.Op.divRow Mist.kit q29 q32) q604 :); have q606 := (@Iff.mpr (Tropic.Good Mist.kit false false q36)
       (Tropic.Good Mist.kit false false q34) q507 q605 :); (Mist.Rule.bridge_pn q23 q36 true q516 (Tropic.Step.of_zero Mist.kit q36 true q606) q525 :) :); have q609 := (Tropic.Step.of_zero Mist.kit q28 false
       (Mist.Rule.log_mul _ _ _ rfl q608) :); have q610 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 337 25)) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q96 q609) 4 :); have q615 := (fun (q611 : Tropic.Good Mist.kit false false q29) =>
       have q612 := (Tropic.Step.prod_left Mist.kit q29 q33 q34 (Tropic.Op.divRow Mist.kit q29 q32) q611 :); have q613 := (@Iff.mpr (Tropic.Good Mist.kit false false q36) (Tropic.Good Mist.kit false false q34) q507 q612 :);
       (Mist.Rule.bridge_pn q23 q36 true q516 (Tropic.Step.of_zero Mist.kit q36 true q613) q525 :) :); have q616 := (Tropic.Step.of_zero Mist.kit q31 false (Mist.Rule.log_mul _ _ _ rfl q615) :); have q617 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.spot (Nat.pow 337 30)) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q105 q616) 4 :); have q621 := (Tropic.Lin.plus _ _ _ _ _ q610 _ (Tropic.Lin.plus _ _ _ _ _ q617 _ q620) :); have q622 := (Tropic.Lin.plus _ _ _ _ _ q596 _
       (Tropic.Lin.plus _ _ _ _ _ q602 _ q621) :); have q626 := (fun (q623 : Tropic.Good Mist.kit false false q34) => have q624 := (@Iff.mpr (Tropic.Good Mist.kit false false q36) (Tropic.Good Mist.kit false false q34) q507 q623 :);
       (Mist.Rule.bridge_pn q23 q36 true q516 (Tropic.Step.of_zero Mist.kit q36 true q624) q525 :) :); have q627 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q29 q32) q626 :); have q628 := (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q395
       (Tropic.Step.of_zero Mist.kit q35 false q627) :); have q629 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 337 39)) q628 4 :); have q631 := (Tropic.Step.prod_nz Mist.kit q43 q42 q44 rfl q556 q563 :);
       have q632 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q43) (Real.log q42)) (Real.log q44)) true (Mist.Rule.log_mul _ _ _ rfl q631) :); have q633 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 48))) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q630 q632) 2 :); have q635 := (Tropic.Step.prod_nz Mist.kit q46 q45 q47 rfl q580 q587 :); have q636 := (Tropic.Step.of_zero Mist.kit
       (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q46) (Real.log q45)) (Real.log q47)) true (Mist.Rule.log_mul _ _ _ rfl q635) :); have q637 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 53)))
       (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q634 q636) 2 :); have q640 := (Tropic.Lin.plus _ _ _ _ _ q637 (Tropic.Pack.spot (Nat.pow 337 58)) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q638 q639) :); have q641 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q629 _ q633) _ q640 :); have q648 := (fun (q642 : Tropic.Good Mist.kit false false q56) => have q643 := (Tropic.Step.prod_sign _ _ _ q58 rfl _ _ (Tropic.Step.of_zero Mist.kit q56 true q642) q329 :);
       have q644 := (@Iff.mpr (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true q331) q643 :); have q645 := (@Iff.mp (Tropic.Good Mist.kit true true q39)
       (Tropic.Good Mist.kit true true q41) (Mist.Rule.eq_sign _ _ true e) q644 :); have q646 := (@Iff.mp (Tropic.Good Mist.kit true true q41) (Tropic.Good Mist.kit true true q60) (Mist.Rule.eq_sign _ _ true q332) q645 :);
       (Tropic.Step.prod_nz Mist.kit q59 q53 q60 rfl q531 q465 (Tropic.Step.sign_zero _ _ q534 q646) :) :); have q655 := (fun (q649 : Tropic.Good Mist.kit false false q57) => have q650 := (Tropic.Step.prod_sign Mist.kit q56 q57 q58
       (@Eq.refl ℝ q58) false true (And.left q328) (Tropic.Step.of_zero Mist.kit q57 true q649) :); have q651 := (@Iff.mpr (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true q331) q650 :);
       have q652 := (@Iff.mp (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q41) (Mist.Rule.eq_sign _ _ true e) q651 :); have q653 := (@Iff.mp (Tropic.Good Mist.kit true true q41) (Tropic.Good Mist.kit true true q60)
       (Mist.Rule.eq_sign _ _ true q332) q652 :); (Tropic.Step.prod_nz Mist.kit q59 q53 q60 rfl q531 q465 (Tropic.Step.sign_zero _ _ q534 q653) :) :); have q656 := (Tropic.Step.prod_nz Mist.kit q56 q57 q58 rfl q648 q655 :);
       have q657 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q56) (Real.log q57)) (Real.log q58)) false (Mist.Rule.log_mul _ _ _ rfl q656) :); have q660 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 337 63)) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q658 q659) (Tropic.Pack.spot (Nat.pow 337 68)) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q474 q657) :);
       have q662 := (Tropic.Step.prod_nz Mist.kit q59 q53 q60 rfl q531 q465 :); have q663 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q59) q54) (Real.log q60)) true
       (Mist.Rule.log_mul _ _ _ rfl q662) :); have q672 := (fun (q664 : Tropic.Good Mist.kit false false q61) => have q665 := (Tropic.Step.prod_sign Mist.kit q3 q61 q62 (@Eq.refl ℝ q62) false true (And.left q546)
       (Tropic.Step.of_zero Mist.kit q61 true q664) :); have q666 := (@Iff.mpr (Tropic.Good Mist.kit true true q56) (Tropic.Good Mist.kit true true q62) (Mist.Rule.eq_sign _ _ true q309) q665 :);
       have q667 := (Tropic.Step.prod_sign _ _ _ q58 (@Eq.refl ℝ q58) _ _ q666 q329 :); have q668 := (@Iff.mpr (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true q331) q667 :);
       have q669 := (@Iff.mp (Tropic.Good Mist.kit true true q39) (Tropic.Good Mist.kit true true q41) (Mist.Rule.eq_sign _ _ true e) q668 :); have q670 := (@Iff.mp (Tropic.Good Mist.kit true true q41) (Tropic.Good Mist.kit true true q60)
       (Mist.Rule.eq_sign _ _ true q332) q669 :); (Tropic.Step.prod_nz Mist.kit q59 q53 q60 rfl q531 q465 (Tropic.Step.sign_zero _ _ q534 q670) :) :); have q673 := (Tropic.Step.prod_nz Mist.kit q3 q61 q62 rfl q543 q672 :);
       have q674 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13 (Real.log q61)) (Real.log q62)) false (Mist.Rule.log_mul _ _ _ rfl q673) :);
       have q676 := (Tropic.Step.prod_nz Mist.kit q64 q49 q65 rfl q527 q450 :); have q677 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q64) q50) (Real.log q65)) true
       (Mist.Rule.log_mul _ _ _ rfl q676) :); have q678 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 337 76)) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q488 q674) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 81)))
       (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q675 q677) :); have q679 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 72))) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q661 q663) _ q678 :);
       have q680 := (Tropic.Lin.plus _ _ _ _ _ q641 _ (Tropic.Lin.plus _ _ _ _ _ q660 _ q679) :); have q683 := (fun (q681 : Tropic.Good Mist.kit true true q23) => Tropic.Step.prod_nz Mist.kit q18 q22 q23
       (Tropic.Op.divRow Mist.kit q18 q21) q592 q287 (Tropic.Step.sign_zero _ _ q525 q681) :); (Tropic.Lin.finish Mist.kit q67 true q37 false (Tropic.Pack.spot (Nat.pow 337 42)) (@Tropic.spot_intro _ _ 42 _ 337 rfl rfl) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 2)) (Tropic.Pack.spot (Nat.pow 337 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 3))))) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 4)) (Tropic.Pack.spot (Nat.pow 337 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 6)) 1)
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 7)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 5)) (Tropic.Pack.spot (Nat.pow 337 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 8))))))
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 9)) (Tropic.Pack.spot (Nat.pow 337 10)))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 11))
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 14)) (Tropic.Pack.spot (Nat.pow 337 15)))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 16)) (Tropic.Pack.spot (Nat.pow 337 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 17)))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 10)) (Tropic.Pack.spot (Nat.pow 337 16))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 19)) (Tropic.Pack.spot (Nat.pow 337 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 18)))) (Tropic.Pack.times
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 22)) 2)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 23)) (Tropic.Pack.spot (Nat.pow 337 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 24)))) 4) (Tropic.Pack.times
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 25)) (Tropic.Pack.spot (Nat.pow 337 26)))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 24))))) 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 28)) 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 26)) (Tropic.Pack.spot (Nat.pow 337 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 29)))) 4) (Tropic.Pack.times
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 30)) (Tropic.Pack.spot (Nat.pow 337 31)))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 29))))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 32)) (Tropic.Pack.spot (Nat.pow 337 33))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 34))))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 35))
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 34)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 37)) (Tropic.Pack.spot (Nat.pow 337 36)))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 17))))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 31)) (Tropic.Pack.spot (Nat.pow 337 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 38)))) 4)))) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 39)) (Tropic.Pack.spot (Nat.pow 337 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 38))))) 4) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 41)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 40)) 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 42)) (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 20)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 43))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 44)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 45)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 22)) 4))) 2)
                                                                                                  (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 46)) (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 47))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 48)) (Tropic.Pack.spot (Nat.pow 337 49))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 47)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 49)) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 1))))) 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 50)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 28)) 4))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 51)) (Tropic.Pack.spot (Nat.pow 337 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 52))))) 2) (Tropic.Pack.times
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 53)) (Tropic.Pack.spot (Nat.pow 337 54))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 52)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 54)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 7))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 55)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 32)) 4)))))
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 56)) (Tropic.Pack.spot (Nat.pow 337 55)))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 57)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 58)) (Tropic.Pack.spot (Nat.pow 337 59))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 57)))))))) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 59)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 60)) 1) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 33)) 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 61)) (Tropic.Pack.spot (Nat.pow 337 60))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 62)))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 63)) (Tropic.Pack.spot (Nat.pow 337 64))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 62))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 64))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 65))
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 66))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 67))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 68)) (Tropic.Pack.spot (Nat.pow 337 69))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 67))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 43)) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 69))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 70)) (Tropic.Pack.spot (Nat.pow 337 61))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 71))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 72)) (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 73))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 71)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 44))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 73)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 2)) (Tropic.Pack.spot (Nat.pow 337 74))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 75))))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 76)) (Tropic.Pack.spot (Nat.pow 337 77)))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 75)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 65)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 77))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 78)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 51)) 2))))))) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 66)) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 78))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 79))
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 56))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 80)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 81)) (Tropic.Pack.spot (Nat.pow 337 82))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 80)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 70)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 82))))))
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 83)) 1)
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 46)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 74)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 83)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 84)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 23)) 4))) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 79)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 84)))))))))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 17))) 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 4))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 14)) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 19)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 25)) 4) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 30)) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 35))) 4)))))
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 337 39)) 4) (Tropic.Pack.times
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 48))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 337 53))) 2) (Tropic.Pack.spot (Nat.pow 337 58)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 337 63))
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 68))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 72))) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.spot (Nat.pow 337 76)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 337 81)))))))) (Tropic.Lin.plus _ _ _ _ _ q622 _ q680) 0
                                                                                                  (@Tropic.checked _ q67 _ 337 rfl rfl) (Mist.Rule.bridge_sr q23 q36 false q516 q683) :)
     exact Classical.byContradiction q685)

set_option maxHeartbeats 4000000 in
lemma normer (h : X.MetricInput w C) (n : ℤ) (x : X) :
    w.v (X.normer n x) * wt x ^ (n.natAbs ^ 2) = wt (n • x) := by
  obtain ⟨b, hb, he⟩ := h.mulBounds n
  let d := n.natAbs ^ 2
  apply (div_eq_one_iff_eq (H.pos _).ne').mp
  have hC : 0 < C := zero_lt_one.trans_le H.one_le
  refine fourth_rigid ((2 : ℤ) • ·)
    (fun x => w.v (X.normer n x) * wt x ^ d / wt (n • x))
    (b * C ^ d * C) (by positivity) ?_ ?_ x
  · intro y
    specialize he y
    unfold mulRatio at he
    have hl := pow_le_pow_left₀ (inv_nonneg.mpr hC.le) (H.bound y).1 d
    have hu := pow_le_pow_left₀ (mul_pos (H.pos _) (X.size_pos ..)).le (H.bound y).2 d
    rw [inv_pow, mul_pow] at hl
    rw [mul_pow] at hu
    change b⁻¹ ≤ _ / X.size w y ^ d ∧ _ / X.size w y ^ d ≤ b at he
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := C ^ d
     let q3 := DFunLike.coe (World.v w) (AV.normer X n y)
     let q4 := wt y ^ d
     let q5 := wt (n • y)
     let q6 := q3 * q4 / q5
     let q7 := Real.log q2
     let q8 : ℝ := Tropic.Op.add Mist.kit (Real.log b) q7
     let q9 : ℝ := Tropic.Op.mul Mist.kit b q2
     let q10 := Real.log q9
     let q11 : ℝ := Tropic.Op.sub Mist.kit q8 q10
     let q12 : ℝ := Tropic.Op.add Mist.kit q10 (Real.log C)
     let q13 : ℝ := Tropic.Op.mul Mist.kit q9 C
     let q14 := Real.log q13
     let q15 : ℝ := Tropic.Op.sub Mist.kit q12 q14
     let q16 : ℝ := Tropic.Op.inv Mist.kit q13
     let q17 := Real.log q16
     let q18 := Real.log q3
     let q19 : ℝ := Tropic.Op.add Mist.kit q18 (Real.log q4)
     let q20 : ℝ := Tropic.Op.mul Mist.kit q3 q4
     let q21 := Real.log q20
     let q22 : ℝ := Tropic.Op.sub Mist.kit q19 q21
     let q23 : ℝ := Tropic.Op.inv Mist.kit q5
     let q24 : ℝ := Tropic.Op.add Mist.kit q21 (Real.log q23)
     let q25 : ℝ := Tropic.Op.div Mist.kit q20 q5
     let q26 := Real.log q25
     let q27 : ℝ := Tropic.Op.sub Mist.kit q24 q26
     let q28 : ℝ := Tropic.Op.sub Mist.kit q17 q26
     let q29 : ℝ := Tropic.Op.inv Mist.kit b
     let q30 := PV.size X.toPV w (n • y)
     let q31 := Real.log q30
     let q32 : ℝ := Tropic.Op.add Mist.kit q18 q31
     let q33 : ℝ := Tropic.Op.mul Mist.kit q3 q30
     let q34 := Real.log q33
     let q35 : ℝ := Tropic.Op.sub Mist.kit q32 q34
     let q36 := PV.size X.toPV w y ^ d
     let q37 : ℝ := Tropic.Op.inv Mist.kit q36
     let q38 : ℝ := Tropic.Op.add Mist.kit q34 (Real.log q37)
     let q39 : ℝ := Tropic.Op.div Mist.kit q33 q36
     let q40 := Real.log q39
     let q41 : ℝ := Tropic.Op.sub Mist.kit q38 q40
     let q42 : ℝ := Tropic.Op.inv Mist.kit q2
     let q43 := Real.log q42
     let q44 : ℝ := Tropic.Op.add Mist.kit (Real.log q4) (Real.log q36)
     let q45 : ℝ := Tropic.Op.mul Mist.kit q4 q36
     let q46 := Real.log q45
     let q47 : ℝ := Tropic.Op.sub Mist.kit q44 q46
     let q48 : ℝ := Tropic.Op.add Mist.kit (Real.log q5) q31
     let q49 : ℝ := Tropic.Op.mul Mist.kit q5 q30
     let q50 := Real.log q49
     let q51 : ℝ := Tropic.Op.sub Mist.kit q48 q50
     let q52 : ℝ := Tropic.Op.sub Mist.kit q26 q14
     let q53 : ℝ := Tropic.Op.inv Mist.kit C
     let q54 : (Tropic.Basis Mist.kit) := { base := 89, env := Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log b) fun h => q7)
                                              (Tropic.fork Mist.kit 2 (fun h => q8) (Tropic.fork Mist.kit 3 (fun h => q11) fun h => q10))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log C) (Tropic.fork Mist.kit 6
                                              (fun h => q12) fun h => q15)) (Tropic.fork Mist.kit 8 (fun h => q14) (Tropic.fork Mist.kit 9 (fun h => q17) fun h => Tropic.Step.zero Mist.kit)))) (Tropic.fork Mist.kit 16
                                              (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 11 (fun h => q18) (Tropic.fork Mist.kit 12 (fun h => Real.log q4) fun h => q19)) (Tropic.fork Mist.kit 14 (fun h => q22) (Tropic.fork Mist.kit 15
                                              (fun h => q21) fun h => Real.log q23))) (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (fun h => Real.log q5) (Tropic.fork Mist.kit 18 (fun h => q24) fun h => q27)) (Tropic.fork Mist.kit 20
                                              (fun h => q26) (Tropic.fork Mist.kit 21 (fun h => q28) fun h => Real.log q29))))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 23 (fun h =>
       q31) (Tropic.fork Mist.kit 24 (fun h => q32) fun h => q35)) (Tropic.fork Mist.kit 26 (fun h => q34) (Tropic.fork Mist.kit 27 (fun h => Real.log q37) fun h => Real.log q36))) (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 29 (fun h =>
       q38) (Tropic.fork Mist.kit 30 (fun h => q41) fun h => q40)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Real.log q29) q40) (Tropic.fork Mist.kit 33 (fun h => q43) fun h => q44)))) (Tropic.fork Mist.kit 40
       (Tropic.fork Mist.kit 37 (Tropic.fork Mist.kit 35 (fun h => q47) (Tropic.fork Mist.kit 36 (fun h => q46) fun h => Tropic.Op.sub Mist.kit q43 q46)) (Tropic.fork Mist.kit 38 (fun h => q48) (Tropic.fork Mist.kit 39 (fun h => q51)
       fun h => q50))) (Tropic.fork Mist.kit 43 (Tropic.fork Mist.kit 41 (fun h => Tropic.Op.sub Mist.kit q50 (Real.log C)) (Tropic.fork Mist.kit 42 (fun h => q52) fun h => Tropic.Op.sub Mist.kit q40 (Real.log b))) (Tropic.fork Mist.kit 44
       (fun h => Tropic.Op.sub Mist.kit q46 q7) (Tropic.fork Mist.kit 45 (fun h => Real.log q53) fun h => Tropic.Op.sub Mist.kit (Real.log q53) q50))))) }
     have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q54 3 q11 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 4 q10 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 2 q8 89 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
     have q56 := Tropic.spot_intro Mist.kit q54 5 (Real.log C) 89 rfl rfl
     have q57 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q54 4 q10 89 rfl rfl) _ _ q56 _ _ (Tropic.spot_intro Mist.kit q54 6 q12 89 rfl rfl) rfl
     have q58 := Tropic.Lin.rzPlus _ _ _ q55 _ (Tropic.Lin.rzNeg _ _ _ q57)
     have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 89 rfl rfl) rfl)) _ q58
     have q60 := Tropic.Lin.radd Mist.kit q54 q15 (Tropic.Pack.spot (Nat.pow 89 7)) (Tropic.spot_intro Mist.kit q54 7 q15 89 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 89 8)) (Tropic.spot_intro Mist.kit q54 8 q14 89 rfl rfl) q12
       (Tropic.Pack.spot (Nat.pow 89 6)) (Tropic.spot_intro Mist.kit q54 6 q12 89 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q14)
     have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q54 _ (@Tropic.Lin.radd _ q54 q17 _ (@Tropic.spot_intro _ q54 9 q17 89 rfl rfl) q14 _ (Tropic.spot_intro Mist.kit q54 8 q14 89 rfl rfl) _ _
       (@Tropic.spot_intro _ q54 10 _ 89 rfl rfl) (@Mist.Rule.log_inv q13))) _ (@Tropic.Lin.rzNeg _ q54 _ (@Tropic.Lin.radd _ q54 q18 _ (@Tropic.spot_intro _ q54 11 q18 89 rfl rfl) _ _ (@Tropic.spot_intro _ q54 12 _ 89 rfl rfl) q19 _
       (@Tropic.spot_intro _ q54 13 q19 89 rfl rfl) rfl))
     have q62 := Tropic.Lin.rzPlus Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 7)) (Tropic.Pack.spot (Nat.pow 89 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 6)))) q60 (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 9)) (Tropic.Pack.spot (Nat.pow 89 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 89 11)) (Tropic.Pack.spot (Nat.pow 89 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 13)))))) q61
     have q63 := Tropic.Lin.radd Mist.kit q54 q22 (Tropic.Pack.spot (Nat.pow 89 14)) (Tropic.spot_intro Mist.kit q54 14 q22 89 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 89 15)) (Tropic.spot_intro Mist.kit q54 15 q21 89 rfl rfl) q19
       (Tropic.Pack.spot (Nat.pow 89 13)) (Tropic.spot_intro Mist.kit q54 13 q19 89 rfl rfl) (Tropic.Op.subRow Mist.kit q19 q21)
     have q64 := Tropic.spot_intro Mist.kit q54 16 (Real.log q23) 89 rfl rfl
     have q65 := Tropic.spot_intro Mist.kit q54 17 (Real.log q5) 89 rfl rfl
     have q66 := Tropic.spot_intro Mist.kit q54 10 (Tropic.Step.zero Mist.kit) 89 rfl rfl
     have q67 := Tropic.Lin.radd _ _ _ _ q64 _ _ q65 _ _ q66 (Mist.Rule.log_inv q5)
     have q68 := Tropic.Lin.rzPlus _ _ _ q67 _ (@Tropic.Lin.rzNeg _ q54 _ (@Tropic.Lin.radd _ q54 q21 _ (Tropic.spot_intro Mist.kit q54 15 q21 89 rfl rfl) _ _ q64 q24 _ (@Tropic.spot_intro _ q54 18 q24 89 rfl rfl) rfl))
     have q69 := Tropic.Lin.rzPlus Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 14)) (Tropic.Pack.spot (Nat.pow 89 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 13)))) q63 (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 16)) (Tropic.Pack.spot (Nat.pow 89 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 89 15)) (Tropic.Pack.spot (Nat.pow 89 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 18)))))) q68
     have q70 := Tropic.Lin.radd Mist.kit q54 q27 (Tropic.Pack.spot (Nat.pow 89 19)) (Tropic.spot_intro Mist.kit q54 19 q27 89 rfl rfl) q26 (Tropic.Pack.spot (Nat.pow 89 20)) (Tropic.spot_intro Mist.kit q54 20 q26 89 rfl rfl) q24
       (Tropic.Pack.spot (Nat.pow 89 18)) (Tropic.spot_intro Mist.kit q54 18 q24 89 rfl rfl) (Tropic.Op.subRow Mist.kit q24 q26)
     have q71 := Tropic.spot_intro Mist.kit q54 22 (Real.log q29) 89 rfl rfl
     have q72 := Tropic.spot_intro Mist.kit q54 0 (Real.log b) 89 rfl rfl
     have q73 := Tropic.Lin.radd _ _ _ _ q71 _ _ q72 _ _ q66 (Mist.Rule.log_inv b)
     have q74 := Tropic.Lin.radd Mist.kit q54 q28 (Tropic.Pack.spot (Nat.pow 89 21)) (Tropic.spot_intro Mist.kit q54 21 q28 89 rfl rfl) q26 (Tropic.Pack.spot (Nat.pow 89 20)) (Tropic.spot_intro Mist.kit q54 20 q26 89 rfl rfl) q17
       (Tropic.Pack.spot (Nat.pow 89 9)) (Tropic.spot_intro Mist.kit q54 9 q17 89 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q26)
     have q75 := Tropic.Lin.rzNeg Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 21)) (Tropic.Pack.spot (Nat.pow 89 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 9)))) q74
     have q76 := Tropic.Lin.rzPlus Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 19)) (Tropic.Pack.spot (Nat.pow 89 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 18)))) q70 (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 21)) (Tropic.Pack.spot (Nat.pow 89 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 89 22)) (Tropic.Pack.spot (Nat.pow 89 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 10))))) (Tropic.Lin.rzPlus _ _ _ q75 _ q73)
     have q77 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q59 _ q62) _ (Tropic.Lin.rzPlus _ _ _ q69 _ q76)
     have q78 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q54 11 q18 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 23 q31 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 24 q32 89 rfl rfl) rfl
     have q79 := Tropic.Lin.radd Mist.kit q54 q35 (Tropic.Pack.spot (Nat.pow 89 25)) (Tropic.spot_intro Mist.kit q54 25 q35 89 rfl rfl) q34 (Tropic.Pack.spot (Nat.pow 89 26)) (Tropic.spot_intro Mist.kit q54 26 q34 89 rfl rfl) q32
       (Tropic.Pack.spot (Nat.pow 89 24)) (Tropic.spot_intro Mist.kit q54 24 q32 89 rfl rfl) (Tropic.Op.subRow Mist.kit q32 q34)
     have q80 := Tropic.Lin.rzNeg Mist.kit q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 25)) (Tropic.Pack.spot (Nat.pow 89 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 24)))) q79
     have q81 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q54 _ _ (@Tropic.spot_intro _ q54 27 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ q54 28 _ 89 rfl rfl) _ _ q66 (@Mist.Rule.log_inv q36))
     have q82 := Tropic.Lin.rzPlus _ _ _ q78 _ (Tropic.Lin.rzPlus _ _ _ q80 _ q81)
     have q83 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q54 30 q41 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 31 q40 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 29 q38 89 rfl rfl) (Tropic.Op.subRow Mist.kit q38 q40)
     have q84 := Tropic.spot_intro Mist.kit q54 32 (Tropic.Op.sub Mist.kit (Real.log q29) q40) 89 rfl rfl
     have q85 := Tropic.Lin.radd _ _ _ _ q84 _ _ (Tropic.spot_intro Mist.kit q54 31 q40 89 rfl rfl) _ _ q71 (Tropic.Op.subRow Mist.kit (Real.log q29) q40)
     have q86 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q83) _ q85
     have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q54 q34 _ (Tropic.spot_intro Mist.kit q54 26 q34 89 rfl rfl) _ _ (@Tropic.spot_intro _ q54 27 _ 89 rfl rfl) q38 _ (@Tropic.spot_intro _ q54 29 q38 89 rfl rfl) rfl) _ q86
     have q88 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q54 33 q43 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 1 q7 89 rfl rfl) _ _ q66 (Mist.Rule.log_inv q2)
     have q89 := Tropic.spot_intro Mist.kit q54 12 (Real.log q4) 89 rfl rfl
     have q90 := Tropic.spot_intro Mist.kit q54 28 (Real.log q36) 89 rfl rfl
     have q91 := Tropic.Lin.radd _ _ _ _ q89 _ _ q90 _ _ (Tropic.spot_intro Mist.kit q54 34 q44 89 rfl rfl) rfl
     have q92 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q54 35 q47 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 36 q46 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 34 q44 89 rfl rfl) (Tropic.Op.subRow Mist.kit q44 q46)
     have q93 := Tropic.Lin.rzPlus _ _ _ q91 _ (Tropic.Lin.rzNeg _ _ _ q92)
     have q94 := Tropic.spot_intro Mist.kit q54 37 (Tropic.Op.sub Mist.kit q43 q46) 89 rfl rfl
     have q95 := Tropic.Lin.radd _ _ _ _ q94 _ _ (Tropic.spot_intro Mist.kit q54 36 q46 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 33 q43 89 rfl rfl) (Tropic.Op.subRow Mist.kit q43 q46)
     have q96 := Tropic.Lin.radd _ _ _ _ q65 _ _ (Tropic.spot_intro Mist.kit q54 23 q31 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 38 q48 89 rfl rfl) rfl
     have q97 := Tropic.Lin.rzPlus _ _ _ q95 _ (Tropic.Lin.rzNeg _ _ _ q96)
     have q98 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q54 39 q51 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 40 q50 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 38 q48 89 rfl rfl) (Tropic.Op.subRow Mist.kit q48 q50)
     have q99 := Tropic.spot_intro Mist.kit q54 41 (Tropic.Op.sub Mist.kit q50 (Real.log C)) 89 rfl rfl
     have q100 := Tropic.Lin.radd _ _ _ _ q99 _ _ q56 _ _ (Tropic.spot_intro Mist.kit q54 40 q50 89 rfl rfl) (Tropic.Op.subRow Mist.kit q50 (Real.log C))
     have q101 := Tropic.Lin.rzPlus _ _ _ q97 _ (Tropic.Lin.rzPlus _ _ _ q98 _ q100)
     have q102 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q88 _ q93) _ q101
     have q103 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q82 _ q87) _ q102
     have q104 := Tropic.Lin.ofZero _ _ true q28 _ (Tropic.Lin.rzPlus _ _ _ q77 _ q103)
     have q105 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q107 := Tropic.Step.inv_good Mist.kit b q29 rfl true true
     have q108 := Tropic.Step.inv_good Mist.kit b q29 rfl false false
     let q110 : ℝ := Tropic.Step.one Mist.kit
     have q111 := @Iff.mp (1 ≤ b) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q110 b)) (Tropic.Op.leSub Mist.kit q110 b) hb
     have q113 := fun (q106 : Tropic.Good Mist.kit false false b) => have q109 := (Tropic.Step.of_zero Mist.kit q29 true (Iff.mpr q108 q106) :); have q112 := (Mist.Rule.bridge_nn q110 b true q111 (Iff.mp q107 q109) :);
       (Tropic.Step.pos_one _ q112 :)
     have q115 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) C
     have q116 := Tropic.Step.inv_good Mist.kit C q53 rfl true true
     have q117 := Tropic.Step.inv_good Mist.kit C q53 rfl false false
     have q121 := fun (q114 : Tropic.Good Mist.kit false false q2) => have q118 := (And.left (@Iff.mp _ _ (@And.left _ _ (@Mist.powFacts C _)) q114) :); have q119 := (Tropic.Step.of_zero Mist.kit q53 true (Iff.mpr q117 q118) :);
       (@Iff.mp (0 < C) (¬Tropic.Good Mist.kit true true C) q115 hC (Iff.mp q116 q119) :)
     have q122 := Tropic.Step.prod_nz Mist.kit b q2 q9 rfl q113 q121
     have q123 := Tropic.Step.of_zero Mist.kit q11 true (Mist.Rule.log_mul _ _ _ rfl q122)
     have q124 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro Mist.kit q54 3 q11 89 rfl rfl) q123
     have q125 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 89 10)) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q66 q105) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 3))) q124
     have q129 := fun (q126 : Tropic.Good Mist.kit false false C) => have q127 := (Tropic.Step.of_zero Mist.kit q53 true (Iff.mpr q117 q126) :); (@Iff.mp (0 < C) (¬Tropic.Good Mist.kit true true C) q115 hC (Iff.mp q116 q127) :)
     have q130 := Tropic.Step.prod_nz Mist.kit q9 C q13 (@Eq.refl ℝ q13) q122 q129
     have q131 := Tropic.Step.of_zero Mist.kit q15 true (Mist.Rule.log_mul _ _ _ rfl q130)
     have q132 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro Mist.kit q54 7 q15 89 rfl rfl) q131
     have q137 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q36
     have q138 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ Real.instIsStrictOrderedRing
     have q139 := @pow_pos _ _ _ _ q138 Real.instZeroLEOneClass (PV.size_pos X.toPV w y) d
     have q140 := Tropic.Step.inv_good Mist.kit q36 q37 rfl true true
     let q141 := PV.size X.toPV w y ^ d
     have q143 := fun (q136 : ¬Tropic.Good Mist.kit true false q37) => @Iff.mp (0 < q141) (¬Tropic.Good Mist.kit true true q36) q137 q139 (Iff.mp q140 (Tropic.Step.sign_cover _ _ q136))
     have q145 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q29 q39)) (Tropic.Op.leSub Mist.kit q29 q39) (@And.left _ _ he)
     have q148 := fun (q134 : ¬Tropic.Good Mist.kit true false q30) => have q135 := (Tropic.Step.prod_sign Mist.kit q3 q30 q33 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q134) :);
       have q144 := (Tropic.Step.prod_sign _ _ _ q39 (Tropic.Op.divRow Mist.kit q33 q36) true _ q135 (Classical.byContradiction q143) :); have q146 := (Iff.mp q107 (Mist.Rule.bridge_nn q29 q39 true q145 q144) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q110 b true q111 q146) :)
     have q153 := fun (q133 : Tropic.Good Mist.kit false false q3) => have q149 := (Tropic.Step.prod_sign _ _ _ q33 rfl _ _ (Tropic.Step.of_zero Mist.kit q3 true q133) (Classical.byContradiction q148) :);
       have q150 := (Tropic.Step.prod_sign _ _ _ q39 (Tropic.Op.divRow Mist.kit q33 q36) true _ q149 (Classical.byContradiction q143) :); have q151 := (Iff.mp q107 (Mist.Rule.bridge_nn q29 q39 true q145 q150) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q110 b true q111 q151) :)
     have q155 := Tropic.Step.inv_good Mist.kit q2 q42 rfl false false
     have q156 := Tropic.Step.inv_good Mist.kit q2 q42 rfl true false
     have q159 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q53 q49)) (Tropic.Op.leSub Mist.kit q53 q49) (@And.left _ _ (@bound X w C wt H _))
     have q162 := fun (q158 : ¬Tropic.Good Mist.kit true false q49) => have q160 := (Mist.Rule.bridge_nn q53 q49 true q159 (Tropic.Step.sign_cover _ _ q158) :);
       (@Iff.mp (0 < C) (¬Tropic.Good Mist.kit true true C) q115 hC (Iff.mp q116 q160) :)
     have q163 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q49 C)) (Tropic.Op.leSub Mist.kit q49 C) (@And.right _ _ (@bound X w C wt H _))
     have q165 := fun (q157 : ¬Tropic.Good Mist.kit true false C) => Mist.Rule.bridge_np q49 C true q163 q157 (Classical.byContradiction q162)
     have q166 := And.left (And.right (Mist.powFacts C (Int.natAbs n ^ 2 :)))
     have q167 := Tropic.Op.impApp _ _ q166 (Classical.byContradiction q165)
     have q169 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q42 q45)) (Tropic.Op.leSub Mist.kit q42 q45) hl
     have q174 := fun (q154 : Tropic.Good Mist.kit false false q4) => have q168 := (Tropic.Step.prod_sign _ _ _ q45 rfl _ _ (Tropic.Step.of_zero Mist.kit q4 true q154) (@Iff.mp _ _ (@Tropic.Step.inv_good _ q36 q37 rfl _ _)
       (Classical.byContradiction q143)) :); have q170 := (Tropic.Step.sign_zero _ _ (Iff.mpr q156 q167) (Mist.Rule.bridge_nn q42 q45 true q169 q168) :); have q171 := (Iff.mp (@And.left _ _ (@Mist.powFacts C _)) (Iff.mp q155 q170) :);
       have q172 := (Tropic.Step.of_zero Mist.kit q53 true (Iff.mpr q117 (And.left q171)) :); (@Iff.mp (0 < C) (¬Tropic.Good Mist.kit true true C) q115 hC (Iff.mp q116 q172) :)
     have q175 := Tropic.Step.prod_nz Mist.kit q3 q4 q20 rfl q153 q174
     have q176 := Tropic.Step.of_zero Mist.kit q22 true (Mist.Rule.log_mul _ _ _ rfl q175)
     have q177 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro Mist.kit q54 14 q22 89 rfl rfl) q176
     have q179 := Tropic.Step.inv_good Mist.kit q5 q23 rfl false false
     have q183 := fun (q178 : Tropic.Good Mist.kit false false q23) => have q180 := (Tropic.Step.prod_left Mist.kit q5 q30 q49 (@Eq.refl ℝ q49) (Iff.mp q179 q178) :); have q181 := (Mist.Rule.bridge_nn q53 q49 true q159
       (Tropic.Step.of_zero Mist.kit q49 true q180) :); (@Iff.mp (0 < C) (¬Tropic.Good Mist.kit true true C) q115 hC (Iff.mp q116 q181) :)
     have q184 := Tropic.Step.prod_nz Mist.kit q20 q23 q25 (Tropic.Op.divRow Mist.kit q20 q5) q175 q183
     have q185 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q20 q5) q184
     have q186 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro Mist.kit q54 19 q27 89 rfl rfl) (Tropic.Step.of_zero Mist.kit q27 true q185)
     have q187 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 14))) q177 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 19))) q186
     have q188 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 7))) q132 _ q187
     have q189 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q104 _ q125) _ q188
     have q194 := fun (q190 : Tropic.Good Mist.kit false false q30) => have q191 := (Tropic.Step.prod_right Mist.kit q5 q30 q49 rfl q190 :); have q192 := (Mist.Rule.bridge_nn q53 q49 true q159
       (Tropic.Step.of_zero Mist.kit q49 true q191) :); (@Iff.mp (0 < C) (¬Tropic.Good Mist.kit true true C) q115 hC (Iff.mp q116 q192) :)
     have q195 := Tropic.Step.prod_nz Mist.kit q3 q30 q33 rfl q153 q194
     have q196 := Tropic.Step.of_zero Mist.kit q35 false (Mist.Rule.log_mul _ _ _ rfl q195)
     have q197 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro Mist.kit q54 25 q35 89 rfl rfl) q196
     have q201 := fun (q198 : Tropic.Good Mist.kit false false q37) => have q199 := (Iff.mp q140 (Tropic.Step.of_zero Mist.kit q37 true q198) :); (@Iff.mp (0 < q141) (¬Tropic.Good Mist.kit true true q36) q137 q139 q199 :)
     have q202 := Tropic.Step.prod_nz Mist.kit q33 q37 q39 (Tropic.Op.divRow Mist.kit q33 q36) q195 q201
     have q203 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q33 q36) q202
     have q204 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro Mist.kit q54 30 q41 89 rfl rfl) (Tropic.Step.of_zero Mist.kit q41 false q203)
     have q207 := fun (q205 : Tropic.Good Mist.kit true true q29) => have q206 := (Mist.Rule.bridge_nn q110 b true q111 (Iff.mp q107 q205) :); (Tropic.Step.pos_one _ q206 :)
     have q208 := Tropic.Lin.ofGood _ _ true q28 true _ _ q84 (Mist.Rule.bridge_lr q29 q39 false q145 q207)
     have q209 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 89 30)) q204 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 32))) q208
     have q210 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 89 25)) q197 _ q209
     have q212 := Tropic.Step.inv_good Mist.kit q36 q37 rfl false false
     have q215 := fun (q211 : Tropic.Good Mist.kit false false q36) => have q213 := (Tropic.Step.of_zero Mist.kit q37 true (Iff.mpr q212 q211) :); (@Iff.mp (0 < q141) (¬Tropic.Good Mist.kit true true q36) q137 q139 (Iff.mp q140 q213) :)
     have q216 := Tropic.Step.prod_nz Mist.kit q4 q36 q45 rfl q174 q215
     have q217 := Tropic.Step.of_zero Mist.kit q47 false (Mist.Rule.log_mul _ _ _ rfl q216)
     have q218 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro Mist.kit q54 35 q47 89 rfl rfl) q217
     have q224 := fun (q219 : Tropic.Good Mist.kit true true q42) => have q220 := (Tropic.Step.sign_zero _ _ (Iff.mpr q156 q167) q219 :); have q221 := (Iff.mp (And.left (Mist.powFacts C (Int.natAbs n ^ 2 :))) (Iff.mp q155 q220) :);
       have q222 := (Tropic.Step.of_zero Mist.kit q53 true (Iff.mpr q117 (And.left q221)) :); (@Iff.mp (0 < C) (¬Tropic.Good Mist.kit true true C) q115 hC (Iff.mp q116 q222) :)
     have q225 := Tropic.Lin.ofGood _ _ true q28 true _ _ q94 (Mist.Rule.bridge_lr q42 q45 false q169 q224)
     have q226 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 89 35)) q218 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 37))) q225
     have q230 := fun (q227 : Tropic.Good Mist.kit false false q49) => have q228 := (Mist.Rule.bridge_nn q53 q49 true q159 (Tropic.Step.of_zero Mist.kit q49 true q227) :);
       (@Iff.mp (0 < C) (¬Tropic.Good Mist.kit true true C) q115 hC (Iff.mp q116 q228) :)
     have q231 := Tropic.Step.of_zero Mist.kit q51 true (Mist.Rule.log_mul _ _ _ rfl q230)
     have q232 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro Mist.kit q54 39 q51 89 rfl rfl) q231
     have q236 := fun (q233 : Tropic.Good Mist.kit true true q49) => have q234 := (Iff.mp q116 (Mist.Rule.bridge_nn q53 q49 true q159 q233) :); (@Iff.mp (0 < C) (¬Tropic.Good Mist.kit true true C) q115 hC q234 :)
     have q237 := Tropic.Lin.ofGood _ _ true q28 true _ _ q99 (Mist.Rule.bridge_lr q49 C false q163 q236)
     have q238 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 39))) q232 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 41))) q237
     have q239 := Tropic.Lin.plus _ _ _ _ _ q210 _ (Tropic.Lin.plus _ _ _ _ _ q226 _ q238)
     let q241 : ℝ := Tropic.Op.sub Mist.kit q16 q25
     let q243 : ℝ := Tropic.Op.sub Mist.kit q25 q13
     have q245 := Tropic.Step.inv_good Mist.kit q13 q16 (@Eq.refl ℝ q16) false false
     have q246 := Tropic.Step.inv_good Mist.kit q13 q16 (@Eq.refl ℝ q16) true false
     have q248 := Tropic.Step.prod_sign _ q3 _ q33 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q148)
     have q249 := Tropic.Step.prod_sign _ _ _ q39 (Tropic.Op.divRow Mist.kit q33 q36) false _ q248 (Classical.byContradiction q143)
     have q250 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q39 b)) (Tropic.Op.leSub Mist.kit q39 b) (@And.right _ _ he)
     have q251 := fun (q247 : ¬Tropic.Good Mist.kit true false b) => Mist.Rule.bridge_np q39 b true q250 q247 q249
     have q252 := Tropic.Step.prod_sign Mist.kit b q2 q9 (@Eq.refl ℝ q9) false false (Classical.byContradiction q251) q167
     have q253 := Tropic.Step.prod_sign _ _ _ _ rfl false _ q252 (Classical.byContradiction q165)
     have q254 := Tropic.Step.inv_good Mist.kit q13 q16 (@Eq.refl ℝ q16) true true
     have q257 := fun (q244 : Tropic.Good Mist.kit true true q13) => have q255 := (Tropic.Step.sign_zero _ _ (Iff.mpr q246 q253) (Iff.mpr q254 q244) :); (Tropic.Step.prod_nz Mist.kit q9 C q13 (@Eq.refl ℝ q13) q122 q129 (Iff.mp q245 q255) :)
     have q259 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q54 _ (@Tropic.Lin.rzNeg _ q54 _ (@Tropic.Lin.radd _ q54 _ _ q72 q7 _ (Tropic.spot_intro Mist.kit q54 1 q7 89 rfl rfl) q8 _
       (Tropic.spot_intro Mist.kit q54 2 q8 89 rfl rfl) rfl)) _ q55) _ (@Tropic.Lin.rzPlus _ q54 _ (Tropic.Lin.rzNeg _ _ _ q57) _ (@Tropic.Lin.rzPlus _ q54 _ q60 _ (@Tropic.Lin.radd _ q54 q18 _
       (Tropic.spot_intro Mist.kit q54 11 q18 89 rfl rfl) _ _ q89 q19 _ (Tropic.spot_intro Mist.kit q54 13 q19 89 rfl rfl) rfl)))
     have q260 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q54 42 q52 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 8 q14 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 20 q26 89 rfl rfl) (Tropic.Op.subRow Mist.kit q26 q14)
     have q261 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q260) _ (Tropic.Lin.rzNeg _ _ _ q78)
     have q262 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q54 _ q70) _ q261
     have q263 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q54 _ (@Tropic.Lin.rzNeg _ q54 _ q63) _ (@Tropic.Lin.rzPlus _ q54 _ (@Tropic.Lin.rzNeg _ q54 _ q67) _ (@Tropic.Lin.radd _ q54 q21 _
       (Tropic.spot_intro Mist.kit q54 15 q21 89 rfl rfl) _ _ q64 q24 _ (Tropic.spot_intro Mist.kit q54 18 q24 89 rfl rfl) rfl))) _ q262
     have q264 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q54 _ _ (@Tropic.spot_intro _ q54 27 _ 89 rfl rfl) _ _ q90 _ _ q66 (@Mist.Rule.log_inv q36)) _ (@Tropic.Lin.rzNeg _ q54 _ (@Tropic.Lin.radd _ q54 q34 _
       (Tropic.spot_intro Mist.kit q54 26 q34 89 rfl rfl) _ _ (@Tropic.spot_intro _ q54 27 _ 89 rfl rfl) q38 _ (Tropic.spot_intro Mist.kit q54 29 q38 89 rfl rfl) rfl))
     have q265 := Tropic.spot_intro Mist.kit q54 43 (Tropic.Op.sub Mist.kit q40 (Real.log b)) 89 rfl rfl
     have q266 := Tropic.Lin.radd _ _ _ _ q265 _ _ q72 _ _ (Tropic.spot_intro Mist.kit q54 31 q40 89 rfl rfl) (Tropic.Op.subRow Mist.kit q40 (Real.log b))
     have q267 := Tropic.Lin.rzPlus _ _ _ q266 _ (Tropic.Lin.rzNeg _ _ _ q91)
     have q268 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q79 _ q264) _ (Tropic.Lin.rzPlus _ _ _ q83 _ q267)
     have q269 := Tropic.spot_intro Mist.kit q54 45 (Real.log q53) 89 rfl rfl
     have q270 := Tropic.Lin.radd _ _ _ _ q269 _ _ q56 _ _ q66 (Mist.Rule.log_inv C)
     have q271 := Tropic.spot_intro Mist.kit q54 44 (Tropic.Op.sub Mist.kit q46 q7) 89 rfl rfl
     have q272 := Tropic.Lin.radd _ _ _ _ q271 _ _ (Tropic.spot_intro Mist.kit q54 1 q7 89 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q54 36 q46 89 rfl rfl) (Tropic.Op.subRow Mist.kit q46 q7)
     have q273 := Tropic.Lin.rzPlus _ _ _ q92 _ (Tropic.Lin.rzPlus _ _ _ q272 _ q270)
     have q274 := Tropic.spot_intro Mist.kit q54 46 (Tropic.Op.sub Mist.kit (Real.log q53) q50) 89 rfl rfl
     have q275 := Tropic.Lin.radd _ _ _ _ q274 _ _ (Tropic.spot_intro Mist.kit q54 40 q50 89 rfl rfl) _ _ q269 (Tropic.Op.subRow Mist.kit (Real.log q53) q50)
     have q276 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q98) _ q275
     have q277 := Tropic.Lin.rzPlus _ _ _ q273 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q276)
     have q278 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q259 _ q263) _ (Tropic.Lin.rzPlus _ _ _ q268 _ q277)
     have q279 := Tropic.Lin.ofGood _ _ _ q52 _ _ _ (Tropic.spot_intro Mist.kit q54 3 q11 89 rfl rfl) q123
     have q280 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 89 10)) (Tropic.Lin.ofGood _ _ _ q52 _ _ _ q66 q105) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 3))) q279
     have q281 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q52 _ q278) _ q280
     have q282 := Tropic.Lin.ofGood _ _ _ q52 _ _ _ (Tropic.spot_intro Mist.kit q54 7 q15 89 rfl rfl) q131
     have q283 := Tropic.Step.of_zero Mist.kit q22 false (Mist.Rule.log_mul _ _ _ rfl q175)
     have q284 := Tropic.Lin.ofGood Mist.kit q54 true q52 false q22 (Tropic.Pack.spot (Nat.pow 89 14)) (Tropic.spot_intro Mist.kit q54 14 q22 89 rfl rfl) q283
     have q285 := Tropic.Lin.ofGood Mist.kit q54 true q52 false q27 (Tropic.Pack.spot (Nat.pow 89 19)) (Tropic.spot_intro Mist.kit q54 19 q27 89 rfl rfl) (Tropic.Step.of_zero Mist.kit q27 false q185)
     have q286 := Tropic.Lin.plus Mist.kit q54 true q52 (Tropic.Pack.spot (Nat.pow 89 14)) q284 (Tropic.Pack.spot (Nat.pow 89 19)) q285
     have q287 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 7))) q282 _ q286
     have q288 := Tropic.Step.of_zero Mist.kit q35 true (Mist.Rule.log_mul _ _ _ rfl q195)
     have q289 := Tropic.Lin.ofGood Mist.kit q54 true q52 true q35 (Tropic.Pack.spot (Nat.pow 89 25)) (Tropic.spot_intro Mist.kit q54 25 q35 89 rfl rfl) q288
     have q290 := Tropic.Lin.ofGood Mist.kit q54 true q52 true q41 (Tropic.Pack.spot (Nat.pow 89 30)) (Tropic.spot_intro Mist.kit q54 30 q41 89 rfl rfl) (Tropic.Step.of_zero Mist.kit q41 true q203)
     have q294 := fun (q291 : Tropic.Good Mist.kit true true q39) => have q292 := (Iff.mp q107 (Mist.Rule.bridge_nn q29 q39 true q145 q291) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q110 b true q111 q292) :)
     have q295 := Tropic.Lin.ofGood _ _ true q52 true _ _ q265 (Mist.Rule.bridge_lr q39 b false q250 q294)
     have q296 := Tropic.Lin.plus Mist.kit q54 true q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 30))) q290 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 43))) q295
     have q297 := Tropic.Lin.plus Mist.kit q54 true q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 25))) q289 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 30))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 89 43)))) q296
     have q298 := Tropic.Step.of_zero Mist.kit q47 true (Mist.Rule.log_mul _ _ _ rfl q216)
     have q299 := Tropic.Lin.ofGood Mist.kit q54 true q52 true q47 (Tropic.Pack.spot (Nat.pow 89 35)) (Tropic.spot_intro Mist.kit q54 35 q47 89 rfl rfl) q298
     have q305 := fun (q300 : Tropic.Good Mist.kit true true q45) => have q301 := (Tropic.Step.sign_zero _ _ (Iff.mpr q156 q167) (Mist.Rule.bridge_nn q42 q45 true q169 q300) :); have q302 := (Iff.mp (And.left (Mist.powFacts C
       (Int.natAbs n ^ 2 :))) (Iff.mp q155 q301) :); have q303 := (Tropic.Step.of_zero Mist.kit q53 true (Iff.mpr q117 (And.left q302)) :); (@Iff.mp (0 < C) (¬Tropic.Good Mist.kit true true C) q115 hC (Iff.mp q116 q303) :)
     have q306 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q45 q2)) (Tropic.Op.leSub Mist.kit q45 q2) hu
     have q307 := Tropic.Lin.ofGood _ _ true q52 true _ _ q271 (Mist.Rule.bridge_lr q45 q2 false q306 q305)
     have q308 := Tropic.Lin.plus Mist.kit q54 true q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 35))) q299 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 44))) q307
     have q309 := Tropic.Step.of_zero Mist.kit q51 false (Mist.Rule.log_mul _ _ _ rfl q230)
     have q310 := Tropic.Lin.ofGood Mist.kit q54 true q52 false q51 (Tropic.Pack.spot (Nat.pow 89 39)) (Tropic.spot_intro Mist.kit q54 39 q51 89 rfl rfl) q309
     have q313 := fun (q311 : Tropic.Good Mist.kit true true q53) => @Iff.mp (0 < C) (¬Tropic.Good Mist.kit true true C) q115 hC (Iff.mp q116 q311)
     have q314 := Tropic.Lin.ofGood _ _ true q52 true _ _ q274 (Mist.Rule.bridge_lr q53 q49 false q159 q313)
     have q315 := Tropic.Lin.plus Mist.kit q54 true q52 (Tropic.Pack.spot (Nat.pow 89 39)) q310 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 46))) q314
     have q316 := Tropic.Lin.plus _ _ _ _ _ q297 _ (Tropic.Lin.plus _ _ _ _ _ q308 _ q315)
     have q317 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q281 _ q287) _ q316
     have q319 := fun (q258 : ¬Tropic.Good Mist.kit true true q52) => Tropic.Lin.finish Mist.kit q54 true q52 true (Tropic.Pack.spot (Nat.pow 89 42)) (Tropic.spot_intro Mist.kit q54 42 q52 89 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 0)) (Tropic.Pack.spot (Nat.pow 89 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 89 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 3)) (Tropic.Pack.spot (Nat.pow 89 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 4)) (Tropic.Pack.spot (Nat.pow 89 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 89 7)) (Tropic.Pack.spot (Nat.pow 89 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 11)) (Tropic.Pack.spot (Nat.pow 89 12))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 89 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 14)) (Tropic.Pack.spot (Nat.pow 89 15))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 89 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 16)) (Tropic.Pack.spot (Nat.pow 89 17))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 89 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 15)) (Tropic.Pack.spot (Nat.pow 89 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 18)))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 19)) (Tropic.Pack.spot (Nat.pow 89 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 42)) (Tropic.Pack.spot (Nat.pow 89 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 20))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 11))
       (Tropic.Pack.spot (Nat.pow 89 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 24))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 25))
       (Tropic.Pack.spot (Nat.pow 89 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 27)) (Tropic.Pack.spot (Nat.pow 89 28))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 89 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 26)) (Tropic.Pack.spot (Nat.pow 89 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 29)))))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 30)) (Tropic.Pack.spot (Nat.pow 89 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 89 43)) (Tropic.Pack.spot (Nat.pow 89 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 31)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 12)) (Tropic.Pack.spot
       (Nat.pow 89 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 34)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 35)) (Tropic.Pack.spot (Nat.pow 89 36)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 44)) (Tropic.Pack.spot (Nat.pow 89 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 36))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 45)) (Tropic.Pack.spot (Nat.pow 89 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 89 17)) (Tropic.Pack.spot (Nat.pow 89 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 38)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 39))
       (Tropic.Pack.spot (Nat.pow 89 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 46)) (Tropic.Pack.spot (Nat.pow 89 40))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 89 45))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 7)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 14)) (Tropic.Pack.spot (Nat.pow 89 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 25))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 89 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 43))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 35))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 89 44)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 39)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 46))))))) q317 0 (@Tropic.checked _ q54 _ 89 rfl rfl) q258
     have q321 := fun (q242 : ¬Tropic.Good Mist.kit true true q243) => Mist.Rule.bridge_s _ _ false q242 q257 (Classical.byContradiction q319)
     have q322 := @Iff.mpr _ (Tropic.Good Mist.kit true true q243) (Tropic.Op.leSub Mist.kit q25 q13) (Classical.byContradiction q321)
     have q327 := Tropic.Step.inv_good Mist.kit q36 q37 rfl true false
     have q333 := fun (q326 : ¬Tropic.Good Mist.kit true false q4) => have q328 := (Tropic.Step.prod_sign _ q4 _ q45 (@Eq.refl ℝ q45) true _ (Tropic.Step.sign_cover _ _ q326) (Iff.mp q327 (Classical.byContradiction q143)) :);
       have q329 := (Tropic.Step.sign_zero _ _ (Iff.mpr q156 q167) (Mist.Rule.bridge_nn q42 q45 true q169 q328) :); have q330 := (Iff.mp (And.left (Mist.powFacts C (Int.natAbs n ^ 2 :))) (Iff.mp q155 q329) :);
       have q331 := (Tropic.Step.of_zero Mist.kit q53 true (Iff.mpr q117 (And.left q330)) :); (@Iff.mp (0 < C) (¬Tropic.Good Mist.kit true true C) q115 hC (Iff.mp q116 q331) :)
     have q334 := Tropic.Step.prod_sign _ q3 _ q20 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q333)
     have q336 := Tropic.Step.inv_good Mist.kit q5 q23 rfl true true
     have q340 := fun (q335 : ¬Tropic.Good Mist.kit true false q23) => have q337 := (Tropic.Step.prod_sign _ _ _ q49 (@Eq.refl ℝ q49) _ _ (Iff.mp q336 (Tropic.Step.sign_cover _ _ q335)) (Classical.byContradiction q148) :);
       have q338 := (Iff.mp q116 (Mist.Rule.bridge_nn q53 q49 true q159 q337) :); (@Iff.mp (0 < C) (¬Tropic.Good Mist.kit true true C) q115 hC q338 :)
     have q341 := Tropic.Step.prod_sign _ _ _ q25 (Tropic.Op.divRow Mist.kit q20 q5) false _ q334 (Classical.byContradiction q340)
     have q343 := fun (q325 : Tropic.Good Mist.kit true true q25) => Tropic.Step.prod_nz Mist.kit q20 q23 q25 (Tropic.Op.divRow Mist.kit q20 q5) q175 q183 (Tropic.Step.sign_zero _ _ q341 q325)
     have q345 := fun (q1 : ¬((b * q2 * C)⁻¹ ≤ q6 ∧ q6 ≤ b * q2 * C)) => have q324 := (fun (q240 : Tropic.Good Mist.kit true true q241) => have q323 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q241)
       (Tropic.Op.leSub Mist.kit q16 q25) q240 :); (q1 (And.intro q323 q322) :) :); (Tropic.Lin.finish Mist.kit q54 true q28 true (Tropic.Pack.spot (Nat.pow 89 21)) (@Tropic.spot_intro _ _ 21 _ 89 rfl rfl) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 0)) (Tropic.Pack.spot (Nat.pow 89 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2)))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 3)) (Tropic.Pack.spot (Nat.pow 89 4))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 89 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 4)) (Tropic.Pack.spot
                                                                                       (Nat.pow 89 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 89 7)) (Tropic.Pack.spot (Nat.pow 89 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 9)) (Tropic.Pack.spot (Nat.pow 89 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 89 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 11)) (Tropic.Pack.spot (Nat.pow 89 12)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 13)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 89 14)) (Tropic.Pack.spot (Nat.pow 89 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 13)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 16)) (Tropic.Pack.spot (Nat.pow 89 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 10))))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 15)) (Tropic.Pack.spot (Nat.pow 89 16))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 89 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 19)) (Tropic.Pack.spot
                                                                                       (Nat.pow 89 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 89 21)) (Tropic.Pack.spot (Nat.pow 89 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 9))))) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 22)) (Tropic.Pack.spot (Nat.pow 89 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 10))))))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 11)) (Tropic.Pack.spot
                                                                                       (Nat.pow 89 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 89 25)) (Tropic.Pack.spot (Nat.pow 89 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 24))))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 27)) (Tropic.Pack.spot (Nat.pow 89 28))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 89 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 26)) (Tropic.Pack.spot (Nat.pow 89 27)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 89 30)) (Tropic.Pack.spot (Nat.pow 89 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 29))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 89 32)) (Tropic.Pack.spot (Nat.pow 89 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 22))))))) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 33)) (Tropic.Pack.spot (Nat.pow 89 1))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 89 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 12)) (Tropic.Pack.spot
                                                                                       (Nat.pow 89 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 34)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 89 35)) (Tropic.Pack.spot (Nat.pow 89 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 34))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 37)) (Tropic.Pack.spot (Nat.pow 89 36))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 89 33)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 17)) (Tropic.Pack.spot (Nat.pow 89 23)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 38)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 39))
                                                                                       (Tropic.Pack.spot (Nat.pow 89 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 38)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 89 41)) (Tropic.Pack.spot (Nat.pow 89 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 40))))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 89 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 7)))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 19)))))) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 25)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 30)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 89 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 37))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 41)))))))
                                                                                       (Tropic.Lin.plus _ _ _ _ _ q189 _ q239) 0 (@Tropic.checked _ q54 _ 89 rfl rfl) (Mist.Rule.bridge_s q16 q25 false q324 q343) :)
     exact Classical.byContradiction q345)
  · intro y
    have e := congrArg (fun m => w.v (X.normer m y)) (mul_comm n 2)
    simp only [X.normer_mul, show (2 : ℤ).natAbs ^ 2 = 4 from rfl, map_mul, map_pow] at e
    rw [smul_comm n, ← H.dup y, mul_pow, pow_right_comm _ 4 d]
    unfold d
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := @DFunLike.coe (AbsoluteValue ℂ ℝ) ℂ (fun x => ℝ) _ (World.v w) (@AV.normer X n (@HSMul.hSMul ℤ X.pts X.pts _ 2 y))
     let q3 := Int.natAbs n ^ 2
     let q4 := DFunLike.coe (World.v w) (AV.normer X 2 y) ^ q3
     let q5 := wt y ^ q3
     let q6 := wt (@HSMul.hSMul Int X.pts X.pts (@instHSMul Int X.pts (@ZSMul.toSMul X.pts (@SubNegMonoid.toZSMul X.pts (@AddGroup.toSubNegMonoid X.pts (@AddCommGroup.toAddGroup X.pts X.add))))) (@OfNat.ofNat Int (nat_lit 2) (@instOfNat
       (nat_lit 2))) (@HSMul.hSMul Int X.pts X.pts (@instHSMul Int X.pts (@ZSMul.toSMul X.pts (@SubNegMonoid.toZSMul X.pts (@AddGroup.toSubNegMonoid X.pts (@AddCommGroup.toAddGroup X.pts X.add))))) n y))
     let q7 := DFunLike.coe (World.v w) (AV.normer X n y)
     let q8 := wt (n • y)
     let q9 : ℝ := Tropic.Op.pow Mist.kit q5 4
     let q10 := Real.log q9
     let q11 := Real.log q4
     let q12 : ℝ := Tropic.Op.add Mist.kit q11 q10
     let q13 : ℝ := Tropic.Op.mul Mist.kit q4 q9
     let q14 := Real.log q13
     let q15 : ℝ := Tropic.Op.sub Mist.kit q12 q14
     let q16 := Real.log q2
     let q17 : ℝ := Tropic.Op.add Mist.kit q16 q14
     let q18 : ℝ := Tropic.Op.mul Mist.kit q2 q13
     let q19 := Real.log q18
     let q20 : ℝ := Tropic.Op.sub Mist.kit q17 q19
     let q21 : ℝ := Tropic.Op.inv Mist.kit q6
     let q22 : ℝ := Tropic.Op.add Mist.kit q19 (Real.log q21)
     let q23 : ℝ := Tropic.Op.div Mist.kit q18 q6
     let q24 := Real.log q23
     let q25 : ℝ := Tropic.Op.sub Mist.kit q22 q24
     let q26 : ℝ := Tropic.Op.add Mist.kit (Real.log q7) (Real.log q5)
     let q27 : ℝ := Tropic.Op.mul Mist.kit q7 q5
     let q28 := Real.log q27
     let q29 : ℝ := Tropic.Op.sub Mist.kit q26 q28
     let q30 : ℝ := Tropic.Op.inv Mist.kit q8
     let q31 : ℝ := Tropic.Op.div Mist.kit q27 q8
     let q32 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q28 (Real.log q30)) (Real.log q31)
     let q33 : ℝ := Tropic.Op.pow Mist.kit q31 4
     let q34 := Real.log q33
     let q35 : ℝ := Tropic.Op.sub Mist.kit q24 q34
     let q36 : ℝ := Tropic.Op.mul Mist.kit q2 q4
     let q37 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q16 q11) (Real.log q36)
     let q38 : ℝ := Tropic.Op.pow Mist.kit q7 4
     let q39 := DFunLike.coe (World.v w) (AV.normer X 2 (n • y))
     let q40 := Real.log q39
     let q41 : ℝ := Tropic.Op.mul Mist.kit q39 q38
     let q42 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q40 (Real.log q38)) (Real.log q41)
     let q43 : ℝ := Tropic.Op.pow Mist.kit q8 4
     let q44 : ℝ := Tropic.Op.mul Mist.kit q39 q43
     let q45 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q40 (Real.log q43)) (Real.log q44)
     let q46 : (Tropic.Basis Mist.kit) := { base := 145, env := Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q10) fun h => Real.log q5)
                                              (Tropic.fork Mist.kit 2 (fun h => q11) fun h => q12)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q15) fun h => q14) (Tropic.fork Mist.kit 6 (fun h => q16) (Tropic.fork Mist.kit 7
                                              (fun h => q17) fun h => q20)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q19) fun h => Real.log q21) (Tropic.fork Mist.kit 11 (fun h => Real.log q6)
                                              (Tropic.fork Mist.kit 12 (fun h => Tropic.Step.zero Mist.kit) fun h => q22))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => q25) fun h => q24) (Tropic.fork Mist.kit 16 (fun h =>
                                              Real.log q7) (Tropic.fork Mist.kit 17 (fun h => q26) fun h => q29))))) (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 19 (fun h => q28) fun h =>
       Real.log q30) (Tropic.fork Mist.kit 21 (fun h => Real.log q8) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.add Mist.kit q28 (Real.log q30)) fun h => q32))) (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => Real.log q31)
       fun h => q34) (Tropic.fork Mist.kit 26 (fun h => q35) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit q16 q11) fun h => q37)))) (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 29 (fun h =>
       Real.log q36) fun h => Real.log q38) (Tropic.fork Mist.kit 31 (fun h => q40) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.add Mist.kit q40 (Real.log q38)) fun h => q42))) (Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 34 (fun h =>
       Real.log q41) fun h => Real.log q43) (Tropic.fork Mist.kit 36 (fun h => Tropic.Op.add Mist.kit q40 (Real.log q43)) (Tropic.fork Mist.kit 37 (fun h => q45) fun h => Real.log q44))))) }
     have q47 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q46 2 q11 145 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q46 0 q10 145 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q46 3 q12 145 rfl rfl) (@Eq.refl ℝ q12)
     have q48 := Tropic.Lin.radd Mist.kit q46 q15 (Tropic.Pack.spot (Nat.pow 145 4)) (Tropic.spot_intro Mist.kit q46 4 q15 145 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 145 5)) (Tropic.spot_intro Mist.kit q46 5 q14 145 rfl rfl) q12
       (Tropic.Pack.spot (Nat.pow 145 3)) (Tropic.spot_intro Mist.kit q46 3 q12 145 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q14)
     have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q47) _ q48
     have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 145 rfl rfl) 1 4 (@Mist.Rule.log_pow q5 4)) _ q49
     have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q46 6 q16 145 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q46 5 q14 145 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q46 7 q17 145 rfl rfl) rfl
     have q52 := Tropic.Lin.radd Mist.kit q46 q20 (Tropic.Pack.spot (Nat.pow 145 8)) (Tropic.spot_intro Mist.kit q46 8 q20 145 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 145 9)) (Tropic.spot_intro Mist.kit q46 9 q19 145 rfl rfl) q17
       (Tropic.Pack.spot (Nat.pow 145 7)) (Tropic.spot_intro Mist.kit q46 7 q17 145 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q19)
     have q53 := Tropic.spot_intro Mist.kit q46 11 (Real.log q6) 145 rfl rfl
     have q54 := Tropic.spot_intro Mist.kit q46 12 (Tropic.Step.zero Mist.kit) 145 rfl rfl
     have q55 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q46 10 _ 145 rfl rfl) _ _ q53 _ _ q54 (Mist.Rule.log_inv q6)
     have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q51) _ (Tropic.Lin.rzPlus _ _ _ q52 _ q55)
     have q57 := Tropic.spot_intro Mist.kit q46 14 q25 145 rfl rfl
     have q58 := Tropic.spot_intro Mist.kit q46 15 q24 145 rfl rfl
     have q59 := Tropic.spot_intro Mist.kit q46 13 q22 145 rfl rfl
     have q60 := Tropic.Lin.radd Mist.kit q46 q25 (Tropic.Pack.spot (Nat.pow 145 14)) q57 q24 (Tropic.Pack.spot (Nat.pow 145 15)) q58 q22 (Tropic.Pack.spot (Nat.pow 145 13)) q59 (Tropic.Op.subRow Mist.kit q22 q24)
     have q61 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ q46 _ _ (@Tropic.spot_intro _ q46 16 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 1 _ 145 rfl rfl) q26 _ (@Tropic.spot_intro _ q46 17 q26 145 rfl rfl) rfl) 4
     have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.radd _ q46 q19 _ (Tropic.spot_intro Mist.kit q46 9 q19 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 10 _ 145 rfl rfl) q22 _
       (@Tropic.spot_intro _ q46 13 q22 145 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q60 _ q61)
     have q63 := Tropic.spot_intro Mist.kit q46 18 q29 145 rfl rfl
     have q64 := Tropic.spot_intro Mist.kit q46 19 q28 145 rfl rfl
     have q65 := Tropic.spot_intro Mist.kit q46 17 q26 145 rfl rfl
     have q66 := Tropic.Lin.radd Mist.kit q46 q29 (Tropic.Pack.spot (Nat.pow 145 18)) q63 q28 (Tropic.Pack.spot (Nat.pow 145 19)) q64 q26 (Tropic.Pack.spot (Nat.pow 145 17)) q65 (Tropic.Op.subRow Mist.kit q26 q28)
     have q67 := Tropic.Lin.rzNeg Mist.kit q46 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 18)) (Tropic.Pack.spot (Nat.pow 145 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 17)))) q66
     have q68 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.radd _ q46 _ _ (@Tropic.spot_intro _ q46 20 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 21 _ 145 rfl rfl) _ _ q54 (@Mist.Rule.log_inv q8))) 4
     have q69 := Tropic.Lin.rzPlus _ _ _ q68 _ (@Tropic.Lin.rzTimes _ q46 _ (@Tropic.Lin.radd _ q46 q28 _ q64 _ _ (@Tropic.spot_intro _ q46 20 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 22 _ 145 rfl rfl) rfl) 4)
     have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q67 4) _ q69
     have q71 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q50 _ q56) _ (Tropic.Lin.rzPlus _ _ _ q62 _ q70)
     have q72 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.radd _ q46 q32 _ (@Tropic.spot_intro _ q46 23 q32 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 24 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 22 _ 145 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) 4
     have q73 := Tropic.spot_intro Mist.kit q46 26 q35 145 rfl rfl
     have q74 := Tropic.spot_intro Mist.kit q46 25 q34 145 rfl rfl
     have q75 := Tropic.Lin.radd Mist.kit q46 q35 (Tropic.Pack.spot (Nat.pow 145 26)) q73 q34 (Tropic.Pack.spot (Nat.pow 145 25)) q74 q24 (Tropic.Pack.spot (Nat.pow 145 15)) q58 (Tropic.Op.subRow Mist.kit q24 q34)
     have q76 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ q46 q34 _ q74 _ _ (@Tropic.spot_intro _ q46 24 _ 145 rfl rfl) 1 4 (@Mist.Rule.log_pow q31 4))
     have q77 := Tropic.Lin.rzPlus _ _ _ q72 _ (Tropic.Lin.rzPlus _ _ _ q76 _ q75)
     have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.radd _ q46 q37 _ (@Tropic.spot_intro _ q46 28 q37 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 29 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 27 _ 145 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.rscale _ q46 _ _ (@Tropic.spot_intro _ q46 30 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 16 _ 145 rfl rfl) 1 4 (@Mist.Rule.log_pow q7 4))
     have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q46 q16 _ (Tropic.spot_intro Mist.kit q46 6 q16 145 rfl rfl) q11 _ (Tropic.spot_intro Mist.kit q46 2 q11 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 27 _ 145 rfl rfl) rfl) _ q78
     have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.radd _ q46 q40 _ (@Tropic.spot_intro _ q46 31 q40 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 30 _ 145 rfl rfl) _ _
       (@Tropic.spot_intro _ q46 32 _ 145 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus _ q46 _ (@Tropic.Lin.radd _ q46 q42 _ (@Tropic.spot_intro _ q46 33 q42 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 34 _ 145 rfl rfl) _ _
       (@Tropic.spot_intro _ q46 32 _ 145 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.req _ q46 _ _ (@Tropic.spot_intro _ q46 29 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 34 _ 145 rfl rfl) (@Mist.Rule.eq_log q36 q41 e)))
     have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.rscale _ q46 _ _ (@Tropic.spot_intro _ q46 35 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 21 _ 145 rfl rfl) 1 4 (@Mist.Rule.log_pow q8 4))) _
       (@Tropic.Lin.radd _ q46 q40 _ (@Tropic.spot_intro _ q46 31 q40 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 35 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 36 _ 145 rfl rfl) rfl)
     have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.radd _ q46 q45 _ (@Tropic.spot_intro _ q46 37 q45 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 38 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 36 _ 145 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.req _ q46 _ _ (@Tropic.spot_intro _ q46 38 _ 145 rfl rfl) _ _ q53 (@Mist.Rule.eq_log q44 q6 (@dup X w C wt H _)))
     have q83 := Tropic.Lin.rzPlus _ _ _ q80 _ (Tropic.Lin.rzPlus _ _ _ q81 _ q82)
     have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q77 _ q79) _ q83
     have q85 := Tropic.Lin.ofZero _ _ true q35 _ (Tropic.Lin.rzPlus _ _ _ q71 _ q84)
     have q86 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q87 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 12))) (Tropic.Lin.ofGood _ _ _ q35 _ _ _ q54 q86) 3
     have q90 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q6
     have q95 := fun (q91 : ¬Tropic.Good Mist.kit true false q43) => have q92 := (Tropic.Step.prod_sign Mist.kit q39 q43 q44 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q91) :); have q93 := (@Iff.mp
       (Tropic.Good Mist.kit true true q44) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ _ true (dup H (n • y))) q92 :);
       (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q90 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 (n • y))) q93 :)
     have q99 := fun (q89 : Tropic.Good Mist.kit false false q39) => have q96 := (Tropic.Step.prod_sign _ _ _ q44 rfl _ _ (Tropic.Step.of_zero Mist.kit q39 true q89) (Classical.byContradiction q95) :); have q97 := (@Iff.mp
       (Tropic.Good Mist.kit true true q44) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ _ true (dup H (n • y))) q96 :);
       (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q90 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 (n • y))) q97 :)
     let q102 : ℝ := Tropic.Op.sub Mist.kit q23 q33
     have q104 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.rscale _ q46 q10 _ (Tropic.spot_intro Mist.kit q46 0 q10 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 1 _ 145 rfl rfl) 1 4 (@Mist.Rule.log_pow q5 4))) _
       (@Tropic.Lin.rzPlus _ q46 _ q47 _ (@Tropic.Lin.rzNeg _ q46 _ q48))
     have q105 := Tropic.Lin.rzPlus _ _ _ q104 _ (@Tropic.Lin.rzPlus _ q46 _ q51 _ (@Tropic.Lin.rzPlus _ q46 _ (@Tropic.Lin.rzNeg _ q46 _ q52) _ (@Tropic.Lin.rzNeg _ q46 _ q55)))
     have q106 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.radd _ q46 _ _ (@Tropic.spot_intro _ q46 16 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 1 _ 145 rfl rfl) q26 _ q65 rfl)) 4
     have q107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q46 _ q60) _ q106
     have q108 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q46 q19 _ (Tropic.spot_intro Mist.kit q46 9 q19 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 10 _ 145 rfl rfl) q22 _ q59 rfl) _ q107
     have q109 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.radd _ q46 q28 _ q64 _ _ (@Tropic.spot_intro _ q46 20 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 22 _ 145 rfl rfl) rfl)) 4
     have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q46 _ (@Tropic.Lin.radd _ q46 _ _ (@Tropic.spot_intro _ q46 20 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 21 _ 145 rfl rfl) _ _ q54 (@Mist.Rule.log_inv q8)) 4) _ q109
     have q111 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q46 _ q66 4) _ q110
     have q112 := Tropic.Lin.rzPlus _ _ _ q105 _ (Tropic.Lin.rzPlus _ _ _ q108 _ q111)
     have q113 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q46 _ (@Tropic.Lin.radd _ q46 q32 _ (@Tropic.spot_intro _ q46 23 q32 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 24 _ 145 rfl rfl) _ _
       (@Tropic.spot_intro _ q46 22 _ 145 rfl rfl) (@Tropic.Op.subRow _ _ _)) 4) _ (@Tropic.Lin.rzPlus _ q46 _ (@Tropic.Lin.rscale _ q46 q34 _ q74 _ _ (@Tropic.spot_intro _ q46 24 _ 145 rfl rfl) 1 4 (@Mist.Rule.log_pow q31 4)) _
       (@Tropic.Lin.rzNeg _ q46 _ q75))
     have q114 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q46 q37 _ (@Tropic.spot_intro _ q46 28 q37 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 29 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 27 _ 145 rfl rfl)
       (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.rscale _ q46 _ _ (@Tropic.spot_intro _ q46 30 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 16 _ 145 rfl rfl) 1 4 (@Mist.Rule.log_pow q7 4)))
     have q115 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.radd _ q46 q16 _ (Tropic.spot_intro Mist.kit q46 6 q16 145 rfl rfl) q11 _ (Tropic.spot_intro Mist.kit q46 2 q11 145 rfl rfl) _ _
       (@Tropic.spot_intro _ q46 27 _ 145 rfl rfl) rfl)) _ q114
     have q116 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.radd _ q46 q42 _ (@Tropic.spot_intro _ q46 33 q42 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 34 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 32 _ 145 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.req _ q46 _ _ (@Tropic.spot_intro _ q46 29 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 34 _ 145 rfl rfl) (@Mist.Rule.eq_log q36 q41 e)))
     have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q46 q40 _ (@Tropic.spot_intro _ q46 31 q40 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 30 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 32 _ 145 rfl rfl) rfl) _ q116
     have q118 := Tropic.spot_intro Mist.kit q46 35 (Real.log q43) 145 rfl rfl
     have q119 := Tropic.spot_intro Mist.kit q46 21 (Real.log q8) 145 rfl rfl
     have q120 := Tropic.Lin.rscale _ _ _ _ q118 _ _ q119 _ _ (Mist.Rule.log_pow q8 4)
     have q121 := Tropic.Lin.rzPlus _ _ _ q120 _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.radd _ q46 q40 _ (@Tropic.spot_intro _ q46 31 q40 145 rfl rfl) _ _ q118 _ _ (@Tropic.spot_intro _ q46 36 _ 145 rfl rfl) rfl))
     have q122 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q46 q45 _ (@Tropic.spot_intro _ q46 37 q45 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 38 _ 145 rfl rfl) _ _ (@Tropic.spot_intro _ q46 36 _ 145 rfl rfl)
       (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.rzNeg _ q46 _ (@Tropic.Lin.req _ q46 _ _ (@Tropic.spot_intro _ q46 38 _ 145 rfl rfl) _ _ q53 (@Mist.Rule.eq_log q44 q6 (dup H (n • y)))))
     have q123 := Tropic.Lin.rzPlus _ _ _ q117 _ (Tropic.Lin.rzPlus _ _ _ q121 _ q122)
     have q124 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q113 _ q115) _ q123
     have q125 := Tropic.Lin.ofZero _ _ true q35 _ (Tropic.Lin.rzPlus _ _ _ q112 _ q124)
     have q126 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q127 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 145 12)) (Tropic.Lin.ofGood _ _ _ q35 _ _ _ q54 q126) 3
     have q132 := Tropic.Step.inv_good Mist.kit q6 q21 rfl true true
     have q134 := fun (q131 : ¬Tropic.Good Mist.kit true false q21) => @Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q90 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 (n • y))) (Iff.mp q132 (Tropic.Step.sign_cover _ _ q131))
     have q139 := Mist.powFacts (DFunLike.coe (World.v w) (AV.normer X 2 y)) q3
     have q140 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (AV.normer X 2 y)
     have q141 := Tropic.Op.impApp _ _ (And.left (And.right q139)) (And.left q140)
     have q151 := Tropic.Step.prod_sign Mist.kit q4 q9 q13 rfl false false q141 (Tropic.Step.pow_even Mist.kit q5 q9 2 rfl)
     have q162 := fun (q159 : Tropic.Good Mist.kit false false q21) => have q160 := (Iff.mp q132 (Tropic.Step.of_zero Mist.kit q21 true q159) :);
       (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q90 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 (n • y))) q160 :)
     have q170 := Tropic.Step.prod_sign Mist.kit q2 q4 q36 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q141
     have q186 := Tropic.spot_intro Mist.kit q46 23 q32 145 rfl rfl
     have q188 := Tropic.Step.inv_good Mist.kit q8 q30 rfl false false
     have q193 := fun (q187 : Tropic.Good Mist.kit false false q30) => have q189 := (@Iff.mpr (Tropic.Good Mist.kit false false q43) (Tropic.Good Mist.kit false false q8) (Tropic.Step.pow_zero_link Mist.kit q8 q43 3 rfl)
       (Iff.mp q188 q187) :); have q190 := (Tropic.Step.prod_sign _ q39 _ q44 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q43 true q189) :); have q191 := (@Iff.mp (Tropic.Good Mist.kit true true q44)
       (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ _ true (dup H (n • y))) q190 :); (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q90 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 (n • y))) q191 :)
     have q198 := Tropic.spot_intro Mist.kit q46 28 q37 145 rfl rfl
     have q202 := Tropic.spot_intro Mist.kit q46 33 q42 145 rfl rfl
     have q210 := Tropic.spot_intro Mist.kit q46 37 q45 145 rfl rfl
     have q215 := fun (q211 : Tropic.Good Mist.kit false false q43) => have q212 := (Tropic.Step.prod_sign _ q39 _ q44 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q43 true q211) :);
       have q213 := (@Iff.mp (Tropic.Good Mist.kit true true q44) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ _ true (dup H (n • y))) q212 :);
       (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q90 (pos H (@HSMul.hSMul ℤ X.pts X.pts _ 2 (n • y))) q213 :)
     have q216 := Tropic.Step.prod_nz Mist.kit q39 q43 q44 rfl q99 q215
     have q217 := Tropic.Step.of_zero Mist.kit q45 true (Mist.Rule.log_mul _ _ _ rfl q216)
     have q222 := Tropic.Step.pow_zero_link Mist.kit q31 q33 3 (@Eq.refl ℝ q33)
     have q228 := fun (q103 : ¬Tropic.Good Mist.kit true true q102) => have q137 := (fun (q128 : Tropic.Good Mist.kit false false q4) => have q129 := (Tropic.Step.prod_sign Mist.kit q4 q9 q13 (@Eq.refl ℝ q13) true false
       (Tropic.Step.of_zero Mist.kit q4 true q128) (Tropic.Step.pow_even Mist.kit q5 q9 2 rfl) :); have q130 := (Tropic.Step.prod_sign _ q2 _ q18 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q129 :);
       have q135 := (Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q18 q6) true _ q130 (Classical.byContradiction q134) :); (Mist.Rule.bridge_pn q23 q33 false q103 (Tropic.Step.pow_even Mist.kit q31 q33 2 rfl) q135 :) :);
       have q146 := (fun (q138 : Tropic.Good Mist.kit false false q9) => have q142 := (Tropic.Step.prod_sign Mist.kit q4 q9 q13 (@Eq.refl ℝ q13) false true q141 (Tropic.Step.of_zero Mist.kit q9 true q138) :);
       have q143 := (Tropic.Step.prod_sign _ q2 _ q18 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q142 :); have q144 := (Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q18 q6) true _ q143
       (Classical.byContradiction q134) :); (Mist.Rule.bridge_pn q23 q33 false q103 (Tropic.Step.pow_even Mist.kit q31 q33 2 rfl) q144 :) :); have q147 := (Tropic.Step.prod_nz Mist.kit q4 q9 q13 rfl q137 q146 :);
       have q148 := (Tropic.Step.of_zero Mist.kit q15 false (Mist.Rule.log_mul _ _ _ rfl q147) :); have q149 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro Mist.kit q46 4 q15 145 rfl rfl) q148 :); have q155 := (fun
       (q150 : Tropic.Good Mist.kit false false q2) => have q152 := (Tropic.Step.prod_sign _ _ _ q18 rfl _ false (Tropic.Step.of_zero Mist.kit q2 true q150) q151 :); have q153 := (Tropic.Step.prod_sign _ _ _ q23
       (Tropic.Op.divRow Mist.kit q18 q6) true _ q152 (Classical.byContradiction q134) :); (Mist.Rule.bridge_pn q23 q33 false q103 (Tropic.Step.pow_even Mist.kit q31 q33 2 rfl) q153 :) :);
       have q156 := (Tropic.Step.prod_nz Mist.kit q2 q13 q18 rfl q155 q147 :); have q157 := (Tropic.Step.of_zero Mist.kit q20 false (Mist.Rule.log_mul _ _ _ rfl q156) :); have q158 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _
       (Tropic.spot_intro Mist.kit q46 8 q20 145 rfl rfl) q157 :); have q163 := (Tropic.Step.prod_nz Mist.kit q18 q21 q23 (Tropic.Op.divRow Mist.kit q18 q6) q156 q162 :); have q164 := (Mist.Rule.log_mul _ _ _
       (Tropic.Op.divRow Mist.kit q18 q6) q163 :); have q165 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _ q57 (Tropic.Step.of_zero Mist.kit q25 false q164) :); have q166 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 145 8)) q158
       (Tropic.Pack.spot (Nat.pow 145 14)) q165 :); have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 145 4)) q149 _ q166 :); have q168 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q125 _ q127) _ q167 :);
       have q175 := (fun (q169 : Tropic.Good Mist.kit false false q7) => have q171 := (@Iff.mpr (Tropic.Good Mist.kit false false q38) (Tropic.Good Mist.kit false false q7) (Tropic.Step.pow_zero_link Mist.kit q7 q38 3 rfl) q169 :);
       have q172 := (Tropic.Step.prod_sign _ q39 _ q41 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q38 true q171) :); have q173 := (@Iff.mpr (Tropic.Good Mist.kit true true q36)
       (Tropic.Good Mist.kit true true q41) (Mist.Rule.eq_sign _ _ true e) q172 :); (Tropic.Step.prod_nz Mist.kit q2 q4 q36 rfl q155 q137 (Tropic.Step.sign_zero _ _ q170 q173) :) :); have q182 := (fun
       (q176 : Tropic.Good Mist.kit false false q5) => have q177 := (@Iff.mpr (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false q5) (Tropic.Step.pow_zero_link Mist.kit q5 q9 3 rfl) q176 :);
       have q178 := (Tropic.Step.prod_sign Mist.kit q4 q9 q13 (@Eq.refl ℝ q13) false true q141 (Tropic.Step.of_zero Mist.kit q9 true q177) :); have q179 := (Tropic.Step.prod_sign _ q2 _ q18 rfl false true (@And.left _ _
       (@Mist.Abs.basic _ _ _ _)) q178 :); have q180 := (Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q18 q6) true _ q179 (Classical.byContradiction q134) :); (Mist.Rule.bridge_pn q23 q33 false q103
       (Tropic.Step.pow_even Mist.kit q31 q33 2 rfl) q180 :) :); have q183 := (Tropic.Step.prod_nz Mist.kit q7 q5 q27 rfl q175 q182 :); have q184 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q183) :);
       have q185 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 18))) (Tropic.Lin.ofGood _ _ _ q35 _ _ _ q63 q184) 4 :); have q194 := (Tropic.Step.prod_nz Mist.kit q27 q30 q31
       (Tropic.Op.divRow Mist.kit q27 q8) q183 q193 :); have q195 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q27 q8) q194 :); have q196 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _ q186 (Tropic.Step.of_zero Mist.kit q32 true q195) :);
       have q197 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 23))) q196 4 :); have q199 := (Tropic.Step.prod_nz Mist.kit q2 q4 q36 rfl q155 q137 :); have q200 := (Tropic.Step.of_zero Mist.kit q37 true
       (Mist.Rule.log_mul _ _ _ rfl q199) :); have q201 := (Tropic.Lin.ofGood Mist.kit q46 true q35 true q37 (Tropic.Pack.spot (Nat.pow 145 28)) q198 q200 :); have q207 := (fun (q203 : Tropic.Good Mist.kit false false q38) =>
       have q204 := (Tropic.Step.prod_sign _ q39 _ q41 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q38 true q203) :); have q205 := (@Iff.mpr (Tropic.Good Mist.kit true true q36)
       (Tropic.Good Mist.kit true true q41) (Mist.Rule.eq_sign _ _ true e) q204 :); (Tropic.Step.prod_nz Mist.kit q2 q4 q36 rfl q155 q137 (Tropic.Step.sign_zero _ _ q170 q205) :) :);
       have q208 := (Tropic.Step.prod_nz Mist.kit q39 q38 q41 rfl q99 q207 :); have q209 := (Tropic.Step.of_zero Mist.kit q42 false (Mist.Rule.log_mul _ _ _ rfl q208) :); have q218 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 145 33)) (Tropic.Lin.ofGood _ _ _ q35 _ _ _ q202 q209) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 37))) (Tropic.Lin.ofGood _ _ _ q35 _ _ _ q210 q217) :); have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 145 28))) q201 _ q218 :); have q220 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q185 _ q197) _ q219 :); have q226 := (fun (q221 : Tropic.Good Mist.kit true true q33) =>
       have q223 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit q31 q33 2 rfl) q221 :); have q224 := (@Iff.mp (Tropic.Good Mist.kit false false q33) (Tropic.Good Mist.kit false false q31) q222 q223 :);
       (Tropic.Step.prod_nz Mist.kit q27 q30 q31 (Tropic.Op.divRow Mist.kit q27 q8) q183 q193 q224 :) :);
       (Tropic.Lin.finish Mist.kit q46 true q35 true (Tropic.Pack.spot (Nat.pow 145 26)) q73 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 1)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 145 2)) (Tropic.Pack.spot (Nat.pow 145 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 4)) (Tropic.Pack.spot
          (Nat.pow 145 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 6)) (Tropic.Pack.spot (Nat.pow 145 5))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 145 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 8)) (Tropic.Pack.spot (Nat.pow 145 9))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 145 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 10)) (Tropic.Pack.spot (Nat.pow 145 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 12)))))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 9)) (Tropic.Pack.spot (Nat.pow 145 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 13)))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 14)) (Tropic.Pack.spot (Nat.pow 145 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 13))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 16)) (Tropic.Pack.spot (Nat.pow 145 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 17))))) 4))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 145 18)) (Tropic.Pack.spot (Nat.pow 145 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 17)))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 145 20)) (Tropic.Pack.spot (Nat.pow 145 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 12)))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 19))
          (Tropic.Pack.spot (Nat.pow 145 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 22))))) 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 145 23)) (Tropic.Pack.spot (Nat.pow 145 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 22)))) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 25)) 1) (Tropic.Pack.swap
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 24)) 4))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 26)) (Tropic.Pack.spot (Nat.pow 145 25))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 145 15))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 6)) (Tropic.Pack.spot (Nat.pow 145 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 27)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 28)) (Tropic.Pack.spot (Nat.pow 145 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 27)))) (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 16)) 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 145 31)) (Tropic.Pack.spot (Nat.pow 145 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 32)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 33))
          (Tropic.Pack.spot (Nat.pow 145 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 32))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 34)))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 35)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 21)) 4))) (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 31)) (Tropic.Pack.spot (Nat.pow 145 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 36)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 145 37)) (Tropic.Pack.spot (Nat.pow 145 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 36)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 38)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 145 11)))))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 12)) 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 4)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 8)) (Tropic.Pack.spot (Nat.pow 145 14)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 18))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 23))) 4)) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 145 28))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 37))))))) (Tropic.Lin.plus _ _ _ _ _ q168 _ q220) 0 (@Tropic.checked _ q46 _ 145 rfl rfl)
          (Mist.Rule.bridge_s q23 q33 false q103 q226) :)
     have q235 := Tropic.Step.prod_sign _ q2 _ q18 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q151
     have q236 := Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q18 q6) false _ q235 (Classical.byContradiction q134)
     have q241 := @Iff.mp (Tropic.Good Mist.kit true false q36) (Tropic.Good Mist.kit true false q41) (Mist.Rule.eq_sign _ _ false e) q170
     have q287 := Tropic.Step.of_zero Mist.kit q45 false (Mist.Rule.log_mul _ _ _ rfl q216)
     have q288 := Tropic.Lin.ofGood Mist.kit q46 true q35 false q45 (Tropic.Pack.spot (Nat.pow 145 37)) q210 q287
     have q296 := fun (q1 : (¬q2 * (q4 * q5 ^ 4) / q6 = (q7 * q5 / q8) ^ 4 :)) => have q231 := (fun (q101 : Tropic.Good Mist.kit true false q102) => have q229 := (Tropic.Step.sign_zero _ _ q101 (Classical.byContradiction q228) :);
       have q230 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q102) (Tropic.Op.eqSub Mist.kit q23 q33) q229 :); (q1 q230 :) :); have q238 := (fun (q100 : Tropic.Good Mist.kit false false q38) =>
       have q232 := (Tropic.Step.prod_left Mist.kit q7 q5 q27 rfl (@Iff.mp _ _ (Tropic.Step.pow_zero_link Mist.kit q7 q38 3 rfl) q100) :); have q233 := (Tropic.Step.prod_left Mist.kit q27 q30 q31 (Tropic.Op.divRow Mist.kit q27 q8) q232 :);
       have q234 := (@Iff.mpr (Tropic.Good Mist.kit false false q33) (Tropic.Good Mist.kit false false q31) q222 q233 :); (Mist.Rule.bridge_pn q23 q33 true q231 (Tropic.Step.of_zero Mist.kit q33 true q234) q236 :) :); have q243 := (fun
       (q88 : Tropic.Good Mist.kit false false q4) => have q239 := (Tropic.Step.prod_sign _ q2 _ q36 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q4 true q88) :); have q240 := (@Iff.mp
       (Tropic.Good Mist.kit true true q36) (Tropic.Good Mist.kit true true q41) (Mist.Rule.eq_sign _ _ true e) q239 :); (Tropic.Step.prod_nz Mist.kit q39 q38 q41 rfl q99 q238 (Tropic.Step.sign_zero _ _ q241 q240) :) :); have q249 := (fun
       (q244 : Tropic.Good Mist.kit false false q9) => have q245 := (Tropic.Step.prod_right Mist.kit q7 q5 q27 rfl (@Iff.mp _ _ (Tropic.Step.pow_zero_link Mist.kit q5 q9 3 rfl) q244) :);
       have q246 := (Tropic.Step.prod_left Mist.kit q27 q30 q31 (Tropic.Op.divRow Mist.kit q27 q8) q245 :); have q247 := (@Iff.mpr (Tropic.Good Mist.kit false false q33) (Tropic.Good Mist.kit false false q31) q222 q246 :);
       (Mist.Rule.bridge_pn q23 q33 true q231 (Tropic.Step.of_zero Mist.kit q33 true q247) q236 :) :); have q250 := (Tropic.Step.prod_nz Mist.kit q4 q9 q13 rfl q243 q249 :); have q251 := (Tropic.Step.of_zero Mist.kit q15 true
       (Mist.Rule.log_mul _ _ _ rfl q250) :); have q252 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro Mist.kit q46 4 q15 145 rfl rfl) q251 :); have q257 := (fun (q253 : Tropic.Good Mist.kit false false q2) =>
       have q254 := (Tropic.Step.prod_sign Mist.kit q2 q4 q36 (@Eq.refl ℝ q36) true false (Tropic.Step.of_zero Mist.kit q2 true q253) q141 :); have q255 := (@Iff.mp (Tropic.Good Mist.kit true true q36) (Tropic.Good Mist.kit true true q41)
       (Mist.Rule.eq_sign _ _ true e) q254 :); (Tropic.Step.prod_nz Mist.kit q39 q38 q41 rfl q99 q238 (Tropic.Step.sign_zero _ _ q241 q255) :) :); have q258 := (Tropic.Step.prod_nz Mist.kit q2 q13 q18 rfl q257 q250 :);
       have q259 := (Tropic.Step.of_zero Mist.kit q20 true (Mist.Rule.log_mul _ _ _ rfl q258) :); have q260 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro Mist.kit q46 8 q20 145 rfl rfl) q259 :);
       have q261 := (Tropic.Step.prod_nz Mist.kit q18 q21 q23 (Tropic.Op.divRow Mist.kit q18 q6) q258 q162 :); have q262 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q18 q6) q261 :);
       have q263 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _ q57 (Tropic.Step.of_zero Mist.kit q25 true q262) :); have q264 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 8))) q260 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 145 14))) q263 :); have q265 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 4))) q252 _ q264 :); have q266 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q85 _ q87) _ q265 :);
       have q271 := (fun (q267 : Tropic.Good Mist.kit false false q27) => have q268 := (Tropic.Step.prod_left Mist.kit q27 q30 q31 (Tropic.Op.divRow Mist.kit q27 q8) q267 :); have q269 := (@Iff.mpr (Tropic.Good Mist.kit false false q33)
       (Tropic.Good Mist.kit false false q31) q222 q268 :); (Mist.Rule.bridge_pn q23 q33 true q231 (Tropic.Step.of_zero Mist.kit q33 true q269) q236 :) :); have q272 := (Tropic.Step.of_zero Mist.kit q29 false
       (Mist.Rule.log_mul _ _ _ rfl q271) :); have q273 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 145 18)) (Tropic.Lin.ofGood _ _ _ q35 _ _ _ q63 q272) 4 :); have q277 := (fun (q274 : Tropic.Good Mist.kit false false q31) =>
       have q275 := (@Iff.mpr (Tropic.Good Mist.kit false false q33) (Tropic.Good Mist.kit false false q31) q222 q274 :); (Mist.Rule.bridge_pn q23 q33 true q231 (Tropic.Step.of_zero Mist.kit q33 true q275) q236 :) :);
       have q278 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q27 q8) q277 :); have q279 := (Tropic.Lin.ofGood _ _ _ q35 _ _ _ q186 (Tropic.Step.of_zero Mist.kit q32 false q278) :); have q280 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.spot (Nat.pow 145 23)) q279 4 :); have q281 := (Tropic.Step.prod_nz Mist.kit q2 q4 q36 rfl q257 q243 :); have q282 := (Tropic.Step.of_zero Mist.kit q37 false (Mist.Rule.log_mul _ _ _ rfl q281) :);
       have q283 := (Tropic.Lin.ofGood Mist.kit q46 true q35 false q37 (Tropic.Pack.spot (Nat.pow 145 28)) q198 q282 :); have q284 := (Tropic.Step.prod_nz Mist.kit q39 q38 q41 rfl q99 q238 :);
       have q285 := (Tropic.Step.of_zero Mist.kit q42 true (Mist.Rule.log_mul _ _ _ rfl q284) :); have q286 := (Tropic.Lin.ofGood Mist.kit q46 true q35 true q42 (Tropic.Pack.spot (Nat.pow 145 33)) q202 q285 :);
       have q289 := (Tropic.Lin.plus Mist.kit q46 true q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 33))) q286 (Tropic.Pack.spot (Nat.pow 145 37)) q288 :); have q290 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 145 28)) q283 _ q289 :); have q291 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q273 _ q280) _ q290 :); have q294 := (fun (q292 : Tropic.Good Mist.kit true true q23) => Tropic.Step.prod_nz Mist.kit q18 q21 q23
       (Tropic.Op.divRow Mist.kit q18 q6) q258 q162 (Tropic.Step.sign_zero _ _ q236 q292) :); (Tropic.Lin.finish Mist.kit q46 true q35 false (Tropic.Pack.spot (Nat.pow 145 26)) (@Tropic.spot_intro _ _ 26 _ 145 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 1)) 4)))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 2)) (Tropic.Pack.spot (Nat.pow 145 0)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 4))
                                                                                                 (Tropic.Pack.spot (Nat.pow 145 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 6)) (Tropic.Pack.spot (Nat.pow 145 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 145 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 8)) (Tropic.Pack.spot
                                                                                                 (Nat.pow 145 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                 (Nat.pow 145 10)) (Tropic.Pack.spot (Nat.pow 145 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 12))))))) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 9)) (Tropic.Pack.spot (Nat.pow 145 10)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                 (Nat.pow 145 14)) (Tropic.Pack.spot (Nat.pow 145 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 13)))) (Tropic.Pack.times
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 16)) (Tropic.Pack.spot (Nat.pow 145 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 145 17)))) 4))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                 (Nat.pow 145 18)) (Tropic.Pack.spot (Nat.pow 145 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 17))))) 4) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 20)) (Tropic.Pack.spot
                                                                                                 (Nat.pow 145 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 12))))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 145 19)) (Tropic.Pack.spot (Nat.pow 145 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 22)))) 4)))))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 145 23)) (Tropic.Pack.spot (Nat.pow 145 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 22))))) 4)
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 25)) 1) (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 24)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 26))
                                                                                                 (Tropic.Pack.spot (Nat.pow 145 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 6)) (Tropic.Pack.spot (Nat.pow 145 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 145 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 28))
                                                                                                 (Tropic.Pack.spot (Nat.pow 145 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 27))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 145 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 16)) 4)))))) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 31)) (Tropic.Pack.spot
                                                                                                 (Nat.pow 145 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 145 33)) (Tropic.Pack.spot (Nat.pow 145 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 32))))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 34)))))) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 35)) 1) (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 21)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 31))
                                                                                                 (Tropic.Pack.spot (Nat.pow 145 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 36))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 37)) (Tropic.Pack.spot (Nat.pow 145 38))) (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.spot (Nat.pow 145 36))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 38)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 145 11))))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 12))) 3)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.spot (Nat.pow 145 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 145 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 145 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 145 18)) 4) (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 145 23)) 4)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 145 28)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                 (Tropic.Pack.spot (Nat.pow 145 33))) (Tropic.Pack.spot (Nat.pow 145 37)))))) (Tropic.Lin.plus _ _ _ _ _ q266 _ q291) 0
                                                                                                 (@Tropic.checked _ q46 _ 145 rfl rfl) (Mist.Rule.bridge_sr q23 q33 false q231 q294) :)
     exact Classical.byContradiction q296)

end DupWeight

end SAV.AV
