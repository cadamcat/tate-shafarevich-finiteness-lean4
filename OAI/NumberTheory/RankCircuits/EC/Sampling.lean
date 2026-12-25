-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.EC.Weight
public import OAI.NumberTheory.RankCircuits.EC.Parameter

/-!
# Maximum-modulus bounds by sampling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Geo

variable (E : Geo) (w : World)

section

variable {ι : Type*} [Fintype ι] {L : ℝ}

lemma avoidance (X : ι → Pt) (hL : 1 ≤ L)
    (sep : ∀ i j, i ≠ j → 1 ≤ E.rho w (X i - X j) * L)
    {κ : Type*} [Fintype κ] (P : κ → Pt) (n : Fintype.card κ < Fintype.card ι) :
    ∃ i, ∀ k, 1 ≤ E.delta w (X i - P k) * (E.slack w ^ 2 * L) := by
  by_contra! h
  choose k hk using h
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt k n
  have hi := hk i; rw [eq] at hi
  have s := sep i j ne
  rw [show X i - X j = (X i - P (k j)) - (X j - P (k j)) by abel] at s
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := X i - P (k j) - (X j - P (k j))
   let q3 := Model.rho E.toModel w q2
   let q4 := Real.log q3
   let q5 : ℝ := Tropic.Op.add Mist.kit q4 (Real.log L)
   let q6 : ℝ := Tropic.Op.mul Mist.kit q3 L
   let q7 := Real.log q6
   let q8 : ℝ := Tropic.Step.one Mist.kit
   let q9 := slack E w
   let q10 : ℝ := Tropic.Op.pow Mist.kit q9 2
   let q11 := Real.log q9
   let q12 : ℝ := Tropic.Op.add Mist.kit (Real.log q10) (Real.log L)
   let q13 : ℝ := Tropic.Op.mul Mist.kit q10 L
   let q14 := Real.log q13
   let q15 : ℝ := Tropic.Op.sub Mist.kit q12 q14
   let q16 := E.delta w (X i - P (k j))
   let q17 := Real.log q16
   let q18 : ℝ := Tropic.Op.add Mist.kit q17 q14
   let q19 : ℝ := Tropic.Op.mul Mist.kit q16 q13
   let q20 := Real.log q19
   let q21 : ℝ := Tropic.Op.sub Mist.kit q18 q20
   let q22 : ℝ := Tropic.Op.sub Mist.kit (Real.log q8) q20
   let q23 := Model.rho E.toModel w (X i - P (k j))
   let q24 := Model.rho E.toModel w (X j - P (k j))
   let q25 : ℝ := Tropic.Op.sup Mist.kit q23 q24
   let q26 := Real.log q25
   let q27 := Real.log q23
   let q28 : ℝ := Tropic.Op.sub Mist.kit q26 q27
   have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q30 := World.loss w 2
   let q31 := Real.log q30
   let q32 : ℝ := Tropic.Op.add Mist.kit q31 q26
   let q33 : ℝ := Tropic.Op.mul Mist.kit q30 q25
   let q34 := Real.log q33
   let q35 : ℝ := Tropic.Op.sub Mist.kit q32 q34
   let q36 : ℝ := Tropic.Op.add Mist.kit q11 q17
   let q37 : ℝ := Tropic.Op.mul Mist.kit q9 q16
   let q38 := Real.log q37
   let q39 : ℝ := Tropic.Op.sub Mist.kit q36 q38
   let q40 := E.delta w (X j - P (k j))
   let q41 := Real.log q40
   let q42 : ℝ := Tropic.Op.add Mist.kit q41 q14
   let q43 : ℝ := Tropic.Op.mul Mist.kit q40 q13
   let q44 := Real.log q43
   let q45 : ℝ := Tropic.Op.sub Mist.kit q42 q44
   let q46 : ℝ := Tropic.Op.sub Mist.kit (Real.log q8) q44
   let q47 := Real.log q24
   let q48 : ℝ := Tropic.Op.sub Mist.kit q26 q47
   let q49 : ℝ := Tropic.Op.add Mist.kit q11 q41
   let q50 : ℝ := Tropic.Op.mul Mist.kit q9 q40
   let q51 := Real.log q50
   let q52 : ℝ := Tropic.Op.sub Mist.kit q49 q51
   let q53 : (Tropic.Basis Mist.kit) := { base := 63, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log L) (Tropic.fork Mist.kit 2
                                            (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit q5 q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) q7)
                                            fun h => Real.log q8) (Tropic.fork Mist.kit 7 (fun h => Real.log q10) (Tropic.fork Mist.kit 8 (fun h => q11) fun h => q12)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11
                                            (Tropic.fork Mist.kit 10 (fun h => q15) fun h => q14) (Tropic.fork Mist.kit 12 (fun h => q17) (Tropic.fork Mist.kit 13 (fun h => q18) fun h => q21))) (Tropic.fork Mist.kit 16
                                            (Tropic.fork Mist.kit 15 (fun h => q20) fun h => q22) (Tropic.fork Mist.kit 17 (fun h => q28) (Tropic.fork Mist.kit 18 (fun h => q27) fun h => q26))))) (Tropic.fork Mist.kit 29
     (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => q31) fun h => q32) (Tropic.fork Mist.kit 22 (fun h => q35) (Tropic.fork Mist.kit 23 (fun h => q34) fun h => Tropic.Op.sub Mist.kit q4 q34)))
     (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => q36) fun h => q39) (Tropic.fork Mist.kit 27 (fun h => q38) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit q27 q38) fun h => Tropic.Op.sub Mist.kit q31 q11))))
     (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => q41) fun h => q42) (Tropic.fork Mist.kit 32 (fun h => q45) (Tropic.fork Mist.kit 33 (fun h => q44) fun h => q46))) (Tropic.fork Mist.kit 37
     (Tropic.fork Mist.kit 35 (fun h => q48) (Tropic.fork Mist.kit 36 (fun h => q47) fun h => q49)) (Tropic.fork Mist.kit 38 (fun h => q52) (Tropic.fork Mist.kit 39 (fun h => q51) fun h => Tropic.Op.sub Mist.kit q47 q51))))) }
   have q54 := Tropic.spot_intro Mist.kit q53 1 (Real.log L) 63 rfl rfl
   have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q53 0 q4 63 rfl rfl) _ _ q54 _ _ (Tropic.spot_intro Mist.kit q53 2 q5 63 rfl rfl) (@Eq.refl ℝ q5)
   have q56 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q53 3 _ 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 4 q7 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 2 q5 63 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q7)
   have q57 := Tropic.Lin.rzPlus _ _ _ q55 _ (Tropic.Lin.rzNeg _ _ _ q56)
   have q58 := Tropic.spot_intro Mist.kit q53 7 (Real.log q10) 63 rfl rfl
   have q59 := Tropic.Lin.rscale _ _ _ _ q58 _ _ (Tropic.spot_intro Mist.kit q53 8 q11 63 rfl rfl) _ _ (Mist.Rule.log_pow q9 2)
   have q60 := Tropic.spot_intro Mist.kit q53 6 (Real.log q8) 63 rfl rfl
   have q61 := Tropic.spot_intro Mist.kit q53 5 (Tropic.Op.sub Mist.kit (Real.log q8) q7) 63 rfl rfl
   have q62 := Tropic.Lin.radd _ _ _ _ q61 _ _ (Tropic.spot_intro Mist.kit q53 4 q7 63 rfl rfl) _ _ q60 (Tropic.Op.subRow Mist.kit (Real.log q8) q7)
   have q63 := Tropic.Lin.rzPlus _ _ _ q57 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q59)
   have q64 := Tropic.Lin.radd Mist.kit q53 q15 (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.spot_intro Mist.kit q53 10 q15 63 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 63 11)) (Tropic.spot_intro Mist.kit q53 11 q14 63 rfl rfl) q12
     (Tropic.Pack.spot (Nat.pow 63 9)) (Tropic.spot_intro Mist.kit q53 9 q12 63 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q14)
   have q65 := Tropic.Lin.radd _ _ _ _ q58 _ _ q54 _ _ (Tropic.spot_intro Mist.kit q53 9 q12 63 rfl rfl) rfl
   have q66 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q65) _ q64
   have q67 := Tropic.Lin.radd Mist.kit q53 q21 (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.spot_intro Mist.kit q53 14 q21 63 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.spot_intro Mist.kit q53 15 q20 63 rfl rfl) q18
     (Tropic.Pack.spot (Nat.pow 63 13)) (Tropic.spot_intro Mist.kit q53 13 q18 63 rfl rfl) (Tropic.Op.subRow Mist.kit q18 q20)
   have q68 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q53 12 q17 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 11 q14 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 13 q18 63 rfl rfl) rfl
   have q69 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q68) _ q67
   have q70 := Tropic.Lin.rzPlus _ _ _ q63 _ (Tropic.Lin.rzPlus _ _ _ q66 _ q69)
   have q71 := Tropic.Lin.radd Mist.kit q53 q28 (Tropic.Pack.spot (Nat.pow 63 17)) (Tropic.spot_intro Mist.kit q53 17 q28 63 rfl rfl) q27 (Tropic.Pack.spot (Nat.pow 63 18)) (Tropic.spot_intro Mist.kit q53 18 q27 63 rfl rfl) q26
     (Tropic.Pack.spot (Nat.pow 63 19)) (Tropic.spot_intro Mist.kit q53 19 q26 63 rfl rfl) (Tropic.Op.subRow Mist.kit q26 q27)
   have q72 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q53 16 q22 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 15 q20 63 rfl rfl) _ _ q60 (Tropic.Op.subRow Mist.kit (Real.log q8) q20)
   have q73 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q72) _ q71
   have q74 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q53 20 q31 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 19 q26 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 21 q32 63 rfl rfl) rfl
   have q75 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q53 22 q35 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 23 q34 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 21 q32 63 rfl rfl) (Tropic.Op.subRow Mist.kit q32 q34)
   have q76 := Tropic.Lin.rzPlus _ _ _ q74 _ (Tropic.Lin.rzNeg _ _ _ q75)
   have q77 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q53 26 q39 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 27 q38 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 25 q36 63 rfl rfl) (Tropic.Op.subRow Mist.kit q36 q38)
   have q78 := Tropic.spot_intro Mist.kit q53 28 (Tropic.Op.sub Mist.kit q27 q38) 63 rfl rfl
   have q79 := Tropic.Lin.radd _ _ _ _ q78 _ _ (Tropic.spot_intro Mist.kit q53 27 q38 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 18 q27 63 rfl rfl) (Tropic.Op.subRow Mist.kit q27 q38)
   have q80 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q53 29 _ 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 8 q11 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 20 q31 63 rfl rfl) (Tropic.Op.subRow Mist.kit q31 q11)
   have q81 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q77) _ (Tropic.Lin.rzPlus _ _ _ q79 _ q80)
   have q82 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q53 8 q11 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 12 q17 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 25 q36 63 rfl rfl) rfl
   have q83 := Tropic.spot_intro Mist.kit q53 24 (Tropic.Op.sub Mist.kit q4 q34) 63 rfl rfl
   have q84 := Tropic.Lin.radd _ _ _ _ q83 _ _ (Tropic.spot_intro Mist.kit q53 23 q34 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 0 q4 63 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q34)
   have q85 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q84 _ q82) _ q81
   have q86 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q73 _ q76) _ q85
   have q87 := Tropic.Lin.ofZero _ _ true q22 _ (Tropic.Lin.rzPlus _ _ _ q70 _ q86)
   let q91 := Model.rho E.toModel w (X j)
   have q92 := @Iff.mp (q91 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q91 q8)) (Tropic.Op.leSub Mist.kit q91 q8) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
   have q94 := fun (q90 : ¬Tropic.Good Mist.kit true false q8) => Mist.Rule.bridge_np q91 q8 true q92 q90 (@And.left _ _ (@Model.rho_basic _ w _))
   have q95 := @Iff.mp (1 ≤ L) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 L)) (Tropic.Op.leSub Mist.kit q8 L) hL
   have q97 := fun (q89 : ¬Tropic.Good Mist.kit true false L) => Mist.Rule.bridge_np q8 L true q95 q89 (Classical.byContradiction q94)
   have q99 := @Iff.mp (1 ≤ q3 * L) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q6)) (Tropic.Op.leSub Mist.kit q8 q6) s
   have q101 := fun (q88 : Tropic.Good Mist.kit false false q3) => have q98 := (Tropic.Step.prod_sign _ _ _ q6 rfl _ _ (Tropic.Step.of_zero Mist.kit q3 true q88) (Classical.byContradiction q97) :);
     (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q8 q6 true q99 q98) :)
   have q103 := @And.left (0 ≤ q3) (q3 ≤ 1 ∧ (q3 = 0 ↔ q2 = 0)) (Model.rho_basic E.toModel w q2)
   have q106 := fun (q102 : Tropic.Good Mist.kit false false L) => have q104 := (Tropic.Step.prod_sign Mist.kit q3 L q6 (@Eq.refl ℝ q6) false true q103 (Tropic.Step.of_zero Mist.kit L true q102) :);
     (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q8 q6 true q99 q104) :)
   have q107 := Tropic.Step.prod_nz Mist.kit q3 L q6 rfl q101 q106
   have q108 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q5 q7) false (Mist.Rule.log_mul _ _ _ rfl q107)
   have q109 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro _ q53 3 _ 63 rfl rfl) q108
   have q110 := Tropic.Lin.plus _ _ _ _ _ q87 (Tropic.Pack.spot (Nat.pow 63 3)) q109
   have q113 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q30 q9)) (Tropic.Op.leSub Mist.kit q30 q9) (And.right (slack_basic E w))
   have q115 := Mist.Rule.bridge_nn q25 q24 false (Tropic.Op.maxY Mist.kit q23 q24) (@And.left _ _ (@Model.rho_basic _ w _))
   have q117 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q33)) (Tropic.Op.leSub Mist.kit q3 q33) (@And.left _ _ (@Model.rho_sub_rules _ w _ _))
   have q120 := fun (q111 : Tropic.Good Mist.kit false false q10) => have q112 := (@Iff.mp (Tropic.Good Mist.kit false false q10) (Tropic.Good Mist.kit false false q9) (Tropic.Step.pow_zero_link Mist.kit q9 q10 1 rfl) q111 :);
     have q114 := (Mist.Rule.bridge_nn q30 q9 true q113 (Tropic.Step.of_zero Mist.kit q9 true q112) :); have q116 := (Tropic.Step.prod_sign Mist.kit q30 q25 q33 rfl true false q114 q115 :);
     have q118 := (Tropic.Step.prod_sign Mist.kit q3 L q6 (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q3 q33 true q117 q116) (Classical.byContradiction q97) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q8 q6 true q99 q118) :)
   have q121 := Tropic.Step.prod_nz Mist.kit q10 L q13 (@Eq.refl ℝ q13) q120 q106
   have q122 := Tropic.Step.of_zero Mist.kit q15 true (Mist.Rule.log_mul _ _ _ rfl q121)
   have q123 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro Mist.kit q53 10 q15 63 rfl rfl) q122
   have q129 := fun (q125 : ¬Tropic.Good Mist.kit true false q30) => have q126 := (Tropic.Step.prod_sign Mist.kit q30 q25 q33 rfl true false (Tropic.Step.sign_cover _ _ q125) q115 :); have q127 := (Tropic.Step.prod_sign Mist.kit q3 L q6
     (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q3 q33 true q117 q126) (Classical.byContradiction q97) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q8 q6 true q99 q127) :)
   have q131 := Tropic.Lin.radd Mist.kit q53 q45 (Tropic.Pack.spot (Nat.pow 63 32)) (Tropic.spot_intro Mist.kit q53 32 q45 63 rfl rfl) q44 (Tropic.Pack.spot (Nat.pow 63 33)) (Tropic.spot_intro Mist.kit q53 33 q44 63 rfl rfl) q42
     (Tropic.Pack.spot (Nat.pow 63 31)) (Tropic.spot_intro Mist.kit q53 31 q42 63 rfl rfl) (Tropic.Op.subRow Mist.kit q42 q44)
   have q132 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q53 30 q41 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 11 q14 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 31 q42 63 rfl rfl) rfl
   have q133 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q132) _ q131
   have q134 := Tropic.Lin.rzPlus _ _ _ q63 _ (Tropic.Lin.rzPlus _ _ _ q66 _ q133)
   have q135 := Tropic.Lin.radd Mist.kit q53 q48 (Tropic.Pack.spot (Nat.pow 63 35)) (Tropic.spot_intro Mist.kit q53 35 q48 63 rfl rfl) q47 (Tropic.Pack.spot (Nat.pow 63 36)) (Tropic.spot_intro Mist.kit q53 36 q47 63 rfl rfl) q26
     (Tropic.Pack.spot (Nat.pow 63 19)) (Tropic.spot_intro Mist.kit q53 19 q26 63 rfl rfl) (Tropic.Op.subRow Mist.kit q26 q47)
   have q136 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q53 34 q46 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 33 q44 63 rfl rfl) _ _ q60 (Tropic.Op.subRow Mist.kit (Real.log q8) q44)
   have q137 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q136) _ q135
   have q138 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q53 8 q11 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 30 q41 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 37 q49 63 rfl rfl) rfl
   have q139 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q53 38 q52 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 39 q51 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 37 q49 63 rfl rfl) (Tropic.Op.subRow Mist.kit q49 q51)
   have q140 := Tropic.spot_intro Mist.kit q53 40 (Tropic.Op.sub Mist.kit q47 q51) 63 rfl rfl
   have q141 := Tropic.Lin.radd _ _ _ _ q140 _ _ (Tropic.spot_intro Mist.kit q53 39 q51 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q53 36 q47 63 rfl rfl) (Tropic.Op.subRow Mist.kit q47 q51)
   have q142 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q139) _ q141
   have q143 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q53 _ q84 _ q80) _ (Tropic.Lin.rzPlus _ _ _ q138 _ q142)
   have q144 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q137 _ q76) _ q143
   have q145 := Tropic.Lin.ofZero _ _ true q46 _ (Tropic.Lin.rzPlus _ _ _ q134 _ q144)
   have q146 := Tropic.Lin.plus _ _ _ _ _ q145 (Tropic.Pack.spot (Nat.pow 63 3)) (@Tropic.Lin.ofGood _ q53 _ q46 _ _ _ (@Tropic.spot_intro _ q53 3 _ 63 rfl rfl) q108)
   have q147 := Tropic.Lin.ofGood _ _ _ q46 _ _ _ (Tropic.spot_intro Mist.kit q53 10 q15 63 rfl rfl) q122
   have q150 := @Iff.mp (1 ≤ q9) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q9)) (Tropic.Op.leSub Mist.kit q8 q9) (And.left (slack_basic E w))
   have q152 := fun (q149 : ¬Tropic.Good Mist.kit true false q9) => Mist.Rule.bridge_np q8 q9 true q150 q149 (Classical.byContradiction q94)
   have q154 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q24 q50)) (Tropic.Op.leSub Mist.kit q24 q50) (@And.right _ _ (@delta_compare E w _))
   have q165 := Mist.Rule.bridge_lr q8 q6 false q99 (Tropic.Step.pos_one Mist.kit)
   have q173 := fun (q169 : Tropic.Good Mist.kit false false q30) => have q170 := (Tropic.Step.prod_sign Mist.kit q30 q25 q33 (@Eq.refl ℝ q33) true false (Tropic.Step.of_zero Mist.kit q30 true q169) q115 :);
     have q171 := (Tropic.Step.prod_sign Mist.kit q3 L q6 (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q3 q33 true q117 q170) (Classical.byContradiction q97) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q8 q6 true q99 q171) :)
   have q178 := fun (q174 : Tropic.Good Mist.kit false false q25) => have q175 := (Tropic.Step.prod_sign _ _ _ q33 rfl _ _ (Classical.byContradiction q129) (Tropic.Step.of_zero Mist.kit q25 true q174) :);
     have q176 := (Tropic.Step.prod_sign Mist.kit q3 L q6 (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q3 q33 true q117 q175) (Classical.byContradiction q97) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q8 q6 true q99 q176) :)
   have q179 := Tropic.Step.prod_nz Mist.kit q30 q25 q33 rfl q173 q178
   have q180 := Tropic.Step.of_zero Mist.kit q35 false (Mist.Rule.log_mul _ _ _ rfl q179)
   have q181 := Tropic.Lin.ofGood _ _ _ q46 _ _ _ (Tropic.spot_intro Mist.kit q53 22 q35 63 rfl rfl) q180
   have q185 := fun (q182 : Tropic.Good Mist.kit true true q3) => have q183 := (Tropic.Step.prod_sign _ _ _ q6 rfl _ _ q182 (Classical.byContradiction q97) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q8 q6 true q99 q183) :)
   have q186 := Tropic.Lin.ofGood _ _ true q46 true _ _ q83 (Mist.Rule.bridge_lr q3 q33 false q117 q185)
   have q187 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 22)) q181 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24))) q186
   have q193 := fun (q189 : Tropic.Good Mist.kit true true q30) => have q190 := (Tropic.Step.prod_sign Mist.kit q30 q25 q33 (@Eq.refl ℝ q33) true false q189 q115 :); have q191 := (Tropic.Step.prod_sign Mist.kit q3 L q6
     (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q3 q33 true q117 q190) (Classical.byContradiction q97) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q8 q6 true q99 q191) :)
   have q194 := Tropic.Lin.ofGood _ _ true q46 true _ _ (@Tropic.spot_intro _ q53 29 _ 63 rfl rfl) (Mist.Rule.bridge_lr q30 q9 false q113 q193)
   have q200 := fun (q195 : Tropic.Good Mist.kit false false q9) => have q196 := (Mist.Rule.bridge_nn q30 q9 true q113 (Tropic.Step.of_zero Mist.kit q9 true q195) :);
     have q197 := (Tropic.Step.prod_sign Mist.kit q30 q25 q33 rfl true false q196 q115 :); have q198 := (Tropic.Step.prod_sign Mist.kit q3 L q6 (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q3 q33 true q117 q197)
     (Classical.byContradiction q97) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q8 q6 true q99 q198) :)
   let q214 : ℝ := Tropic.Op.sub Mist.kit q8 q43
   have q217 := fun (q213 : Tropic.Good Mist.kit true true q214) => have q215 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q214) (Tropic.Op.leSub Mist.kit q8 q43) q213 :);
     (@Iff.mp (q40 * (q9 ^ 2 * L) < 1 :) _ (Tropic.Op.ltNot Mist.kit q43 q8) (hk j) q215 :)
   have q226 := Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q9 q10 1 rfl) (Classical.byContradiction q97)
   have q231 := fun (q130 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q25 q23)) => have q155 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q23 q24 q130) :); have q160 := (fun
     (q148 : Tropic.Good Mist.kit false false q40) => have q153 := (Tropic.Step.prod_sign _ _ _ q50 rfl _ _ (Classical.byContradiction q152) (Tropic.Step.of_zero Mist.kit q40 true q148) :);
     have q156 := (Mist.Rule.bridge_nn q25 q24 true q155 (Mist.Rule.bridge_nn q24 q50 true q154 q153) :); have q157 := (Tropic.Step.prod_sign Mist.kit q30 q25 q33 (@Eq.refl ℝ q33) false true (Classical.byContradiction q129) q156 :);
     have q158 := (Tropic.Step.prod_sign Mist.kit q3 L q6 (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q3 q33 true q117 q157) (Classical.byContradiction q97) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q8 q6 true q99 q158) :) :);
     have q161 := (Tropic.Step.prod_nz Mist.kit q40 q13 q43 rfl q160 q121 :); have q162 := (Tropic.Step.of_zero Mist.kit q45 true (Mist.Rule.log_mul _ _ _ rfl q161) :); have q163 := (Tropic.Lin.ofGood _ _ _ q46 _ _ _
     (Tropic.spot_intro Mist.kit q53 32 q45 63 rfl rfl) q162 :); have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))) q147 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))) q163 :);
     have q166 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))) (Tropic.Lin.ofGood _ _ true q46 true _ _ q61 q165) _ q164 :); have q167 := (Mist.Rule.bridge_eq _ _
     (Tropic.Op.maxComp Mist.kit q23 q24 q130) :); have q168 := (Tropic.Lin.ofGood Mist.kit q53 true q46 true q48 (Tropic.Pack.spot (Nat.pow 63 35)) (Tropic.spot_intro Mist.kit q53 35 q48 63 rfl rfl)
     (Tropic.Step.of_zero Mist.kit q48 true q167) :); have q188 := (Tropic.Lin.plus Mist.kit q53 true q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 35))) q168 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 22)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 63 24)))) q187 :); have q201 := (Tropic.Step.prod_nz Mist.kit q9 q40 q50 rfl q200 q160 :); have q202 := (Tropic.Step.of_zero Mist.kit q52 false (Mist.Rule.log_mul _ _ _ rfl q201) :);
     have q203 := (Tropic.Lin.ofGood _ _ _ q46 _ _ _ (Tropic.spot_intro Mist.kit q53 38 q52 63 rfl rfl) q202 :); have q208 := (fun (q204 : Tropic.Good Mist.kit true true q24) => have q205 := (Tropic.Step.prod_sign Mist.kit q30 q25 q33
     (@Eq.refl ℝ q33) false true (Classical.byContradiction q129) (Mist.Rule.bridge_nn q25 q24 true q155 q204) :); have q206 := (Tropic.Step.prod_sign Mist.kit q3 L q6 (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q3 q33 true q117 q205)
     (Classical.byContradiction q97) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q8 q6 true q99 q206) :) :); have q209 := (Tropic.Lin.ofGood _ _ true q46 true _ _ q140 (Mist.Rule.bridge_lr q24 q50 false q154 q208) :);
     have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 38)) q203 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))) q209 :); have q211 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 63 29))) q194 _ q210 :); have q212 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q146 _ q166) _ (Tropic.Lin.plus _ _ _ _ _ q188 _ q211) :); have q225 := (fun (q219 : ¬Tropic.Good Mist.kit true false q40) =>
     have q220 := (Tropic.Step.prod_sign _ _ q40 q50 rfl _ true (Classical.byContradiction q152) (Tropic.Step.sign_cover _ _ q219) :); have q221 := (Mist.Rule.bridge_nn q25 q24 true q155 (Mist.Rule.bridge_nn q24 q50 true q154 q220) :);
     have q222 := (Tropic.Step.prod_sign Mist.kit q30 q25 q33 (@Eq.refl ℝ q33) false true (Classical.byContradiction q129) q221 :); have q223 := (Tropic.Step.prod_sign Mist.kit q3 L q6 (@Eq.refl ℝ q6) true false
     (Mist.Rule.bridge_nn q3 q33 true q117 q222) (Classical.byContradiction q97) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q8 q6 true q99 q223) :) :); have q227 := (Tropic.Step.prod_sign _ _ _ q43 rfl _ false
     (Classical.byContradiction q225) q226 :); have q229 := (fun (q218 : Tropic.Good Mist.kit true true q43) => Tropic.Step.prod_nz Mist.kit q40 q13 q43 rfl q160 q121 (Tropic.Step.sign_zero _ _ q227 q218) :);
     (Tropic.Lin.finish Mist.kit q53 true q46 true (Tropic.Pack.spot (Nat.pow 63 34)) (Tropic.spot_intro Mist.kit q53 34 q46 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 5))
        (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 63 8)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 7)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 63 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 63 32)) (Tropic.Pack.spot (Nat.pow 63 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 31))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 63 34)) (Tropic.Pack.spot (Nat.pow 63 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 35)) (Tropic.Pack.spot (Nat.pow 63 36)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.Pack.spot (Nat.pow 63 19))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 63 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 22)) (Tropic.Pack.spot (Nat.pow 63 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 21))))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.Pack.spot (Nat.pow 63 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 63 29)) (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot (Nat.pow 63 30)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 37)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 38)) (Tropic.Pack.spot (Nat.pow 63 39))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 63 37))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 36))))))))) (Tropic.Pack.spot
        (Nat.pow 63 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 35))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24))))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 38)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))))))) q212 0 (@Tropic.checked _ q53 _ 63 rfl rfl)
        (Mist.Rule.bridge_s q8 q43 false q217 q229) :)
   have q232 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q231)
   have q234 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q23 q37)) (Tropic.Op.leSub Mist.kit q23 q37) (@And.right _ _ (@delta_compare E w _))
   have q239 := fun (q124 : Tropic.Good Mist.kit false false q16) => have q233 := (Tropic.Step.prod_sign _ _ _ q37 rfl _ _ (Classical.byContradiction q152) (Tropic.Step.of_zero Mist.kit q16 true q124) :);
     have q235 := (Mist.Rule.bridge_nn q25 q23 true q232 (Mist.Rule.bridge_nn q23 q37 true q234 q233) :); have q236 := (Tropic.Step.prod_sign Mist.kit q30 q25 q33 (@Eq.refl ℝ q33) false true (Classical.byContradiction q129) q235 :);
     have q237 := (Tropic.Step.prod_sign Mist.kit q3 L q6 (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q3 q33 true q117 q236) (Classical.byContradiction q97) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q8 q6 true q99 q237) :)
   have q240 := Tropic.Step.prod_nz Mist.kit q16 q13 q19 rfl q239 q121
   have q241 := Tropic.Step.of_zero Mist.kit q21 true (Mist.Rule.log_mul _ _ _ rfl q240)
   have q242 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro Mist.kit q53 14 q21 63 rfl rfl) q241
   have q243 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))) q123 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14))) q242
   have q244 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))) (Tropic.Lin.ofGood _ _ true q22 true _ _ q61 q165) _ q243
   have q245 := Mist.Rule.bridge_eq _ _ (Classical.byContradiction q231)
   have q246 := Tropic.Lin.ofGood Mist.kit q53 true q22 true q28 (Tropic.Pack.spot (Nat.pow 63 17)) (Tropic.spot_intro Mist.kit q53 17 q28 63 rfl rfl) (Tropic.Step.of_zero Mist.kit q28 true q245)
   have q247 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro Mist.kit q53 22 q35 63 rfl rfl) q180
   have q248 := Tropic.Lin.ofGood _ _ true q22 true _ _ q83 (Mist.Rule.bridge_lr q3 q33 false q117 q185)
   have q249 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 22)) q247 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24))) q248
   have q250 := Tropic.Lin.plus Mist.kit q53 true q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17))) q246 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24)))) q249
   have q251 := Tropic.Step.prod_nz Mist.kit q9 q16 q37 rfl q200 q239
   have q252 := Tropic.Step.of_zero Mist.kit q39 false (Mist.Rule.log_mul _ _ _ rfl q251)
   have q253 := Tropic.Lin.ofGood Mist.kit q53 true q22 false q39 (Tropic.Pack.spot (Nat.pow 63 26)) (Tropic.spot_intro Mist.kit q53 26 q39 63 rfl rfl) q252
   have q258 := fun (q254 : Tropic.Good Mist.kit true true q23) => have q255 := (Tropic.Step.prod_sign Mist.kit q30 q25 q33 (@Eq.refl ℝ q33) false true (Classical.byContradiction q129) (Mist.Rule.bridge_nn q25 q23 true q232 q254) :);
     have q256 := (Tropic.Step.prod_sign Mist.kit q3 L q6 (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q3 q33 true q117 q255) (Classical.byContradiction q97) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q8 q6 true q99 q256) :)
   have q259 := Tropic.Lin.ofGood _ _ true q22 true _ _ q78 (Mist.Rule.bridge_lr q23 q37 false q234 q258)
   have q260 := Tropic.Lin.ofGood _ _ true q22 true _ _ (@Tropic.spot_intro _ q53 29 _ 63 rfl rfl) (Mist.Rule.bridge_lr q30 q9 false q113 q193)
   have q261 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 28))) q259 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29))) q260
   have q262 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 26)) q253 _ q261
   have q263 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q110 _ q244) _ (Tropic.Lin.plus _ _ _ _ _ q250 _ q262)
   let q265 : ℝ := Tropic.Op.sub Mist.kit q8 q19
   have q268 := fun (q264 : Tropic.Good Mist.kit true true q265) => have q266 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q265) (Tropic.Op.leSub Mist.kit q8 q19) q264 :);
     (@Iff.mp (q16 * (q9 ^ 2 * L) < 1 :) _ (Tropic.Op.ltNot Mist.kit q19 q8) hi q266 :)
   have q276 := fun (q270 : ¬Tropic.Good Mist.kit true false q16) => have q271 := (Tropic.Step.prod_sign _ _ q16 q37 rfl _ true (Classical.byContradiction q152) (Tropic.Step.sign_cover _ _ q270) :);
     have q272 := (Mist.Rule.bridge_nn q25 q23 true q232 (Mist.Rule.bridge_nn q23 q37 true q234 q271) :); have q273 := (Tropic.Step.prod_sign Mist.kit q30 q25 q33 (@Eq.refl ℝ q33) false true (Classical.byContradiction q129) q272 :);
     have q274 := (Tropic.Step.prod_sign Mist.kit q3 L q6 (@Eq.refl ℝ q6) true false (Mist.Rule.bridge_nn q3 q33 true q117 q273) (Classical.byContradiction q97) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q8 q6 true q99 q274) :)
   have q277 := Tropic.Step.prod_sign _ _ _ q19 rfl _ false (Classical.byContradiction q276) q226
   have q279 := fun (q269 : Tropic.Good Mist.kit true true q19) => Tropic.Step.prod_nz Mist.kit q16 q13 q19 rfl q239 q121 (Tropic.Step.sign_zero _ _ q277 q269)
   have q280 := Tropic.Lin.finish Mist.kit q53 true q22 true (Tropic.Pack.spot (Nat.pow 63 16)) (@Tropic.spot_intro _ _ 16 _ 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 5))
     (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 63 8)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 7)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 63 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 12)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.Pack.spot
     (Nat.pow 63 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 16))
     (Tropic.Pack.spot (Nat.pow 63 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 17)) (Tropic.Pack.spot (Nat.pow 63 18))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 63 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.Pack.spot (Nat.pow 63 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 21)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 22)) (Tropic.Pack.spot (Nat.pow 63 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 21))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.Pack.spot (Nat.pow 63 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot (Nat.pow 63 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 26)) (Tropic.Pack.spot (Nat.pow 63 27))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 63 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 28)) (Tropic.Pack.spot (Nat.pow 63 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 18)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 63 29)) (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 20))))))))) (Tropic.Pack.spot (Nat.pow 63 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 26)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 28)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29))))))) q263 0 (@Tropic.checked _ q53 _ 63 rfl rfl) (Mist.Rule.bridge_s q8 q19 false q268 q279)
   exact Classical.byContradiction (fun (q1 : ¬False) => q280))

variable {d : ℤ} {z : Z} {f : Z → ℂ}

lemma sample_bound (X : ι → Z) (hL : 1 ≤ L)
    (sep : ∀ i j, i ≠ j → 1 ≤ E.rho w (pr (X i) - pr (X j)) * L)

    (hf : E.T.Sec d z f) (hd : d.toNat < Fintype.card ι)
    {R} (h : ∀ i, w.v (f (X i)) / E.weight w d z (X i) ≤ R) (x) :
    let B := R * (E.slack w ^ 3 * L)^d.toNat
    w.v (f x) / E.weight w d z x ≤ B ∧
      ∀ y, f y = 0 → w.v (f x) / E.weight w d z x ≤ B * E.rho w (pr x - pr y) := by
  obtain ⟨P,c,hc,e⟩ := E.cost_bound_factor w hf
  obtain ⟨i,hi⟩ := E.avoidance w _ hL sep P (by simpa)
  let M := E.slack w ^ 3 * L
  let fct u k := E.delta w (pr u - P k)
  let H k := fct (X i) k * M
  have m : 0 ≤ M := by (set_option backward.isDefEq.respectTransparency false in
                        have q4 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) L
                        have q5 := @Iff.mp (1 ≤ L) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) L)) q4 hL
                        have q7 := fun (q3 : ¬Tropic.Good Mist.kit true false L) => have q6 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) L true q5 (Tropic.Step.sign_cover _ _ q3) :); (Tropic.Step.pos_one _ q6 :)
                        have q12 := fun (q1 : ¬0 ≤ M) => have q9 := (fun (q2 : Tropic.Good Mist.kit true false (slack E w)) => have q8 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (@Iff.mpr _ _ (@Tropic.Step.pow_odd _ _ _ 1 rfl _) q2)
                          (Classical.byContradiction q7) :); (q1 q8 :) :); have q10 := (Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) (slack E w) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) (@And.left _ _ (@slack_basic E w))) q9 :);
                          have q11 := (Tropic.Step.sign_cover Mist.kit (Tropic.Step.one Mist.kit) q10 :); (Tropic.Step.pos_one _ q11 :)
                        exact Classical.byContradiction q12)
  have upper : c * ∏ k, H k ≤ R * M^d.toNat := by
    have h' := h i; rw [e] at h'
    simpa [H,fct,Finset.prod_mul_distrib,←mul_assoc] using
      mul_le_mul_of_nonneg_right h' (pow_nonneg m d.toNat)
  have low (k) : E.slack w ≤ H k := by
    have a := hi k
    unfold H fct; (set_option backward.isDefEq.respectTransparency false in
                   let q2 := slack E w
                   let q3 := E.delta w (DFunLike.coe pr (X i) - P k)
                   let q4 := Tropic.Op.pow Mist.kit q2 3
                   let q5 := Tropic.Op.add Mist.kit (Real.log q4) (Real.log L)
                   let q6 := Tropic.Op.mul Mist.kit q4 L
                   let q7 := Tropic.Op.sub Mist.kit q5 (Real.log q6)
                   let q8 := Real.log q3
                   let q9 := Tropic.Op.add Mist.kit q8 (Real.log q6)
                   let q10 := Tropic.Op.mul Mist.kit q3 q6
                   let q11 := Real.log q10
                   let q12 := Tropic.Op.sub Mist.kit q9 q11
                   let q13 := Tropic.Op.sub Mist.kit (Real.log q2) q11
                   let q14 := Tropic.Op.pow Mist.kit q2 2
                   let q15 := Tropic.Op.mul Mist.kit q14 L
                   let q16 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q14) (Real.log L)) (Real.log q15)
                   let q17 := Tropic.Op.add Mist.kit q8 (Real.log q15)
                   let q18 := Tropic.Op.mul Mist.kit q3 q15
                   let q19 := Real.log q18
                   let q20 := Tropic.Op.sub Mist.kit q17 q19
                   let q21 := Tropic.Step.one Mist.kit
                   let q22 : (Tropic.Basis Mist.kit) := { base := 45, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q2) (Tropic.fork Mist.kit 2
                                                            (fun h => Real.log L) (Tropic.fork Mist.kit 3 (fun h => q5) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => q8)
                                                            (Tropic.fork Mist.kit 7 (fun h => q9) (Tropic.fork Mist.kit 8 (fun h => q12) fun h => q11)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                     q13) fun h => Real.log q14) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log q14) (Real.log L)) (Tropic.fork Mist.kit 13 (fun h => q16) fun h => Real.log q15))) (Tropic.fork Mist.kit 16
                     (Tropic.fork Mist.kit 15 (fun h => q17) fun h => q20) (Tropic.fork Mist.kit 17 (fun h => q19) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q21) q19) fun h => Real.log q21)))) }
                   have q23 := Tropic.spot_intro Mist.kit q22 0 (Real.log q4) 45 rfl rfl
                   have q24 := Tropic.spot_intro Mist.kit q22 2 (Real.log L) 45 rfl rfl
                   have q25 := Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ (Tropic.spot_intro Mist.kit q22 3 q5 45 rfl rfl) (@Eq.refl ℝ q5)
                   have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q22 4 q7 45 rfl rfl) _ _ (@Tropic.spot_intro _ q22 5 _ 45 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q22 3 q5 45 rfl rfl) (@Tropic.Op.subRow _ q5 _)
                   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
                   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 45 rfl rfl) 1 3 (@Mist.Rule.log_pow q2 3)) _ q27
                   have q29 := Tropic.Lin.radd Mist.kit q22 q12 (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.spot_intro Mist.kit q22 8 q12 45 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.spot_intro Mist.kit q22 9 q11 45 rfl rfl) q9
                     (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.spot_intro Mist.kit q22 7 q9 45 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q11)
                   have q30 := Tropic.spot_intro Mist.kit q22 1 (Real.log q2) 45 rfl rfl
                   have q31 := Tropic.Lin.radd Mist.kit q22 q13 (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.spot_intro Mist.kit q22 10 q13 45 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.spot_intro Mist.kit q22 9 q11 45 rfl rfl)
                     (Real.log q2) (Tropic.Pack.spot (Nat.pow 45 1)) q30 (Tropic.Op.subRow Mist.kit (Real.log q2) q11)
                   have q32 := Tropic.Lin.rzNeg Mist.kit q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) q31
                   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.radd _ q22 q8 _ (@Tropic.spot_intro _ q22 6 q8 45 rfl rfl) _ _ (@Tropic.spot_intro _ q22 5 _ 45 rfl rfl) q9 _
                     (@Tropic.spot_intro _ q22 7 q9 45 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q29 _ q32)
                   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q22 _ _ (@Tropic.spot_intro _ q22 11 _ 45 rfl rfl) _ _ q24 _ _ (@Tropic.spot_intro _ q22 12 _ 45 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q22 _
                     (@Tropic.Lin.radd _ q22 q16 _ (@Tropic.spot_intro _ q22 13 q16 45 rfl rfl) _ _ (@Tropic.spot_intro _ q22 14 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ q22 12 _ 45 rfl rfl) (@Tropic.Op.subRow _ _ _)))
                   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.rscale _ q22 _ _ (@Tropic.spot_intro _ q22 11 _ 45 rfl rfl) _ _ q30 1 2 (@Mist.Rule.log_pow q2 2))) _ q34
                   have q36 := Tropic.Lin.radd Mist.kit q22 q20 (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.spot_intro Mist.kit q22 16 q20 45 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 45 17))
                     (Tropic.spot_intro Mist.kit q22 17 q19 45 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 45 15)) (Tropic.spot_intro Mist.kit q22 15 q17 45 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q19)
                   have q37 := Tropic.Lin.rzNeg Mist.kit q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) q36
                   have q38 := Tropic.spot_intro Mist.kit q22 19 (Real.log q21) 45 rfl rfl
                   have q39 := Tropic.spot_intro Mist.kit q22 18 (Tropic.Op.sub Mist.kit (Real.log q21) q19) 45 rfl rfl
                   have q40 := Tropic.Lin.radd _ _ _ _ q39 _ _ (Tropic.spot_intro Mist.kit q22 17 q19 45 rfl rfl) _ _ q38 (Tropic.Op.subRow Mist.kit (Real.log q21) q19)
                   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q22 q8 _ (@Tropic.spot_intro _ q22 6 q8 45 rfl rfl) _ _ (@Tropic.spot_intro _ q22 14 _ 45 rfl rfl) q17 _ (@Tropic.spot_intro _ q22 15 q17 45 rfl rfl) rfl) _
                     (Tropic.Lin.rzPlus _ _ _ q37 _ q40)
                   have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q28 _ q33) _ (Tropic.Lin.rzPlus _ _ _ q35 _ q41)
                   have q48 := fun (q43 : Tropic.Good Mist.kit false false q4) => have q44 := (@Iff.mpr (Tropic.Good Mist.kit false false q14) (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q14 1 rfl)
                     (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ q2 q4 2 rfl) q43) :); have q45 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl ℝ q15) q44 :); have q46 := (Tropic.Step.of_zero _ _ true
                     (Tropic.Step.prod_right _ q3 _ q18 rfl q45) :); have q47 := (Mist.Rule.bridge_nn q21 q18 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q21 q18) a) q46 :); (Tropic.Step.pos_one _ q47 :)
                   have q56 := fun (q51 : Tropic.Good Mist.kit false false q2) => have q52 := (@Iff.mpr (Tropic.Good Mist.kit false false q14) (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q14 1 rfl) q51 :);
                     have q53 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl ℝ q15) q52 :); have q54 := (Tropic.Step.of_zero _ _ true (Tropic.Step.prod_right _ q3 _ q18 rfl q53) :); have q55 := (Mist.Rule.bridge_nn q21 q18 true (@Iff.mp _ _
                     (@Tropic.Op.leSub _ q21 q18) a) q54 :); (Tropic.Step.pos_one _ q55 :)
                   have q60 := fun (q57 : Tropic.Good Mist.kit false false q3) => have q58 := (Tropic.Step.prod_left Mist.kit q3 q15 q18 rfl q57 :); have q59 := (Mist.Rule.bridge_nn q21 q18 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q21 q18) a)
                     (Tropic.Step.of_zero _ _ true q58) :); (Tropic.Step.pos_one _ q59 :)
                   let q62 := Tropic.Op.mul Mist.kit q2 q3
                   have q64 := fun (q61 : ¬Tropic.Good Mist.kit true false q62) => Mist.Rule.bridge_np (Model.rho E.toModel w (DFunLike.coe pr (X i) - P k)) q62 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ q62) (@And.right _ _
                     (@delta_compare E w _))) q61 (@And.left _ _ (@Model.rho_basic _ w _))
                   let q67 := Model.rho E.toModel w (P k)
                   have q68 := @Iff.mp (q67 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q67 q21)) (Tropic.Op.leSub Mist.kit q67 q21) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                   have q70 := fun (q66 : ¬Tropic.Good Mist.kit true false q21) => Mist.Rule.bridge_np q67 q21 true q68 q66 (@And.left _ _ (@Model.rho_basic _ w _))
                   have q72 := fun (q65 : ¬Tropic.Good Mist.kit true false q2) => Mist.Rule.bridge_np q21 q2 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q21 q2) (@And.left _ _ (@slack_basic E w))) q65 (Classical.byContradiction q70)
                   have q76 := fun (q50 : ¬Tropic.Good Mist.kit true false q3) => have q73 := (Tropic.Step.prod_sign _ _ q3 q62 rfl _ true (Classical.byContradiction q72) (Tropic.Step.sign_cover _ _ q50) :);
                     have q74 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q64) q73 :); (Tropic.Step.prod_nz Mist.kit q2 q3 q62 (@Eq.refl ℝ q62) q56 q60 q74 :)
                   have q80 := fun (q49 : Tropic.Good Mist.kit false false L) => have q77 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q2 q14 1 rfl) (Tropic.Step.of_zero Mist.kit L true q49) :);
                     have q78 := (Tropic.Step.prod_sign _ _ _ q18 rfl _ true (Classical.byContradiction q76) q77 :); have q79 := (Mist.Rule.bridge_nn q21 q18 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q21 q18) a) q78 :);
                     (Tropic.Step.pos_one _ q79 :)
                   have q81 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q48 q80)
                   have q82 := Tropic.Lin.ofGood Mist.kit q22 true q13 true q7 (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.spot_intro Mist.kit q22 4 q7 45 rfl rfl) (Tropic.Step.of_zero Mist.kit q7 true q81)
                   have q83 := Tropic.Step.prod_nz Mist.kit q3 q6 q10 (@Eq.refl ℝ q10) q60 (Tropic.Step.prod_nz _ _ _ _ rfl q48 q80)
                   have q84 := Tropic.Step.of_zero Mist.kit q12 true (Mist.Rule.log_mul _ _ _ rfl q83)
                   have q85 := Tropic.Lin.ofGood Mist.kit q22 true q13 true q12 (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.spot_intro Mist.kit q22 8 q12 45 rfl rfl) q84
                   have q86 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))) q85
                   have q87 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q42) _ q86
                   have q91 := fun (q88 : Tropic.Good Mist.kit false false q15) => have q89 := (Tropic.Step.of_zero _ _ true (Tropic.Step.prod_right _ q3 _ q18 rfl q88) :); have q90 := (Mist.Rule.bridge_nn q21 q18 true (@Iff.mp _ _
                     (@Tropic.Op.leSub _ q21 q18) a) q89 :); (Tropic.Step.pos_one _ q90 :)
                   have q92 := Tropic.Step.of_zero Mist.kit q16 false (Mist.Rule.log_mul _ _ _ rfl q91)
                   have q93 := Tropic.Lin.ofGood Mist.kit q22 true q13 false q16 (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.spot_intro Mist.kit q22 13 q16 45 rfl rfl) q92
                   have q96 := fun (q94 : Tropic.Good Mist.kit false false q18) => have q95 := (Mist.Rule.bridge_nn q21 q18 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q21 q18) a) (Tropic.Step.of_zero _ _ true q94) :);
                     (Tropic.Step.pos_one _ q95 :)
                   have q97 := Tropic.Step.of_zero Mist.kit q20 false (Mist.Rule.log_mul _ _ _ rfl q96)
                   have q98 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro Mist.kit q22 16 q20 45 rfl rfl) q97
                   have q99 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 13)) q93 (Tropic.Pack.spot (Nat.pow 45 16)) q98
                   have q100 := Tropic.Step.of_zero Mist.kit (Real.log q21) false Real.log_one
                   have q101 := Mist.Rule.bridge_lr q21 q18 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q21 q18) a) (Tropic.Step.pos_one Mist.kit)
                   have q102 := Tropic.Lin.plus Mist.kit q22 true q13 (Tropic.Pack.spot (Nat.pow 45 19)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q38 q100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18)))
                     (Tropic.Lin.ofGood _ _ true q13 true _ _ q39 q101)
                   have q103 := Tropic.Lin.plus _ _ _ _ _ q87 _ (Tropic.Lin.plus _ _ _ _ _ q99 _ q102)
                   have q112 := fun (q108 : ¬Tropic.Good Mist.kit true false L) => have q109 := (Tropic.Step.prod_sign _ _ _ _ rfl false true (Tropic.Step.pow_even Mist.kit q2 q14 1 rfl) (Tropic.Step.sign_cover _ _ q108) :);
                     have q110 := (Tropic.Step.prod_sign _ _ _ q18 rfl _ true (Classical.byContradiction q76) q109 :); have q111 := (Mist.Rule.bridge_nn q21 q18 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q21 q18) a) q110 :);
                     (Tropic.Step.pos_one _ q111 :)
                   have q113 := Tropic.Step.prod_sign _ _ _ _ rfl _ _ (@Iff.mpr _ _ (@Tropic.Step.pow_odd _ q2 q4 1 rfl _) (Classical.byContradiction q72)) (Classical.byContradiction q112)
                   have q114 := Tropic.Step.prod_sign _ _ _ q10 rfl _ false (Classical.byContradiction q76) q113
                   have q116 := fun (q107 : Tropic.Good Mist.kit true true q10) => Tropic.Step.prod_nz Mist.kit q3 q6 q10 (@Eq.refl ℝ q10) q60 (Tropic.Step.prod_nz _ _ _ _ rfl q48 q80) (Tropic.Step.sign_zero _ _ q114 q107)
                   have q118 := fun (q1 : ¬q2 ≤ q3 * M) => have q106 := (fun (q104 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q10)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q10) q104) :);
                     (Tropic.Lin.finish Mist.kit q22 true q13 true (Tropic.Pack.spot (Nat.pow 45 10)) (@Tropic.spot_intro _ _ 10 _ 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 1)) 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 0)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4))
                        (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot
                        (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 8)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap
                        (Tropic.Pack.spot (Nat.pow 45 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 45 1)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                        (Nat.pow 45 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))
                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))))))) (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18))
                        (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 19)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 45 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 13)) (Tropic.Pack.spot (Nat.pow 45 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 19)) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 45 18)))))) q103 0 (@Tropic.checked _ q22 _ 45 rfl rfl) (Mist.Rule.bridge_s q2 q10 false q106 q116) :)
                   exact Classical.byContradiction q118)
  have prod (s : Finset (Fin d.toNat)) : (∏ k ∈ s, fct x k) ≤ ∏ k ∈ s, H k :=
    Finset.prod_le_prod (fun _ _ ↦ E.delta_nonneg ..) (fun k _ ↦ (E.delta_le ..).trans (low k))

  dsimp only
  rw [e]
  refine ⟨(mul_le_mul_of_nonneg_left (prod _) hc).trans upper,fun y hy ↦
    le_trans ?_ (mul_le_mul_of_nonneg_right upper (E.rho_nonneg ..))⟩
  rcases eq_or_ne c 0 with rfl|ne
  · simp
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  have y0 := e y
  rw [hy,map_zero,zero_div] at y0
  obtain ⟨k,mem,hk⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp y0.symm).resolve_left ne)
  have eq := sub_eq_zero.mp ((E.delta_eq_zero ..).mp hk)
  rw [eq, ← Finset.mul_prod_erase _ _ mem,← Finset.mul_prod_erase _ H mem,
    mul_right_comm (H k)]
  exact mul_le_mul ((E.delta_compare ..).1.trans
      (mul_le_mul_of_nonneg_right (low k) (E.rho_nonneg ..))) (prod _)
    (Finset.prod_nonneg fun _ _ ↦ E.delta_nonneg ..) (by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := Model.rho E.toModel w (DFunLike.coe pr x - P k)
                                                          have q4 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (slack E w) (H k))) (Tropic.Op.leSub Mist.kit (slack E w) (H k)) (low k)
                                                          let q7 := Model.rho E.toModel w (P k)
                                                          have q8 := Tropic.Op.leSub Mist.kit q7 (Tropic.Step.one Mist.kit)
                                                          have q9 := @Iff.mp (q7 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 (Tropic.Step.one Mist.kit))) q8 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                                                          have q11 := fun (q6 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Mist.Rule.bridge_np q7 (Tropic.Step.one Mist.kit) true q9 q6 (@And.left _ _
                                                            (@Model.rho_basic _ w _))
                                                          have q13 := fun (q5 : ¬Tropic.Good Mist.kit true false (slack E w)) => Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) (slack E w) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _)
                                                            (@And.left _ _ (@slack_basic E w))) q5 (Classical.byContradiction q11)
                                                          have q15 := fun (q3 : ¬Tropic.Good Mist.kit true false (H k)) => Mist.Rule.bridge_np (slack E w) (H k) true q4 q3 (Classical.byContradiction q13)
                                                          have q16 := Model.rho_basic E.toModel w (DFunLike.coe pr x - P k)
                                                          have q17 := Tropic.Step.prod_sign Mist.kit (H k) q2 (Tropic.Op.mul Mist.kit (H k) q2) (@Eq.refl ℝ (Tropic.Op.mul Mist.kit (H k) q2)) false false (Classical.byContradiction q15)
                                                            (And.left q16)
                                                          exact Classical.byContradiction (fun (q1 : ¬0 ≤ H k * q2) => q1 q17)))

end

variable {d : ℤ} {z : Z} {f : Z → ℂ}

lemma grid_sep [Mist.Ultra w.v] {n : ℕ} (hn : w.v (n:ℂ) = 1)
    (i j : Grid n) (ne : i ≠ j) :
    E.rho w ((i:Pt) - j) = 1 :=
  E.rho_grid_unit w hn ((grid n).sub_mem i.property j.property)
    (sub_ne_zero.mpr (mt Subtype.ext ne))

lemma grid_max [Mist.Ultra w.v] (good : E.slack w = 1)
    {n : ℕ} (hn : w.v (n:ℂ) = 1)
    (hf : E.T.Sec d z f) (hd : d < (n^2 : ℕ))
    {R} (h : ∀ i : Grid n, w.v (f i.up) ≤ R) (x) :
    w.v (f x) / E.weight w d z x ≤ R := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  have b := E.sample_bound w (fun i : Grid n ↦ i.up) le_rfl
    (fun i j ne ↦ by simp [E.grid_sep w hn i j ne])
    hf (by rw [Grid.card]; have : 0 < n^2 := pow_pos (NeZero.pos _) _; omega) (R := R)
    (fun i ↦ by
      rw [E.weight_tors,div_one]
      · exact h i
      · rw [Grid.pr_up]; exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨n,NeZero.pos _,i.property⟩)
    x
  simpa [good] using b.1

lemma packing (n : ℕ) :
    ∃ k : ℕ, n < k^2 ∧ ∀ i j : Grid k, i ≠ j →
      1 ≤ E.rho w ((i:Pt)-j) * w.loss (n+1) := by
  cases w with
  | inf g =>
    refine ⟨n+1, by nlinarith, fun i j ne ↦ ?_⟩
    rw [World.loss_inf,mul_comm,←Nat.cast_add_one]
    exact E.rho_grid _ (Nat.succ_pos _) ((grid _).sub_mem i.property j.property)
      (sub_ne_zero.mpr (mt Subtype.ext ne))
  | @fin p e =>
    obtain ⟨q,l,qpr⟩ := Nat.exists_infinite_primes (max (n+1) (p.val+1))
    have unit := (World.v_nat_unit e q).mpr
      (mt (Nat.prime_dvd_prime_iff_eq p.prop qpr).mp (by omega))
    refine ⟨q,lt_of_lt_of_le (show n < q by omega) (by nlinarith),fun i j ne ↦ ?_⟩
    rw [E.grid_sep _ unit i j ne]; simp

lemma avoid_points {ι : Type*} [Fintype ι] (P : ι → Pt) :
    ∃ Q, ∀ i, 1 ≤ E.delta w (Q-P i) * (E.slack w ^ 2 * w.loss (Fintype.card ι + 1)) := by
  obtain ⟨k,l,h⟩ := E.packing w (Fintype.card ι)
  have : NeZero k := ⟨by rintro rfl; simp at l⟩
  obtain ⟨i,b⟩ := E.avoidance w _ (by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1
                                       let q2 : ℝ := Nat.cast (Fintype.card ι) + 1
                                       let q3 := World.loss w q2
                                       have q4 := Tropic.Op.subRow Mist.kit (Tropic.Step.one Mist.kit) q3
                                       let q5 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q3
                                       let q6 := @Tropic.Basis.mk Mist.kit (nat_lit 13) (Tropic.fork Mist.kit (nat_lit 2) (Tropic.fork Mist.kit (nat_lit 0) (fun (h : Nat) => @Nat.cast Real Real.instNatCast (@Fintype.card ι qi1))
                                         (Tropic.fork Mist.kit (nat_lit 1) (fun (h : Nat) => Tropic.Step.one Mist.kit) fun (h : Nat) => Tropic.Op.add Mist.kit (@Nat.cast Real Real.instNatCast (@Fintype.card ι qi1))
                                         (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit (nat_lit 4) (Tropic.fork Mist.kit (nat_lit 3) (fun (h : Nat) => q5) fun (h : Nat) => q3) (Tropic.fork Mist.kit (nat_lit 5) (fun (h : Nat) =>
                                         Tropic.Op.sub Mist.kit q3 (Tropic.Op.add Mist.kit (@Nat.cast Real Real.instNatCast (@Fintype.card ι qi1)) (Tropic.Step.one Mist.kit))) fun (h : Nat) => Tropic.Op.sub Mist.kit q3
                                         (Tropic.Step.one Mist.kit))))
                                       have q7 := Tropic.spot_intro Mist.kit q6 1 (Tropic.Step.one Mist.kit) 13 rfl rfl
                                       have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q6 3 q5 13 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q6 4 q3 13 rfl rfl) _ _ q7 q4
                                       have q9 := Tropic.spot_intro Mist.kit q6 2 (Tropic.Op.add Mist.kit (@Nat.cast Real Real.instNatCast (@Fintype.card ι qi1)) (Tropic.Step.one Mist.kit)) 13 rfl rfl
                                       have q10 := Tropic.Op.subRow Mist.kit q3 (Tropic.Op.add Mist.kit (@Nat.cast Real Real.instNatCast (@Fintype.card ι qi1)) (Tropic.Step.one Mist.kit))
                                       have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q6 5 _ 13 rfl rfl) _ _ q9 _ _ (Tropic.spot_intro Mist.kit q6 4 q3 13 rfl rfl) q10
                                       have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ (Tropic.Lin.rzNeg _ _ _ q11)
                                       have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) _ _
                                         (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) rfl)) _ q12
                                       have q14 := @Eq.refl ℝ (Nat.cast (Fintype.card ι))
                                       have q15 := @Eq.refl ℕ 13
                                       have q16 := Tropic.spot_intro ((Mist.kit : Tropic.Kit) :) ((q6 : (Tropic.Basis Mist.kit)) :) ((0 : ℕ) :) (((Nat.cast (Fintype.card ι)) : ℝ) :) ((13 : ℕ) :) q14 q15
                                       have q17 := Tropic.Lin.ofGood _ _ true q5 false _ _ q16 (Mist.nnonneg (Fintype.card ι))
                                       have q18 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Op.add Mist.kit (@Nat.cast Real Real.instNatCast (@Fintype.card ι qi1)) (Tropic.Step.one Mist.kit))
                                       have q20 := Tropic.Op.subRow Mist.kit q3 (Tropic.Step.one Mist.kit)
                                       have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q6 6 _ 13 rfl q15) _ _ q7 _ _ (Tropic.spot_intro Mist.kit q6 4 q3 13 rfl rfl) q20
                                       have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ (Tropic.Lin.rzNeg _ _ _ q21)
                                       have q23 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
                                       have q28 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q3
                                       have q38 := fun (q1 : ¬1 ≤ q3) => have q30 := (fun (q27 : Tropic.Good Mist.kit true true q5) => have q29 := (@Iff.mpr (1 ≤ q3) (Tropic.Good Mist.kit true true q5) q28 q27 :); (q1 q29 :) :);
                                         have q32 := (fun (q19 : ¬(q3 = q2 ∧ ¬Mist.Ultra (World.v w))) => have q24 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q23
                                         (@And.left _ _ (@Tropic.Op.orElim _ _ (@World.loss_cases w q2) q19)) :); have q25 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro _ q6 6 _ 13 rfl q15) (Tropic.Step.of_zero _ _ false q24) :);
                                         have q26 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q22) (Tropic.Pack.spot (Nat.pow 13 6)) q25 :); (Tropic.Lin.finish Mist.kit q6 true q5 true (Tropic.Pack.spot (Nat.pow 13 3))
                                         (Tropic.spot_intro Mist.kit q6 3 q5 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot
                                         (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.spot (Nat.pow 13 6))) q26 0 (@Tropic.checked _ q6 _ 13 q15 rfl) q30 :) :); have q33 := (@Iff.mp (q3 = q2)
                                         (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Tropic.Op.add Mist.kit (@Nat.cast Real Real.instNatCast (@Fintype.card ι qi1)) (Tropic.Step.one Mist.kit)))) q18 (And.left
                                         (Classical.byContradiction q32)) :); have q34 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro _ q6 5 _ 13 rfl q15) (Tropic.Step.of_zero _ _ false q33) :);
                                         have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 0)) q17 (Tropic.Pack.spot (Nat.pow 13 5)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _
                                         (Tropic.Lin.ofZero _ _ true q5 _ q13) _ q35 :); (Tropic.Lin.finish Mist.kit q6 true q5 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                            (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))))
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 5)))) q36 0 (@Tropic.checked _ q6 _ 13 q15 rfl) q30 :)
                                       exact Classical.byContradiction q38)) h P (by rw [Grid.card]; exact l)
  exact ⟨_,b⟩

lemma vanish_bound (hf : E.T.Sec d z f) {R} (h : ∀ x, w.v (f x) / E.weight w d z x ≤ R)
    {y} (hy : f y = 0) (x) :
    w.v (f x) / E.weight w d z x ≤
      R * (E.slack w ^ 3 * w.loss (d.toNat + 1)) ^ d.toNat * E.rho w (pr x - pr y) := by
  obtain ⟨k,l,s⟩ := E.packing w d.toNat
  have : NeZero k := ⟨by rintro rfl; simp at l⟩
  simp_rw [← Grid.pr_up] at s
  exact (E.sample_bound w _ (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : ℝ := Nat.cast (Int.toNat d) + 1
                                 let q3 := World.loss w q2
                                 have q4 := Tropic.Op.subRow Mist.kit (Tropic.Step.one Mist.kit) q3
                                 let q5 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q3
                                 let q6 := @Tropic.Basis.mk Mist.kit (nat_lit 13) (Tropic.fork Mist.kit (nat_lit 2) (Tropic.fork Mist.kit (nat_lit 0) (fun (h : Nat) => @Nat.cast Real Real.instNatCast (Int.toNat d)) (Tropic.fork Mist.kit
                                   (nat_lit 1) (fun (h : Nat) => Tropic.Step.one Mist.kit) fun (h : Nat) => Tropic.Op.add Mist.kit (@Nat.cast Real Real.instNatCast (Int.toNat d)) (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit
                                   (nat_lit 4) (Tropic.fork Mist.kit (nat_lit 3) (fun (h : Nat) => q5) fun (h : Nat) => q3) (Tropic.fork Mist.kit (nat_lit 5) (fun (h : Nat) => Tropic.Op.sub Mist.kit q3 (Tropic.Op.add Mist.kit
                                   (@Nat.cast Real Real.instNatCast (Int.toNat d)) (Tropic.Step.one Mist.kit))) fun (h : Nat) => Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))))
                                 have q7 := Tropic.spot_intro Mist.kit q6 1 (Tropic.Step.one Mist.kit) 13 rfl rfl
                                 have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q6 3 q5 13 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q6 4 q3 13 rfl rfl) _ _ q7 q4
                                 have q9 := Tropic.spot_intro Mist.kit q6 2 (Tropic.Op.add Mist.kit (@Nat.cast Real Real.instNatCast (Int.toNat d)) (Tropic.Step.one Mist.kit)) 13 rfl rfl
                                 have q10 := Tropic.Op.subRow Mist.kit q3 (Tropic.Op.add Mist.kit (@Nat.cast Real Real.instNatCast (Int.toNat d)) (Tropic.Step.one Mist.kit))
                                 have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q6 5 _ 13 rfl rfl) _ _ q9 _ _ (Tropic.spot_intro Mist.kit q6 4 q3 13 rfl rfl) q10
                                 have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ (Tropic.Lin.rzNeg _ _ _ q11)
                                 have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) _ _
                                   (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) rfl)) _ q12
                                 have q14 := @Eq.refl ℝ (Nat.cast (Int.toNat d))
                                 have q15 := @Eq.refl ℕ 13
                                 have q16 := Tropic.spot_intro ((Mist.kit : Tropic.Kit) :) ((q6 : (Tropic.Basis Mist.kit)) :) ((0 : ℕ) :) (((Nat.cast (Int.toNat d)) : ℝ) :) ((13 : ℕ) :) q14 q15
                                 have q17 := Tropic.Lin.ofGood _ _ true q5 false _ _ q16 (Mist.nnonneg (Int.toNat d))
                                 have q18 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Op.add Mist.kit (@Nat.cast Real Real.instNatCast (Int.toNat d)) (Tropic.Step.one Mist.kit))
                                 have q20 := Tropic.Op.subRow Mist.kit q3 (Tropic.Step.one Mist.kit)
                                 have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q6 6 _ 13 rfl q15) _ _ q7 _ _ (Tropic.spot_intro Mist.kit q6 4 q3 13 rfl rfl) q20
                                 have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ (Tropic.Lin.rzNeg _ _ _ q21)
                                 have q23 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
                                 have q28 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q3
                                 have q38 := fun (q1 : ¬1 ≤ q3) => have q30 := (fun (q27 : Tropic.Good Mist.kit true true q5) => have q29 := (@Iff.mpr (1 ≤ q3) (Tropic.Good Mist.kit true true q5) q28 q27 :); (q1 q29 :) :); have q32 := (fun
                                   (q19 : ¬(q3 = q2 ∧ ¬Mist.Ultra (World.v w))) => have q24 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q23 (@And.left _ _
                                   (@Tropic.Op.orElim _ _ (@World.loss_cases w q2) q19)) :); have q25 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro _ q6 6 _ 13 rfl q15) (Tropic.Step.of_zero _ _ false q24) :);
                                   have q26 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q22) (Tropic.Pack.spot (Nat.pow 13 6)) q25 :); (Tropic.Lin.finish Mist.kit q6 true q5 true (Tropic.Pack.spot (Nat.pow 13 3))
                                   (Tropic.spot_intro Mist.kit q6 3 q5 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot
                                   (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.spot (Nat.pow 13 6))) q26 0 (@Tropic.checked _ q6 _ 13 q15 rfl) q30 :) :); have q33 := (@Iff.mp (q3 = q2)
                                   (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Tropic.Op.add Mist.kit (@Nat.cast Real Real.instNatCast (Int.toNat d)) (Tropic.Step.one Mist.kit)))) q18 (And.left
                                   (Classical.byContradiction q32)) :); have q34 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro _ q6 5 _ 13 rfl q15) (Tropic.Step.of_zero _ _ false q33) :); have q35 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.spot (Nat.pow 13 0)) q17 (Tropic.Pack.spot (Nat.pow 13 5)) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q13) _ q35 :);
                                   (Tropic.Lin.finish Mist.kit q6 true q5 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                      (Nat.pow 13 5)))) q36 0 (@Tropic.checked _ q6 _ 13 q15 rfl) q30 :)
                                 exact Classical.byContradiction q38)) s hf (by rw [Grid.card]; exact l)
    (fun _ ↦ h _) x).2 y hy

/-! ## Unit fill at standard places -/

section

variable [Mist.Ultra w.v] (good : E.slack w = 1)
include good

lemma pair_unit {ι : Type*} [Fintype ι] (P : ι → Pt) (z : Z) :
    ∃ a b, a+b=z ∧ E.delta w (pr a) = 1 ∧ E.delta w (pr b) = 1 ∧
      ∀ i, E.delta w (P i + pr a) = 1 ∧ E.delta w (P i + pr b) = 1 := by
  let P' : Option ι → Pt := (Option.elim · 0 P)
  let S : Option ι ⊕ Option ι → Pt := Sum.elim (fun i ↦ -P' i) (fun i ↦ P' i + pr z)
  obtain ⟨Q,h⟩ := E.avoid_points w S
  obtain ⟨a,rfl⟩ := pr_surjective Q

  have u i : E.delta w (pr a - S i) = 1 := by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 qi2
                                               let q2 := DFunLike.coe pr a - S i
                                               let q3 := E.delta w q2
                                               let q4 : ℝ := Tropic.Step.one Mist.kit
                                               let q5 := Real.log q3
                                               let q6 : ℝ := Tropic.Op.sub Mist.kit q5 (Real.log q4)
                                               let q7 := slack E w
                                               let q8 := Model.rho E.toModel w q2
                                               let q9 := Real.log q8
                                               let q10 : ℝ := Tropic.Op.add Mist.kit (Real.log q7) q9
                                               let q11 : ℝ := Tropic.Op.mul Mist.kit q7 q8
                                               let q12 := Real.log q11
                                               let q13 : ℝ := Tropic.Op.sub Mist.kit q10 q12
                                               let q14 : ℝ := Tropic.Op.pow Mist.kit q7 2
                                               let q15 : ℝ := Nat.cast (Fintype.card (Option ι ⊕ Option ι)) + 1
                                               let q16 := World.loss w q15
                                               let q17 : ℝ := Tropic.Op.add Mist.kit (Real.log q14) (Real.log q16)
                                               let q18 : ℝ := Tropic.Op.mul Mist.kit q14 q16
                                               let q19 := Real.log q18
                                               let q20 : ℝ := Tropic.Op.sub Mist.kit q17 q19
                                               let q21 : ℝ := Tropic.Op.add Mist.kit q5 q19
                                               let q22 : ℝ := Tropic.Op.mul Mist.kit q3 q18
                                               let q23 := Real.log q22
                                               let q24 : ℝ := Tropic.Op.sub Mist.kit q21 q23
                                               let q25 : (Tropic.Basis Mist.kit) := { base := 35, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q6) fun h => Real.log q4)
                                                                                        (Tropic.fork Mist.kit 2 (fun h => q5) fun h => Real.log q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q9) fun h => q10)
                                                                                        (Tropic.fork Mist.kit 6 (fun h => q13) (Tropic.fork Mist.kit 7 (fun h => q12) fun h => Tropic.Op.sub Mist.kit q5 q12)))) (Tropic.fork Mist.kit 13
                                                 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit q9 (Real.log q4)) fun h => Real.log q14) (Tropic.fork Mist.kit 11 (fun h => Real.log q16)
                                                 (Tropic.fork Mist.kit 12 (fun h => q17) fun h => q20))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => q19) fun h => q21) (Tropic.fork Mist.kit 16 (fun h => q24)
                                                 (Tropic.fork Mist.kit 17 (fun h => q23) fun h => Tropic.Op.sub Mist.kit (Real.log q4) q23)))) }
                                               have q26 := Tropic.spot_intro Mist.kit q25 3 (Real.log q7) 35 rfl rfl
                                               have q27 := Tropic.spot_intro Mist.kit q25 1 (Real.log q4) 35 rfl rfl
                                               have q28 := Tropic.Lin.req _ _ _ _ q26 _ _ q27 (Mist.Rule.eq_log _ q4 good)
                                               have q29 := Tropic.Lin.radd _ _ _ _ q26 _ _ (Tropic.spot_intro Mist.kit q25 4 q9 35 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 5 q10 35 rfl rfl) rfl
                                               have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ q29
                                               have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 0 q6 35 rfl rfl) _ _ q27 _ _ (Tropic.spot_intro Mist.kit q25 2 q5 35 rfl rfl) (Tropic.Op.subRow Mist.kit q5 (Real.log q4))
                                               have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) _ q30
                                               have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 6 q13 35 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 7 q12 35 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 5 q10 35 rfl rfl)
                                                 (Tropic.Op.subRow Mist.kit q10 q12)
                                               have q34 := Tropic.spot_intro Mist.kit q25 8 (Tropic.Op.sub Mist.kit q5 q12) 35 rfl rfl
                                               have q35 := Tropic.Lin.radd _ _ _ _ q34 _ _ (Tropic.spot_intro Mist.kit q25 7 q12 35 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 2 q5 35 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q12)
                                               have q36 := Tropic.spot_intro Mist.kit q25 9 (Tropic.Op.sub Mist.kit q9 (Real.log q4)) 35 rfl rfl
                                               have q37 := Tropic.Lin.radd _ _ _ _ q36 _ _ q27 _ _ (Tropic.spot_intro Mist.kit q25 4 q9 35 rfl rfl) (Tropic.Op.subRow Mist.kit q9 (Real.log q4))
                                               have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q33) _ (Tropic.Lin.rzPlus _ _ _ q35 _ q37)
                                               have q39 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q38)
                                               have q40 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
                                               have q41 := Tropic.Lin.plus _ _ _ _ _ q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q27 q40)
                                               have q44 := fun (q42 : Tropic.Good Mist.kit false false q7) => have q43 := (@Iff.mp (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true good)
                                                 (Tropic.Step.of_zero Mist.kit q7 true q42) :); (Tropic.Step.pos_one _ q43 :)
                                               have q46 := @Iff.mp (1 ≤ q3 * (q7 ^ 2 * q16) :) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q22)) (Tropic.Op.leSub Mist.kit q4 q22) (h i)
                                               let q48 := Model.rho E.toModel w (S i)
                                               have q49 := @Iff.mp (Model.rho E.toModel w (Sum.elim (fun i => -P' i) (fun i => P' i + DFunLike.coe pr z) i) ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q48 q4))
                                                 (Tropic.Op.leSub Mist.kit q48 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                                               have q51 := fun (q47 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q48 q4 true q49 q47 (@And.left _ _ (@Model.rho_basic _ w _))
                                               have q52 := @Iff.mpr (Tropic.Good Mist.kit true false q7) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ q4 false good) (Classical.byContradiction q51)
                                               have q54 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q11)) (Tropic.Op.leSub Mist.kit q3 q11) (@And.left _ _ (@delta_compare E w q2))
                                               have q55 := Mist.Rule.eq_sign q16 q4 false (@World.loss_ultra _ qi1 q15)
                                               have q56 := @Iff.mpr (Tropic.Good Mist.kit true false q16) (Tropic.Good Mist.kit true false q4) q55 (Classical.byContradiction q51)
                                               have q57 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q18) false _ (Tropic.Step.pow_even Mist.kit q7 q14 1 rfl) q56
                                               have q60 := fun (q45 : Tropic.Good Mist.kit false false q8) => have q53 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ q52 (Tropic.Step.of_zero Mist.kit q8 true q45) :);
                                                 have q58 := (Tropic.Step.prod_sign Mist.kit q3 q18 q22 (@Eq.refl ℝ q22) true false (Mist.Rule.bridge_nn q3 q11 true q54 q53) q57 :);
                                                 (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q4 q22 true q46 q58) :)
                                               have q61 := Tropic.Step.prod_nz Mist.kit q7 q8 q11 rfl q44 q60
                                               have q62 := Tropic.Step.of_zero Mist.kit q13 false (Mist.Rule.log_mul _ _ _ rfl q61)
                                               have q63 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro Mist.kit q25 6 q13 35 rfl rfl) q62
                                               have q67 := fun (q64 : Tropic.Good Mist.kit true true q3) => have q65 := (Tropic.Step.prod_sign _ _ _ q22 rfl _ false q64 q57 :);
                                                 (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q4 q22 true q46 q65) :)
                                               have q68 := Tropic.Lin.ofGood _ _ true q6 true _ _ q34 (Mist.Rule.bridge_lr q3 q11 false q54 q67)
                                               have q69 := @Iff.mp (q8 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q4)) (Tropic.Op.leSub Mist.kit q8 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w q2)))
                                               have q74 := fun (q70 : Tropic.Good Mist.kit true true q8) => have q71 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ q52 q70 :); have q72 := (Tropic.Step.prod_sign Mist.kit q3 q18 q22
                                                 (@Eq.refl ℝ q22) true false (Mist.Rule.bridge_nn q3 q11 true q54 q71) q57 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q4 q22 true q46 q72) :)
                                               have q75 := Tropic.Lin.ofGood _ _ true q6 true _ _ q36 (Mist.Rule.bridge_lr q8 q4 false q69 q74)
                                               have q76 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) q75
                                               have q77 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 6)) q63 _ q76
                                               let q79 : ℝ := Tropic.Op.sub Mist.kit q3 q4
                                               have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.rscale _ q25 _ _ (@Tropic.spot_intro _ q25 10 _ 35 rfl rfl) _ _ q26 1 2 (@Mist.Rule.log_pow q7 2))) _
                                                 (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 10 _ 35 rfl rfl) _ _ (@Tropic.spot_intro _ q25 11 _ 35 rfl rfl) q17 _ (@Tropic.spot_intro _ q25 12 q17 35 rfl rfl) rfl)
                                               have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q25 _ q31 _ (@Tropic.Lin.rzTimes _ q25 _ (Tropic.Lin.rzNeg _ _ _ q28) 2)) _ q82
                                               have q84 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 2 q5 35 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 14 q19 35 rfl rfl) _ _
                                                 (Tropic.spot_intro Mist.kit q25 15 q21 35 rfl rfl) rfl
                                               have q85 := Tropic.Lin.radd Mist.kit q25 q20 (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.spot_intro Mist.kit q25 13 q20 35 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 35 14))
                                                 (Tropic.spot_intro Mist.kit q25 14 q19 35 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.spot_intro Mist.kit q25 12 q17 35 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q19)
                                               have q86 := Tropic.Lin.rzNeg Mist.kit q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 35 12)))) q85
                                               have q87 := Tropic.spot_intro Mist.kit q25 18 (Tropic.Op.sub Mist.kit (Real.log q4) q23) 35 rfl rfl
                                               have q88 := Tropic.Lin.radd _ _ _ _ q87 _ _ (Tropic.spot_intro Mist.kit q25 17 q23 35 rfl rfl) _ _ q27 (Tropic.Op.subRow Mist.kit (Real.log q4) q23)
                                               have q89 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 11 _ 35 rfl rfl) _ _ q27 (@Mist.Rule.eq_log q16 q4 (@World.loss_ultra _ qi1 q15)))
                                               have q90 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 16 q24 35 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 17 q23 35 rfl rfl) _ _
                                                 (Tropic.spot_intro Mist.kit q25 15 q21 35 rfl rfl) (Tropic.Op.subRow Mist.kit q21 q23)
                                               have q91 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q90) _ (Tropic.Lin.rzPlus _ _ _ q88 _ q89)
                                               have q92 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q86 _ q84) _ q91
                                               have q93 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q83 _ q92)
                                               have q94 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q27 q40) 3
                                               have q98 := fun (q95 : Tropic.Good Mist.kit false false q14) => have q96 := (@Iff.mp (Tropic.Good Mist.kit false false q14) (Tropic.Good Mist.kit false false q7)
                                                 (Tropic.Step.pow_zero_link Mist.kit q7 q14 1 rfl) q95 :); have q97 := (@Iff.mp (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true good)
                                                 (Tropic.Step.of_zero Mist.kit q7 true q96) :); (Tropic.Step.pos_one _ q97 :)
                                               have q103 := fun (q100 : ¬Tropic.Good Mist.kit true false q3) => have q101 := (Tropic.Step.prod_sign _ q3 _ q22 rfl true false (Tropic.Step.sign_cover _ _ q100) q57 :);
                                                 (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q4 q22 true q46 q101) :)
                                               have q107 := fun (q99 : Tropic.Good Mist.kit false false q16) => have q104 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q7 q14 1 rfl)
                                                 (Tropic.Step.of_zero Mist.kit q16 true q99) :); have q105 := (Tropic.Step.prod_sign _ _ _ q22 rfl _ true (Classical.byContradiction q103) q104 :);
                                                 (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q4 q22 true q46 q105) :)
                                               have q108 := Tropic.Step.prod_nz Mist.kit q14 q16 q18 (@Eq.refl ℝ q18) q98 q107
                                               have q109 := Tropic.Step.of_zero Mist.kit q20 false (Mist.Rule.log_mul _ _ _ rfl q108)
                                               have q110 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro Mist.kit q25 13 q20 35 rfl rfl) q109
                                               let q112 : ℝ := Tropic.Op.mul Mist.kit q7 q3
                                               have q113 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q112)) (Tropic.Op.leSub Mist.kit q8 q112) (And.right (delta_compare E w q2))
                                               have q119 := fun (q111 : Tropic.Good Mist.kit false false q3) => have q114 := (Tropic.Step.prod_right Mist.kit q7 q3 q112 rfl q111 :); have q115 := (Mist.Rule.bridge_nn q8 q112 true q113
                                                 (Tropic.Step.of_zero Mist.kit q112 true q114) :); have q116 := (Tropic.Step.prod_sign Mist.kit q7 q8 q11 (@Eq.refl ℝ q11) false true q52 q115 :);
                                                 have q117 := (Tropic.Step.prod_sign Mist.kit q3 q18 q22 (@Eq.refl ℝ q22) true false (Mist.Rule.bridge_nn q3 q11 true q54 q116) q57 :);
                                                 (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q4 q22 true q46 q117) :)
                                               have q120 := Tropic.Step.prod_nz Mist.kit q3 q18 q22 rfl q119 q108
                                               have q121 := Tropic.Step.of_zero Mist.kit q24 false (Mist.Rule.log_mul _ _ _ rfl q120)
                                               have q122 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro Mist.kit q25 16 q24 35 rfl rfl) q121
                                               have q123 := Mist.Rule.bridge_lr q4 q22 false q46 (Tropic.Step.pos_one Mist.kit)
                                               have q124 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 16)) q122 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Lin.ofGood _ _ true q6 true _ _ q87 q123)
                                               have q125 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 13)) q110 _ q124
                                               have q126 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q93 _ q94) _ q125
                                               have q128 := fun (q81 : ¬Tropic.Good Mist.kit true false q6) => Tropic.Lin.finish Mist.kit q25 true q6 false (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.spot_intro Mist.kit q25 0 q6 35 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot
                                                 (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 35 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                 (Tropic.Pack.spot (Nat.pow 35 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 35 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 14)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 35 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 17)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 17)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))))))))
                                                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))) 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))))) q126 0 (@Tropic.checked _ q25 _ 35 rfl rfl) q81
                                               have q130 := fun (q80 : ¬Tropic.Good Mist.kit true false q79) => Mist.Rule.bridge_sr _ _ false q80 q67 (Classical.byContradiction q128)
                                               have q136 := fun (q1 : ¬q3 = 1) => have q133 := (fun (q78 : Tropic.Good Mist.kit true true q79) => have q131 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q130) q78 :);
                                                 have q132 := (@Iff.mpr (q3 = 1) (Tropic.Good Mist.kit false false q79) (Tropic.Op.eqSub Mist.kit q3 q4) q131 :); (q1 q132 :) :); have q134 := (Mist.Rule.bridge_s q3 q4 false q133
                                                 (Tropic.Step.pos_one Mist.kit) :); (Tropic.Lin.finish Mist.kit q25 true q6 true (Tropic.Pack.spot (Nat.pow 35 0)) (@Tropic.spot_intro _ _ 0 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot
                                                                                       (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
                                                                                       (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 1)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 35 6)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))))
                                                                                       (Tropic.Lin.plus _ _ _ _ _ q41 _ q77) 0 (@Tropic.checked _ q25 _ 35 rfl rfl) q134 :)
                                               exact Classical.byContradiction q136)
  have v (i : Option ι) :
      E.delta w (P' i + pr a) = 1 ∧ E.delta w (P' i + pr (z-a)) = 1 := by
    rw [add_comm,← sub_neg_eq_add,map_sub,←add_sub_assoc]
    exact ⟨u (.inl i),by rw [←delta_neg,neg_sub]; exact u (.inr i)⟩
  obtain ⟨da,db⟩ := v none
  exact ⟨a,z-a,by abel,by simpa [P'] using da,by simpa [P'] using db,fun i ↦ v (some i)⟩

end

structure Flat (d : ℤ) (z : Z) (f : Z → ℂ) : Prop where
  sec : E.T.Sec d z f
  bound : ∀ x, w.v (f x) / E.weight w d z x ≤ 1

def Fills {ι : Type*} (X : ι → Z) (d : ℤ) (z : Z) : Prop :=
  ∃ f, E.Flat w d z f ∧ ∀ i, w.v (f (X i)) / E.weight w d z (X i) = 1

lemma fills_add {ι : Type*} (X : ι → Z) {d' z'}
    (h : E.Fills w X d z) (h' : E.Fills w X d' z') : E.Fills w X (d+d') (z+z') := by
  obtain ⟨f,h,a⟩ := h
  obtain ⟨g,k,b⟩ := h'

  exact ⟨_,⟨h.sec.mul k.sec,fun x ↦ by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := DFunLike.coe (World.v w) (f x * g x)
                                        let q3 := weight E w (d + d') (z + z') x
                                        let q4 := Tropic.Op.inv Mist.kit q3
                                        let q5 := Real.log q4
                                        let q6 := Tropic.Op.add Mist.kit (Real.log q2) q5
                                        let q7 := Tropic.Op.div Mist.kit q2 q3
                                        let q8 := Real.log q7
                                        let q9 := Tropic.Op.sub Mist.kit q6 q8
                                        let q10 := Tropic.Step.one Mist.kit
                                        let q11 := Tropic.Op.sub Mist.kit q8 (Real.log q10)
                                        let q12 := weight E w d z x
                                        let q13 := Tropic.Op.inv Mist.kit q12
                                        let q14 := DFunLike.coe (World.v w) (f x)
                                        let q15 := Tropic.Op.add Mist.kit (Real.log q14) (Real.log q13)
                                        let q16 := Tropic.Op.div Mist.kit q14 q12
                                        let q17 := Real.log q16
                                        let q18 := Tropic.Op.sub Mist.kit q15 q17
                                        let q19 := weight E w d' z' x
                                        let q20 := Tropic.Op.inv Mist.kit q19
                                        let q21 := DFunLike.coe (World.v w) (g x)
                                        let q22 := Real.log q21
                                        let q23 := Tropic.Op.add Mist.kit q22 (Real.log q20)
                                        let q24 := Tropic.Op.div Mist.kit q21 q19
                                        let q25 := Real.log q24
                                        let q26 := Tropic.Op.sub Mist.kit q23 q25
                                        let q27 := Tropic.Op.add Mist.kit (Real.log q12) (Real.log q19)
                                        let q28 := Tropic.Op.mul Mist.kit q12 q19
                                        let q29 := Tropic.Op.sub Mist.kit q27 (Real.log q28)
                                        let q30 := Tropic.Op.mul Mist.kit q14 q21
                                        let q31 := Real.log q30
                                        let q32 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q14) q22) q31
                                        let q33 : (Tropic.Basis Mist.kit) := { base := 63, env := Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1
                                                                                 (fun h => Real.log q3) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => q6)
                                                                                 (Tropic.fork Mist.kit 5 (fun h => q9) fun h => q8))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => q11) (Tropic.fork Mist.kit 8 (fun h =>
                                                                                 Real.log q10) fun h => Real.log q13)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q12) fun h => Real.log q14) (Tropic.fork Mist.kit 12
                                                                                 (fun h => q15) fun h => q18)))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14 (fun h => q17) (Tropic.fork Mist.kit 15 (fun h =>
                                          Tropic.Op.sub Mist.kit q17 (Real.log q10)) fun h => Real.log q20)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => Real.log q19) fun h => q22) (Tropic.fork Mist.kit 19 (fun h => q23)
                                          fun h => q26))) (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => q25) fun h => Tropic.Op.sub Mist.kit q25 (Real.log q10)) (Tropic.fork Mist.kit 23 (fun h => q27)
                                          fun h => q29)) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q28) fun h => Tropic.Op.add Mist.kit (Real.log q14) q22) (Tropic.fork Mist.kit 27 (fun h => q32) fun h =>
                                          q31)))) }
                                        have q34 := Tropic.spot_intro Mist.kit q33 1 (Real.log q3) 63 rfl rfl
                                        have q35 := Tropic.spot_intro Mist.kit q33 2 (Tropic.Step.zero Mist.kit) 63 rfl rfl
                                        have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 0 q5 63 rfl rfl) _ _ q34 _ _ q35 (Mist.Rule.log_inv q3)
                                        have q37 := Tropic.spot_intro Mist.kit q33 3 (Real.log q2) 63 rfl rfl
                                        have q38 := Tropic.Lin.radd _ _ _ _ q37 _ _ (Tropic.spot_intro Mist.kit q33 0 q5 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 4 q6 63 rfl rfl) rfl
                                        have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q36) _ q38
                                        have q40 := Tropic.Lin.radd Mist.kit q33 q9 (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.spot_intro Mist.kit q33 5 q9 63 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 63 6))
                                          (Tropic.spot_intro Mist.kit q33 6 q8 63 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 63 4)) (Tropic.spot_intro Mist.kit q33 4 q6 63 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
                                        have q41 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 63 4)))) q40
                                        have q42 := Tropic.spot_intro Mist.kit q33 8 (Real.log q10) 63 rfl rfl
                                        have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 7 q11 63 rfl rfl) _ _ q42 _ _ (Tropic.spot_intro Mist.kit q33 6 q8 63 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q10))
                                        have q44 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 7)) (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 63 6)))) q43
                                        have q45 := Tropic.Lin.rzPlus _ _ _ q39 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q44)
                                        have q46 := Tropic.spot_intro Mist.kit q33 9 (Real.log q13) 63 rfl rfl
                                        have q47 := Tropic.spot_intro Mist.kit q33 10 (Real.log q12) 63 rfl rfl
                                        have q48 := Tropic.Lin.radd _ _ _ _ q46 _ _ q47 _ _ q35 (Mist.Rule.log_inv q12)
                                        have q49 := Tropic.Lin.rzPlus _ _ _ q48 _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 11 _ 63 rfl rfl) _ _ q46 q15 _
                                          (@Tropic.spot_intro _ q33 12 q15 63 rfl rfl) rfl))
                                        have q50 := Tropic.Lin.radd Mist.kit q33 q18 (Tropic.Pack.spot (Nat.pow 63 13)) (Tropic.spot_intro Mist.kit q33 13 q18 63 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 63 14))
                                          (Tropic.spot_intro Mist.kit q33 14 q17 63 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 63 12)) (Tropic.spot_intro Mist.kit q33 12 q15 63 rfl rfl) (Tropic.Op.subRow Mist.kit q15 q17)
                                        have q51 := Tropic.spot_intro Mist.kit q33 16 (Real.log q20) 63 rfl rfl
                                        have q52 := Tropic.spot_intro Mist.kit q33 17 (Real.log q19) 63 rfl rfl
                                        have q53 := Tropic.Lin.radd _ _ _ _ q51 _ _ q52 _ _ q35 (Mist.Rule.log_inv q19)
                                        have q54 := Tropic.spot_intro Mist.kit q33 15 (Tropic.Op.sub Mist.kit q17 (Real.log q10)) 63 rfl rfl
                                        have q55 := Tropic.Lin.radd _ _ _ _ q54 _ _ q42 _ _ (Tropic.spot_intro Mist.kit q33 14 q17 63 rfl rfl) (Tropic.Op.subRow Mist.kit q17 (Real.log q10))
                                        have q56 := Tropic.Lin.rzPlus _ _ _ q50 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q53)
                                        have q57 := Tropic.Lin.rzPlus _ _ _ q45 _ (Tropic.Lin.rzPlus _ _ _ q49 _ q56)
                                        have q58 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 20 q26 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 21 q25 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 19 q23 63 rfl rfl)
                                          (Tropic.Op.subRow Mist.kit q23 q25)
                                        have q59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 18 q22 63 rfl rfl) _ _ q51 _ _ (Tropic.spot_intro Mist.kit q33 19 q23 63 rfl rfl) (@Eq.refl ℝ q23)
                                        have q60 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 18)) (Tropic.Pack.spot (Nat.pow 63 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 63 19)))) q59
                                        have q61 := Tropic.spot_intro Mist.kit q33 22 (Tropic.Op.sub Mist.kit q25 (Real.log q10)) 63 rfl rfl
                                        have q62 := Tropic.Lin.radd _ _ _ _ q61 _ _ q42 _ _ (Tropic.spot_intro Mist.kit q33 21 q25 63 rfl rfl) (Tropic.Op.subRow Mist.kit q25 (Real.log q10))
                                        have q63 := Tropic.Lin.radd _ _ _ _ q47 _ _ q52 _ _ (Tropic.spot_intro Mist.kit q33 23 q27 63 rfl rfl) (@Eq.refl ℝ q27)
                                        have q64 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot (Nat.pow 63 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 63 23)))) q63
                                        have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q60 _ q58) _ (Tropic.Lin.rzPlus _ _ _ q62 _ q64)
                                        have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q33 q29 _ (@Tropic.spot_intro _ q33 24 q29 63 rfl rfl) _ _ (@Tropic.spot_intro _ q33 25 _ 63 rfl rfl) q27 _
                                          (Tropic.spot_intro Mist.kit q33 23 q27 63 rfl rfl) (@Tropic.Op.subRow _ q27 _)) _ (@Tropic.Lin.req _ q33 _ _ q34 _ _ (@Tropic.spot_intro _ q33 25 _ 63 rfl rfl) (@Mist.Rule.eq_log q3 q28
                                          (@weight_add E w d d' z z' x)))
                                        have q67 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (f x) (g x)
                                        have q68 := Tropic.Lin.req Mist.kit q33 (Real.log q2) (Tropic.Pack.spot (Nat.pow 63 3)) q37 q31 (Tropic.Pack.spot (Nat.pow 63 28)) (Tropic.spot_intro Mist.kit q33 28 q31 63 rfl rfl)
                                          (Mist.Rule.eq_log _ _ q67)
                                        have q69 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 28)))) q68
                                        have q70 := Tropic.spot_intro Mist.kit q33 26 (Tropic.Op.add Mist.kit (Real.log q14) q22) 63 rfl rfl
                                        have q71 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q14) q22) q31
                                        have q72 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 27 q32 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 28 q31 63 rfl rfl) _ _ q70 q71
                                        have q73 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q72) _ q69
                                        have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 11 _ 63 rfl rfl) q22 _ (Tropic.spot_intro Mist.kit q33 18 q22 63 rfl rfl) _ _
                                          (@Tropic.spot_intro _ q33 26 _ 63 rfl rfl) rfl) _ q73
                                        have q75 := Tropic.Lin.rzPlus _ _ _ q65 _ (Tropic.Lin.rzPlus _ _ _ q66 _ q74)
                                        have q76 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q57 _ q75)
                                        have q77 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                        have q78 := Tropic.Lin.plus Mist.kit q33 true q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 63 0)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot
                                          (Nat.pow 63 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.Pack.spot
                                          (Nat.pow 63 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 7)) (Tropic.Pack.spot (Nat.pow 63 8)))
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 9)) (Tropic.Pack.spot (Nat.pow 63 10)))
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 11)) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 63 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 13)) (Tropic.Pack.spot (Nat.pow 63 14))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 63 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 63 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 16)) (Tropic.Pack.spot (Nat.pow 63 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2))))))))
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 18)) (Tropic.Pack.spot (Nat.pow 63 16))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 63 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.Pack.spot (Nat.pow 63 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 63 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 22)) (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 21))))
                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot (Nat.pow 63 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 23)))))))
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.Pack.spot (Nat.pow 63 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 23))))
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 11))
                                          (Tropic.Pack.spot (Nat.pow 63 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 27))
                                          (Tropic.Pack.spot (Nat.pow 63 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 26))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 63 28)))))))))) q76 (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q35 q77)
                                        have q85 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q19
                                        have q86 := Tropic.Step.inv_good Mist.kit q19 q20 rfl true true
                                        have q88 := fun (q84 : ¬Tropic.Good Mist.kit true false q20) => @Iff.mp (0 < q19) (¬Tropic.Good Mist.kit true true q19) q85 (weight_pos E w d' z' x) (Iff.mp q86 (Tropic.Step.sign_cover _ _ q84))
                                        have q89 := Tropic.Step.prod_sign _ q21 _ q24 (Tropic.Op.divRow Mist.kit q21 q19) false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q88)
                                        have q91 := fun (q83 : ¬Tropic.Good Mist.kit true false q10) => Mist.Rule.bridge_np q24 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q24 q10) (@Flat.bound E w d' z' g k x)) q83 q89
                                        have q92 := Tropic.Step.inv_good Mist.kit q3 q4 rfl true false
                                        have q93 := Mist.Rule.eq_sign _ _ false (weight_add E w d d' z z' x)
                                        have q94 := Tropic.Step.inv_good Mist.kit q12 q13 rfl true false
                                        have q96 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q12
                                        have q97 := Tropic.Step.inv_good Mist.kit q12 q13 rfl true true
                                        have q99 := fun (q95 : ¬Tropic.Good Mist.kit true false q13) => @Iff.mp (0 < q12) (¬Tropic.Good Mist.kit true true q12) q96 (weight_pos E w d z x) (Iff.mp q97 (Tropic.Step.sign_cover _ _ q95))
                                        have q100 := Tropic.Step.prod_sign _ _ _ q28 rfl _ _ (Iff.mp q94 (Classical.byContradiction q99)) (@Iff.mp _ _ (@Tropic.Step.inv_good _ q19 q20 rfl _ _) (Classical.byContradiction q88))
                                        have q101 := @Iff.mpr (Tropic.Good Mist.kit true false q3) (Tropic.Good Mist.kit true false q28) q93 q100
                                        have q107 := Tropic.Step.inv_good Mist.kit q12 q13 rfl false false
                                        have q110 := fun (q106 : Tropic.Good Mist.kit false false q12) => have q108 := (Iff.mp q97 (Tropic.Step.of_zero _ _ true (Iff.mpr q107 q106)) :);
                                          (@Iff.mp (0 < q12) (¬Tropic.Good Mist.kit true true q12) q96 (weight_pos E w d z x) q108 :)
                                        have q112 := Tropic.Step.inv_good Mist.kit q19 q20 rfl false false
                                        have q115 := fun (q111 : Tropic.Good Mist.kit false false q19) => have q113 := (Iff.mp q86 (Tropic.Step.of_zero _ _ true (Iff.mpr q112 q111)) :);
                                          (@Iff.mp (0 < q19) (¬Tropic.Good Mist.kit true true q19) q85 (weight_pos E w d' z' x) q113 :)
                                        have q116 := Mist.Rule.eq_sign _ _ true (weight_add E w d d' z z' x)
                                        have q119 := fun (q105 : Tropic.Good Mist.kit false false q4) => have q117 := (@Iff.mp (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q28) q116 (@Iff.mp _ _
                                          (@Tropic.Step.inv_good _ q3 q4 rfl _ _) (@Tropic.Step.of_zero _ q4 _ q105)) :); (Tropic.Step.prod_nz Mist.kit q12 q19 q28 (@Eq.refl ℝ q28) q110 q115 (Tropic.Step.sign_zero _ _ q100 q117) :)
                                        have q123 := Tropic.Step.of_zero Mist.kit (Real.log q10) true Real.log_one
                                        have q132 := fun (q130 : Tropic.Good Mist.kit false false q13) => @Iff.mp (0 < q12) (¬Tropic.Good Mist.kit true true q12) q96 (weight_pos E w d z x) (@Iff.mp _ _ q97
                                          (@Tropic.Step.of_zero _ q13 _ q130))
                                        have q139 := Tropic.Step.prod_sign _ q14 _ q16 (Tropic.Op.divRow Mist.kit q14 q12) false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q99)
                                        have q151 := fun (q149 : Tropic.Good Mist.kit false false q20) => @Iff.mp (0 < q19) (¬Tropic.Good Mist.kit true true q19) q85 (weight_pos E w d' z' x) (@Iff.mp _ _ q86
                                          (@Tropic.Step.of_zero _ q20 _ q149))
                                        have q160 := Tropic.Step.prod_nz Mist.kit q12 q19 q28 rfl q110 q115
                                        have q161 := Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q160)
                                        have q162 := Tropic.Lin.ofGood Mist.kit q33 true q11 true q29 (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.spot_intro Mist.kit q33 24 q29 63 rfl rfl) q161
                                        have q174 := fun (q1 : ¬q2 / q3 ≤ 1) => have q82 := (fun (q80 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q10)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q7 q10) q80) :);
                                          have q104 := (fun (q79 : Tropic.Good Mist.kit false false q2) => have q102 := (Tropic.Step.prod_sign _ _ _ q7 (Tropic.Op.divRow Mist.kit q2 q3) _ _ (Tropic.Step.of_zero Mist.kit q2 true q79)
                                          (Iff.mpr q92 q101) :); (Mist.Rule.bridge_pn q7 q10 false q82 (Classical.byContradiction q91) q102 :) :); have q120 := (Tropic.Step.prod_nz Mist.kit q2 q4 q7
                                          (Tropic.Op.divRow Mist.kit q2 q3) q104 q119 :); have q121 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q2 q3) q120 :); have q122 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
                                          (Tropic.spot_intro Mist.kit q33 5 q9 63 rfl rfl) (Tropic.Step.of_zero Mist.kit q9 false q121) :); have q129 := (fun (q124 : Tropic.Good Mist.kit false false q14) =>
                                          have q125 := (Tropic.Step.prod_sign _ _ q21 q30 rfl _ false (Tropic.Step.of_zero Mist.kit q14 true q124) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q126 := (@Iff.mpr
                                          (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q30) (Mist.Rule.eq_sign _ _ true q67) q125 :); have q127 := (Tropic.Step.prod_sign _ _ _ q7
                                          (Tropic.Op.divRow Mist.kit q2 q3) _ _ q126 (Iff.mpr q92 q101) :); (Mist.Rule.bridge_pn q7 q10 false q82 (Classical.byContradiction q91) q127 :) :);
                                          have q133 := (Tropic.Step.prod_nz Mist.kit q14 q13 q16 (Tropic.Op.divRow Mist.kit q14 q12) q129 q132 :); have q134 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q14 q12) q133 :);
                                          have q135 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro Mist.kit q33 13 q18 63 rfl rfl) (Tropic.Step.of_zero Mist.kit q18 true q134) :);
                                          have q136 := (Tropic.Lin.plus Mist.kit q33 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q42 q123) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 63 13))) q135 :); have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 5)) q122 _ q136 :); have q141 := (fun (q138 : Tropic.Good Mist.kit true true q16) =>
                                          Tropic.Step.prod_nz Mist.kit q14 q13 q16 (Tropic.Op.divRow Mist.kit q14 q12) q129 q132 (Tropic.Step.sign_zero _ _ q139 q138) :); have q142 := (Mist.Rule.bridge_lr q16 q10 false (@Iff.mp _ _
                                          (@Tropic.Op.leSub _ q16 q10) (@Flat.bound E w d z f h x)) q141 :); have q148 := (fun (q143 : Tropic.Good Mist.kit false false q21) => have q144 := (Tropic.Step.prod_sign _ q14 _ q30 rfl false _
                                          (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q21 true q143) :); have q145 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q30)
                                          (Mist.Rule.eq_sign _ _ true q67) q144 :); have q146 := (Tropic.Step.prod_sign _ _ _ q7 (Tropic.Op.divRow Mist.kit q2 q3) _ _ q145 (Iff.mpr q92 q101) :); (Mist.Rule.bridge_pn q7 q10 false q82
                                          (Classical.byContradiction q91) q146 :) :); have q152 := (Tropic.Step.prod_nz Mist.kit q21 q20 q24 (Tropic.Op.divRow Mist.kit q21 q19) q148 q151 :); have q153 := (Mist.Rule.log_mul _ _ _
                                          (Tropic.Op.divRow Mist.kit q21 q19) q152 :); have q154 := (Tropic.Lin.ofGood Mist.kit q33 true q11 true q26 (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.spot_intro Mist.kit q33 20 q26 63 rfl rfl)
                                          (Tropic.Step.of_zero Mist.kit q26 true q153) :); have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15))) (Tropic.Lin.ofGood _ _ true q11 true _ _ q54 q142)
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 20))) q154 :); have q158 := (fun (q156 : Tropic.Good Mist.kit true true q24) => Tropic.Step.prod_nz Mist.kit q21 q20 q24
                                          (Tropic.Op.divRow Mist.kit q21 q19) q148 q151 (Tropic.Step.sign_zero _ _ q89 q156) :); have q159 := (Mist.Rule.bridge_lr q24 q10 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q24 q10)
                                          (@Flat.bound E w d' z' g k x)) q158 :); have q163 := (Tropic.Step.prod_nz Mist.kit q14 q21 q30 rfl q129 q148 :); have q164 := (Tropic.Step.of_zero Mist.kit q32 false
                                          (Mist.Rule.log_mul _ _ _ rfl q163) :); have q165 := (Tropic.Lin.ofGood Mist.kit q33 true q11 false q32 (Tropic.Pack.spot (Nat.pow 63 27)) (Tropic.spot_intro Mist.kit q33 27 q32 63 rfl rfl) q164 :);
                                          have q166 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24))) q162 (Tropic.Pack.spot (Nat.pow 63 27)) q165 :); have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 63 22))) (Tropic.Lin.ofGood _ _ true q11 true _ _ q61 q159) _ q166 :); have q168 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q78 _ q137) _
                                          (Tropic.Lin.plus _ _ _ _ _ q155 _ q167) :); have q172 := (fun (q169 : Tropic.Good Mist.kit true true q10) => have q170 := (Mist.Rule.bridge_nn q24 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q24 q10)
                                          (@Flat.bound E w d' z' g k x)) q169 :); (Tropic.Step.prod_nz Mist.kit q21 q20 q24 (Tropic.Op.divRow Mist.kit q21 q19) q148 q151 (Tropic.Step.sign_zero _ _ q89 q170) :) :);
                                          (Tropic.Lin.finish Mist.kit q33 true q11 true (Tropic.Pack.spot (Nat.pow 63 7)) (@Tropic.spot_intro _ _ 7 _ 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 63 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 63 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 63 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 7)) (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 63 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 9)) (Tropic.Pack.spot (Nat.pow 63 10))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 63 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 11)) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 63 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 13)) (Tropic.Pack.spot (Nat.pow 63 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 63 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 63 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 16)) (Tropic.Pack.spot (Nat.pow 63 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2))))))))
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 18)) (Tropic.Pack.spot (Nat.pow 63 16)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.Pack.spot (Nat.pow 63 21))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 63 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 22)) (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 63 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot (Nat.pow 63 17))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 63 23))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 24)) (Tropic.Pack.spot (Nat.pow 63 25)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 23)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 25))))) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 11)) (Tropic.Pack.spot (Nat.pow 63 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 26)))) (Tropic.Pack.plus
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 27)) (Tropic.Pack.spot (Nat.pow 63 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 26)))))
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 28)))))))))) (Tropic.Pack.spot (Nat.pow 63 2))) (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13)))))) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 63 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24))) (Tropic.Pack.spot (Nat.pow 63 27)))))) q168 0 (@Tropic.checked _ q33 _ 63 rfl rfl)
                                             (Mist.Rule.bridge_s q7 q10 false q82 q172) :)
                                        exact Classical.byContradiction q174)⟩,
    fun i ↦ by (set_option backward.isDefEq.respectTransparency false in
                let q2 := DFunLike.coe (World.v w) (f (X i) * g (X i))
                let q3 := weight E w (d + d') (z + z') (X i)
                let q4 := q2 / q3
                let q5 := Tropic.Op.inv Mist.kit q3
                let q6 := Real.log q5
                let q7 := Tropic.Op.add Mist.kit (Real.log q2) q6
                let q8 := Tropic.Op.div Mist.kit q2 q3
                let q9 := Real.log q8
                let q10 := Tropic.Op.sub Mist.kit q7 q9
                let q11 := Tropic.Step.one Mist.kit
                let q12 := Tropic.Op.sub Mist.kit q9 (Real.log q11)
                let q13 := weight E w d z (X i)
                let q14 := Tropic.Op.inv Mist.kit q13
                let q15 := DFunLike.coe (World.v w) (f (X i))
                let q16 := Tropic.Op.div Mist.kit q15 q13
                let q17 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q14)) (Real.log q16)
                let q18 := weight E w d' z' (X i)
                let q19 := Tropic.Op.inv Mist.kit q18
                let q20 := DFunLike.coe (World.v w) (g (X i))
                let q21 := Tropic.Op.div Mist.kit q20 q18
                let q22 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q19)) (Real.log q21)
                let q23 := Tropic.Op.mul Mist.kit q13 q18
                let q24 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) (Real.log q18)) (Real.log q23)
                let q25 := Tropic.Op.mul Mist.kit q15 q20
                let q26 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q20)) (Real.log q25)
                let q27 : (Tropic.Basis Mist.kit) := { base := 59, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                         Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) (Tropic.fork Mist.kit 4 (fun h => q7) fun h => q10))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6
                                                         (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => q12) fun h => Real.log q11)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log q14) fun h => Real.log q13)
                                                         (Tropic.fork Mist.kit 11 (fun h => Real.log q15) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q14))))) (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 15
                  (Tropic.fork Mist.kit 13 (fun h => q17) (Tropic.fork Mist.kit 14 (fun h => Real.log q16) fun h => Real.log q19)) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => Real.log q18) fun h => Real.log q20)
                  (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q19)) fun h => q22))) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 20 (fun h => Real.log q21) (Tropic.fork Mist.kit 21 (fun h =>
                  Tropic.Op.add Mist.kit (Real.log q13) (Real.log q18)) fun h => q24)) (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 23 (fun h => Real.log q23) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q20))
                  (Tropic.fork Mist.kit 25 (fun h => q26) fun h => Real.log q25)))) }
                have q28 := Tropic.spot_intro Mist.kit q27 1 (Real.log q3) 59 rfl rfl
                have q29 := Tropic.spot_intro Mist.kit q27 2 (Tropic.Step.zero Mist.kit) 59 rfl rfl
                have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q27 0 q6 59 rfl rfl) _ _ q28 _ _ q29 (Mist.Rule.log_inv q3)
                have q31 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 3 _ 59 rfl rfl) q6 _ (Tropic.spot_intro Mist.kit q27 0 q6 59 rfl rfl) q7 _ (@Tropic.spot_intro _ q27 4 q7 59 rfl rfl) rfl)
                have q32 := Tropic.Lin.radd Mist.kit q27 q10 (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.spot_intro Mist.kit q27 5 q10 59 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 59 6)) (Tropic.spot_intro Mist.kit q27 6 q9 59 rfl rfl) q7
                  (Tropic.Pack.spot (Nat.pow 59 4)) (Tropic.spot_intro Mist.kit q27 4 q7 59 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q9)
                have q33 := Tropic.spot_intro Mist.kit q27 8 (Real.log q11) 59 rfl rfl
                have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q27 7 q12 59 rfl rfl) _ _ q33 _ _ (Tropic.spot_intro Mist.kit q27 6 q9 59 rfl rfl) (Tropic.Op.subRow Mist.kit q9 (Real.log q11))
                have q35 := Tropic.Lin.rzPlus Mist.kit q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.Pack.spot (Nat.pow 59 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 4)))) q32 (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 7)) (Tropic.Pack.spot (Nat.pow 59 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6)))) q34
                have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q31) _ q35
                have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 9 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 10 _ 59 rfl rfl) _ _ q29 (@Mist.Rule.log_inv q13))) _
                  (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 11 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 9 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 12 _ 59 rfl rfl) rfl)
                have q38 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q27 14 _ 59 rfl rfl) _ _ q33 (Mist.Rule.eq_log _ q11 (a i))
                have q39 := Tropic.Lin.rzPlus _ _ _ q38 _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 15 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 16 _ 59 rfl rfl) _ _ q29 (@Mist.Rule.log_inv q18)))
                have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 q17 _ (@Tropic.spot_intro _ q27 13 q17 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 14 _ 59 rfl rfl) _ _
                  (@Tropic.spot_intro _ q27 12 _ 59 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q39
                have q41 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q40)
                have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 17 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 15 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 18 _ 59 rfl rfl) rfl) _
                  (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 q22 _ (@Tropic.spot_intro _ q27 19 q22 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 20 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 18 _ 59 rfl rfl)
                  (@Tropic.Op.subRow _ _ _)))
                have q43 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q27 20 _ 59 rfl rfl) _ _ q33 (Mist.Rule.eq_log _ q11 (b i))
                have q44 := Tropic.Lin.rzPlus _ _ _ q43 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 10 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 16 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 21 _ 59 rfl rfl) rfl)
                have q45 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q27 _ _ q28 _ _ (@Tropic.spot_intro _ q27 23 _ 59 rfl rfl) (@Mist.Rule.eq_log q3 q23 (@weight_add E w d d' z z' _)))
                have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 q24 _ (@Tropic.spot_intro _ q27 22 q24 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 23 _ 59 rfl rfl) _ _
                  (@Tropic.spot_intro _ q27 21 _ 59 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q45
                have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q27 q26 _ (@Tropic.spot_intro _ q27 25 q26 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 26 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 24 _ 59 rfl rfl)
                  (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.req _ q27 _ _ (@Tropic.spot_intro _ q27 3 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 26 _ 59 rfl rfl) (@Mist.Rule.eq_log q2 q25 (@Mist.Abs.mul _ _ _ _ _)))
                have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 11 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 17 _ 59 rfl rfl) _ _
                  (@Tropic.spot_intro _ q27 24 _ 59 rfl rfl) rfl)) _ q47
                have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q42 _ q44) _ (Tropic.Lin.rzPlus _ _ _ q46 _ q48)
                have q50 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q49)
                have q51 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                have q52 := Tropic.Lin.plus _ _ _ _ _ q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q29 q51)
                have q56 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q13
                have q57 := Tropic.Step.inv_good Mist.kit q13 q14 rfl true true
                have q59 := fun (q55 : ¬Tropic.Good Mist.kit true false q14) => @Iff.mp (0 < q13) (¬Tropic.Good Mist.kit true true q13) q56 (weight_pos E w d z (X i)) (Iff.mp q57 (Tropic.Step.sign_cover _ _ q55))
                have q62 := fun (q54 : Tropic.Good Mist.kit false false q15) => have q60 := (Tropic.Step.prod_sign _ _ _ q16 (Tropic.Op.divRow Mist.kit q15 q13) _ _ (Tropic.Step.of_zero Mist.kit q15 true q54)
                  (Classical.byContradiction q59) :); have q61 := (@Iff.mp (Tropic.Good Mist.kit true true q16) (Tropic.Good Mist.kit true true q11) (Mist.Rule.eq_sign _ q11 true (a i)) q60 :); (Tropic.Step.pos_one _ q61 :)
                have q65 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q18
                have q66 := Tropic.Step.inv_good Mist.kit q18 q19 rfl true true
                have q68 := fun (q64 : ¬Tropic.Good Mist.kit true false q19) => @Iff.mp (0 < q18) (¬Tropic.Good Mist.kit true true q18) q65 (weight_pos E w d' z' (X i)) (Iff.mp q66 (Tropic.Step.sign_cover _ _ q64))
                have q71 := fun (q63 : Tropic.Good Mist.kit false false q20) => have q69 := (Tropic.Step.prod_sign _ _ _ q21 (Tropic.Op.divRow Mist.kit q20 q18) _ _ (Tropic.Step.of_zero Mist.kit q20 true q63)
                  (Classical.byContradiction q68) :); have q70 := (@Iff.mp (Tropic.Good Mist.kit true true q21) (Tropic.Good Mist.kit true true q11) (Mist.Rule.eq_sign _ q11 true (b i)) q69 :); (Tropic.Step.pos_one _ q70 :)
                have q72 := Tropic.Step.prod_sign Mist.kit q15 q20 q25 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                have q73 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (f (X i)) (g (X i))
                have q76 := fun (q53 : Tropic.Good Mist.kit false false q2) => have q74 := (@Iff.mp (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q25) (Mist.Rule.eq_sign _ _ true q73)
                  (Tropic.Step.of_zero Mist.kit q2 true q53) :); (Tropic.Step.prod_nz Mist.kit q15 q20 q25 (@Eq.refl ℝ q25) q62 q71 (Tropic.Step.sign_zero _ _ q72 q74) :)
                have q79 := Tropic.Step.inv_good Mist.kit q13 q14 rfl false false
                have q82 := fun (q78 : Tropic.Good Mist.kit false false q13) => have q80 := (Iff.mp q57 (Tropic.Step.of_zero _ _ true (Iff.mpr q79 q78)) :);
                  (@Iff.mp (0 < q13) (¬Tropic.Good Mist.kit true true q13) q56 (weight_pos E w d z (X i)) q80 :)
                have q84 := Tropic.Step.inv_good Mist.kit q18 q19 rfl false false
                have q87 := fun (q83 : Tropic.Good Mist.kit false false q18) => have q85 := (Iff.mp q66 (Tropic.Step.of_zero _ _ true (Iff.mpr q84 q83)) :);
                  (@Iff.mp (0 < q18) (¬Tropic.Good Mist.kit true true q18) q65 (weight_pos E w d' z' (X i)) q85 :)
                have q88 := Tropic.Step.prod_sign _ _ _ q23 rfl _ _ (@Iff.mp _ _ (@Tropic.Step.inv_good _ q13 q14 rfl _ _) (Classical.byContradiction q59)) (@Iff.mp _ _ (@Tropic.Step.inv_good _ q18 q19 rfl _ _)
                  (Classical.byContradiction q68))
                have q89 := Mist.Rule.eq_sign _ _ true (weight_add E w d d' z z' (X i))
                have q90 := Tropic.Step.inv_good Mist.kit q3 q5 rfl true true
                have q93 := fun (q77 : Tropic.Good Mist.kit false false q5) => have q91 := (@Iff.mp (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q23) q89 (Iff.mp q90 (Tropic.Step.of_zero _ _ true q77)) :);
                  (Tropic.Step.prod_nz Mist.kit q13 q18 q23 (@Eq.refl ℝ q23) q82 q87 (Tropic.Step.sign_zero _ _ q88 q91) :)
                have q94 := Tropic.Step.prod_nz Mist.kit q2 q5 q8 (Tropic.Op.divRow Mist.kit q2 q3) q76 q93
                have q95 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q2 q3) q94
                have q96 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro Mist.kit q27 5 q10 59 rfl rfl) (Tropic.Step.of_zero Mist.kit q10 true q95)
                have q97 := Tropic.Step.of_zero Mist.kit (Real.log q11) false Real.log_one
                have q98 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 5))) q96 (Tropic.Pack.spot (Nat.pow 59 8)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q33 q97)
                have q101 := fun (q99 : Tropic.Good Mist.kit false false q14) => @Iff.mp (0 < q13) (¬Tropic.Good Mist.kit true true q13) q56 (weight_pos E w d z (X i)) (@Iff.mp _ _ q57 (@Tropic.Step.of_zero _ q14 _ q99))
                have q102 := Tropic.Step.prod_nz Mist.kit q15 q14 q16 (Tropic.Op.divRow Mist.kit q15 q13) q62 q101
                have q103 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q15 q13) q102
                have q104 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro Mist.kit q27 13 q17 59 rfl rfl) (Tropic.Step.of_zero Mist.kit q17 false q103)
                have q107 := fun (q105 : Tropic.Good Mist.kit false false q19) => @Iff.mp (0 < q18) (¬Tropic.Good Mist.kit true true q18) q65 (weight_pos E w d' z' (X i)) (@Iff.mp _ _ q66 (@Tropic.Step.of_zero _ q19 _ q105))
                have q108 := Tropic.Step.prod_nz Mist.kit q20 q19 q21 (Tropic.Op.divRow Mist.kit q20 q18) q71 q107
                have q109 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q20 q18) q108
                have q110 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro Mist.kit q27 19 q22 59 rfl rfl) (Tropic.Step.of_zero Mist.kit q22 false q109)
                have q111 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 13)) q104 (Tropic.Pack.spot (Nat.pow 59 19)) q110
                have q112 := Tropic.Step.prod_nz Mist.kit q13 q18 q23 rfl q82 q87
                have q113 := @Tropic.Step.of_zero.{0} Mist.kit q24 false (Mist.Rule.log_mul _ _ _ (@Eq.refl ℝ q23) q112)
                have q114 := Tropic.Lin.ofGood Mist.kit q27 true q12 false q24 (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.spot_intro Mist.kit q27 22 q24 59 rfl rfl) q113
                have q115 := Tropic.Step.prod_nz Mist.kit q15 q20 q25 rfl q62 q71
                have q116 := @Tropic.Step.of_zero.{0} Mist.kit q26 true (Mist.Rule.log_mul _ _ _ (@Eq.refl ℝ q25) q115)
                have q117 := Tropic.Lin.ofGood Mist.kit q27 true q12 true q26 (Tropic.Pack.spot (Nat.pow 59 25)) (Tropic.spot_intro Mist.kit q27 25 q26 59 rfl rfl) q116
                have q118 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 22)) q114 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 25))) q117
                have q119 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q52 _ q98) _ (Tropic.Lin.plus _ _ _ _ _ q111 _ q118)
                let q121 := Tropic.Op.sub Mist.kit q8 q11
                have q124 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q27 _ (@Tropic.Lin.rzNeg _ q27 _ q30) _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 3 _ 59 rfl rfl) q6 _
                  (Tropic.spot_intro Mist.kit q27 0 q6 59 rfl rfl) q7 _ (Tropic.spot_intro Mist.kit q27 4 q7 59 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus _ q27 _ (@Tropic.Lin.rzNeg _ q27 _ q32) _ (@Tropic.Lin.rzNeg _ q27 _ q34))
                have q125 := Tropic.spot_intro Mist.kit q27 9 (Real.log q14) 59 rfl rfl
                have q126 := Tropic.spot_intro Mist.kit q27 10 (Real.log q13) 59 rfl rfl
                have q127 := Tropic.Lin.radd _ _ _ _ q125 _ _ q126 _ _ q29 (Mist.Rule.log_inv q13)
                have q128 := Tropic.Lin.rzPlus _ _ _ q127 _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 11 _ 59 rfl rfl) _ _ q125 _ _ (@Tropic.spot_intro _ q27 12 _ 59 rfl rfl) rfl))
                have q129 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q27 q17 _ (Tropic.spot_intro Mist.kit q27 13 q17 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 14 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 12 _ 59 rfl rfl)
                  (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.rzPlus _ q27 _ (@Tropic.Lin.rzNeg _ q27 _ q38) _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 15 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 16 _ 59 rfl rfl) _ _ q29
                  (@Mist.Rule.log_inv q18)))
                have q130 := Tropic.Lin.rzPlus _ _ _ q124 _ (Tropic.Lin.rzPlus _ _ _ q128 _ q129)
                have q131 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 17 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 15 _ 59 rfl rfl) _ _
                  (@Tropic.spot_intro _ q27 18 _ 59 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q27 q22 _ (Tropic.spot_intro Mist.kit q27 19 q22 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 20 _ 59 rfl rfl) _ _
                  (@Tropic.spot_intro _ q27 18 _ 59 rfl rfl) (@Tropic.Op.subRow _ _ _))
                have q132 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ q43) _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ q126 _ _ (@Tropic.spot_intro _ q27 16 _ 59 rfl rfl) _ _
                  (@Tropic.spot_intro _ q27 21 _ 59 rfl rfl) rfl))
                have q133 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 q26 _ (Tropic.spot_intro Mist.kit q27 25 q26 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 26 _ 59 rfl rfl) _ _
                  (@Tropic.spot_intro _ q27 24 _ 59 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.req _ q27 _ _ (@Tropic.spot_intro _ q27 3 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 26 _ 59 rfl rfl)
                  (@Mist.Rule.eq_log q2 q25 q73)))
                have q134 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 11 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 17 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 24 _ 59 rfl rfl) rfl) _ q133
                have q135 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q27 _ (@Tropic.Lin.radd _ q27 q24 _ (Tropic.spot_intro Mist.kit q27 22 q24 59 rfl rfl) _ _ (@Tropic.spot_intro _ q27 23 _ 59 rfl rfl) _ _
                  (@Tropic.spot_intro _ q27 21 _ 59 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.req _ q27 _ _ q28 _ _ (@Tropic.spot_intro _ q27 23 _ 59 rfl rfl) (@Mist.Rule.eq_log q3 q23 (weight_add E w d d' z z' (X i))))) _ q134
                have q136 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q131 _ q132) _ q135
                have q137 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q130 _ q136)
                have q138 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                have q139 := Tropic.Lin.plus _ _ _ _ _ q137 (Tropic.Pack.spot (Nat.pow 59 2)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q29 q138)
                have q140 := Tropic.Lin.ofGood Mist.kit q27 true q12 false q10 (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.spot_intro Mist.kit q27 5 q10 59 rfl rfl) (Tropic.Step.of_zero Mist.kit q10 false q95)
                have q141 := Tropic.Step.of_zero Mist.kit (Real.log q11) true Real.log_one
                have q142 := Tropic.Lin.plus Mist.kit q27 true q12 (Tropic.Pack.spot (Nat.pow 59 5)) q140 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 8))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q33 q141)
                have q143 := Tropic.Lin.ofGood Mist.kit q27 true q12 true q17 (Tropic.Pack.spot (Nat.pow 59 13)) (Tropic.spot_intro Mist.kit q27 13 q17 59 rfl rfl) (Tropic.Step.of_zero Mist.kit q17 true q103)
                have q144 := Tropic.Lin.ofGood Mist.kit q27 true q12 true q22 (Tropic.Pack.spot (Nat.pow 59 19)) (Tropic.spot_intro Mist.kit q27 19 q22 59 rfl rfl) (Tropic.Step.of_zero Mist.kit q22 true q109)
                have q145 := Tropic.Lin.plus Mist.kit q27 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 13))) q143 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 19))) q144
                have q146 := Tropic.Step.of_zero Mist.kit q24 true (Mist.Rule.log_mul _ _ _ (@Eq.refl ℝ q23) q112)
                have q147 := Tropic.Lin.ofGood Mist.kit q27 true q12 true q24 (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.spot_intro Mist.kit q27 22 q24 59 rfl rfl) q146
                have q148 := Tropic.Step.of_zero Mist.kit q26 false (Mist.Rule.log_mul _ _ _ (@Eq.refl ℝ q25) q115)
                have q149 := Tropic.Lin.ofGood Mist.kit q27 true q12 false q26 (Tropic.Pack.spot (Nat.pow 59 25)) (Tropic.spot_intro Mist.kit q27 25 q26 59 rfl rfl) q148
                have q150 := Tropic.Lin.plus Mist.kit q27 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 22))) q147 (Tropic.Pack.spot (Nat.pow 59 25)) q149
                have q151 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q139 _ q142) _ (Tropic.Lin.plus _ _ _ _ _ q145 _ q150)
                have q153 := fun (q123 : ¬Tropic.Good Mist.kit true true q12) => Tropic.Lin.finish Mist.kit q27 true q12 true (Tropic.Pack.spot (Nat.pow 59 7)) (Tropic.spot_intro Mist.kit q27 7 q12 59 rfl rfl) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.spot
                  (Nat.pow 59 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.spot (Nat.pow 59 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 59 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.Pack.spot (Nat.pow 59 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 4)))))
                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 7)) (Tropic.Pack.spot (Nat.pow 59 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 9)) (Tropic.Pack.spot (Nat.pow 59 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 59 11)) (Tropic.Pack.spot (Nat.pow 59 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 13))
                  (Tropic.Pack.spot (Nat.pow 59 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 14)) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 59 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 15)) (Tropic.Pack.spot (Nat.pow 59 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 17)) (Tropic.Pack.spot (Nat.pow 59 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 18))))) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 19)) (Tropic.Pack.spot (Nat.pow 59 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 59 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 10)) (Tropic.Pack.spot (Nat.pow 59 16))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 59 21))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Pack.spot (Nat.pow 59 23))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 59 21)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 11))
                  (Tropic.Pack.spot (Nat.pow 59 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 25)) (Tropic.Pack.spot
                  (Nat.pow 59 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 24))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 26)))))))))) (Tropic.Pack.spot
                  (Nat.pow 59 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 13)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 22))) (Tropic.Pack.spot (Nat.pow 59 25))))) q151 0 (@Tropic.checked _ q27 _ 59 rfl rfl) q123
                have q155 := fun (q122 : ¬Tropic.Good Mist.kit true true q121) => Mist.Rule.bridge_s _ _ false q122 (Tropic.Step.pos_one Mist.kit) (Classical.byContradiction q153)
                have q160 := @Iff.mpr (Tropic.Good Mist.kit true false q2) (Tropic.Good Mist.kit true false q25) (Mist.Rule.eq_sign _ _ false q73) q72
                have q161 := Tropic.Step.inv_good Mist.kit q3 q5 rfl true false
                have q162 := Mist.Rule.eq_sign _ _ false (weight_add E w d d' z z' (X i))
                have q163 := @Iff.mpr (Tropic.Good Mist.kit true false q3) (Tropic.Good Mist.kit true false q23) q162 q88
                have q164 := Tropic.Step.prod_sign _ _ _ q8 (Tropic.Op.divRow Mist.kit q2 q3) _ _ q160 (Iff.mpr q161 q163)
                have q166 := fun (q159 : Tropic.Good Mist.kit true true q8) => Tropic.Step.prod_nz Mist.kit q2 q5 q8 (Tropic.Op.divRow Mist.kit q2 q3) q76 q93 (Tropic.Step.sign_zero _ _ q164 q159)
                have q168 := fun (q1 : ¬q4 = 1) => have q158 := (fun (q120 : Tropic.Good Mist.kit true false q121) => have q156 := (Tropic.Step.sign_zero _ _ q120 (Classical.byContradiction q155) :); have q157 := (@Iff.mpr (q4 = 1)
                  (Tropic.Good Mist.kit false false q121) (Tropic.Op.eqSub Mist.kit q8 q11) q156 :); (q1 q157 :) :);
                  (Tropic.Lin.finish Mist.kit q27 true q12 false (Tropic.Pack.spot (Nat.pow 59 7)) (@Tropic.spot_intro _ _ 7 _ 59 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.spot (Nat.pow 59 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2)))) (Tropic.Pack.swap
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.spot (Nat.pow 59 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.Pack.spot (Nat.pow 59 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 7)) (Tropic.Pack.spot
                     (Nat.pow 59 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 9)) (Tropic.Pack.spot
                     (Nat.pow 59 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 11)) (Tropic.Pack.spot (Nat.pow 59 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 59 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 13)) (Tropic.Pack.spot (Nat.pow 59 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 12)))))
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 15))
                     (Tropic.Pack.spot (Nat.pow 59 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 17))
                     (Tropic.Pack.spot (Nat.pow 59 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 19)) (Tropic.Pack.spot (Nat.pow 59 20)))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 59 10)) (Tropic.Pack.spot (Nat.pow 59 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Pack.spot (Nat.pow 59 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 21))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 1)) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 59 23)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 11)) (Tropic.Pack.spot (Nat.pow 59 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 59 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 25)) (Tropic.Pack.spot (Nat.pow 59 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 24)))) (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 26))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 5)))
                     (Tropic.Pack.spot (Nat.pow 59 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 13)) (Tropic.Pack.spot (Nat.pow 59 19))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 59 25)))))) q119 0 (@Tropic.checked _ q27 _ 59 rfl rfl) (Mist.Rule.bridge_sr q8 q11 false q158 q166) :)
                exact Classical.byContradiction q168)⟩

lemma fills [Mist.Ultra w.v] (good : E.slack w = 1)
    {ι : Type*} [Fintype ι] (X : ι → Z) (hd : 2 ≤ d) : E.Fills w X d z := by
  have single (a) (s : E.delta w (pr a) = 1)
      (t : ∀ i, E.delta w (pr (X i) + pr a) = 1) : E.Fills w X 1 a := by
    have na : pr a ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := DFunLike.coe pr a
                              let q3 := Tropic.Step.one Mist.kit
                              let q6 := Model.rho E.toModel w q2
                              have q7 := @Iff.mp (q6 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q3)) (Tropic.Op.leSub Mist.kit q6 q3) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w q2)))
                              have q9 := fun (q5 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q6 q3 true q7 q5 (@And.left _ _ (@Model.rho_basic _ w q2))
                              have q11 := fun (q4 : ¬Tropic.Good Mist.kit true false (slack E w)) => Mist.Rule.bridge_np q3 (slack E w) true (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 _) (@And.left _ _ (@slack_basic E w))) q4
                                (Classical.byContradiction q9)
                              let q15 := E.delta w q2
                              let q16 := Tropic.Op.mul Mist.kit (slack E w) q15
                              have q18 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q16)) (Tropic.Op.leSub Mist.kit q6 q16) (@And.right _ _ (@delta_compare E w q2))
                              let q20 := Tropic.Op.mul Mist.kit (slack E w) q6
                              have q22 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q20)) (Tropic.Op.leSub Mist.kit q15 q20) (@And.left _ _ (@delta_compare E w q2))
                              have q24 := fun (q1 : ¬q2 ≠ 0) => have q13 := (fun (q12 : ¬q2 = 0) => q1 (Iff.mpr (Iff.refl (¬q2 = 0)) q12) :); have q14 := (Iff.mpr (delta_eq_zero E w q2) (Classical.byContradiction q13) :);
                                have q17 := (Tropic.Step.prod_right Mist.kit (slack E w) q15 q16 rfl q14 :); have q19 := (Mist.Rule.bridge_nn q6 q16 true q18 (Tropic.Step.of_zero _ _ true q17) :); have q21 := (Tropic.Step.prod_sign Mist.kit
                                (slack E w) q6 q20 (@Eq.refl ℝ q20) false true (Classical.byContradiction q11) q19 :); have q23 := (@Iff.mp (Tropic.Good Mist.kit true true q15) (Tropic.Good Mist.kit true true q3)
                                (Mist.Rule.eq_sign _ q3 true s) (Mist.Rule.bridge_nn q15 q20 true q22 q21) :); (Tropic.Step.pos_one _ q23 :)
                              exact Classical.byContradiction q24)
    exact ⟨_,⟨(E.T.sec_psi a).div_const (E.T.sigma a),
      fun x ↦ by rw [E.cost_psi_ratio w na]; (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := E.delta w (DFunLike.coe pr x + DFunLike.coe pr a)
                                              let q3 := E.delta w (DFunLike.coe pr a)
                                              let q4 := Tropic.Op.inv Mist.kit q3
                                              let q5 := Real.log q2
                                              let q6 := Tropic.Op.add Mist.kit q5 (Real.log q4)
                                              let q7 := Tropic.Op.div Mist.kit q2 q3
                                              let q8 := Real.log q7
                                              let q9 := Tropic.Op.sub Mist.kit q6 q8
                                              let q10 := Tropic.Step.one Mist.kit
                                              let q11 := Tropic.Op.sub Mist.kit q8 (Real.log q10)
                                              let q12 := slack E w
                                              let q13 := Model.rho E.toModel w (DFunLike.coe pr x + DFunLike.coe pr a)
                                              let q14 := Real.log q13
                                              let q15 := Tropic.Op.add Mist.kit (Real.log q12) q14
                                              let q16 := Tropic.Op.mul Mist.kit q12 q13
                                              let q17 := Real.log q16
                                              let q18 := Tropic.Op.sub Mist.kit q15 q17
                                              let q19 : (Tropic.Basis Mist.kit) := { base := 35, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h =>
                                                                                       Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) fun h => q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q6)
                                                                                       fun h => q9) (Tropic.fork Mist.kit 6 (fun h => q8) fun h => q11))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h =>
                                                Real.log q10) fun h => Real.log q12) (Tropic.fork Mist.kit 10 (fun h => q14) fun h => q15)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q18) fun h => q17)
                                                (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit q5 q17) fun h => Tropic.Op.sub Mist.kit q14 (Real.log q10)))) }
                                              have q20 := Tropic.spot_intro Mist.kit q19 0 (Real.log q4) 35 rfl rfl
                                              have q21 := Tropic.spot_intro Mist.kit q19 1 (Real.log q3) 35 rfl rfl
                                              have q22 := Tropic.spot_intro Mist.kit q19 2 (Tropic.Step.zero Mist.kit) 35 rfl rfl
                                              have q23 := Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 (Mist.Rule.log_inv q3)
                                              have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q19 3 q5 35 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro Mist.kit q19 4 q6 35 rfl rfl) rfl
                                              have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q24
                                              have q26 := Tropic.spot_intro Mist.kit q19 8 (Real.log q10) 35 rfl rfl
                                              have q27 := Tropic.Lin.radd Mist.kit q19 q11 (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.spot_intro Mist.kit q19 7 q11 35 rfl rfl) (Real.log q10) (Tropic.Pack.spot (Nat.pow 35 8)) q26 q8
                                                (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro Mist.kit q19 6 q8 35 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q10))
                                              have q28 := Tropic.Lin.rzNeg Mist.kit q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 35 6)))) q27
                                              have q29 := Tropic.spot_intro Mist.kit q19 9 (Real.log q12) 35 rfl rfl
                                              have q30 := Tropic.Lin.req _ _ _ _ q29 _ _ q26 (Mist.Rule.eq_log _ q10 good)
                                              have q31 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzNeg _ _ _ q30)
                                              have q32 := Tropic.Lin.radd Mist.kit q19 q9 (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.spot_intro Mist.kit q19 5 q9 35 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 35 6))
                                                (Tropic.spot_intro Mist.kit q19 6 q8 35 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro Mist.kit q19 4 q6 35 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
                                              have q33 := Tropic.Lin.rzNeg Mist.kit q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 35 4)))) q32
                                              have q34 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q31)
                                              have q35 := Tropic.Lin.radd Mist.kit q19 q18 (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.spot_intro Mist.kit q19 12 q18 35 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 35 13))
                                                (Tropic.spot_intro Mist.kit q19 13 q17 35 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.spot_intro Mist.kit q19 11 q15 35 rfl rfl) (Tropic.Op.subRow Mist.kit q15 q17)
                                              have q36 := Tropic.Lin.rzNeg Mist.kit q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 35 11)))) q35
                                              have q37 := Tropic.spot_intro Mist.kit q19 14 (Tropic.Op.sub Mist.kit q5 q17) 35 rfl rfl
                                              have q38 := Tropic.Lin.radd _ _ _ _ q37 _ _ (Tropic.spot_intro Mist.kit q19 13 q17 35 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 3 q5 35 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q17)
                                              have q39 := Tropic.spot_intro Mist.kit q19 15 (Tropic.Op.sub Mist.kit q14 (Real.log q10)) 35 rfl rfl
                                              have q40 := Tropic.Lin.radd _ _ _ _ q39 _ _ q26 _ _ (Tropic.spot_intro Mist.kit q19 10 q14 35 rfl rfl) (Tropic.Op.subRow Mist.kit q14 (Real.log q10))
                                              have q41 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q40)
                                              have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q19 _ (@Tropic.Lin.req _ q19 _ _ q21 _ _ q26 (@Mist.Rule.eq_log q3 q10 s)) _ (@Tropic.Lin.radd _ q19 _ _ q29 q14 _
                                                (@Tropic.spot_intro _ q19 10 q14 35 rfl rfl) q15 _ (@Tropic.spot_intro _ q19 11 q15 35 rfl rfl) rfl)) _ q41
                                              have q43 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q42)
                                              have q44 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                              let q50 := Model.rho E.toModel w (DFunLike.coe pr x)
                                              have q51 := @Iff.mp (q50 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q50 q10)) (Tropic.Op.leSub Mist.kit q50 q10) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                                              have q53 := fun (q49 : ¬Tropic.Good Mist.kit true false q10) => Mist.Rule.bridge_np q50 q10 true q51 q49 (@And.left _ _ (@Model.rho_basic _ w _))
                                              have q54 := @Iff.mpr (Tropic.Good Mist.kit true false q12) (Tropic.Good Mist.kit true false q10) (Mist.Rule.eq_sign _ q10 false good) (Classical.byContradiction q53)
                                              let q55 := Tropic.Op.mul Mist.kit q12 q2
                                              have q56 := delta_compare E w (DFunLike.coe pr x + DFunLike.coe pr a)
                                              have q57 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q55)) (Tropic.Op.leSub Mist.kit q13 q55) (And.right q56)
                                              have q62 := Tropic.Step.inv_good Mist.kit q3 q4 rfl true false
                                              have q63 := @Iff.mpr (Tropic.Good Mist.kit true false q3) (Tropic.Good Mist.kit true false q10) (Mist.Rule.eq_sign _ q10 false s) (Classical.byContradiction q53)
                                              have q68 := Tropic.Step.inv_good Mist.kit q3 q4 rfl true true
                                              have q104 := @Iff.mp (q13 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q10)) (Tropic.Op.leSub Mist.kit q13 q10) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                                              have q124 := fun (q1 : ¬q2 / q3 ≤ 1) => have q48 := (fun (q46 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q10)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q7 q10) q46) :);
                                                have q66 := (fun (q45 : Tropic.Good Mist.kit false false q2) => have q58 := (Tropic.Step.prod_right Mist.kit q12 q2 q55 rfl q45 :); have q59 := (Mist.Rule.bridge_nn q13 q55 true q57
                                                (Tropic.Step.of_zero _ _ true q58) :); have q60 := (Tropic.Step.prod_sign Mist.kit q12 q13 q16 (@Eq.refl ℝ q16) false true q54 q59 :); have q61 := (Mist.Rule.bridge_nn q2 q16 true (@Iff.mp _ _
                                                (@Tropic.Op.leSub _ q2 q16) (@And.left _ _ (@delta_compare E w _))) q60 :); have q64 := (Tropic.Step.prod_sign Mist.kit q2 q4 q7 (Tropic.Op.divRow Mist.kit q2 q3) true false q61
                                                (Iff.mpr q62 q63) :); (Mist.Rule.bridge_pn q7 q10 false q48 (Classical.byContradiction q53) q64 :) :); have q77 := (fun (q67 : Tropic.Good Mist.kit false false q4) => have q69 := (@Iff.mp
                                                (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ q10 true s) (Iff.mp q68 (Tropic.Step.of_zero _ _ true q67)) :); have q70 := (@Iff.mpr
                                                (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ q10 true good) q69 :); have q71 := (Tropic.Step.prod_left Mist.kit q12 q2 q55 rfl
                                                (Tropic.Step.sign_zero _ _ q54 q70) :); have q72 := (Mist.Rule.bridge_nn q13 q55 true q57 (Tropic.Step.of_zero _ _ true q71) :); have q73 := (Tropic.Step.prod_sign Mist.kit q12 q13 q16
                                                (@Eq.refl ℝ q16) false true q54 q72 :); have q74 := (Mist.Rule.bridge_nn q2 q16 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q16) (@And.left _ _ q56)) q73 :);
                                                have q75 := (Tropic.Step.prod_sign Mist.kit q2 q4 q7 (Tropic.Op.divRow Mist.kit q2 q3) true false q74 (Iff.mpr q62 q63) :); (Mist.Rule.bridge_pn q7 q10 false q48
                                                (Classical.byContradiction q53) q75 :) :); have q78 := (Tropic.Step.prod_nz Mist.kit q2 q4 q7 (Tropic.Op.divRow Mist.kit q2 q3) q66 q77 :); have q79 := (Mist.Rule.log_mul _ _ _
                                                (Tropic.Op.divRow Mist.kit q2 q3) q78 :); have q80 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro Mist.kit q19 5 q9 35 rfl rfl) (Tropic.Step.of_zero Mist.kit q9 false q79) :);
                                                have q81 := (Tropic.Lin.plus Mist.kit q19 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q22 q44) (Tropic.Pack.spot (Nat.pow 35 5)) q80 :);
                                                have q89 := (fun (q82 : Tropic.Good Mist.kit false false q12) => have q83 := (Tropic.Step.prod_left Mist.kit q12 q2 q55 rfl q82 :); have q84 := (Mist.Rule.bridge_nn q13 q55 true q57
                                                (Tropic.Step.of_zero _ _ true q83) :); have q85 := (Tropic.Step.prod_sign Mist.kit q12 q13 q16 (@Eq.refl ℝ q16) false true q54 q84 :); have q86 := (Mist.Rule.bridge_nn q2 q16 true (@Iff.mp _ _
                                                (@Tropic.Op.leSub _ q2 q16) (@And.left _ _ q56)) q85 :); have q87 := (Tropic.Step.prod_sign Mist.kit q2 q4 q7 (Tropic.Op.divRow Mist.kit q2 q3) true false q86 (Iff.mpr q62 q63) :);
                                                (Mist.Rule.bridge_pn q7 q10 false q48 (Classical.byContradiction q53) q87 :) :); have q95 := (fun (q90 : Tropic.Good Mist.kit false false q13) =>
                                                have q91 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _ q54 (Tropic.Step.of_zero Mist.kit q13 true q90) :); have q92 := (Mist.Rule.bridge_nn q2 q16 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q16)
                                                (@And.left _ _ q56)) q91 :); have q93 := (Tropic.Step.prod_sign Mist.kit q2 q4 q7 (Tropic.Op.divRow Mist.kit q2 q3) true false q92 (Iff.mpr q62 q63) :); (Mist.Rule.bridge_pn q7 q10 false q48
                                                (Classical.byContradiction q53) q93 :) :); have q96 := (Tropic.Step.prod_nz Mist.kit q12 q13 q16 rfl q89 q95 :); have q97 := (Tropic.Step.of_zero Mist.kit q18 false
                                                (Mist.Rule.log_mul _ _ _ rfl q96) :); have q98 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro Mist.kit q19 12 q18 35 rfl rfl) q97 :); have q102 := (fun
                                                (q99 : Tropic.Good Mist.kit true true q2) => have q100 := (Tropic.Step.prod_sign _ _ _ q7 (Tropic.Op.divRow Mist.kit q2 q3) _ _ q99 (Iff.mpr q62 q63) :); (Mist.Rule.bridge_pn q7 q10 false q48
                                                (Classical.byContradiction q53) q100 :) :); have q103 := (Mist.Rule.bridge_lr q2 q16 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q16) (@And.left _ _ q56)) q102 :); have q109 := (fun
                                                (q105 : Tropic.Good Mist.kit true true q13) => have q106 := (Mist.Rule.bridge_nn q2 q16 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q16) (@And.left _ _ q56))
                                                (Tropic.Step.prod_sign _ _ _ q16 rfl _ _ q54 q105) :); have q107 := (Tropic.Step.prod_sign Mist.kit q2 q4 q7 (Tropic.Op.divRow Mist.kit q2 q3) true false q106 (Iff.mpr q62 q63) :);
                                                (Mist.Rule.bridge_pn q7 q10 false q48 (Classical.byContradiction q53) q107 :) :); have q110 := (Tropic.Lin.ofGood _ _ true q11 true _ _ q39 (Mist.Rule.bridge_lr q13 q10 false q104 q109) :);
                                                have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Lin.ofGood _ _ true q11 true _ _ q37 q103) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 35 15))) q110 :); have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) q98 _ q111 :); have q113 := (Tropic.Lin.plus _ _ _ _ _
                                                (Tropic.Lin.plus _ _ _ _ _ q43 _ q81) _ q112 :); have q122 := (fun (q114 : Tropic.Good Mist.kit true true q10) => have q115 := (@Iff.mpr (Tropic.Good Mist.kit true true q12)
                                                (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ q10 true good) q114 :); have q116 := (Tropic.Step.prod_left Mist.kit q12 q2 q55 rfl (Tropic.Step.sign_zero _ _ q54 q115) :);
                                                have q117 := (Mist.Rule.bridge_nn q13 q55 true q57 (Tropic.Step.of_zero _ _ true q116) :); have q118 := (Tropic.Step.prod_sign Mist.kit q12 q13 q16 (@Eq.refl ℝ q16) false true q54 q117 :);
                                                have q119 := (Mist.Rule.bridge_nn q2 q16 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q16) (@And.left _ _ q56)) q118 :); have q120 := (Tropic.Step.prod_sign Mist.kit q2 q4 q7
                                                (Tropic.Op.divRow Mist.kit q2 q3) true false q119 (Iff.mpr q62 q63) :); (Mist.Rule.bridge_pn q7 q10 false q48 (Classical.byContradiction q53) q120 :) :);
                                                (Tropic.Lin.finish Mist.kit q19 true q11 true (Tropic.Pack.spot (Nat.pow 35 7)) (@Tropic.spot_intro _ _ 7 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))))) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))
                                                   (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 35 15)))))) q113 0 (@Tropic.checked _ q19 _ 35 rfl rfl) (Mist.Rule.bridge_s q7 q10 false q48 q122) :)
                                              exact Classical.byContradiction q124)⟩,
      fun i ↦ by rw [E.cost_psi_ratio w na, t i,s,div_one]⟩
  induction d,hd using Int.leInduction generalizing z with
  | base =>
    obtain ⟨a,b,rfl,da,db,p⟩ := E.pair_unit w good (fun i ↦ pr (X i)) z
    exact E.fills_add w X (single a da (fun i ↦ (p i).1)) (single b db (fun i ↦ (p i).2))
  | succ d hd ih =>
    obtain ⟨a,b,rfl,-,db,p⟩ := E.pair_unit w good (fun i ↦ pr (X i)) z
    exact E.fills_add w X ih (single b db (fun i ↦ (p i).2))

end OAI.NumberTheory.RankCircuits.EC.Geo
