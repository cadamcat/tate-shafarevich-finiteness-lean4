-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.MX.Eval.Iterate

/-!
# Local evaluation cost on bounded arcs

Recall the split into words upstairs and downstairs in `Affine`. It
remains to bound the downstairs affine pole factor and combine. The
budget enters here to control both the magnitude of this factor and
the radius.
-/

public section

namespace SAV.MX.PeakBound

open OAI.NumberTheory.RankCircuits EC

variable {X : AV} {σ : Type*} {w : World} {t : X.Arc σ}
variable {K R S D : ℝ} {F : OAI.NumberTheory.ShaFiniteness.Amb} {b : X.ι → ℂ}

private lemma pole_lower {i} (hi : X.Peak w t.base i)
    (hK : Enough X w K) (hb : Budget X b t.base w D) :
    (K * D)⁻¹ ≤ w.v (MvPowerSeries.constantCoeff (affinePole b t i)) := by
  have hcc := congrArg MvPowerSeries.constantCoeff (affinePole_eq b t hi.ne)
  simp only [map_mul, map_sum, PV.Inf.constantCoeff_coord, MvPowerSeries.constantCoeff_C]
    at hcc
  have hc := hb.cover
  rw [dotProduct, ← hcc] at hc
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (DFunLike.coe MvPowerSeries.constantCoeff (affinePole b t i))
   let q3 : ℝ := Tropic.Op.add Mist.kit (Real.log K) (Real.log D)
   let q4 : ℝ := Tropic.Op.mul Mist.kit K D
   let q5 : ℝ := Tropic.Op.sub Mist.kit q3 (Real.log q4)
   let q6 : ℝ := Tropic.Op.inv Mist.kit q4
   let q7 := Real.log q6
   let q8 := Real.log q2
   let q9 : ℝ := Tropic.Op.sub Mist.kit q7 q8
   let q10 := (AV.slack X).toFun w
   let q11 := Real.log q10
   let q12 : ℝ := Tropic.Op.add Mist.kit q11 (Real.log D)
   let q13 : ℝ := Tropic.Op.mul Mist.kit q10 D
   let q14 : ℝ := Tropic.Op.sub Mist.kit q12 (Real.log q13)
   let q15 := X.coord t.base i
   let q16 := DFunLike.coe MvPowerSeries.constantCoeff (affinePole b t i) * q15
   let q17 := DFunLike.coe (World.v w) q16
   let q18 := Real.log q17
   let q19 : ℝ := Tropic.Op.mul Mist.kit q13 q17
   let q20 := Real.log q19
   let q21 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) q18) q20
   let q22 := PV.size X.toPV w t.base
   let q23 := Real.log q22
   let q24 := DFunLike.coe (World.v w) q15
   let q25 := Real.log q24
   let q26 : ℝ := Tropic.Op.mul Mist.kit q2 q24
   let q27 := Real.log q26
   let q28 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 q25) q27
   let q29 : (Tropic.Basis Mist.kit) := { base := 49, env := Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log K) (Tropic.fork Mist.kit 1 (fun h => Real.log D) fun h => q3))
                                            (Tropic.fork Mist.kit 3 (fun h => q5) (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit)
                                            (Tropic.fork Mist.kit 7 (fun h => q9) fun h => q8)) (Tropic.fork Mist.kit 9 (fun h => q11) (Tropic.fork Mist.kit 10 (fun h => q12) fun h => q14)))) (Tropic.fork Mist.kit 17
     (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 12 (fun h => Real.log q13) (Tropic.fork Mist.kit 13 (fun h => q18) fun h => Tropic.Op.add Mist.kit (Real.log q13) q18)) (Tropic.fork Mist.kit 15 (fun h => q21) (Tropic.fork Mist.kit 16
     (fun h => q20) fun h => Tropic.Op.sub Mist.kit q23 q20))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => q23) (Tropic.fork Mist.kit 19 (fun h => q25) fun h => Tropic.Op.sub Mist.kit q11 (Real.log K)))
     (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.add Mist.kit q8 q25) (Tropic.fork Mist.kit 22 (fun h => q28) fun h => q27)))) }
   have q30 := Tropic.spot_intro Mist.kit q29 4 (Real.log q4) 49 rfl rfl
   have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q29 3 q5 49 rfl rfl) _ _ q30 _ _ (Tropic.spot_intro Mist.kit q29 2 q3 49 rfl rfl) (Tropic.Op.subRow Mist.kit q3 (Real.log q4))
   have q32 := Tropic.spot_intro Mist.kit q29 6 (Tropic.Step.zero Mist.kit) 49 rfl rfl
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q29 5 q7 49 rfl rfl) _ _ q30 _ _ q32 (Mist.Rule.log_inv q4)
   have q34 := Tropic.Lin.rzPlus _ _ _ q31 _ (Tropic.Lin.rzNeg _ _ _ q33)
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 49 rfl rfl) rfl)) _ q34
   have q36 := Tropic.spot_intro Mist.kit q29 1 (Real.log D) 49 rfl rfl
   have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q29 9 q11 49 rfl rfl) _ _ q36 _ _ (Tropic.spot_intro Mist.kit q29 10 q12 49 rfl rfl) (@Eq.refl ℝ q12)
   have q38 := Tropic.Lin.radd Mist.kit q29 q9 (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.spot_intro Mist.kit q29 7 q9 49 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.spot_intro Mist.kit q29 8 q8 49 rfl rfl) q7 (Tropic.Pack.spot
     (Nat.pow 49 5)) (Tropic.spot_intro Mist.kit q29 5 q7 49 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q8)
   have q39 := Tropic.Lin.rzNeg Mist.kit q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot (Nat.pow 49 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 5)))) q38
   have q40 := Tropic.spot_intro Mist.kit q29 12 (Real.log q13) 49 rfl rfl
   have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q29 11 q14 49 rfl rfl) _ _ q40 _ _ (Tropic.spot_intro Mist.kit q29 10 q12 49 rfl rfl) (Tropic.Op.subRow Mist.kit q12 (Real.log q13))
   have q42 := Tropic.Lin.radd _ _ _ _ q40 _ _ (Tropic.spot_intro Mist.kit q29 13 q18 49 rfl rfl) _ _ (@Tropic.spot_intro _ q29 14 _ 49 rfl rfl) rfl
   have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q41) _ q42
   have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q39 _ q37) _ q43
   have q45 := Tropic.Lin.req Mist.kit q29 q25 (Tropic.Pack.spot (Nat.pow 49 19)) (Tropic.spot_intro Mist.kit q29 19 q25 49 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.spot_intro Mist.kit q29 18 q23 49 rfl rfl)
     (Mist.Rule.eq_log _ _ (PV.Peak.eq hi))
   have q46 := Tropic.Lin.rzNeg Mist.kit q29 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18)))) q45
   have q47 := Tropic.spot_intro Mist.kit q29 17 (Tropic.Op.sub Mist.kit q23 q20) 49 rfl rfl
   have q48 := Tropic.Lin.radd _ _ _ _ q47 _ _ (Tropic.spot_intro Mist.kit q29 16 q20 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q29 18 q23 49 rfl rfl) (Tropic.Op.subRow Mist.kit q23 q20)
   have q49 := Tropic.spot_intro Mist.kit q29 14 (Tropic.Op.add Mist.kit (Real.log q13) q18) 49 rfl rfl
   have q50 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) q18) q20
   have q51 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q29 15 q21 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q29 16 q20 49 rfl rfl) _ _ q49 q50
   have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q51) _ (Tropic.Lin.rzPlus _ _ _ q48 _ q46)
   have q53 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (DFunLike.coe MvPowerSeries.constantCoeff (affinePole b t i)) q15
   have q54 := Tropic.Lin.req Mist.kit q29 q18 (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.spot_intro Mist.kit q29 13 q18 49 rfl rfl) q27 (Tropic.Pack.spot (Nat.pow 49 23)) (Tropic.spot_intro Mist.kit q29 23 q27 49 rfl rfl)
     (Mist.Rule.eq_log _ _ q53)
   have q55 := Tropic.Lin.rzNeg Mist.kit q29 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 23)))) q54
   have q56 := Tropic.spot_intro Mist.kit q29 21 (Tropic.Op.add Mist.kit q8 q25) 49 rfl rfl
   have q57 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q8 q25) q27
   have q58 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q29 22 q28 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q29 23 q27 49 rfl rfl) _ _ q56 q57
   have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q58) _ q55
   have q60 := Tropic.spot_intro Mist.kit q29 0 (Real.log K) 49 rfl rfl
   have q61 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q29 20 _ 49 rfl rfl) _ _ q60 _ _ (Tropic.spot_intro Mist.kit q29 9 q11 49 rfl rfl) (Tropic.Op.subRow Mist.kit q11 (Real.log K))
   have q62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q29 8 q8 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q29 19 q25 49 rfl rfl) _ _ q56 rfl
   have q63 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q61 _ q62) _ q59
   have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q35 _ q44) _ (Tropic.Lin.rzPlus _ _ _ q52 _ q63)
   have q65 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q66 := Tropic.Lin.ofGood Mist.kit q29 true q9 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 49 6)) q32 q65
   have q67 := Tropic.Lin.plus Mist.kit q29 true q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot (Nat.pow 49 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 9))
     (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 19))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.Pack.spot (Nat.pow 49 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 23))))))))) (Tropic.Lin.ofZero _ _ true q9 _ q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))) q66
   let q70 : ℝ := Tropic.Op.sub Mist.kit q6 q2
   have q73 := Tropic.Step.inv_good Mist.kit q4 q6 (@Eq.refl ℝ q6) true true
   have q75 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) D
   have q77 := fun (q74 : ¬Tropic.Good Mist.kit true false D) => @Iff.mp (0 < D) (¬Tropic.Good Mist.kit true true D) q75 (Budget.pos hb) (Tropic.Step.sign_cover _ _ q74)
   have q83 := fun (q81 : Tropic.Good Mist.kit false false D) => @Iff.mp (0 < D) (¬Tropic.Good Mist.kit true true D) q75 (Budget.pos hb) (Tropic.Step.of_zero Mist.kit D true q81)
   have q88 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q16
   have q89 := @And.left (0 ≤ DFunLike.coe (World.v w) q16) (DFunLike.coe (World.v w) q16 = 0 ↔ q16 = 0) q88
   have q91 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q22 q19)) (Tropic.Op.leSub Mist.kit q22 q19) hc
   let q92 : ℝ := Tropic.Step.one Mist.kit
   have q93 := @Iff.mp (1 ≤ q22) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q92 q22)) (Tropic.Op.leSub Mist.kit q92 q22) (PV.one_le_size X.toPV w t.base)
   have q95 := fun (q86 : Tropic.Good Mist.kit false false q10) => have q87 := (Tropic.Step.prod_sign _ _ _ q13 rfl _ _ (Tropic.Step.of_zero Mist.kit q10 true q86) (Classical.byContradiction q77) :);
     have q90 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q19) true false q87 q89 :); have q94 := (Mist.Rule.bridge_nn q92 q22 true q93 (Mist.Rule.bridge_nn q22 q19 true q91 q90) :); (Tropic.Step.pos_one _ q94 :)
   have q96 := Tropic.Step.prod_nz Mist.kit q10 D q13 rfl q95 q83
   have q97 := Tropic.Step.of_zero Mist.kit q14 false (Mist.Rule.log_mul _ _ _ rfl q96)
   have q98 := Tropic.Lin.ofGood Mist.kit q29 true q9 false q14 (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.spot_intro Mist.kit q29 11 q14 49 rfl rfl) q97
   have q105 := fun (q101 : ¬Tropic.Good Mist.kit true false q10) => have q102 := (Tropic.Step.prod_sign _ q10 _ q13 rfl true _ (Tropic.Step.sign_cover _ _ q101) (Classical.byContradiction q77) :);
     have q103 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q102 q89 :); have q104 := (Mist.Rule.bridge_nn q92 q22 true q93 (Mist.Rule.bridge_nn q22 q19 true q91 q103) :); (Tropic.Step.pos_one _ q104 :)
   have q106 := Tropic.Step.prod_sign _ _ _ q13 rfl _ _ (Classical.byContradiction q105) (Classical.byContradiction q77)
   have q109 := fun (q100 : Tropic.Good Mist.kit false false q17) => have q107 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q106 (Tropic.Step.of_zero Mist.kit q17 true q100) :); have q108 := (Mist.Rule.bridge_nn q92 q22 true q93
     (Mist.Rule.bridge_nn q22 q19 true q91 q107) :); (Tropic.Step.pos_one _ q108 :)
   have q110 := Tropic.Step.prod_nz Mist.kit q13 q17 q19 (@Eq.refl ℝ q19) q96 q109
   have q111 := Tropic.Step.of_zero Mist.kit q21 false (Mist.Rule.log_mul _ _ _ rfl q110)
   have q112 := Tropic.Lin.ofGood Mist.kit q29 true q9 false q21 (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.spot_intro Mist.kit q29 15 q21 49 rfl rfl) q111
   have q115 := fun (q113 : Tropic.Good Mist.kit true true q22) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q92 q22 true q93 q113)
   have q116 := Tropic.Lin.ofGood _ _ true q9 true _ _ q47 (Mist.Rule.bridge_lr q22 q19 false q91 q115)
   have q117 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 15)) q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17))) q116
   have q122 := fun (q118 : Tropic.Good Mist.kit true true q10) => have q119 := (Tropic.Step.prod_sign _ _ _ q13 rfl _ _ q118 (Classical.byContradiction q77) :); have q120 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q119 q89 :);
     have q121 := (Mist.Rule.bridge_nn q92 q22 true q93 (Mist.Rule.bridge_nn q22 q19 true q91 q120) :); (Tropic.Step.pos_one _ q121 :)
   have q123 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 K)) (Tropic.Op.leSub Mist.kit q10 K) (Enough.slack hK)
   have q124 := Tropic.spot_intro Mist.kit q29 20 (Tropic.Op.sub Mist.kit q11 (Real.log K)) 49 rfl rfl
   have q125 := Tropic.Lin.ofGood _ _ true q9 true _ _ q124 (Mist.Rule.bridge_lr q10 K false q123 q122)
   have q131 := fun (q126 : Tropic.Good Mist.kit false false q2) => have q127 := (Tropic.Step.prod_sign _ _ q24 q26 rfl _ false (Tropic.Step.of_zero Mist.kit q2 true q126) (@And.left _ _ (@Mist.Abs.basic _ _ _ q15)) :);
     have q128 := (@Iff.mpr (Tropic.Good Mist.kit true true q17) (Tropic.Good Mist.kit true true q26) (Mist.Rule.eq_sign _ _ true q53) q127 :); have q129 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q106 q128 :);
     have q130 := (Mist.Rule.bridge_nn q92 q22 true q93 (Mist.Rule.bridge_nn q22 q19 true q91 q129) :); (Tropic.Step.pos_one _ q130 :)
   have q137 := fun (q132 : Tropic.Good Mist.kit false false q24) => have q133 := (Tropic.Step.prod_sign _ q2 _ q26 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q24 true q132) :);
     have q134 := (@Iff.mpr (Tropic.Good Mist.kit true true q17) (Tropic.Good Mist.kit true true q26) (Mist.Rule.eq_sign _ _ true q53) q133 :); have q135 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q106 q134 :);
     have q136 := (Mist.Rule.bridge_nn q92 q22 true q93 (Mist.Rule.bridge_nn q22 q19 true q91 q135) :); (Tropic.Step.pos_one _ q136 :)
   have q138 := Tropic.Step.prod_nz Mist.kit q2 q24 q26 rfl q131 q137
   have q139 := Tropic.Step.of_zero Mist.kit q28 false (Mist.Rule.log_mul _ _ _ rfl q138)
   have q140 := Tropic.Lin.ofGood Mist.kit q29 true q9 false q28 (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.spot_intro Mist.kit q29 22 q28 49 rfl rfl) q139
   have q141 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20))) q125 (Tropic.Pack.spot (Nat.pow 49 22)) q140
   have q148 := fun (q143 : Tropic.Good Mist.kit true true q2) => have q144 := (Tropic.Step.prod_sign _ _ q24 q26 rfl _ false q143 (@And.left _ _ (@Mist.Abs.basic _ _ _ q15)) :); have q145 := (@Iff.mpr (Tropic.Good Mist.kit true true q17)
     (Tropic.Good Mist.kit true true q26) (Mist.Rule.eq_sign _ _ true q53) q144 :); have q146 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q106 q145 :); have q147 := (Mist.Rule.bridge_nn q92 q22 true q93
     (Mist.Rule.bridge_nn q22 q19 true q91 q146) :); (Tropic.Step.pos_one _ q147 :)
   have q150 := fun (q1 : ¬(K * D)⁻¹ ≤ q2) => have q72 := (fun (q69 : Tropic.Good Mist.kit true true q70) => have q71 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q70) (Tropic.Op.leSub Mist.kit q6 q2) q69 :); (q1 q71 :) :);
     have q80 := (fun (q68 : Tropic.Good Mist.kit false false K) => have q78 := (Tropic.Step.prod_sign _ _ _ q4 rfl _ _ (Tropic.Step.of_zero Mist.kit K true q68) (Classical.byContradiction q77) :); (Mist.Rule.bridge_pn q6 q2 false q72
     (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Iff.mpr q73 q78) :) :); have q84 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit K D q4 rfl q80 q83) :); have q85 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
     (Tropic.spot_intro Mist.kit q29 3 q5 49 rfl rfl) (Tropic.Step.of_zero Mist.kit q5 true q84) :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3))) q85 (Tropic.Pack.spot (Nat.pow 49 11)) q98 :);
     have q142 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q67 _ q99) _ (Tropic.Lin.plus _ _ _ _ _ q117 _ q141) :);
     (Tropic.Lin.finish Mist.kit q29 true q9 true (Tropic.Pack.spot (Nat.pow 49 7)) (@Tropic.spot_intro _ _ 7 _ 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.spot
        (Nat.pow 49 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot (Nat.pow 49 8)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 9)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 19)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 49 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.Pack.spot (Nat.pow 49 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 23))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3))) (Tropic.Pack.spot (Nat.pow 49 11))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20))) (Tropic.Pack.spot
        (Nat.pow 49 22))))) q142 0 (@Tropic.checked _ q29 _ 49 rfl rfl) (Mist.Rule.bridge_s q6 q2 false q72 q148) :)
   exact Classical.byContradiction q150)

variable [Finite σ]

private lemma word (ht : PeakBound w R t)
    {i} (hi : X.Peak w t.base i) (hK : Enough X w K)
    {d : ℕ} (a : Fin d → X.ι) :
    Control w R (∏ r, t.aff i (a r)) (K^d) := by
  simpa using w.gauss_prod Finset.univ (b := fun _ => K)
    (fun r _ => (ht.bound hi (a r)).mono hK.loss)

-- Upstairs word consumes `K` per letter; similarly the downstairs word.
-- The inverse transition costs `(K^6)^(e-1)` when `e = 4^l`; in the
-- downstairs word it does not appear. In both, we also pay the affine
-- pole cost at most `K^2 * D`.
private lemma combine {e : ℕ} (hK : 1 ≤ K) (hD : 1 ≤ D) (he : e ≠ 0)
    (hs : K^7 * D ≤ S) (m n : ℕ) :
    (K^(e*m) * ((K^2*D) * (K^6)^(e-1))^m) *
      (K^n * (K^2*D)^n) ≤ S^(e*m+n) := by
  have hp : 0 < K := one_pos.trans_le hK
  have hp' : 0 < D := one_pos.trans_le hD
  have sp : 0 < S := (by positivity : 0 < K^7 * D).trans_le hs
  have hs₁ : K * (K^2*D) ≤ S := by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : ℝ := Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit K 2) D
                                    let q3 : ℝ := Tropic.Op.mul Mist.kit K q2
                                    let q4 := Real.log q3
                                    let q5 : ℝ := Tropic.Op.sub Mist.kit q4 (Real.log S)
                                    let q6 : ℝ := Tropic.Op.pow Mist.kit K 7
                                    let q7 : ℝ := Tropic.Op.mul Mist.kit q6 D
                                    have q8 := Tropic.spot_intro Mist.kit ({ base := 61, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2))
                                                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)))
                                                                               (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))
                                                                               (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) (Tropic.fork Mist.kit 7 (fun h =>
                                                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4) fun h => q4)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10
                                      (Tropic.fork Mist.kit 9 (fun h => q5) fun h => Real.log S) (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log D))) (Tropic.fork Mist.kit 14
                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 15 (fun h =>
                                      Tropic.Op.sub Mist.kit (Real.log q7) (Real.log S)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log K)) fun h => Real.log
                                      (Tropic.Step.one Mist.kit))))) }) 0 (Real.log (Tropic.Op.pow Mist.kit K 2)) 61 rfl rfl
                                    have q9 := Tropic.spot_intro Mist.kit ({ base := 61, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2))
                                                                               fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)))
                                                                               (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))
                                                                               (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) (Tropic.fork Mist.kit 7 (fun h =>
                                                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4) fun h => q4)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10
                                      (Tropic.fork Mist.kit 9 (fun h => q5) fun h => Real.log S) (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log D))) (Tropic.fork Mist.kit 14
                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 15 (fun h =>
                                      Tropic.Op.sub Mist.kit (Real.log q7) (Real.log S)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log K)) fun h => Real.log
                                      (Tropic.Step.one Mist.kit))))) }) 1 (Real.log K) 61 rfl rfl
                                    have q10 := Tropic.Lin.rscale _ _ _ _ q8 _ _ q9 _ _ (Mist.Rule.log_pow K 2)
                                    have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ (@Tropic.spot_intro _ _ 2 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 61 rfl rfl) rfl
                                    have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q11
                                    have q13 := Tropic.Lin.radd _ _ _ _ q9 _ _ (@Tropic.spot_intro _ _ 5 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 61 rfl rfl) rfl
                                    have q14 := Tropic.spot_intro Mist.kit ({ base := 61, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2))
                                                                                fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)))
                                                                                (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))
                                                                                (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) (Tropic.fork Mist.kit 7 (fun h =>
                                                                                Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4) fun h => q4)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10
                                      (Tropic.fork Mist.kit 9 (fun h => q5) fun h => Real.log S) (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log D))) (Tropic.fork Mist.kit 14
                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 15 (fun h =>
                                      Tropic.Op.sub Mist.kit (Real.log q7) (Real.log S)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log K)) fun h => Real.log
                                      (Tropic.Step.one Mist.kit))))) }) 7 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4) 61 rfl rfl
                                    have q15 := Tropic.spot_intro Mist.kit ({ base := 61, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2))
                                                                                fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)))
                                                                                (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))
                                                                                (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) (Tropic.fork Mist.kit 7 (fun h =>
                                                                                Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4) fun h => q4)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10
                                      (Tropic.fork Mist.kit 9 (fun h => q5) fun h => Real.log S) (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log D))) (Tropic.fork Mist.kit 14
                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 15 (fun h =>
                                      Tropic.Op.sub Mist.kit (Real.log q7) (Real.log S)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log K)) fun h => Real.log
                                      (Tropic.Step.one Mist.kit))))) }) 8 q4 61 rfl rfl
                                    have q16 := Tropic.spot_intro Mist.kit ({ base := 61, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2))
                                                                                fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)))
                                                                                (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))
                                                                                (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) (Tropic.fork Mist.kit 7 (fun h =>
                                                                                Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4) fun h => q4)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10
                                      (Tropic.fork Mist.kit 9 (fun h => q5) fun h => Real.log S) (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log D))) (Tropic.fork Mist.kit 14
                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 15 (fun h =>
                                      Tropic.Op.sub Mist.kit (Real.log q7) (Real.log S)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log K)) fun h => Real.log
                                      (Tropic.Step.one Mist.kit))))) }) 6 (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) 61 rfl rfl
                                    have q17 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4
                                    have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17)
                                    have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 4 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 61 rfl rfl) _ _
                                      (@Tropic.spot_intro _ _ 3 _ 61 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ (Tropic.Lin.rzPlus _ _ _ q13 _ q18)
                                    have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 11 _ 61 rfl rfl) _ _ q9 1 7 (@Mist.Rule.log_pow K 7)) _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _
                                      (@Tropic.spot_intro _ _ 11 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ _ 12 _ 61 rfl rfl) rfl))
                                    have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 q5 61 rfl rfl) _ _ (@Tropic.spot_intro _ _ 10 _ 61 rfl rfl) _ _ q15 (Tropic.Op.subRow Mist.kit q4 (Real.log S))
                                    have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q20
                                    have q23 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log S)
                                    have q24 := Tropic.spot_intro Mist.kit ({ base := 61, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2))
                                                                                fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)))
                                                                                (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))
                                                                                (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) (Tropic.fork Mist.kit 7 (fun h =>
                                                                                Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4) fun h => q4)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10
                                      (Tropic.fork Mist.kit 9 (fun h => q5) fun h => Real.log S) (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log D))) (Tropic.fork Mist.kit 14
                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 15 (fun h =>
                                      Tropic.Op.sub Mist.kit (Real.log q7) (Real.log S)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log K)) fun h => Real.log
                                      (Tropic.Step.one Mist.kit))))) }) 15 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log S)) 61 rfl rfl
                                    have q25 := Tropic.spot_intro Mist.kit ({ base := 61, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2))
                                                                                fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)))
                                                                                (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))
                                                                                (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) (Tropic.fork Mist.kit 7 (fun h =>
                                                                                Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4) fun h => q4)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10
                                      (Tropic.fork Mist.kit 9 (fun h => q5) fun h => Real.log S) (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log D))) (Tropic.fork Mist.kit 14
                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 15 (fun h =>
                                      Tropic.Op.sub Mist.kit (Real.log q7) (Real.log S)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log K)) fun h => Real.log
                                      (Tropic.Step.one Mist.kit))))) }) 10 (Real.log S) 61 rfl rfl
                                    have q26 := Tropic.spot_intro Mist.kit ({ base := 61, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2))
                                                                                fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)))
                                                                                (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))
                                                                                (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) (Tropic.fork Mist.kit 7 (fun h =>
                                                                                Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4) fun h => q4)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10
                                      (Tropic.fork Mist.kit 9 (fun h => q5) fun h => Real.log S) (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log D))) (Tropic.fork Mist.kit 14
                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 15 (fun h =>
                                      Tropic.Op.sub Mist.kit (Real.log q7) (Real.log S)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log K)) fun h => Real.log
                                      (Tropic.Step.one Mist.kit))))) }) 14 (Real.log q7) 61 rfl rfl
                                    have q27 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log K)
                                    have q28 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 16 _ 61 rfl rfl) _ _ q9 _ _ (@Tropic.spot_intro _ _ 17 _ 61 rfl rfl) q27
                                    have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ q26 q23) _ (Tropic.Lin.rzTimes _ _ _ q28 4)
                                    have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 13 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ _ 14 _ 61 rfl rfl) _ _ (@Tropic.spot_intro _ _ 12 _ 61 rfl rfl)
                                      (@Tropic.Op.subRow _ _ _)) _ q29
                                    have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q12 _ q19) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q30)
                                    have q38 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) K
                                    have q39 := @Iff.mp (1 ≤ K) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) K)) q38 hK
                                    have q42 := fun (q37 : ¬Tropic.Good Mist.kit true false q6) => have q40 := (Iff.mp (Tropic.Step.pow_odd Mist.kit K q6 3 rfl true) (Tropic.Step.sign_cover _ _ q37) :); have q41 := (Mist.Rule.bridge_nn
                                      (Tropic.Step.one Mist.kit) K true q39 q40 :); (Tropic.Step.pos_one _ q41 :)
                                    have q44 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) D
                                    have q45 := @Iff.mp (1 ≤ D) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) D)) q44 hD
                                    have q47 := fun (q43 : ¬Tropic.Good Mist.kit true false D) => have q46 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) D true q45 (Tropic.Step.sign_cover _ _ q43) :); (Tropic.Step.pos_one _ q46 :)
                                    have q48 := Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q42) (Classical.byContradiction q47)
                                    have q49 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 S)) (Tropic.Op.leSub Mist.kit q7 S) hs
                                    have q50 := fun (q36 : ¬Tropic.Good Mist.kit true false S) => Mist.Rule.bridge_np q7 S true q49 q36 q48
                                    have q55 := Tropic.spot_intro Mist.kit ({ base := 61, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2))
                                                                                fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)))
                                                                                (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))
                                                                                (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) (Tropic.fork Mist.kit 7 (fun h =>
                                                                                Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4) fun h => q4)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10
                                      (Tropic.fork Mist.kit 9 (fun h => q5) fun h => Real.log S) (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log D))) (Tropic.fork Mist.kit 14
                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 15 (fun h =>
                                      Tropic.Op.sub Mist.kit (Real.log q7) (Real.log S)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log K)) fun h => Real.log
                                      (Tropic.Step.one Mist.kit))))) }) 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q2)) 61 rfl rfl
                                    have q60 := fun (q56 : Tropic.Good Mist.kit false false K) => have q57 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false K)
                                      (Tropic.Step.pow_zero_link Mist.kit K q6 6 rfl) q56 :); have q58 := (Iff.mp (Tropic.Step.pow_odd Mist.kit K q6 3 rfl true) (Tropic.Step.of_zero Mist.kit q6 true q57) :); have q59 := (Mist.Rule.bridge_nn
                                      (Tropic.Step.one Mist.kit) K true q39 q58 :); (Tropic.Step.pos_one _ q59 :)
                                    have q68 := fun (q65 : Tropic.Good Mist.kit false false q6) => have q66 := (Iff.mp (Tropic.Step.pow_odd Mist.kit K q6 3 rfl true) (Tropic.Step.of_zero Mist.kit q6 true q65) :);
                                      have q67 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) K true q39 q66 :); (Tropic.Step.pos_one _ q67 :)
                                    have q76 := Tropic.spot_intro Mist.kit ({ base := 61, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2))
                                                                                fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)))
                                                                                (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))
                                                                                (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) (Tropic.fork Mist.kit 7 (fun h =>
                                                                                Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4) fun h => q4)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10
                                      (Tropic.fork Mist.kit 9 (fun h => q5) fun h => Real.log S) (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log D))) (Tropic.fork Mist.kit 14
                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 15 (fun h =>
                                      Tropic.Op.sub Mist.kit (Real.log q7) (Real.log S)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log K)) fun h => Real.log
                                      (Tropic.Step.one Mist.kit))))) }) 13 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)) (Real.log q7)) 61 rfl rfl
                                    have q82 := Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) K false q39 (Tropic.Step.pos_one Mist.kit)
                                    have q83 := Tropic.spot_intro Mist.kit ({ base := 61, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2))
                                                                                fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)))
                                                                                (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))
                                                                                (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) (Tropic.fork Mist.kit 7 (fun h =>
                                                                                Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4) fun h => q4)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10
                                      (Tropic.fork Mist.kit 9 (fun h => q5) fun h => Real.log S) (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log D))) (Tropic.fork Mist.kit 14
                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 15 (fun h =>
                                      Tropic.Op.sub Mist.kit (Real.log q7) (Real.log S)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log K)) fun h => Real.log
                                      (Tropic.Step.one Mist.kit))))) }) 16 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log K)) 61 rfl rfl
                                    have q84 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 16))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q83 q82) 4
                                    have q85 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
                                    have q86 := Tropic.spot_intro Mist.kit ({ base := 61, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2))
                                                                                fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)))
                                                                                (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))
                                                                                (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) (Tropic.fork Mist.kit 7 (fun h =>
                                                                                Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4) fun h => q4)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10
                                      (Tropic.fork Mist.kit 9 (fun h => q5) fun h => Real.log S) (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log D))) (Tropic.fork Mist.kit 14
                                      (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 15 (fun h =>
                                      Tropic.Op.sub Mist.kit (Real.log q7) (Real.log S)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log K)) fun h => Real.log
                                      (Tropic.Step.one Mist.kit))))) }) 17 (Real.log (Tropic.Step.one Mist.kit)) 61 rfl rfl
                                    have q87 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 61 17)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q86 q85) 4
                                    have q94 := fun (q1 : (¬K * (K ^ 2 * D) ≤ S :)) => have q35 := (fun (q33 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 S)) => have q34 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                      (Tropic.Op.sub Mist.kit q3 S)) (Tropic.Op.leSub Mist.kit q3 S) q33 :); (q1 q34 :) :); have q53 := (fun (q32 : Tropic.Good Mist.kit false false q2) => have q51 := (Tropic.Step.prod_sign _ _ _ q3 rfl _ _
                                      (@Iff.mp _ _ (@Tropic.Step.pow_odd _ K q6 3 rfl _) (Classical.byContradiction q42)) (Tropic.Step.of_zero Mist.kit q2 true q32) :); (Mist.Rule.bridge_pn q3 S false q35
                                      (Classical.byContradiction q50) q51 :) :); have q54 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))
                                      (Real.log q2)) false (Mist.Rule.log_mul _ _ _ rfl q53) :); have q61 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit K q2 q3 rfl q60 q53) :); have q62 := (Tropic.Step.of_zero Mist.kit
                                      (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4) false q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 61 4))
                                      (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q55 q54) (Tropic.Pack.spot (Nat.pow 61 7)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q14 q62) :); have q64 := (Tropic.Lin.plus _ _ _ _ _
                                      (Tropic.Lin.ofZero _ _ true q5 _ q31) _ q63 :); have q73 := (fun (q69 : Tropic.Good Mist.kit false false D) => have q70 := (Tropic.Step.prod_right _ _ _ _ (@Eq.refl ℝ q2) q69 :);
                                      have q71 := (Tropic.Step.prod_sign _ _ _ q3 rfl _ _ (@Iff.mp _ _ (@Tropic.Step.pow_odd _ K q6 3 rfl _) (Classical.byContradiction q42)) (Tropic.Step.of_zero Mist.kit q2 true q70) :);
                                      (Mist.Rule.bridge_pn q3 S false q35 (Classical.byContradiction q50) q71 :) :); have q74 := (Tropic.Step.prod_nz Mist.kit q6 D q7 (@Eq.refl ℝ q7) q68 q73 :); have q75 := (Tropic.Step.of_zero Mist.kit
                                      (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)) (Real.log q7)) true (Mist.Rule.log_mul _ _ _ rfl q74) :); have q79 := (fun (q77 : Tropic.Good Mist.kit true true q7) =>
                                      Tropic.Step.prod_nz Mist.kit q6 D q7 (@Eq.refl ℝ q7) q68 q73 (Tropic.Step.sign_zero _ _ q48 q77) :); have q80 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q24 (Mist.Rule.bridge_lr q7 S false q49 q79) :);
                                      have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 13))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q76 q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 15))) q80 :);
                                      have q88 := (Tropic.Lin.plus _ _ _ _ _ q81 _ (Tropic.Lin.plus _ _ _ _ _ q87 _ q84) :); have q92 := (fun (q89 : Tropic.Good Mist.kit true true S) => have q90 := (Tropic.Step.sign_zero _ _ q48
                                      (Mist.Rule.bridge_nn q7 S true q49 q89) :); (Tropic.Step.prod_nz Mist.kit q6 D q7 (@Eq.refl ℝ q7) q68 q73 q90 :) :);
                                      (Tropic.Lin.finish Mist.kit ({ base := 61, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h =>
                                                                       Real.log K) (Tropic.fork Mist.kit 2 (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))) (Tropic.fork Mist.kit 5
                                                                       (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q2)) fun h =>
                                                                       Real.log q2) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit
                                                                       (Tropic.Op.add Mist.kit (Real.log K) (Real.log q2)) q4) fun h => q4)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q5) fun h =>
                                         Real.log S) (Tropic.fork Mist.kit 11 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log D))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h =>
                                         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log S))
                                         (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log K)) fun h => Real.log (Tropic.Step.one Mist.kit))))) }) true q5 true (Tropic.Pack.spot
                                         (Nat.pow 61 9)) (@Tropic.spot_intro _ _ 9 _ 61 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 61 0)) (Tropic.Pack.spot (Nat.pow 61 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 61 4)) (Tropic.Pack.spot (Nat.pow 61 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 1))
                                         (Tropic.Pack.spot (Nat.pow 61 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 7)) (Tropic.Pack.spot
                                         (Nat.pow 61 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 6)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 9))
                                         (Tropic.Pack.spot (Nat.pow 61 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 11)) 1)
                                         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 1)) 7))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 11)) (Tropic.Pack.spot (Nat.pow 61 2)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 13)) (Tropic.Pack.spot (Nat.pow 61 14)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 15)) (Tropic.Pack.spot (Nat.pow 61 10))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 61 14)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 16)) (Tropic.Pack.spot (Nat.pow 61 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 61 17)))) 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 4)) (Tropic.Pack.spot (Nat.pow 61 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 61 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 15)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 17)) 4) (Tropic.Pack.times (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 61 16))) 4)))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q88) 0 (@Tropic.checked _ _ _ 61 rfl rfl) (Mist.Rule.bridge_s q3 S false q35 q92) :)
                                    exact Classical.byContradiction q94)
  have hs₂ : K * K^6 ≤ S := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 : ℝ := Tropic.Op.mul Mist.kit K (Tropic.Op.pow Mist.kit K 6)
                                let q3 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log S)
                                let q4 : ℝ := Tropic.Op.pow Mist.kit K 7
                                let q5 : ℝ := Tropic.Op.mul Mist.kit q4 D
                                let q6 : ℝ := Tropic.Step.one Mist.kit
                                have q7 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 1
                                                                           (fun h => Real.log K) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6)))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                           (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)) fun h => Real.log q2)
                                                                           (Tropic.fork Mist.kit 5 (fun h => q3) fun h => Real.log S))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h =>
                                  Real.log D) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5)))
                                  (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log S)) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                                  (Real.log D)) fun h => Real.log q6))) }) 0 (Real.log (Tropic.Op.pow Mist.kit K 6)) 43 rfl rfl
                                have q8 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 1
                                                                           (fun h => Real.log K) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6)))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                           (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)) fun h => Real.log q2)
                                                                           (Tropic.fork Mist.kit 5 (fun h => q3) fun h => Real.log S))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h =>
                                  Real.log D) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5)))
                                  (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log S)) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                                  (Real.log D)) fun h => Real.log q6))) }) 1 (Real.log K) 43 rfl rfl
                                have q9 := Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ (Mist.Rule.log_pow K 6)
                                have q10 := Tropic.Lin.radd _ _ _ _ q8 _ _ q7 _ _ (@Tropic.spot_intro _ _ 2 _ 43 rfl rfl) rfl
                                have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                                have q12 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)
                                have q13 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 1
                                                                            (fun h => Real.log K) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6)))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                            (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)) fun h => Real.log q2)
                                                                            (Tropic.fork Mist.kit 5 (fun h => q3) fun h => Real.log S))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q4)
                                  fun h => Real.log D) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5)))
                                  (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log S)) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                                  (Real.log D)) fun h => Real.log q6))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)) 43 rfl rfl
                                have q14 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 1
                                                                            (fun h => Real.log K) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6)))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                            (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)) fun h => Real.log q2)
                                                                            (Tropic.fork Mist.kit 5 (fun h => q3) fun h => Real.log S))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q4)
                                  fun h => Real.log D) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5)))
                                  (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log S)) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                                  (Real.log D)) fun h => Real.log q6))) }) 4 (Real.log q2) 43 rfl rfl
                                have q15 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 1
                                                                            (fun h => Real.log K) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6)))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                            (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)) fun h => Real.log q2)
                                                                            (Tropic.fork Mist.kit 5 (fun h => q3) fun h => Real.log S))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q4)
                                  fun h => Real.log D) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5)))
                                  (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log S)) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                                  (Real.log D)) fun h => Real.log q6))) }) 2 (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) 43 rfl rfl
                                have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q12)
                                have q17 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log S)
                                have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 q3 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 43 rfl rfl) _ _ q14 q17
                                have q19 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 43 rfl rfl) _ _ q8 1 7 (@Mist.Rule.log_pow K 7)) _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _
                                  (@Tropic.spot_intro _ _ 7 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 8 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 9 _ 43 rfl rfl) rfl))
                                have q21 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5)
                                have q22 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 1
                                                                            (fun h => Real.log K) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6)))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                            (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)) fun h => Real.log q2)
                                                                            (Tropic.fork Mist.kit 5 (fun h => q3) fun h => Real.log S))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q4)
                                  fun h => Real.log D) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5)))
                                  (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log S)) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                                  (Real.log D)) fun h => Real.log q6))) }) 10 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5)) 43 rfl rfl
                                have q23 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 1
                                                                            (fun h => Real.log K) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6)))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                            (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)) fun h => Real.log q2)
                                                                            (Tropic.fork Mist.kit 5 (fun h => q3) fun h => Real.log S))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q4)
                                  fun h => Real.log D) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5)))
                                  (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log S)) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                                  (Real.log D)) fun h => Real.log q6))) }) 11 (Real.log q5) 43 rfl rfl
                                have q24 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 1
                                                                            (fun h => Real.log K) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6)))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                            (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)) fun h => Real.log q2)
                                                                            (Tropic.fork Mist.kit 5 (fun h => q3) fun h => Real.log S))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q4)
                                  fun h => Real.log D) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5)))
                                  (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log S)) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                                  (Real.log D)) fun h => Real.log q6))) }) 9 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) 43 rfl rfl
                                have q25 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log S)
                                have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 12 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 43 rfl rfl) _ _ q23 q25
                                have q27 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log D)
                                have q28 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 1
                                                                            (fun h => Real.log K) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6)))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                            (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)) fun h => Real.log q2)
                                                                            (Tropic.fork Mist.kit 5 (fun h => q3) fun h => Real.log S))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q4)
                                  fun h => Real.log D) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5)))
                                  (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log S)) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                                  (Real.log D)) fun h => Real.log q6))) }) 13 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log D)) 43 rfl rfl
                                have q29 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 1
                                                                            (fun h => Real.log K) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6)))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                            (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)) fun h => Real.log q2)
                                                                            (Tropic.fork Mist.kit 5 (fun h => q3) fun h => Real.log S))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q4)
                                  fun h => Real.log D) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5)))
                                  (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log S)) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                                  (Real.log D)) fun h => Real.log q6))) }) 8 (Real.log D) 43 rfl rfl
                                have q30 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 1
                                                                            (fun h => Real.log K) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6)))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                            (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)) fun h => Real.log q2)
                                                                            (Tropic.fork Mist.kit 5 (fun h => q3) fun h => Real.log S))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q4)
                                  fun h => Real.log D) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5)))
                                  (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log S)) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                                  (Real.log D)) fun h => Real.log q6))) }) 14 (Real.log q6) 43 rfl rfl
                                have q31 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q30 q27)
                                have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q24 q21) _ q31
                                have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q11 _ q19) _ (Tropic.Lin.rzPlus _ _ _ q20 _ q32)
                                have q37 := @Iff.mp (1 ≤ K) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 K)) (Tropic.Op.leSub Mist.kit q6 K) hK
                                have q39 := fun (q34 : Tropic.Good Mist.kit false false K) => have q35 := (@Iff.mpr (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false K)
                                  (Tropic.Step.pow_zero_link Mist.kit K q4 6 rfl) q34 :); have q36 := (Iff.mp (Tropic.Step.pow_odd Mist.kit K q4 3 rfl true) (Tropic.Step.of_zero Mist.kit q4 true q35) :);
                                  (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q6 K true q37 q36) :)
                                have q41 := Tropic.Step.pow_zero_link Mist.kit K (Tropic.Op.pow Mist.kit K 6) 5 rfl
                                have q46 := fun (q40 : Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit K 6)) => have q42 := (@Iff.mp (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit K 6))
                                  (Tropic.Good Mist.kit false false K) q41 q40 :); have q43 := (@Iff.mpr (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false K) (Tropic.Step.pow_zero_link Mist.kit K q4 6 rfl) q42 :);
                                  have q44 := (Iff.mp (Tropic.Step.pow_odd Mist.kit K q4 3 rfl true) (Tropic.Step.of_zero Mist.kit q4 true q43) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q6 K true q37 q44) :)
                                have q47 := Tropic.Step.prod_nz Mist.kit K (Tropic.Op.pow Mist.kit K 6) q2 (@Eq.refl ℝ q2) q39 q46
                                have q48 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)) false (Mist.Rule.log_mul _ _ _ rfl q47)
                                have q52 := fun (q49 : Tropic.Good Mist.kit false false q4) => have q50 := (Iff.mp (Tropic.Step.pow_odd Mist.kit K q4 3 rfl true) (Tropic.Step.of_zero Mist.kit q4 true q49) :);
                                  (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q6 K true q37 q50) :)
                                have q54 := @Iff.mp (1 ≤ D) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 D)) (Tropic.Op.leSub Mist.kit q6 D) hD
                                have q56 := fun (q53 : Tropic.Good Mist.kit false false D) => have q55 := (Mist.Rule.bridge_nn q6 D true q54 (Tropic.Step.of_zero Mist.kit D true q53) :); (Tropic.Step.pos_one _ q55 :)
                                have q57 := Tropic.Step.prod_nz Mist.kit q4 D q5 (@Eq.refl ℝ q5) q52 q56
                                have q58 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5)) true (Mist.Rule.log_mul _ _ _ rfl q57)
                                have q59 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q13 q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))
                                  (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q22 q58)
                                have q60 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q33) _ q59
                                have q65 := fun (q62 : ¬Tropic.Good Mist.kit true false q4) => have q63 := (Iff.mp (Tropic.Step.pow_odd Mist.kit K q4 3 rfl true) (Tropic.Step.sign_cover _ _ q62) :);
                                  (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q6 K true q37 q63) :)
                                have q68 := fun (q66 : ¬Tropic.Good Mist.kit true false D) => have q67 := (Mist.Rule.bridge_nn q6 D true q54 (Tropic.Step.sign_cover _ _ q66) :); (Tropic.Step.pos_one _ q67 :)
                                have q69 := Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q65) (Classical.byContradiction q68)
                                have q71 := fun (q61 : Tropic.Good Mist.kit true true q5) => Tropic.Step.prod_nz Mist.kit q4 D q5 (@Eq.refl ℝ q5) q52 q56 (Tropic.Step.sign_zero _ _ q69 q61)
                                have q72 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 S)) (Tropic.Op.leSub Mist.kit q5 S) hs
                                have q73 := Tropic.spot_intro Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 1
                                                                            (fun h => Real.log K) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6)))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                            (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)) fun h => Real.log q2)
                                                                            (Tropic.fork Mist.kit 5 (fun h => q3) fun h => Real.log S))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q4)
                                  fun h => Real.log D) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5)))
                                  (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log S)) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                                  (Real.log D)) fun h => Real.log q6))) }) 12 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log S)) 43 rfl rfl
                                have q74 := Tropic.Lin.ofGood _ _ true q3 true _ _ q73 (Mist.Rule.bridge_lr q5 S false q72 q71)
                                have q75 := Tropic.Step.of_zero Mist.kit (Real.log q6) false Real.log_one
                                have q76 := Mist.Rule.bridge_lr q6 D false q54 (Tropic.Step.pos_one Mist.kit)
                                have q77 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q30 q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13)))
                                  (Tropic.Lin.ofGood _ _ true q3 true _ _ q28 q76)
                                have q78 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) q74 _ q77
                                have q85 := fun (q82 : Tropic.Good Mist.kit true true S) => have q83 := (Tropic.Step.sign_zero _ _ q69 (Mist.Rule.bridge_nn q5 S true q72 q82) :);
                                  (Tropic.Step.prod_nz Mist.kit q4 D q5 (@Eq.refl ℝ q5) q52 q56 q83 :)
                                have q87 := fun (q1 : (¬K * K ^ 6 ≤ S :)) => have q81 := (fun (q79 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 S)) => have q80 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                  (Tropic.Op.sub Mist.kit q2 S)) (Tropic.Op.leSub Mist.kit q2 S) q79 :); (q1 q80 :) :);
                                  (Tropic.Lin.finish Mist.kit ({ base := 43, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 6)) (Tropic.fork Mist.kit 1 (fun h =>
                                                                   Real.log K) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6)))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h =>
                                                                   Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log (Tropic.Op.pow Mist.kit K 6))) (Real.log q2)) fun h => Real.log q2) (Tropic.fork Mist.kit 5 (fun h =>
                                                                   q3) fun h => Real.log S))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q4) fun h => Real.log D) (Tropic.fork Mist.kit 9
                                     (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log D)) (Real.log q5))) (Tropic.fork Mist.kit 12
                                     (Tropic.fork Mist.kit 11 (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log S)) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log D)) fun h =>
                                     Real.log q6))) }) true q3 true (Tropic.Pack.spot (Nat.pow 43 5)) (@Tropic.spot_intro _ _ 5 _ 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 6)))) (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 43 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 7))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7))
                                     (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot
                                     (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 6)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 43 14)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13)))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q78) 0 (@Tropic.checked _ _ _ 43 rfl rfl)
                                     (Mist.Rule.bridge_s q2 S false q81 q85) :)
                                exact Classical.byContradiction q87)
  rw [pow_add, pow_mul, pow_mul, ← mul_pow _ _ m, ← mul_pow _ _ n]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ m)
    (pow_le_pow_left₀ (by positivity) hs₁ n) (by positivity) (by positivity)
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  rw [pow_succ' K e, pow_succ' S e, Nat.succ_sub_one,
    mul_mul_mul_comm K, ← mul_pow _ _ e]
  exact mul_le_mul hs₁ (pow_le_pow_left₀ (by positivity) hs₂ e) (by positivity) sp.le

variable [MetricKit] [X.Standard] [X.Algebraic]

private lemma inv_affinePole (ht : PeakBound w R t)
    {i} (hi : X.Peak w t.base i) (hK : Enough X w K)
    (hp : Pole X F b) (hb : Budget X b t.base w D)
    (hs : R * (K^6 * D) ≤ S) :
    Control w S (affinePole b t i)⁻¹ (K^2*D) := by
  have hc : Control w R (affinePole b t i) (K^3) := by
    refine (w.gauss_sum Finset.univ (sq_nonneg K) ?_).mono ?_
    · intro j _
      exact ((w.gauss_C _ _).mul (ht.bound hi j)).mono
        (by (set_option backward.isDefEq.respectTransparency false in
             rename_i qi1 qi2 qi3 _
             let q2 := DFunLike.coe (World.v w) (b j)
             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
             let q4 := World.loss w 2
             let q5 : ℝ := Tropic.Op.mul Mist.kit q2 q4
             let q6 := Real.log q5
             let q7 : ℝ := Tropic.Op.pow Mist.kit K 2
             let q8 : ℝ := Tropic.Op.sub Mist.kit q6 (Real.log q7)
             let q9 := (baseSlack X).toFun w
             have q10 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h =>
                                                         Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6)
                                                         (Tropic.fork Mist.kit 4 (fun h => q6) fun h => Real.log q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log K) (Tropic.fork Mist.kit 7 (fun h => q8) fun h =>
               Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9))) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log K)) fun h => Tropic.Op.sub Mist.kit
               (Real.log q4) (Real.log K)))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6) 27 rfl rfl
             have q11 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h =>
                                                         Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6)
                                                         (Tropic.fork Mist.kit 4 (fun h => q6) fun h => Real.log q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log K) (Tropic.fork Mist.kit 7 (fun h => q8) fun h =>
               Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9))) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log K)) fun h => Tropic.Op.sub Mist.kit
               (Real.log q4) (Real.log K)))) }) 4 q6 27 rfl rfl
             have q12 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h =>
                                                         Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6)
                                                         (Tropic.fork Mist.kit 4 (fun h => q6) fun h => Real.log q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log K) (Tropic.fork Mist.kit 7 (fun h => q8) fun h =>
               Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9))) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log K)) fun h => Tropic.Op.sub Mist.kit
               (Real.log q4) (Real.log K)))) }) 2 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) 27 rfl rfl
             have q13 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6
             have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q13)
             have q15 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h =>
                                                         Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6)
                                                         (Tropic.fork Mist.kit 4 (fun h => q6) fun h => Real.log q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log K) (Tropic.fork Mist.kit 7 (fun h => q8) fun h =>
               Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9))) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log K)) fun h => Tropic.Op.sub Mist.kit
               (Real.log q4) (Real.log K)))) }) 5 (Real.log q7) 27 rfl rfl
             have q16 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h =>
                                                         Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6)
                                                         (Tropic.fork Mist.kit 4 (fun h => q6) fun h => Real.log q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log K) (Tropic.fork Mist.kit 7 (fun h => q8) fun h =>
               Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9))) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log K)) fun h => Tropic.Op.sub Mist.kit
               (Real.log q4) (Real.log K)))) }) 6 (Real.log K) 27 rfl rfl
             have q17 := Tropic.Lin.rscale _ _ _ _ q15 _ _ q16 _ _ (Mist.Rule.log_pow K 2)
             have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) rfl) _
               (Tropic.Lin.rzPlus _ _ _ q14 _ q17)
             have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 7 q8 27 rfl rfl) _ _ q15 _ _ q11 (Tropic.Op.subRow Mist.kit q6 (Real.log q7))
             have q20 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q9)
             have q21 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h =>
                                                         Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6)
                                                         (Tropic.fork Mist.kit 4 (fun h => q6) fun h => Real.log q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log K) (Tropic.fork Mist.kit 7 (fun h => q8) fun h =>
               Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9))) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log K)) fun h => Tropic.Op.sub Mist.kit
               (Real.log q4) (Real.log K)))) }) 8 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) 27 rfl rfl
             have q22 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h =>
                                                         Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6)
                                                         (Tropic.fork Mist.kit 4 (fun h => q6) fun h => Real.log q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log K) (Tropic.fork Mist.kit 7 (fun h => q8) fun h =>
               Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9))) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log K)) fun h => Tropic.Op.sub Mist.kit
               (Real.log q4) (Real.log K)))) }) 9 (Real.log q9) 27 rfl rfl
             have q23 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h =>
                                                         Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6)
                                                         (Tropic.fork Mist.kit 4 (fun h => q6) fun h => Real.log q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log K) (Tropic.fork Mist.kit 7 (fun h => q8) fun h =>
               Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9))) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log K)) fun h => Tropic.Op.sub Mist.kit
               (Real.log q4) (Real.log K)))) }) 0 (Real.log q2) 27 rfl rfl
             have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ (Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ q23 q20)
             have q25 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log K)
             have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 10 _ 27 rfl rfl) _ _ q16 _ _ q22 q25
             have q27 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log K)
             have q28 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 11 _ 27 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) q27
             have q29 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28)
             have q30 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q29)
             have q53 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q9)) (Tropic.Op.leSub Mist.kit q2 q9) (@Pole.bound_base _ _ _ qi1 qi2 qi3 hp w j)
             have q59 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 K)) (Tropic.Op.leSub Mist.kit q9 K) (Enough.base hK)
             have q60 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h =>
                                                         Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6)
                                                         (Tropic.fork Mist.kit 4 (fun h => q6) fun h => Real.log q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log K) (Tropic.fork Mist.kit 7 (fun h => q8) fun h =>
               Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9))) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log K)) fun h => Tropic.Op.sub Mist.kit
               (Real.log q4) (Real.log K)))) }) 10 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log K)) 27 rfl rfl
             have q66 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 K)) (Tropic.Op.leSub Mist.kit q4 K) (Enough.loss hK)
             have q67 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h =>
                                                         Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6)
                                                         (Tropic.fork Mist.kit 4 (fun h => q6) fun h => Real.log q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log K) (Tropic.fork Mist.kit 7 (fun h => q8) fun h =>
               Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9))) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log K)) fun h => Tropic.Op.sub Mist.kit
               (Real.log q4) (Real.log K)))) }) 11 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)) 27 rfl rfl
             have q79 := fun (q1 : (¬q2 * q4 ≤ K ^ 2 :)) => have q34 := (fun (q32 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q7)) => have q33 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q7))
               (Tropic.Op.leSub Mist.kit q5 q7) q32 :); (q1 q33 :) :); have q38 := (fun (q35 : ¬Tropic.Good Mist.kit true false q4) => have q36 := (Tropic.Step.prod_sign Mist.kit q2 q4 q5 rfl false true (@And.left _ _
               (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.sign_cover _ _ q35) :); (Mist.Rule.bridge_pn q5 q7 false q34 (Tropic.Step.pow_even Mist.kit K q7 1 rfl) q36 :) :); have q41 := (fun (q31 : Tropic.Good Mist.kit false false q2) =>
               have q39 := (Tropic.Step.prod_sign _ _ _ q5 rfl _ _ (Tropic.Step.of_zero Mist.kit q2 true q31) (Classical.byContradiction q38) :); (Mist.Rule.bridge_pn q5 q7 false q34 (Tropic.Step.pow_even Mist.kit K q7 1 rfl) q39 :) :);
               have q45 := (fun (q42 : Tropic.Good Mist.kit false false q4) => have q43 := (Tropic.Step.prod_sign _ q2 _ q5 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q4 true q42) :);
               (Mist.Rule.bridge_pn q5 q7 false q34 (Tropic.Step.pow_even Mist.kit K q7 1 rfl) q43 :) :); have q46 := (Tropic.Step.prod_nz Mist.kit q2 q4 q5 rfl q41 q45 :); have q47 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
               (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6) false (Mist.Rule.log_mul _ _ _ rfl q46) :); have q48 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q10 q47) :);
               have q52 := (fun (q49 : Tropic.Good Mist.kit true true q2) => have q50 := (Tropic.Step.prod_sign _ _ _ q5 rfl _ _ q49 (Classical.byContradiction q38) :); (Mist.Rule.bridge_pn q5 q7 false q34
               (Tropic.Step.pow_even Mist.kit K q7 1 rfl) q50 :) :); have q54 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q21 (Mist.Rule.bridge_lr q2 q9 false q53 q52) :); have q58 := (fun (q55 : Tropic.Good Mist.kit true true q9) =>
               have q56 := (Tropic.Step.prod_sign Mist.kit q2 q4 q5 (@Eq.refl ℝ q5) true false (Mist.Rule.bridge_nn q2 q9 true q53 q55) (Classical.byContradiction q38) :); (Mist.Rule.bridge_pn q5 q7 false q34
               (Tropic.Step.pow_even Mist.kit K q7 1 rfl) q56 :) :); have q61 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q60 (Mist.Rule.bridge_lr q9 K false q59 q58) :); have q65 := (fun (q62 : Tropic.Good Mist.kit true true q4) =>
               have q63 := (Tropic.Step.prod_sign _ q2 _ q5 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q62 :); (Mist.Rule.bridge_pn q5 q7 false q34 (Tropic.Step.pow_even Mist.kit K q7 1 rfl) q63 :) :);
               have q68 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q67 (Mist.Rule.bridge_lr q4 K false q66 q65) :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q61 (Tropic.Pack.swap
               (Tropic.Pack.spot (Nat.pow 27 11))) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q54 _ q69 :); have q77 := (fun (q71 : Tropic.Good Mist.kit true true q7) =>
               have q72 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit K q7 1 rfl) q71 :); have q73 := (@Iff.mp (Tropic.Good Mist.kit false false q7) (Tropic.Good Mist.kit false false K)
               (Tropic.Step.pow_zero_link Mist.kit K q7 1 rfl) q72 :); have q74 := (Mist.Rule.bridge_nn q4 K true q66 (Tropic.Step.of_zero Mist.kit K true q73) :); have q75 := (Tropic.Step.prod_sign Mist.kit q2 q4 q5 rfl false true
               (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q74 :); (Mist.Rule.bridge_pn q5 q7 false q34 (Tropic.Step.pow_even Mist.kit K q7 1 rfl) q75 :) :);
               (Tropic.Lin.finish Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                (Real.log q2) (Real.log q4))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q4)) q6) (Tropic.fork Mist.kit 4 (fun h => q6) fun h =>
                                                Real.log q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log K) (Tropic.fork Mist.kit 7 (fun h => q8) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)))
                  (Tropic.fork Mist.kit 9 (fun h => Real.log q9) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log K)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log K)))) }) true q8 true
                  (Tropic.Pack.spot (Nat.pow 27 7)) (@Tropic.spot_intro _ _ 7 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                  (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot
                  (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                  (Nat.pow 27 6)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                  (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))))) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.plus
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q70) 0 (@Tropic.checked _ _ _ 27 rfl rfl)
                  (Mist.Rule.bridge_s q5 q7 false q34 q77) :)
             exact Classical.byContradiction q79))
    · rw [Finset.card_univ]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := World.loss w (Nat.cast (Fintype.card X.ι))
       let q3 : ℝ := Tropic.Op.mul Mist.kit q2 (Tropic.Op.pow Mist.kit K 2)
       let q4 := Real.log q3
       let q5 : ℝ := Tropic.Op.pow Mist.kit K 3
       let q6 : ℝ := Tropic.Op.sub Mist.kit q4 (Real.log q5)
       have q7 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K) (Tropic.fork Mist.kit 2
                                                  (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => q6) fun h =>
         Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)))) }) 2 (Real.log q2) 23 rfl rfl
       have q8 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K) (Tropic.fork Mist.kit 2
                                                  (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => q6) fun h =>
         Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)))) }) 0 (Real.log (Tropic.Op.pow Mist.kit K 2)) 23 rfl rfl
       have q9 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K) (Tropic.fork Mist.kit 2
                                                  (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => q6) fun h =>
         Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)))) }) 3 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2))) 23 rfl rfl
       have q10 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2)))
       have q11 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K) (Tropic.fork Mist.kit 2
                                                   (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => q6) fun h =>
         Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)))) }) 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2))) q4) 23 rfl rfl
       have q12 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K) (Tropic.fork Mist.kit 2
                                                   (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => q6) fun h =>
         Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)))) }) 5 q4 23 rfl rfl
       have q13 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2))) q4
       have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q9 q13)
       have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 q10) _ q14
       have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) 1 2 (@Mist.Rule.log_pow K 2))) _ q15
       have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 7 q6 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 23 rfl rfl) _ _ q12 (Tropic.Op.subRow Mist.kit q4 (Real.log q5))
       have q18 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K) (Tropic.fork Mist.kit 2
                                                   (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => q6) fun h =>
         Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)))) }) 8 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)) 23 rfl rfl
       have q19 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K) (Tropic.fork Mist.kit 2
                                                   (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
         Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => q6) fun h =>
         Tropic.Op.sub Mist.kit (Real.log q2) (Real.log K)))) }) 1 (Real.log K) 23 rfl rfl
       have q20 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log K)
       have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q7 q20)
       have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) 1 3 (@Mist.Rule.log_pow K 3)) _ q21
       have q23 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q22)
       let q26 : ℝ := Tropic.Op.sub Mist.kit q3 q5
       have q30 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) K
       have q31 := @Iff.mp (1 ≤ K) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) K)) q30 (Enough.one hK)
       have q34 := fun (q29 : Tropic.Good Mist.kit true true q5) => have q32 := (Iff.mp (Tropic.Step.pow_odd Mist.kit K q5 1 rfl true) q29 :); have q33 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) K true q31 q32 :);
         (Tropic.Step.pos_one _ q33 :)
       have q35 := Tropic.Step.pow_even Mist.kit K (Tropic.Op.pow Mist.kit K 2) 1 rfl
       have q53 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 K)) (Tropic.Op.leSub Mist.kit q2 K) (Enough.card hK)
       have q60 := fun (q1 : (¬q2 * K ^ 2 ≤ K ^ 3 :)) => have q28 := (fun (q25 : ¬Tropic.Good Mist.kit true false q26) => have q27 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q26) (Tropic.Op.leSub Mist.kit q3 q5)
         (Tropic.Step.sign_cover _ _ q25) :); (q1 q27 :) :); have q38 := (fun (q24 : Tropic.Good Mist.kit false false q2) => have q36 := (Tropic.Step.prod_sign _ _ (Tropic.Op.pow Mist.kit K 2) q3 rfl _ false
         (Tropic.Step.of_zero Mist.kit q2 true q24) q35 :); (Mist.Rule.bridge_np q3 q5 false (Classical.byContradiction q28) q34 q36 :) :); have q43 := (fun (q40 : ¬Tropic.Good Mist.kit true false q2) =>
         have q41 := (Tropic.Step.prod_sign Mist.kit q2 (Tropic.Op.pow Mist.kit K 2) q3 rfl true false (Tropic.Step.sign_cover _ _ q40) q35 :); (Mist.Rule.bridge_np q3 q5 false (Classical.byContradiction q28) q34 q41 :) :); have q46 := (fun
         (q39 : Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit K 2)) => have q44 := (Tropic.Step.prod_sign _ _ _ q3 rfl _ _ (Classical.byContradiction q43) (Tropic.Step.of_zero _ _ true q39) :); (Mist.Rule.bridge_np q3 q5 false
         (Classical.byContradiction q28) q34 q44 :) :); have q47 := (Tropic.Step.prod_nz Mist.kit q2 (Tropic.Op.pow Mist.kit K 2) q3 (@Eq.refl ℝ q3) q38 q46 :); have q48 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
         (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2))) q4) false (Mist.Rule.log_mul _ _ _ rfl q47) :); have q52 := (fun (q49 : Tropic.Good Mist.kit true true q2) => have q50 := (Tropic.Step.prod_sign _ _
         (Tropic.Op.pow Mist.kit K 2) q3 rfl _ false q49 q35 :); (Mist.Rule.bridge_np q3 q5 false (Classical.byContradiction q28) q34 q50 :) :); have q54 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q18
         (Mist.Rule.bridge_lr q2 K false q53 q52) :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q11 q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q54 :);
         have q58 := (fun (q56 : Tropic.Good Mist.kit true true q26) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q3 q5) q56) :);
         (Tropic.Lin.finish Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Real.log K) (Tropic.fork Mist.kit 2 (fun h =>
                                          Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit
            (Tropic.Op.add Mist.kit (Real.log q2) (Real.log (Tropic.Op.pow Mist.kit K 2))) q4) fun h => q4) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) (Tropic.fork Mist.kit 7 (fun h => q6) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
            (Real.log K)))) }) true q6 true (Tropic.Pack.spot (Nat.pow 23 7)) (@Tropic.spot_intro _ _ 7 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
            (Tropic.Pack.spot (Nat.pow 23 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot
            (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 23 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 3))) (Tropic.Pack.plus
            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 23 8))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q55) 0 (@Tropic.checked _ _ _ 23 rfl rfl) (Mist.Rule.bridge_s q3 q5 false q58 q34) :)
       exact Classical.byContradiction q60)
  exact (hc.reciprocal ht.pos (one_le_pow₀ hK.one)
    (one_le_mul_of_one_le_of_one_le hK.one hb.one) (pole_lower hi hK hb)
    (by (set_option backward.isDefEq.respectTransparency false in
         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q3 := World.loss w 2
         let q5 : ℝ := Tropic.Op.pow Mist.kit q3 2
         let q6 : ℝ := Tropic.Op.pow Mist.kit K 3
         let q7 : ℝ := Tropic.Op.mul Mist.kit q5 q6
         let q8 : ℝ := Tropic.Op.mul Mist.kit K D
         let q9 : ℝ := Tropic.Op.mul Mist.kit q7 q8
         let q10 : ℝ := Tropic.Op.mul Mist.kit R q9
         let q11 : ℝ := Tropic.Op.sub Mist.kit q10 S
         have q16 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) R
         have q18 := fun (q15 : ¬Tropic.Good Mist.kit true false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q16 (pos ht) (Tropic.Step.sign_cover _ _ q15)
         let q19 : ℝ := Tropic.Op.pow Mist.kit K 6
         let q21 : ℝ := Tropic.Step.one Mist.kit
         have q22 := @Iff.mp (1 ≤ D) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q21 D)) (Tropic.Op.leSub Mist.kit q21 D) (Budget.one hb)
         have q24 := fun (q20 : ¬Tropic.Good Mist.kit true false D) => have q23 := (Mist.Rule.bridge_nn q21 D true q22 (Tropic.Step.sign_cover _ _ q20) :); (Tropic.Step.pos_one _ q23 :)
         have q25 := Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit K q19 3 rfl) (Classical.byContradiction q24)
         let q26 : ℝ := Tropic.Op.mul Mist.kit q19 D
         let q27 : ℝ := Tropic.Op.mul Mist.kit R q26
         have q28 := Tropic.Step.prod_sign _ _ _ q27 rfl _ false (Classical.byContradiction q18) q25
         have q29 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q27 S)) (Tropic.Op.leSub Mist.kit q27 S) hs
         have q30 := fun (q14 : ¬Tropic.Good Mist.kit true false S) => Mist.Rule.bridge_np q27 S true q29 q14 q28
         let q34 := Real.log q3
         let q35 : ℝ := Tropic.Op.add Mist.kit (Real.log q5) (Real.log q6)
         let q36 := Real.log q7
         let q37 : ℝ := Tropic.Op.sub Mist.kit q35 q36
         let q38 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log D)) (Real.log q8)
         let q39 : ℝ := Tropic.Op.add Mist.kit q36 (Real.log q8)
         let q40 := Real.log q9
         let q41 : ℝ := Tropic.Op.sub Mist.kit q39 q40
         let q42 : ℝ := Tropic.Op.add Mist.kit (Real.log R) q40
         let q43 := Real.log q10
         let q44 : ℝ := Tropic.Op.sub Mist.kit q42 q43
         let q45 : ℝ := Tropic.Op.sub Mist.kit q43 (Real.log S)
         let q46 : ℝ := Tropic.Op.add Mist.kit (Real.log q19) (Real.log D)
         let q47 := Real.log q26
         let q48 : ℝ := Tropic.Op.sub Mist.kit q46 q47
         let q49 := Real.log q27
         let q50 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) q47) q49
         let q51 : (Tropic.Basis Mist.kit) := { base := 73, env := Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) (Tropic.fork Mist.kit 1 (fun h => q34) fun h =>
                                                  Real.log q6)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log K) fun h => q35) (Tropic.fork Mist.kit 5 (fun h => q37) fun h => q36))) (Tropic.fork Mist.kit 9
                                                  (Tropic.fork Mist.kit 7 (fun h => Real.log D) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log D)) fun h => q38)) (Tropic.fork Mist.kit 11
                                                  (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => q39) (Tropic.fork Mist.kit 12 (fun h => q41) fun h => q40)))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16
           (Tropic.fork Mist.kit 14 (fun h => Real.log R) (Tropic.fork Mist.kit 15 (fun h => q42) fun h => q44)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => q43) fun h => q45) (Tropic.fork Mist.kit 19 (fun h => Real.log S)
           fun h => Real.log q19))) (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => q46) fun h => q48) (Tropic.fork Mist.kit 23 (fun h => q47) fun h => Tropic.Op.add Mist.kit (Real.log R) q47))
           (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => q50) fun h => q49) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.sub Mist.kit q49 (Real.log S)) fun h => Tropic.Op.sub Mist.kit q34 (Real.log K))))) }
         have q52 := Tropic.spot_intro Mist.kit q51 0 (Real.log q5) 73 rfl rfl
         have q53 := Tropic.Lin.rscale _ _ _ _ q52 _ _ (Tropic.spot_intro Mist.kit q51 1 q34 73 rfl rfl) _ _ (Mist.Rule.log_pow q3 2)
         have q54 := Tropic.spot_intro Mist.kit q51 2 (Real.log q6) 73 rfl rfl
         have q55 := Tropic.spot_intro Mist.kit q51 3 (Real.log K) 73 rfl rfl
         have q56 := Tropic.Lin.rscale Mist.kit q51 (Real.log q6) (Tropic.Pack.spot (Nat.pow 73 2)) q54 (Real.log K) (Tropic.Pack.spot (Nat.pow 73 3)) q55 1 3 (Mist.Rule.log_pow K 3)
         have q57 := Tropic.Lin.rzNeg Mist.kit q51 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 3)) 3))) q56
         have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q53) _ q57
         have q59 := Tropic.Lin.radd _ _ _ _ q52 _ _ q54 _ _ (Tropic.spot_intro Mist.kit q51 4 q35 73 rfl rfl) rfl
         have q60 := Tropic.Lin.radd Mist.kit q51 q37 (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.spot_intro Mist.kit q51 5 q37 73 rfl rfl) q36 (Tropic.Pack.spot (Nat.pow 73 6)) (Tropic.spot_intro Mist.kit q51 6 q36 73 rfl rfl) q35
           (Tropic.Pack.spot (Nat.pow 73 4)) (Tropic.spot_intro Mist.kit q51 4 q35 73 rfl rfl) (Tropic.Op.subRow Mist.kit q35 q36)
         have q61 := Tropic.Lin.rzNeg Mist.kit q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.Pack.spot (Nat.pow 73 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4)))) q60
         have q62 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.rzPlus _ _ _ q59 _ q61)
         have q63 := Tropic.spot_intro Mist.kit q51 7 (Real.log D) 73 rfl rfl
         have q64 := Tropic.spot_intro Mist.kit q51 8 (Tropic.Op.add Mist.kit (Real.log K) (Real.log D)) 73 rfl rfl
         have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q55 _ _ q63 _ _ q64 rfl) _ (@Tropic.Lin.rzNeg _ q51 _ (@Tropic.Lin.radd _ q51 q38 _ (@Tropic.spot_intro _ q51 9 q38 73 rfl rfl) _ _
           (@Tropic.spot_intro _ q51 10 _ 73 rfl rfl) _ _ q64 (@Tropic.Op.subRow _ _ _)))
         have q66 := Tropic.spot_intro Mist.kit q51 10 (Real.log q8) 73 rfl rfl
         have q67 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q51 6 q36 73 rfl rfl) _ _ q66 _ _ (Tropic.spot_intro Mist.kit q51 11 q39 73 rfl rfl) rfl
         have q68 := Tropic.spot_intro Mist.kit q51 14 (Real.log R) 73 rfl rfl
         have q69 := Tropic.Lin.radd _ _ _ _ q68 _ _ (Tropic.spot_intro Mist.kit q51 13 q40 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q51 15 q42 73 rfl rfl) rfl
         have q70 := Tropic.Lin.radd Mist.kit q51 q41 (Tropic.Pack.spot (Nat.pow 73 12)) (Tropic.spot_intro Mist.kit q51 12 q41 73 rfl rfl) q40 (Tropic.Pack.spot (Nat.pow 73 13)) (Tropic.spot_intro Mist.kit q51 13 q40 73 rfl rfl) q39
           (Tropic.Pack.spot (Nat.pow 73 11)) (Tropic.spot_intro Mist.kit q51 11 q39 73 rfl rfl) (Tropic.Op.subRow Mist.kit q39 q40)
         have q71 := Tropic.Lin.rzNeg Mist.kit q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 12)) (Tropic.Pack.spot (Nat.pow 73 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 11)))) q70
         have q72 := Tropic.Lin.rzPlus _ _ _ q67 _ (Tropic.Lin.rzPlus _ _ _ q71 _ q69)
         have q73 := Tropic.Lin.rzPlus _ _ _ q62 _ (Tropic.Lin.rzPlus _ _ _ q65 _ q72)
         have q74 := Tropic.Lin.radd Mist.kit q51 q44 (Tropic.Pack.spot (Nat.pow 73 16)) (Tropic.spot_intro Mist.kit q51 16 q44 73 rfl rfl) q43 (Tropic.Pack.spot (Nat.pow 73 17)) (Tropic.spot_intro Mist.kit q51 17 q43 73 rfl rfl) q42
           (Tropic.Pack.spot (Nat.pow 73 15)) (Tropic.spot_intro Mist.kit q51 15 q42 73 rfl rfl) (Tropic.Op.subRow Mist.kit q42 q43)
         have q75 := Tropic.Lin.rzNeg Mist.kit q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 16)) (Tropic.Pack.spot (Nat.pow 73 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 15)))) q74
         have q76 := Tropic.spot_intro Mist.kit q51 19 (Real.log S) 73 rfl rfl
         have q77 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q51 18 q45 73 rfl rfl) _ _ q76 _ _ (Tropic.spot_intro Mist.kit q51 17 q43 73 rfl rfl) (Tropic.Op.subRow Mist.kit q43 (Real.log S))
         have q78 := Tropic.Lin.rzNeg Mist.kit q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 18)) (Tropic.Pack.spot (Nat.pow 73 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 17)))) q77
         have q79 := Tropic.spot_intro Mist.kit q51 20 (Real.log q19) 73 rfl rfl
         have q80 := Tropic.Lin.rscale _ _ _ _ q79 _ _ q55 _ _ (Mist.Rule.log_pow K 6)
         have q81 := Tropic.Lin.rzPlus _ _ _ q80 _ (@Tropic.Lin.rzNeg _ q51 _ (@Tropic.Lin.radd _ q51 _ _ q79 _ _ q63 q46 _ (@Tropic.spot_intro _ q51 21 q46 73 rfl rfl) rfl))
         have q82 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q75 _ q78) _ q81
         have q83 := Tropic.Lin.radd Mist.kit q51 q48 (Tropic.Pack.spot (Nat.pow 73 22)) (Tropic.spot_intro Mist.kit q51 22 q48 73 rfl rfl) q47 (Tropic.Pack.spot (Nat.pow 73 23)) (Tropic.spot_intro Mist.kit q51 23 q47 73 rfl rfl) q46
           (Tropic.Pack.spot (Nat.pow 73 21)) (Tropic.spot_intro Mist.kit q51 21 q46 73 rfl rfl) (Tropic.Op.subRow Mist.kit q46 q47)
         have q84 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q51 _ _ q68 q47 _ (Tropic.spot_intro Mist.kit q51 23 q47 73 rfl rfl) _ _ (@Tropic.spot_intro _ q51 24 _ 73 rfl rfl) rfl)
         have q85 := Tropic.spot_intro Mist.kit q51 27 (Tropic.Op.sub Mist.kit q49 (Real.log S)) 73 rfl rfl
         have q86 := Tropic.Lin.radd _ _ _ _ q85 _ _ q76 _ _ (Tropic.spot_intro Mist.kit q51 26 q49 73 rfl rfl) (Tropic.Op.subRow Mist.kit q49 (Real.log S))
         have q87 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q51 28 _ 73 rfl rfl) _ _ q55 _ _ (Tropic.spot_intro Mist.kit q51 1 q34 73 rfl rfl) (Tropic.Op.subRow Mist.kit q34 (Real.log K))
         have q88 := Tropic.Lin.rzPlus _ _ _ q86 _ (Tropic.Lin.rzTimes _ _ _ q87 2)
         have q89 := Tropic.spot_intro Mist.kit q51 24 (Tropic.Op.add Mist.kit (Real.log R) q47) 73 rfl rfl
         have q90 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log R) q47) q49
         have q91 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q51 25 q50 73 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q51 26 q49 73 rfl rfl) _ _ q89 q90
         have q92 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q83 _ q84) _ (Tropic.Lin.rzPlus _ _ _ q91 _ q88)
         have q93 := Tropic.Lin.rzPlus _ _ _ q73 _ (Tropic.Lin.rzPlus _ _ _ q82 _ q92)
         have q118 := fun (q116 : Tropic.Good Mist.kit false false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q16 (pos ht) (Tropic.Step.of_zero Mist.kit R true q116)
         have q146 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 K)) (Tropic.Op.leSub Mist.kit q3 K) (Enough.loss hK)
         have q147 := Tropic.spot_intro Mist.kit q51 28 (Tropic.Op.sub Mist.kit q34 (Real.log K)) 73 rfl rfl
         have q165 := fun (q163 : ¬Tropic.Good Mist.kit true false q21) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q163)
         have q173 := fun (q1 : (¬R * (q3 ^ 2 * K ^ 3 * (K * D)) ≤ S :)) => have q13 := (fun (q4 : Tropic.Good Mist.kit true true q11) => have q12 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q11) (Tropic.Op.leSub Mist.kit q10 S) q4 :);
           (q1 q12 :) :); have q98 := (fun (q94 : Tropic.Good Mist.kit false false q7) => have q95 := (Tropic.Step.prod_left Mist.kit q7 q8 q9 (@Eq.refl ℝ q9) q94 :); have q96 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _
           (Classical.byContradiction q18) (Tropic.Step.of_zero Mist.kit q9 true q95) :); (Mist.Rule.bridge_pn q10 S false q13 (Classical.byContradiction q30) q96 :) :); have q99 := (Tropic.Step.of_zero Mist.kit q37 false
           (Mist.Rule.log_mul _ _ _ rfl q98) :); have q100 := (Tropic.Lin.ofGood _ _ _ q45 _ _ _ (Tropic.spot_intro Mist.kit q51 5 q37 73 rfl rfl) q99 :); have q101 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q45 _ q93)
           (Tropic.Pack.spot (Nat.pow 73 5)) q100 :); have q106 := (fun (q102 : Tropic.Good Mist.kit false false q8) => have q103 := (Tropic.Step.prod_right Mist.kit q7 q8 q9 (@Eq.refl ℝ q9) q102 :);
           have q104 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q18) (Tropic.Step.of_zero Mist.kit q9 true q103) :); (Mist.Rule.bridge_pn q10 S false q13 (Classical.byContradiction q30) q104 :) :);
           have q107 := (Tropic.Step.of_zero Mist.kit q38 false (Mist.Rule.log_mul _ _ _ rfl q106) :); have q108 := (Tropic.Lin.ofGood Mist.kit q51 true q45 false q38 (Tropic.Pack.spot (Nat.pow 73 9))
           (Tropic.spot_intro Mist.kit q51 9 q38 73 rfl rfl) q107 :); have q112 := (fun (q109 : Tropic.Good Mist.kit false false q9) => have q110 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q18)
           (Tropic.Step.of_zero Mist.kit q9 true q109) :); (Mist.Rule.bridge_pn q10 S false q13 (Classical.byContradiction q30) q110 :) :); have q113 := (Tropic.Step.of_zero Mist.kit q41 false (Mist.Rule.log_mul _ _ _ rfl q112) :);
           have q114 := (Tropic.Lin.ofGood _ _ _ q45 _ _ _ (Tropic.spot_intro Mist.kit q51 12 q41 73 rfl rfl) q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 9)) q108 (Tropic.Pack.spot (Nat.pow 73 12)) q114 :);
           have q119 := (Tropic.Step.prod_nz Mist.kit R q9 q10 rfl q118 q112 :); have q120 := (Tropic.Step.of_zero Mist.kit q44 false (Mist.Rule.log_mul _ _ _ rfl q119) :); have q121 := (Tropic.Lin.ofGood _ _ _ q45 _ _ _
           (Tropic.spot_intro Mist.kit q51 16 q44 73 rfl rfl) q120 :); have q129 := (fun (q122 : Tropic.Good Mist.kit false false q19) => have q123 := (@Iff.mp (Tropic.Good Mist.kit false false q19) (Tropic.Good Mist.kit false false K)
           (Tropic.Step.pow_zero_link Mist.kit K q19 5 rfl) q122 :); have q124 := (@Iff.mpr (Tropic.Good Mist.kit false false q6) (Tropic.Good Mist.kit false false K) (Tropic.Step.pow_zero_link Mist.kit K q6 2 rfl) q123 :);
           have q125 := (Tropic.Step.prod_right Mist.kit q5 q6 q7 (@Eq.refl ℝ q7) q124 :); have q126 := (Tropic.Step.prod_left Mist.kit q7 q8 q9 (@Eq.refl ℝ q9) q125 :); have q127 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _
           (Classical.byContradiction q18) (Tropic.Step.of_zero Mist.kit q9 true q126) :); (Mist.Rule.bridge_pn q10 S false q13 (Classical.byContradiction q30) q127 :) :); have q134 := (fun (q130 : Tropic.Good Mist.kit false false D) =>
           have q131 := (Tropic.Step.prod_right Mist.kit q7 q8 q9 (@Eq.refl ℝ q9) (Tropic.Step.prod_right Mist.kit K D q8 rfl q130) :); have q132 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q18)
           (Tropic.Step.of_zero Mist.kit q9 true q131) :); (Mist.Rule.bridge_pn q10 S false q13 (Classical.byContradiction q30) q132 :) :); have q135 := (Tropic.Step.prod_nz Mist.kit q19 D q26 (@Eq.refl ℝ q26) q129 q134 :);
           have q136 := (Tropic.Step.of_zero Mist.kit q48 true (Mist.Rule.log_mul _ _ _ rfl q135) :); have q137 := (Tropic.Lin.ofGood _ _ _ q45 _ _ _ (Tropic.spot_intro Mist.kit q51 22 q48 73 rfl rfl) q136 :);
           have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 73 16)) q121 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 22))) q137 :); have q139 := (Tropic.Step.prod_nz Mist.kit R q26 q27 (@Eq.refl ℝ q27) q118 q135 :);
           have q140 := (Tropic.Step.of_zero Mist.kit q50 true (Mist.Rule.log_mul _ _ _ rfl q139) :); have q141 := (Tropic.Lin.ofGood Mist.kit q51 true q45 true q50 (Tropic.Pack.spot (Nat.pow 73 25))
           (Tropic.spot_intro Mist.kit q51 25 q50 73 rfl rfl) q140 :); have q144 := (fun (q142 : Tropic.Good Mist.kit true true q27) => Tropic.Step.prod_nz Mist.kit R q26 q27 (@Eq.refl ℝ q27) q118 q135
           (Tropic.Step.sign_zero _ _ q28 q142) :); have q145 := (Tropic.Lin.ofGood _ _ true q45 true _ _ q85 (Mist.Rule.bridge_lr q27 S false q29 q144) :); have q156 := (fun (q153 : Tropic.Good Mist.kit true true S) =>
           have q154 := (Tropic.Step.sign_zero _ _ q28 (Mist.Rule.bridge_nn q27 S true q29 q153) :); (Tropic.Step.prod_nz Mist.kit R q26 q27 (@Eq.refl ℝ q27) q118 q135 q154 :) :); have q158 := (fun
           (q33 : ¬Tropic.Good Mist.kit true true q3) => have q148 := (Tropic.Lin.ofGood _ _ true q45 true _ _ q147 (Mist.Rule.bridge_lr q3 K false q146 q33) :); have q149 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 73 28))) q148 2 :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 27))) q145 _ q149 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 73 25))) q141 _ q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q101 _ q115) _ (Tropic.Lin.plus _ _ _ _ _ q138 _ q151) :); (Tropic.Lin.finish Mist.kit q51 true q45 true (Tropic.Pack.spot
           (Nat.pow 73 18)) (@Tropic.spot_intro _ _ 18 _ 73 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 2)) 1)
           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 3)) 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 0)) (Tropic.Pack.spot (Nat.pow 73 2))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 73 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 5)) (Tropic.Pack.spot (Nat.pow 73 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 4)))))))
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 3)) (Tropic.Pack.spot (Nat.pow 73 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 8)))) (Tropic.Pack.swap
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 9)) (Tropic.Pack.spot (Nat.pow 73 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 73 6)) (Tropic.Pack.spot (Nat.pow 73 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
           (Nat.pow 73 12)) (Tropic.Pack.spot (Nat.pow 73 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 14)) (Tropic.Pack.spot (Nat.pow 73 13)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 15)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 16)) (Tropic.Pack.spot
           (Nat.pow 73 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 18)) (Tropic.Pack.spot (Nat.pow 73 19))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 73 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 73 3)) 6))) (Tropic.Pack.swap
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 20)) (Tropic.Pack.spot (Nat.pow 73 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 21))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 22)) (Tropic.Pack.spot (Nat.pow 73 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
           (Nat.pow 73 14)) (Tropic.Pack.spot (Nat.pow 73 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 25)) (Tropic.Pack.spot
           (Nat.pow 73 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 27)) (Tropic.Pack.spot (Nat.pow 73 19))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 73 26)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 28)) (Tropic.Pack.spot (Nat.pow 73 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 1)))) 2))))))
           (Tropic.Pack.spot (Nat.pow 73 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 9)) (Tropic.Pack.spot (Nat.pow 73 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 73 16)) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 73 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 25))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 73 27))) (Tropic.Pack.times (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 73 28))) 2))))) q152 0 (@Tropic.checked _ q51 _ 73 rfl rfl) (Mist.Rule.bridge_s q10 S false q13 q156) :) :); have q160 := (fun (q31 : q3 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q32 := (@Iff.mp (q3 = 2)
           (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left q31) :); (Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false
           (Tropic.Step.of_zero _ _ false q32) (Mist.Rule.pos_nat 0) (Classical.byContradiction q158) :) :); have q161 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w 2) q160) :); have q162 := (@Iff.mp (q3 = 1)
           (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 q21)) (Tropic.Op.eqSub Mist.kit q3 q21) q161 :); have q166 := (Mist.Rule.bridge_nn q3 q21 false (Tropic.Step.of_zero _ _ false q162)
           (Classical.byContradiction q165) :); have q167 := (Tropic.Step.sign_zero Mist.kit q3 q166 (Classical.byContradiction q158) :); have q168 := (@Iff.mpr (Tropic.Good Mist.kit false false q5) (Tropic.Good Mist.kit false false q3)
           (Tropic.Step.pow_zero_link Mist.kit q3 q5 1 rfl) q167 :); have q169 := (Tropic.Step.prod_left Mist.kit q5 q6 q7 (@Eq.refl ℝ q7) q168 :); have q170 := (Tropic.Step.prod_left Mist.kit q7 q8 q9 (@Eq.refl ℝ q9) q169 :);
           have q171 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q18) (Tropic.Step.of_zero Mist.kit q9 true q170) :); (Mist.Rule.bridge_pn q10 S false q13 (Classical.byContradiction q30) q171 :)
         exact Classical.byContradiction q173))).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           let q3 := World.loss w 2
                                                           let q6 : ℝ := Tropic.Op.mul Mist.kit K D
                                                           let q7 : ℝ := Tropic.Op.mul Mist.kit q3 q6
                                                           let q8 : ℝ := Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit K 2) D
                                                           have q11 := Tropic.Step.pow_even Mist.kit K (Tropic.Op.pow Mist.kit K 2) 1 rfl
                                                           have q13 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) D
                                                           have q14 := @Iff.mp (1 ≤ D) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) D)) q13 (Budget.one hb)
                                                           have q16 := fun (q12 : ¬Tropic.Good Mist.kit true false D) => have q15 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) D true q14 (Tropic.Step.sign_cover _ _ q12) :);
                                                             (Tropic.Step.pos_one _ q15 :)
                                                           have q17 := Tropic.Step.prod_sign _ _ _ _ rfl false _ q11 (Classical.byContradiction q16)
                                                           let q19 := Real.log q7
                                                           let q20 : ℝ := Tropic.Op.sub Mist.kit q19 (Real.log q8)
                                                           have q21 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log K) (Tropic.fork Mist.kit 1
                                                                                                       (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log D))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                                                       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log D)) (Real.log q6)) fun h => Real.log q6)
                                                                                                       (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)))) (Tropic.fork Mist.kit 10
                                                             (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q19) fun h => q19) (Tropic.fork Mist.kit 9
                                                             (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))) (Tropic.fork Mist.kit 12
                                                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q8)) fun h => Real.log q8)
                                                             (Tropic.fork Mist.kit 13 (fun h => q20) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 0 (Real.log K) 33 rfl rfl
                                                           have q22 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log K) (Tropic.fork Mist.kit 1
                                                                                                       (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log D))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                                                       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log D)) (Real.log q6)) fun h => Real.log q6)
                                                                                                       (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)))) (Tropic.fork Mist.kit 10
                                                             (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q19) fun h => q19) (Tropic.fork Mist.kit 9
                                                             (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))) (Tropic.fork Mist.kit 12
                                                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q8)) fun h => Real.log q8)
                                                             (Tropic.fork Mist.kit 13 (fun h => q20) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 1 (Real.log D) 33 rfl rfl
                                                           have q23 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log K) (Tropic.fork Mist.kit 1
                                                                                                       (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log D))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                                                       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log D)) (Real.log q6)) fun h => Real.log q6)
                                                                                                       (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)))) (Tropic.fork Mist.kit 10
                                                             (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q19) fun h => q19) (Tropic.fork Mist.kit 9
                                                             (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))) (Tropic.fork Mist.kit 12
                                                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q8)) fun h => Real.log q8)
                                                             (Tropic.fork Mist.kit 13 (fun h => q20) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 2 (Tropic.Op.add Mist.kit (Real.log K) (Real.log D)) 33 rfl rfl
                                                           have q24 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log K) (Real.log D))
                                                           have q25 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 33 rfl rfl) _ _ q23 (@Tropic.Op.subRow _ _ _))
                                                           have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ q23 q24) _ q25
                                                           have q27 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log K) (Tropic.fork Mist.kit 1
                                                                                                       (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log D))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                                                       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log D)) (Real.log q6)) fun h => Real.log q6)
                                                                                                       (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)))) (Tropic.fork Mist.kit 10
                                                             (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q19) fun h => q19) (Tropic.fork Mist.kit 9
                                                             (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))) (Tropic.fork Mist.kit 12
                                                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q8)) fun h => Real.log q8)
                                                             (Tropic.fork Mist.kit 13 (fun h => q20) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 5 (Real.log q3) 33 rfl rfl
                                                           have q28 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log K) (Tropic.fork Mist.kit 1
                                                                                                       (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log D))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                                                       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log D)) (Real.log q6)) fun h => Real.log q6)
                                                                                                       (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)))) (Tropic.fork Mist.kit 10
                                                             (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q19) fun h => q19) (Tropic.fork Mist.kit 9
                                                             (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))) (Tropic.fork Mist.kit 12
                                                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q8)) fun h => Real.log q8)
                                                             (Tropic.fork Mist.kit 13 (fun h => q20) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 4 (Real.log q6) 33 rfl rfl
                                                           have q29 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log K) (Tropic.fork Mist.kit 1
                                                                                                       (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log D))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                                                       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log D)) (Real.log q6)) fun h => Real.log q6)
                                                                                                       (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)))) (Tropic.fork Mist.kit 10
                                                             (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q19) fun h => q19) (Tropic.fork Mist.kit 9
                                                             (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))) (Tropic.fork Mist.kit 12
                                                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q8)) fun h => Real.log q8)
                                                             (Tropic.fork Mist.kit 13 (fun h => q20) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 6 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) 33 rfl rfl
                                                           have q30 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6))
                                                           have q31 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log K) (Tropic.fork Mist.kit 1
                                                                                                       (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log D))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                                                       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log D)) (Real.log q6)) fun h => Real.log q6)
                                                                                                       (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)))) (Tropic.fork Mist.kit 10
                                                             (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q19) fun h => q19) (Tropic.fork Mist.kit 9
                                                             (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))) (Tropic.fork Mist.kit 12
                                                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q8)) fun h => Real.log q8)
                                                             (Tropic.fork Mist.kit 13 (fun h => q20) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 7 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                             (Real.log q6)) q19) 33 rfl rfl
                                                           have q32 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log K) (Tropic.fork Mist.kit 1
                                                                                                       (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log D))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                                                       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log D)) (Real.log q6)) fun h => Real.log q6)
                                                                                                       (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)))) (Tropic.fork Mist.kit 10
                                                             (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q19) fun h => q19) (Tropic.fork Mist.kit 9
                                                             (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))) (Tropic.fork Mist.kit 12
                                                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q8)) fun h => Real.log q8)
                                                             (Tropic.fork Mist.kit 13 (fun h => q20) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 8 q19 33 rfl rfl
                                                           have q33 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q19
                                                           have q34 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q31 _ _ q32 _ _ q29 q33)
                                                           have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q27 _ _ q28 _ _ q29 q30) _ q34
                                                           have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 33 rfl rfl) _ _ q21 1 2 (@Mist.Rule.log_pow K 2)) _ (@Tropic.Lin.rzNeg _ _ _
                                                             (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 33 rfl rfl) _ _ q22 _ _ (@Tropic.spot_intro _ _ 10 _ 33 rfl rfl) rfl))
                                                           have q37 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 13 q20 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 12 _ 33 rfl rfl) _ _ q32 (Tropic.Op.subRow Mist.kit q19 (Real.log q8))
                                                           have q38 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log K)
                                                           have q39 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 14 _ 33 rfl rfl) _ _ q21 _ _ q27 q38
                                                           have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q37) _ q39
                                                           have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 11 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 12 _ 33 rfl rfl) _ _
                                                             (@Tropic.spot_intro _ _ 10 _ 33 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q40
                                                           have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q35) _ (Tropic.Lin.rzPlus _ _ _ q36 _ q41)
                                                           have q47 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log K) (Tropic.fork Mist.kit 1
                                                                                                       (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log D))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                                                       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log D)) (Real.log q6)) fun h => Real.log q6)
                                                                                                       (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)))) (Tropic.fork Mist.kit 10
                                                             (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q19) fun h => q19) (Tropic.fork Mist.kit 9
                                                             (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))) (Tropic.fork Mist.kit 12
                                                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q8)) fun h => Real.log q8)
                                                             (Tropic.fork Mist.kit 13 (fun h => q20) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K)
                                                             (Real.log D)) (Real.log q6)) 33 rfl rfl
                                                           have q54 := Tropic.Step.pow_zero_link Mist.kit K (Tropic.Op.pow Mist.kit K 2) 1 rfl
                                                           have q65 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log K) (Tropic.fork Mist.kit 1
                                                                                                       (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log D))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                                                       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log D)) (Real.log q6)) fun h => Real.log q6)
                                                                                                       (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)))) (Tropic.fork Mist.kit 10
                                                             (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q19) fun h => q19) (Tropic.fork Mist.kit 9
                                                             (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))) (Tropic.fork Mist.kit 12
                                                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q8)) fun h => Real.log q8)
                                                             (Tropic.fork Mist.kit 13 (fun h => q20) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 11 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log
                                                             (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q8)) 33 rfl rfl
                                                           have q66 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 K)) (Tropic.Op.leSub Mist.kit q3 K) (Enough.loss hK)
                                                           have q67 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log K) (Tropic.fork Mist.kit 1
                                                                                                       (fun h => Real.log D) fun h => Tropic.Op.add Mist.kit (Real.log K) (Real.log D))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3
                                                                                                       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log D)) (Real.log q6)) fun h => Real.log q6)
                                                                                                       (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)))) (Tropic.fork Mist.kit 10
                                                             (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q19) fun h => q19) (Tropic.fork Mist.kit 9
                                                             (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D))) (Tropic.fork Mist.kit 12
                                                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q8)) fun h => Real.log q8)
                                                             (Tropic.fork Mist.kit 13 (fun h => q20) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) 14 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)) 33 rfl rfl
                                                           have q79 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
                                                           have q84 := fun (q82 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q82)
                                                           have q91 := fun (q89 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q89)
                                                           have q93 := fun (q1 : (¬q3 * (K * D) ≤ K ^ 2 * D :)) => have q10 := (fun (q5 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q8)) => have q9 := (@Iff.mpr _
                                                             (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q8)) (Tropic.Op.leSub Mist.kit q7 q8) q5 :); (q1 q9 :) :); have q45 := (fun
                                                             (q43 : Tropic.Good Mist.kit false false q6) => have q44 := (Tropic.Step.of_zero Mist.kit q7 true (Tropic.Step.prod_right Mist.kit q3 q6 q7 rfl q43) :);
                                                             (Mist.Rule.bridge_pn q7 q8 false q10 q17 q44 :) :); have q46 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K) (Real.log D))
                                                             (Real.log q6)) false (Mist.Rule.log_mul _ _ _ rfl q45) :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q42) (Tropic.Pack.spot (Nat.pow 33 3))
                                                             (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q47 q46) :); have q51 := (fun (q49 : Tropic.Good Mist.kit false false q7) => Mist.Rule.bridge_pn q7 q8 false q10 q17
                                                             (Tropic.Step.of_zero Mist.kit q7 true q49) :); have q52 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q19) false
                                                             (Mist.Rule.log_mul _ _ _ rfl q51) :); have q58 := (fun (q53 : Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit K 2)) => have q55 := (@Iff.mp
                                                             (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit K 2)) (Tropic.Good Mist.kit false false K) q54 q53 :); have q56 := (Tropic.Step.prod_left Mist.kit K D q6
                                                             (@Eq.refl ℝ q6) q55 :); have q57 := (Tropic.Step.of_zero Mist.kit q7 true (Tropic.Step.prod_right Mist.kit q3 q6 q7 rfl q56) :);
                                                             (Mist.Rule.bridge_pn q7 q8 false q10 q17 q57 :) :); have q62 := (fun (q59 : Tropic.Good Mist.kit false false D) => have q60 := (Tropic.Step.prod_right Mist.kit q3 q6 q7 rfl
                                                             (Tropic.Step.prod_right Mist.kit K D q6 rfl q59) :); (Mist.Rule.bridge_pn q7 q8 false q10 q17 (Tropic.Step.of_zero Mist.kit q7 true q60) :) :);
                                                             have q63 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q58 q62) :); have q64 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                             (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q8)) true q63 :); have q73 := (fun (q71 : Tropic.Good Mist.kit true true q8) =>
                                                             Tropic.Step.prod_nz _ _ _ _ rfl q58 q62 (Tropic.Step.sign_zero _ _ q17 q71) :); have q75 := (fun (q18 : ¬Tropic.Good Mist.kit true true q3) =>
                                                             have q68 := (Tropic.Lin.ofGood _ _ true q20 true _ _ q67 (Mist.Rule.bridge_lr q3 K false q66 q18) :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 33 11))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q65 q64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                             (Nat.pow 33 7)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q31 q52) _ q69 :); (Tropic.Lin.finish Mist.kit
                                                             ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log K) (Tropic.fork Mist.kit 1 (fun h => Real.log D) fun h =>
                                                                  Tropic.Op.add Mist.kit (Real.log K) (Real.log D))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log K)
                                                                  (Real.log D)) (Real.log q6)) fun h => Real.log q6) (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6))))
                                                                  (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q6)) q19) fun h =>
                                                             q19) (Tropic.fork Mist.kit 9 (fun h => Real.log (Tropic.Op.pow Mist.kit K 2)) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)))
                                                             (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit K 2)) (Real.log D)) (Real.log q8))
                                                             fun h => Real.log q8) (Tropic.fork Mist.kit 13 (fun h => q20) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log K)))) }) true q20 true (Tropic.Pack.spot (Nat.pow 33 13))
                                                             (@Tropic.spot_intro _ _ 13 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))))) (Tropic.Pack.spot
                                                             (Nat.pow 33 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 33 14)))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q70) 0 (@Tropic.checked _ _ _ 33 rfl rfl) (Mist.Rule.bridge_s q7 q8 false q10 q73) :) :); have q78 := (fun
                                                             (q4 : Tropic.Good Mist.kit true false K) => have q76 := (Tropic.Step.prod_sign _ _ _ q6 rfl _ _ q4 (Classical.byContradiction q16) :);
                                                             have q77 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ false (Classical.byContradiction q75) q76 :); (Mist.Rule.bridge_pn q7 q8 false q10 q17 q77 :) :); have q86 := (fun
                                                             (q80 : q3 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q81 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2)))
                                                             (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left q80) :); have q85 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q81)
                                                             (Classical.byContradiction q84) :); (Mist.Rule.bridge_np q3 K true q66 q78 q85 :) :); have q87 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w 2) q86) :);
                                                             have q88 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q79 q87 :); have q92 := (Mist.Rule.bridge_nn q3
                                                             (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q88) (Classical.byContradiction q91) :); (Mist.Rule.bridge_np q3 K true q66 q78 q92 :)
                                                           exact Classical.byContradiction q93))

lemma frame_atom {l m n : ℕ} (ht : PeakBound w R t)
    (hK : Enough X w K) (hp : Pole X F b)
    (hb : Budget X b ((2 ^ l : ℕ) • t.base) w D)
    (hr : R * (K^28)^l * (K^6*D) ≤ S)
    (hs : K^7*D ≤ S) (a : Atom X l m n) :
    Control w S (frameEval X b l (m+n) t (atom X l m n a)) (S^(4^l*m+n)) := by
  obtain ⟨i,hi⟩ := X.exists_peak w t.base
  obtain ⟨hu,j,hj,hT⟩ := ht.iterate hi hK l
  have hp' := hu.inv_affinePole hj hK hp (by rw [PV.Inf.base_nsmul]; exact hb) hr
  have hle : R * (K^28)^l ≤ S :=
    (le_mul_of_one_le_right hu.pos.le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK.one) hb.one)).trans hr
  have hle' : R ≤ S := (le_mul_of_one_le_right ht.pos.le
    (one_le_pow₀ (one_le_pow₀ hK.one))).trans hle
  have hup := ((ht.relax hle').word hi hK a.1).mul
    ((hp'.mul (hT.relax hu.pos hle)).pow m)
  have hdown := ((hu.relax hle).word hj hK a.2).mul (hp'.pow n)
  rw [frameEval_affine b t l m n hi.ne hj.ne]
  exact (hup.mul hdown).mono (combine hK.one hb.one (by positivity) hs m n)

end SAV.MX.PeakBound
